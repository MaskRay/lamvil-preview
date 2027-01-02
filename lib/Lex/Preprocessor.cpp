//===- Preprocessor.cpp - The tokens of a translation unit ----------------===//
#include "Lex/Preprocessor.h"

using namespace lamvil;

Preprocessor::Preprocessor(const PreprocessorOptions &options, Diagnostics &diags, SourceManager &sources, Arena &arena)
    : options(options), diags(diags), sources(sources), arena(arena), state{options.lang, arena, identifiers},
      identifiers(arena) {
  addKeywords(identifiers, options.lang);
  id_defined = &identifiers.get("defined");
  id_va_args = &identifiers.get("__VA_ARGS__");
  id_va_opt = &identifiers.get("__VA_OPT__");
  using enum BuiltinMacro;
  const std::pair<const char *, BuiltinMacro> builtins[] = {
      {"__FILE__", File},
      {"__FILE_NAME__", FileName},
      {"__BASE_FILE__", BaseFile},
      {"__LINE__", Line},
      {"__COUNTER__", Counter},
      {"__DATE__", Date},
      {"__TIME__", Time},
      {"__TIMESTAMP__", Timestamp},
      {"__INCLUDE_LEVEL__", IncludeLevel},
      {"_Pragma", Pragma},
      {"__has_builtin", HasBuiltin},
      {"__has_constexpr_builtin", HasConstexprBuiltin},
      {"__has_feature", HasFeature},
      {"__has_extension", HasExtension},
      {"__has_attribute", HasAttribute},
      {options.lang.isCXX() ? "__has_cpp_attribute" : "__has_c_attribute",
       options.lang.isCXX() ? HasCppAttribute : HasCAttribute},
      {"__has_declspec_attribute", HasDeclspecAttribute},
      {"__declspec", Declspec},
      {"__has_warning", HasWarning},
      {"__has_include", HasInclude},
      {"__has_include_next", HasIncludeNext},
      {"__has_embed", HasEmbed},
      {"__is_identifier", IsIdentifier},
      {"__building_module", BuildingModule},
  };
  for (auto [name, kind] : builtins) {
    if (kind == Declspec ? !options.declspec : options.is_preprocessed)
      continue;
    Macro *m = arena.create<Macro>();
    m->builtin = kind;
    m->is_lexed = true;
    identifiers.get(name).macro = m;
  }
}

void Preprocessor::enterFile(SourceText *file, SourceLoc included_at) {
  SourceLoc base = sources.enter(file, included_at);
  file->was_included = true;
  frames.push_back(
      {Lexer(state, *file, base), file, uint32_t(conditionals.size()), nullptr, tokens.size(), num_directives, false});
  lexer = &frames.back().lexer;
  if (records_inclusions) {
    frames.back().inclusion = inclusions.size();
    inclusions.push_back({base, file, tokens.size(), 0, {}});
  }
  // A byte order mark.
  if (!strncmp(lexer->pos, "\xef\xbb\xbf", 3))
    lexer->pos += 3;
  if (options.lang.gnu || options.is_preprocessed || options.lang.standard == LangOptions::C23 ||
      options.lang.standard >= LangOptions::CXX17)
    return;
  auto trigraph = [](const char *p, const char *end) -> const char * {
    while ((p = static_cast<const char *>(memmem(p, end - p, "?\?", 2))) && (!p[2] || !strchr("=/'()!<>-", p[2])))
      ++p;
    return p;
  };
  const char *const first = trigraph(file->begin, file->end);
  for (const char *p = first; p; p = trigraph(p + 1, file->end))
    if (p[2] == '/')
      return diags.unsupported(lexer->loc(p), "a trigraph");
  // Others change nothing in comments and raw string literals.
  Lexer tokens = *lexer;
  Token t = {};
  for (bool is_end = !first; !is_end; is_end = t.is(Tok::Eof)) {
    tokens.lex(t);
    const std::string_view text = t.is(Tok::Question) ? std::string_view(t.text, 2) : textOf(t);
    if ((t.is(Tok::Question) || t.is(Tok::String) || t.is(Tok::Char)) && trigraph(text.begin(), text.end()) &&
        !text.substr(0, text.find('"')).ends_with('R'))
      return diags.unsupported(t.loc, "a trigraph");
  }
}

bool Preprocessor::leaveFile() {
  Frame &f = frames.back();
  if (lexer->contains(state.open_comment))
    fail(lexer->loc(state.open_comment), "unterminated /* comment");
  if (conditionals.size() != f.num_conditionals)
    fail(conditionals.back().loc, "unterminated conditional directive");
  if (f.is_guard_closed && f.num_tokens == tokens.size() && f.num_directives == num_directives)
    f.file->guard = f.guard;
  if (records_inclusions)
    inclusions[f.inclusion].end_token = tokens.size();
  const uint32_t ignored_errors = sources.ignoredErrors(lexer->loc(lexer->pos));
  frames.pop_back();
  if (frames.empty())
    return false;
  lexer = &frames.back().lexer;
  sources.setIgnoredErrors(lexer->loc(lexer->pos), ignored_errors);
  return true;
}

inline void Preprocessor::emitToken(Token &t) {
  if (t.is(Tok::Identifier)) {
    t.kind = t.ident->kind;
    // "and" and its like.
    if (isPunctuator(t.kind)) {
      std::string_view name = t.ident->name;
      t.text = name.data();
      t.length = name.size();
    }
  } else if (t.kind >= Tok::LParen && t.kind <= Tok::RBrace) {
    if (t.kind <= Tok::LBrace) {
      open_brackets.push(tokens.size());
      t.match = 0;
    } else {
      // Without a match it is its own, which the parser sees.
      t.match = tokens.size();
      constexpr unsigned distance = unsigned(Tok::RParen) - unsigned(Tok::LParen);
      if (!open_brackets.empty() && unsigned(tokens[open_brackets.back()].kind) + distance == unsigned(t.kind)) {
        t.match = open_brackets.pop();
        tokens[t.match].match = tokens.size();
      }
    }
  }
  tokens.push(t);
}

void Preprocessor::emit(Token t) { emitToken(t); }

void Preprocessor::noteBodyToken(const Token &t, SourceLoc at) {
  if (!t.is(Tok::Identifier))
    return;
  if (t.ident->macro)
    noteUse(*t.ident, t.loc);
  record->spelled.push({record->written(at), t.ident, t.loc});
}

SourceLoc Preprocessor::noteArgument(SourceLoc loc) {
  const SourceLoc at = record->written(loc);
  if (at != expansion_loc)
    record->arguments.try_emplace(at, expansion_loc);
  return at;
}

void Preprocessor::noteInvocation(const Identifier &name, SourceLoc loc, SourceLoc end) {
  noteUse(name, loc);
  record->invocations.try_emplace(end, record->written(loc));
}

void Preprocessor::noteUse(const Identifier &name, SourceLoc loc) {
  const auto it = record->places.find(name.macro);
  if (it == record->places.end())
    return;
  // What the body of a macro names is not written at the place that it has here.
  const std::string_view text = sources.textFrom(loc);
  auto continues = [](char c) { return std::isalnum(static_cast<unsigned char>(c)) || c == '_' || c == '$'; };
  if (text.starts_with(name.name) && (text.size() == name.name.size() || !continues(text[name.name.size()])))
    record->uses.push({&name, loc, it->second});
}

void Preprocessor::run(SourceText *main) {
  main_file = main;
  if (cursor)
    cursor_at = std::search(main->begin, main->end, cursor->name.begin(), cursor->name.end());
  sources.is_preprocessed = options.is_preprocessed;
  // Memory that is not used costs nothing, but growing copies.
  tokens.reserve(1 << 22);
  // Entered in reverse, so that the first is read first.
  enterFile(main, 0);
  if (!options.is_preprocessed) {
    std::string includes;
    for (const std::string &name : options.includes)
      includes += "#include \"" + name + "\"\n";
    enterFile(sources.addText("<command line>", options.command_line + includes), 0);
    enterFile(sources.addText("<built-in>", options.predefines), 0);
  }
  Token t;
  for (;;) {
    if (!replacements.empty())
      leaveReplacements();
    is_from_replacement = !replacements.empty();
    if (!is_from_replacement) {
      lexer->lex(t);
      if (t.is(Tok::Hash) && t.has(Token::StartOfLine)) {
        directive(t);
        if (!recover())
          return;
        continue;
      }
      if (t.is(Tok::Eof)) {
        if (leaveFile())
          continue;
        break;
      }
    } else {
      next(t);
    }
    if (t.is(Tok::Identifier) && t.ident->macro && !t.has(Token::NoExpand) && expand(t)) {
      if (!recover())
        return;
      continue;
    }
    if (is_from_replacement) {
      if (record) [[unlikely]]
        t.loc = noteArgument(t.loc);
      else
        t.loc = expansion_loc;
    }
    emitToken(t);
  }
  if (!open_brackets.empty())
    unmatched = tokens[open_brackets[0]], matchBrackets();
  // An error at the end is on the last line.
  if (main->end != main->begin && main->end[-1] == '\n')
    --t.loc;
  tokens.push(t);
  recover();
}

// Some have no match. One that is not closed ends in front of what closes the bracket around it, or of a semicolon, so
// that the parser goes on behind it.
void Preprocessor::matchBrackets() {
  constexpr unsigned distance = unsigned(Tok::RParen) - unsigned(Tok::LParen);
  open_brackets.clear();
  auto close = [&](size_t num_left, uint32_t end) {
    while (open_brackets.size() > num_left) {
      const uint32_t open = open_brackets.pop();
      uint32_t last = end;
      if (!tokens[open].is(Tok::LBrace))
        for (last = open + 1; last < end && !tokens[last].is(Tok::Semi); ++last)
          if (tokens[last].kind >= Tok::LParen && tokens[last].kind <= Tok::LBrace)
            last = tokens[last].match;
      tokens[open].match = std::max(open, std::min(last, end) - 1);
    }
  };
  // How many more of ")", "]" and "}" there are than of what opens them. In f(a[0)); the first ")" stands for "]".
  int num_excess[distance] = {};
  for (const Token &t : tokens)
    if (t.kind >= Tok::LParen && t.kind <= Tok::RBrace)
      num_excess[(unsigned(t.kind) - unsigned(Tok::LParen)) % distance] += t.kind <= Tok::LBrace ? -1 : 1;
  // The semicolons in each open bracket: only those of "for", "if" and "switch" can have any.
  std::vector<unsigned> num_semicolons;
  for (uint32_t i = 0; i != tokens.size(); ++i) {
    Token &t = tokens[i];
    num_semicolons.resize(open_brackets.size());
    while (t.is(Tok::Semi) && !open_brackets.empty() && !tokens[open_brackets.back()].is(Tok::LBrace)) {
      const uint32_t open = open_brackets.back();
      const Tok before = open ? tokens[open - 1].kind : Tok::Semi;
      const bool is_condition = before == Tok::If || before == Tok::Switch || before == Tok::Constexpr;
      if (++num_semicolons.back() <= (before == Tok::For ? 2u : is_condition ? 1u : 0u))
        break;
      close(open_brackets.size() - 1, i);
      num_semicolons.pop_back();
    }
    if (t.kind < Tok::LParen || t.kind > Tok::RBrace)
      continue;
    if (t.kind <= Tok::LBrace) {
      open_brackets.push(i);
      continue;
    }
    // It ends a block only behind a statement: { f(a); ), but not { f(a)); }.
    int &excess = num_excess[unsigned(t.kind) - unsigned(Tok::RParen)];
    const Token *const open = excess > 0 && !open_brackets.empty() ? &tokens[open_brackets.back()] : nullptr;
    if (open && unsigned(open->kind) + distance != unsigned(t.kind) &&
        (!open->is(Tok::LBrace) || tokens[i - 1].is(Tok::Semi) || tokens[i - 1].is(Tok::RBrace))) {
      --excess;
      t.match = open_brackets.pop();
      tokens[t.match].match = i;
      continue;
    }
    // Only a brace closes what is inside of braces.
    size_t n = open_brackets.size();
    while (n && unsigned(tokens[open_brackets[n - 1]].kind) + distance != unsigned(t.kind) &&
           (t.is(Tok::RBrace) || !tokens[open_brackets[n - 1]].is(Tok::LBrace)))
      --n;
    t.match = i;
    if (!n || unsigned(tokens[open_brackets[n - 1]].kind) + distance != unsigned(t.kind))
      continue;
    close(n, i);
    t.match = open_brackets.pop();
    tokens[t.match].match = i;
  }
  close(0, tokens.size());
}
