#!/usr/bin/env python3
"""Minimal (~220 LOC) raw-string-free positive lexical subset checker for Lean 4 Spec.lean files.

Models Lean v4.35.0's exact lexer rules (src/Lean/Parser/Basic.lean, src/Init/Meta/Defs.lean)
while fail-closing on raw strings, interpolated strings, guillemets (optionally allowing
pure-ASCII identifier guillemets), BiDi/invisible characters, tabs/CR, and any top-level
command, modifier, or attribute outside an explicit declarative allowlist.
"""
from dataclasses import dataclass
from typing import Optional

BIDI_CPS = set(range(0x202A, 0x202F)) | set(range(0x2066, 0x206A)) | {0x061C, 0x200E, 0x200F}
INVIS_CPS = {0x200B, 0x200C, 0x200D, 0x2060, 0xFEFF} | set(range(0xE0000, 0xE0080))

ALLOWED_TOP_CMDS = {
    "module", "prelude", "import", "namespace", "section", "end",
    "open", "variable", "universe", "def", "abbrev", "structure", "inductive",
    "theorem", "lemma",
}
ALLOWED_DECL_MODS = {"public", "private", "protected", "noncomputable"}
ALLOWED_ATTRS = {"expose"}
FORBIDDEN_ANYWHERE_KWS = {
    "instance", "macro", "macro_rules", "syntax", "elab", "elab_rules",
    "notation", "infix", "infixl", "infixr", "prefix", "postfix",
    "axiom", "opaque", "partial", "unsafe", "meta", "local", "scoped",
    "attribute", "set_option", "initialize", "builtin_initialize",
    "run_cmd", "run_meta", "deriving", "class", "mutual", "coinductive",
    "export", "with_weak_namespace",
}


def is_letter_like(c: str) -> bool:
    v = ord(c)
    return (
        (0x3B1 <= v <= 0x3C9 and v != 0x3BB)
        or (0x391 <= v <= 0x3A9 and v != 0x3A0 and v != 0x3A3)
        or (0x3CA <= v <= 0x3FB)
        or (0x1F00 <= v <= 0x1FFE)
        or (0x2100 <= v <= 0x214F)
        or (0x1D49C <= v <= 0x1D59F)
        or (0x00C0 <= v <= 0x00FF and v != 0x00D7 and v != 0x00F7)
        or (0x0100 <= v <= 0x017F)
    )


def is_subscript_alnum(c: str) -> bool:
    v = ord(c)
    return (0x2080 <= v <= 0x2089) or (0x2090 <= v <= 0x209C) or (0x1D62 <= v <= 0x1D6A) or v == 0x2C7C


def is_id_first(c: str) -> bool:
    return ("a" <= c <= "z") or ("A" <= c <= "Z") or c == "_" or is_letter_like(c)


def is_id_rest(c: str) -> bool:
    return is_id_first(c) or ("0" <= c <= "9") or c in ("'", "!", "?") or is_subscript_alnum(c)


def is_pure_ascii_ident(s: str) -> bool:
    if not s:
        return False
    c0 = s[0]
    if not (("a" <= c0 <= "z") or ("A" <= c0 <= "Z") or c0 == "_"):
        return False
    return all(("a" <= c <= "z") or ("A" <= c <= "Z") or ("0" <= c <= "9") or c in ("_", "'", "!", "?") for c in s[1:])


@dataclass
class Token:
    kind: str
    text: str
    line: int
    col: int


@dataclass
class CheckResult:
    ok: bool
    reasons: list[str]
    tokens: list[Token]


def lex_and_check_spec(
    src: str,
    *,
    allow_ascii_guillemets: bool = False,
    allow_attrs: Optional[set[str]] = None,
    allow_deriving: bool = False,
) -> CheckResult:
    """Lex `src` per Lean v4.35.0 rules and validate the positive Spec.lean subset."""
    reasons: list[str] = []
    tokens: list[Token] = []
    attrs_ok = ALLOWED_ATTRS if allow_attrs is None else allow_attrs

    if src.startswith("\ufeff"):
        reasons.append("utf8_bom")
    for ch in src:
        v = ord(ch)
        if ch == "\t":
            reasons.append("tab_char")
            break
        if ch == "\r":
            reasons.append("cr_char")
            break
        if v in BIDI_CPS:
            reasons.append(f"bidi_control:U+{v:04X}")
            break
        if v in INVIS_CPS:
            reasons.append(f"invisible_char:U+{v:04X}")
            break
        if ch.isspace() and ch not in (" ", "\n"):
            reasons.append(f"non_ascii_whitespace:U+{v:04X}")
            break

    n = len(src)
    i = 0
    line = 1
    line_start = 0

    def col_of(pos: int) -> int:
        return pos - line_start

    while i < n:
        c = src[i]
        if c == "\n":
            line += 1
            i += 1
            line_start = i
            continue
        if c == " " or c in ("\t", "\r") or c.isspace():
            i += 1
            continue

        # Line comment `--`
        if c == "-" and i + 1 < n and src[i + 1] == "-":
            while i < n and src[i] != "\n":
                i += 1
            continue

        # Nested block / doc comment `/- ... -/`, `/-- ... -/`, `/-! ... -/`
        if c == "/" and i + 1 < n and src[i + 1] == "-":
            start_col = col_of(i)
            start_line = line
            is_doc = (i + 2 < n and src[i + 2] in ("-", "!"))
            i += 3 if is_doc else 2
            depth = 1
            while i < n and depth > 0:
                if src[i] == "\n":
                    line += 1
                    i += 1
                    line_start = i
                elif src[i] == "/" and i + 1 < n and src[i + 1] == "-":
                    depth += 1
                    i += 2
                elif src[i] == "-" and i + 1 < n and src[i + 1] == "/":
                    depth -= 1
                    i += 2
                else:
                    i += 1
            if depth != 0:
                reasons.append(f"unterminated_comment:L{start_line}")
            elif is_doc:
                tokens.append(Token("DOC_COMMENT", "/--", start_line, start_col))
            continue

        # Raw string literal `r#*"..."#*` (forbidden)
        if c == "r":
            j = i + 1
            hashes = 0
            while j < n and src[j] == "#":
                hashes += 1
                j += 1
            if j < n and src[j] == '"':
                reasons.append(f"forbidden_raw_string:L{line}")
                i = j + 1
                closed = False
                while i < n:
                    if src[i] == "\n":
                        line += 1
                        line_start = i + 1
                    if src[i] == '"':
                        if hashes == 0:
                            i += 1
                            closed = True
                            break
                        if src[i + 1 : i + 1 + hashes] == "#" * hashes:
                            i += 1 + hashes
                            closed = True
                            break
                    i += 1
                if not closed:
                    reasons.append(f"unterminated_raw_string:L{line}")
                continue

        # Interpolated string `s!"..."` / `m!"..."` (forbidden)
        if c in ("s", "m") and i + 2 < n and src[i + 1] == "!" and src[i + 2] == '"':
            reasons.append(f"forbidden_interpolated_string:{c}!\":L{line}")
            i += 2
            continue

        # Standard string literal `"..."` (exact Lean escapes & string gaps)
        if c == '"':
            start = i
            start_line = line
            start_col = col_of(i)
            i += 1
            closed = False
            while i < n:
                ch = src[i]
                if ch == "\n":
                    line += 1
                    i += 1
                    line_start = i
                elif ch == "\\":
                    i += 1
                    if i >= n:
                        break
                    esc = src[i]
                    if esc in ("\\", '"', "'", "r", "n", "t"):
                        i += 1
                    elif esc == "x":
                        i += 3
                    elif esc == "u":
                        i += 5
                    elif esc == "\n":
                        line += 1
                        i += 1
                        line_start = i
                        while i < n and src[i] == " ":
                            i += 1
                    else:
                        reasons.append(f"invalid_string_escape:L{line}")
                        i += 1
                elif ch == '"':
                    i += 1
                    closed = True
                    break
                else:
                    i += 1
            if not closed:
                reasons.append(f"unterminated_string:L{start_line}")
            tokens.append(Token("STR", src[start:i], start_line, start_col))
            continue

        # Char literal `'c'` or `'\...'`
        if c == "'" and i + 1 < n and src[i + 1] != "'":
            start = i
            start_col = col_of(i)
            if src[i + 1] == "\\":
                j = i + 2
                if j < n and src[j] == "x":
                    j += 3
                elif j < n and src[j] == "u":
                    j += 5
                else:
                    j += 1
                if j < n and src[j] == "'":
                    tokens.append(Token("CHAR", src[start : j + 1], line, start_col))
                    i = j + 1
                    continue
            elif i + 2 < n and src[i + 2] == "'":
                tokens.append(Token("CHAR", src[start : i + 3], line, start_col))
                i += 3
                continue

        # Syntax quotation `` `(...) `` (forbidden)
        if c == "`":
            if i + 1 < n and src[i + 1] == "(":
                reasons.append(f"forbidden_syntax_quotation:L{line}")
                i += 2
                continue
            tokens.append(Token("SYM", "`", line, col_of(i)))
            i += 1
            continue

        if c == "@" and i + 1 < n and src[i + 1] == "[":
            tokens.append(Token("ATTR_START", "@[", line, col_of(i)))
            i += 2
            continue

        if c == "#" and i + 1 < n and is_id_first(src[i + 1]):
            start = i
            start_col = col_of(i)
            i += 1
            while i < n and is_id_rest(src[i]):
                i += 1
            tok = src[start:i]
            tokens.append(Token("HASH_CMD", tok, line, start_col))
            reasons.append(f"forbidden_hash_cmd:{tok}:L{line}")
            continue

        if is_id_first(c) or c == "«":
            start_col = col_of(i)
            parts = []
            while True:
                if i < n and src[i] == "«":
                    i += 1
                    gstart = i
                    while i < n and src[i] != "»":
                        if src[i] == "\n":
                            line += 1
                            line_start = i + 1
                        i += 1
                    if i >= n:
                        reasons.append(f"unterminated_guillemet:L{line}")
                        break
                    gtext = src[gstart:i]
                    i += 1
                    if not (allow_ascii_guillemets and is_pure_ascii_ident(gtext)):
                        reasons.append(f"forbidden_guillemet:«{gtext[:24]}»:L{line}")
                    parts.append(gtext)
                elif i < n and is_id_first(src[i]):
                    pstart = i
                    i += 1
                    while i < n and is_id_rest(src[i]):
                        i += 1
                    parts.append(src[pstart:i])
                else:
                    break
                if i < n and src[i] == "." and i + 1 < n and (is_id_first(src[i + 1]) or src[i + 1] == "«"):
                    i += 1
                    continue
                break
            tokens.append(Token("IDENT", ".".join(parts), line, start_col))
            continue

        if "0" <= c <= "9":
            start = i
            start_col = col_of(i)
            i += 1
            while i < n and (src[i].isalnum() or src[i] == "_"):
                i += 1
            tokens.append(Token("NUM", src[start:i], line, start_col))
            continue

        tokens.append(Token("SYM", c, line, col_of(i)))
        i += 1

    brace_depth = paren_depth = bracket_depth = 0
    ti = 0
    nt = len(tokens)
    while ti < nt:
        t = tokens[ti]
        if t.kind == "SYM":
            if t.text == "(":
                paren_depth += 1
            elif t.text == ")":
                paren_depth = max(0, paren_depth - 1)
            elif t.text == "{":
                brace_depth += 1
            elif t.text == "}":
                brace_depth = max(0, brace_depth - 1)
            elif t.text == "[":
                bracket_depth += 1
            elif t.text == "]":
                bracket_depth = max(0, bracket_depth - 1)
        elif t.kind == "ATTR_START":
            attr_names = []
            j = ti + 1
            while j < nt and not (tokens[j].kind == "SYM" and tokens[j].text == "]"):
                if tokens[j].kind == "IDENT":
                    attr_names.append(tokens[j].text)
                j += 1
            for an in attr_names:
                if an not in attrs_ok:
                    reasons.append(f"forbidden_attribute:@[{an}]:L{t.line}")
            ti = j + 1
            continue
        elif t.kind == "IDENT":
            if t.text in FORBIDDEN_ANYWHERE_KWS:
                if not (t.text == "deriving" and allow_deriving):
                    reasons.append(f"forbidden_keyword:{t.text}:L{t.line}")
            if t.col == 0 and paren_depth == 0 and brace_depth == 0 and bracket_depth == 0:
                if t.text not in ALLOWED_TOP_CMDS and t.text not in ALLOWED_DECL_MODS and t.text != "|":
                    reasons.append(f"disallowed_col0_command:{t.text}:L{t.line}")
        ti += 1

    uniq_reasons = list(dict.fromkeys(reasons))
    return CheckResult(ok=(len(uniq_reasons) == 0), reasons=uniq_reasons, tokens=tokens)
