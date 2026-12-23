"""Shared lexer for VSPA2 micro-ops: splits the operand text into register, number, identifier and
punctuation lexemes, and gives the operand skeleton used to key encoding forms."""
from __future__ import annotations

import re
from pathlib import Path

GREG = [f"g{i}" for i in range(12)]
AREG = [f"a{i}" for i in range(20)]
RROW = [f"R{i}" for i in range(8)]
RPTR = ["rS0", "rS1", "rS2", "rV", "rSt"]
SSRC = ["S0", "S1", "S2"]
REGS = set(GREG + AREG + RROW + RPTR + SSRC + ["sp"])
REG_CI = {r.lower(): r for r in REGS}          # register names are case-insensitive
KEYWORDS = {w.lower() for w in (Path(__file__).with_name("keywords.txt").read_text().split())}
REGCLASS = {**{r: "ag" for r in GREG + AREG + ["sp"]}, **{r: "R" for r in RROW},
            **{r: "r" for r in RPTR}, **{r: "S" for r in SSRC}}

TOK = re.compile(r"\s*(0x[0-9a-fA-F]+[uUlL]*|\d+[uUlL]*|[A-Za-z_.$][\w.$]*|<<|>>|<=|>=|==|!=|&&|\|\||\S)")


OPS = {"+", "-", "*", "/", "%", "<<", ">>", "&", "|", "^", "~", "(", ")",
       "<", ">", "<=", ">=", "==", "!=", "&&", "||", "!"}
PYOP = {"/": "//", "&&": " and ", "||": " or ", "!": " not "}


def _raw(args: str, regs=None) -> list[tuple[str, object]]:
    regs = REG_CI if regs is None else regs
    out = []
    for m in TOK.finditer(args):
        t = m.group(1)
        if re.fullmatch(r"(0x[0-9a-fA-F]+|\d+)[uUlL]*", t):
            out.append(("num", int(t.rstrip("uUlL"), 0)))
        elif t.lower() in regs:
            out.append(("reg", regs[t.lower()]))
        elif re.fullmatch(r"[A-Za-z_.$][\w.$]*", t):
            out.append(("id", t))
        else:
            out.append(("p", t))
    return out


def lex(args: str, syms: dict[str, int] | None = None, regs=None, keywords=None) -> list[tuple[str, object]]:
    """Lexemes ('reg', name) ('num', int) ('id', name) ('p', char). Arithmetic expressions (numbers,
    symbols from `syms`, operators, parentheses) are folded into one signed ('num', value); a '+'/'-'
    right after a register or ']' that starts such an expression becomes the number's sign."""
    syms = syms or {}
    kws = KEYWORDS if keywords is None else keywords
    raw = _raw(args, regs)
    out: list[tuple[str, object]] = []
    i = 0

    def is_sym(t):
        return t[0] == "id" and t[1] not in syms and t[1].lower() not in kws

    def is_atom(t):
        return t[0] == "num" or (t[0] == "id" and t[1] in syms) or is_sym(t)

    while i < len(raw):
        t = raw[i]
        prev = out[-1] if out else None
        opstart = prev is None or prev in (("p", ","), ("p", "["))
        signpos = prev is not None and (prev[0] == "reg" or prev == ("p", "]"))
        begins = is_atom(t) or (t == ("p", "(") and opstart) or \
            (t[0] == "p" and t[1] in ("+", "-", "~") and (opstart or signpos) and i + 1 < len(raw)
             and (is_atom(raw[i + 1]) or raw[i + 1] == ("p", "(")))
        if not begins:
            out.append(t)
            i += 1
            continue
        j = i
        depth = 0
        expr = ""
        sym = None
        while j < len(raw):
            u = raw[j]
            if is_sym(u):
                if sym is not None:
                    break
                sym = u[1]
                expr += "__S"
            elif is_atom(u):
                expr += str(u[1] if u[0] == "num" else syms[u[1]])
            elif u[0] == "p" and u[1] in OPS:
                if u[1] == "(":
                    depth += 1
                elif u[1] == ")":
                    if depth == 0:
                        break
                    depth -= 1
                expr += PYOP.get(u[1], u[1])
            else:
                break
            j += 1
        try:   # only digits, operators and the placeholder __S reach eval
            v0 = int(eval(expr, {"__builtins__": {}}, {"__S": 0}))
            v1 = int(eval(expr, {"__builtins__": {}}, {"__S": 1})) if sym else v0 + 1
        except Exception:
            out.append(t)
            i += 1
            continue
        if sym is None:
            out.append(("num", v0))
        elif v1 - v0 == 1:
            out.append(("sym", (sym, v0)))
        else:
            out.append(t)
            i += 1
            continue
        i = j
    return out


def skeleton(lx) -> str:
    s = []
    for k, v in lx:
        s.append({"reg": "%", "num": "#", "sym": "#", "id": "@"}.get(k, v if k == "p" else ""))
    return "".join(s)


def render(lx) -> str:
    """Text for a lexeme list (numbers after a register or ']' get an explicit sign)."""
    s = ""
    prev = None
    for k, v in lx:
        if k == "sym":
            k, v = "id", (v[0] if not v[1] else f"{v[0]}{v[1]:+d}")
        if k == "num":
            if prev is not None and (prev == ("p", "]") or prev[0] == "reg"):
                s += f"+{v}" if v >= 0 else f"-{-v}"
            else:
                s += (" " if s and s[-1] == "," else "") + str(v)
        elif k == "p":
            s += v
        else:
            s += (" " if s and s[-1] == "," else "") + v
        prev = (k, v)
    return s


def split_op(op: str) -> tuple[str, str]:
    p = op.strip().split(None, 1)
    return p[0], (p[1] if len(p) > 1 else "")
