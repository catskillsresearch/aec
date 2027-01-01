#!/usr/bin/env python3
# Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
"""Build aec.tex: the writeup of the AEC Lean formalization (style of ananova-cont-2026).

Layout (one pass, pure LaTeX, no pandoc):
  * the author's original LaTeX (source/openai-tex/build) is chopped into small pieces
    (paragraphs, enumerate items, sentence groups), each shown verbatim in a green
    sourcequote box headed by its .tex file and line numbers;
  * every Lean file under AEC/ is attached to the piece it verifies and gets its own
    subsubsection (title in mathematical English), an AI-generated mathematical-English
    translation of its declarations, a GitHub link and the full syntax-highlighted listing
    (leanbox style copied from ananova-cont-2026);
  * blueprint figures (Graphviz -> SVG -> PNG, writeup-figures/) are drawn from the Lean
    import graph with section titles as nodes (arrow A -> B when A imports B);
  * the output is a single self-contained aec.tex that compiles from aec.tex, the PNGs and
    references.bib alone (what arXiv / Hexagon need).
"""
from __future__ import annotations

import collections
import hashlib
import json
import math
import re
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SCRIPTS = ROOT / "scripts"
SRC = ROOT / "source" / "openai-tex" / "build"
BUILD = ROOT / ".build" / "aec"
FIG = ROOT / "writeup-figures"
OUT = ROOT / "aec.tex"
REPO_URL = "https://github.com/catskillsresearch/aec"
# Hexagon edition (python3 scripts/build_writeup.py --hexagon <commit>): no Lean listings (each module
# keeps its bold GitHub link, pinned to <commit>), only the level-1 blueprints (overview, one per
# section, appendix), output in hexagon/ with the PNGs beside aec.tex.  Hexagon times out on the
# full edition and counts every file in the zip.
HEXAGON = "--hexagon" in sys.argv
if HEXAGON:
    GIT_REF = sys.argv[sys.argv.index("--hexagon") + 1]
elif "--pin" in sys.argv:
    GIT_REF = sys.argv[sys.argv.index("--pin") + 1]
else:
    GIT_REF = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
assert GIT_REF != "main" and len(GIT_REF) >= 7, f"GIT_REF must be a pinned commit SHA, got {GIT_REF}"
if HEXAGON:
    OUT = ROOT / "hexagon" / "aec.tex"
OPENAI_COMMIT = "1581d4cbdd69a0faf34b2089614fe2a814316a6a"
OPENAI_PREPRINT_DIR = "preprints/Eventual-Categoricity-for-Abstract-Elementary-Classes-September-24-2026"
BT = chr(96)
sys.path.insert(0, str(SCRIPTS))
import writeup_lean_sanitize as LS  # noqa: E402
import writeup_proof_english as WPE  # noqa: E402

RESULT_ENVS = ["theorem", "lemma", "proposition", "corollary", "claim", "definition",
               "notation", "convention", "remark", "example"]
ENVNAME = {e: e.capitalize() for e in RESULT_ENVS}
CREFNAME = dict(ENVNAME)
CREFNAME.update({"section": "Section", "subsection": "Section", "subsubsection": "Section",
                 "paragraph": "Paragraph", "equation": "Equation", "enumi": "Item",
                 "figure": "Figure", "table": "Table"})

# ---------------------------------------------------------------- small helpers

def run(cmd, cwd=None, check=True):
    return subprocess.run(cmd, cwd=cwd, check=check, capture_output=True, text=True)


def brace_group(s: str, i: int):
    """s[i] == '{'; return (content, index after closing brace)."""
    assert s[i] == "{", (s[i:i + 30])
    depth = 0
    j = i
    while j < len(s):
        c = s[j]
        if c == "\\":
            j += 2
            continue
        if c == "{":
            depth += 1
        elif c == "}":
            depth -= 1
            if depth == 0:
                return s[i + 1:j], j + 1
        j += 1
    raise ValueError("unbalanced: " + s[i:i + 60])


def balanced(tex: str) -> bool:
    depth = 0
    dollars = 0
    i = 0
    while i < len(tex):
        c = tex[i]
        if c == "\\":
            i += 2
            continue
        if c == "%":
            nl = tex.find("\n", i)
            i = len(tex) if nl < 0 else nl
            continue
        if c == "{":
            depth += 1
        elif c == "}":
            depth -= 1
            if depth < 0:
                return False
        elif c == "$":
            dollars += 1
        i += 1
    if depth != 0 or dollars % 2:
        return False
    if len(re.findall(r"(?<!\\)\\\[", tex)) != len(re.findall(r"(?<!\\)\\\]", tex)):
        return False
    for env in set(re.findall(r"\\begin\{([^}]*)\}", tex)) | set(re.findall(r"\\end\{([^}]*)\}", tex)):
        if tex.count("\\begin{" + env + "}") != tex.count("\\end{" + env + "}"):
            return False
    return True


def esc_text(s: str) -> str:
    out = []
    for ch in s:
        if ch == "\\":
            out.append(r"\textbackslash{}")
        elif ch in "{}#$%&_":
            out.append("\\" + ch)
        elif ch == "~":
            out.append(r"\textasciitilde{}")
        elif ch == "^":
            out.append(r"\textasciicircum{}")
        else:
            out.append(ch)
    return "".join(out)


def esc_tt(s: str) -> str:
    return r"\texttt{" + esc_text(s) + "}"


def md_inline(s: str) -> str:
    """Docstring markdown (code spans, **bold**, *emph*) -> LaTeX text."""
    if s.count(BT) % 2:
        k = s.rfind(BT)
        s = s[:k] + s[k + 1:]
    codes = []

    def keep(m):
        codes.append(esc_tt(m.group(0).strip(BT)))
        return "\x00" + str(len(codes) - 1) + "\x01"

    s = re.sub(BT + "+[^" + BT + "]*" + BT + "+", keep, s)

    def keepmath(m):
        body = m.group(1) if m.group(1) is not None else m.group(2)
        body = body.strip()
        if not body or not balanced("$" + body + "$") or "$" in body:
            return m.group(0).replace("$", "").replace("\\(", "").replace("\\)", "")
        codes.append("$" + body + "$")
        return "\x00" + str(len(codes) - 1) + "\x01"

    s = re.sub(r"\$([^$\n]{1,200})\$|\\\((.{1,200}?)\\\)", keepmath, s)
    t = esc_text(s)
    t = re.sub(r"\*\*(\S(?:.*?\S)?)\*\*", r"\\textbf{\1}", t)
    t = re.sub(r"(?<![\w*])\*(\S(?:[^*]*?\S)?)\*(?![\w*])", r"\\emph{\1}", t)
    t = t.replace("*", r"\textasteriskcentered{}")
    t = re.sub("\x00(\\d+)\x01", lambda m: codes[int(m.group(1))], t)
    return t


def plain(s: str) -> str:
    """Strip markdown / LaTeX to plain text (graph labels, pdf bookmarks)."""
    s = s.replace(BT, "")
    s = re.sub(r"\*+", "", s)
    s = re.sub(r"\\[a-zA-Z]+\*?(\[[^\]]*\])?", " ", s)
    s = re.sub(r"[{}$\\]", "", s)
    return re.sub(r"\s+", " ", s).strip()


def ascii_plain(s: str) -> str:
    import unicodedata
    s = plain(s)
    out = []
    for ch in s:
        if ord(ch) < 128:
            out.append(ch)
        else:
            d = unicodedata.normalize("NFKD", ch)
            d = "".join(c for c in d if ord(c) < 128)
            out.append(d if d else GREEK_NAMES.get(ch, ""))
    return re.sub(r"\s+", " ", "".join(out)).strip()


GREEK_NAMES = {"α": "alpha", "β": "beta", "γ": "gamma", "δ": "delta", "ε": "epsilon", "ϵ": "epsilon",
               "ζ": "zeta", "η": "eta", "θ": "theta", "ι": "iota", "κ": "kappa", "λ": "lambda",
               "μ": "mu", "µ": "mu", "ν": "nu", "ξ": "xi", "π": "pi", "ρ": "rho", "σ": "sigma",
               "τ": "tau", "φ": "phi", "ϕ": "phi", "χ": "chi", "ψ": "psi", "ω": "omega",
               "Γ": "Gamma", "Δ": "Delta", "∆": "Delta", "Θ": "Theta", "Λ": "Lambda", "Σ": "Sigma",
               "Φ": "Phi", "Ψ": "Psi", "Ω": "Omega", "ℵ": "aleph", "ℶ": "beth", "ℓ": "ell"}

STOP = set("""the and for with that this from are its any each which into over then than
there their these those has have not but all one two can let such let also when where
only every some our use used uses using given same both more most being been was were will
would may must shall onto upon thus hence since because via per under above below between
within without whose what who how why lemma theorem proposition corollary definition claim
remark proof section level levels""".split())


def words(s: str) -> list[str]:
    s = "".join(" " + GREEK_NAMES[c] + " " if c in GREEK_NAMES else c for c in s)
    s = re.sub(r"\\([a-zA-Z]+)", r" \1 ", s)
    s = re.sub(r"([a-z])([A-Z])", r"\1 \2", s)
    s = s.replace("_", " ")
    toks = re.findall(r"[A-Za-z]+", s.lower())
    return [t for t in toks if (len(t) >= 3 or t in ("mu", "nu", "xi", "pi")) and t not in STOP]


# ---------------------------------------------------------------- author LaTeX: labels

def author_build() -> Path:
    """Compile the author's main.tex once (cached) to read its label numbers and cite keys."""
    d = BUILD / "author"
    h = hashlib.sha256()
    for f in sorted(SRC.rglob("*")):
        if f.is_file():
            h.update(f.name.encode())
            h.update(f.read_bytes())
    stamp = h.hexdigest()
    if (d / "main.aux").is_file() and (d / "stamp").is_file() and (d / "stamp").read_text() == stamp:
        return d
    if d.exists():
        shutil.rmtree(d)
    shutil.copytree(SRC, d)
    main = d / "main.tex"
    if run(["kpsewhich", "alpha-linked.bst"], check=False).returncode != 0:
        main.write_text(main.read_text().replace("{alpha-linked}", "{alpha}"))
    for cmd in (["pdflatex", "-interaction=nonstopmode", "main.tex"], ["bibtex", "main"],
                ["pdflatex", "-interaction=nonstopmode", "main.tex"],
                ["pdflatex", "-interaction=nonstopmode", "main.tex"]):
        run(cmd, cwd=d, check=False)
    (d / "stamp").write_text(stamp)
    return d


def read_aux(d: Path):
    labels = {}
    types = {}
    cites = {}
    for line in (d / "main.aux").read_text(errors="replace").splitlines():
        if line.startswith("\\newlabel{"):
            key, i = brace_group(line, len("\\newlabel"))
            if key.endswith("@cref"):
                m = re.match(r"\{\{\[([a-zA-Z]+)\]", line[i:])
                if m:
                    types[key[:-5]] = m.group(1)
                continue
            body, _ = brace_group(line, i)
            num, k = brace_group(body, 0)
            labels[key] = num
        elif line.startswith("\\bibcite{"):
            key, i = brace_group(line, len("\\bibcite"))
            lab, _ = brace_group(line, i)
            cites[key] = lab
    return labels, types, cites


# ---------------------------------------------------------------- author LaTeX: pieces

class Piece:
    def __init__(self, **kw):
        self.__dict__.update(kw)
        self.files = []


def split_sentences(text: str, base_line: int):
    """Split at sentence ends outside braces, math and environments. Returns [(chunk, l1, l2)]."""
    cuts = []
    depth = 0
    inmath = False
    disp = 0
    envd = 0
    i = 0
    n = len(text)
    while i < n:
        c = text[i]
        if c == "\\":
            if text.startswith("\\[", i):
                disp += 1
            elif text.startswith("\\]", i):
                disp -= 1
            elif text.startswith("\\begin{", i):
                envd += 1
            elif text.startswith("\\end{", i):
                envd -= 1
            i += 2
            continue
        if c == "{":
            depth += 1
        elif c == "}":
            depth -= 1
        elif c == "$":
            inmath = not inmath
        elif c == "." and depth == 0 and not inmath and disp == 0 and envd == 0:
            prev = re.search(r"(\S+)$", text[:i])
            pw = prev.group(1).lower() if prev else ""
            nxt = re.match(r"\s+(\S)", text[i + 1:])
            if nxt and pw not in ("i.e", "e.g", "cf", "resp", "etc", "vs", "p", "pp", "ch", "no") \
                    and (nxt.group(1).isupper() or nxt.group(1) in "\\$("):
                cuts.append(i + 1)
        i += 1
    sents = []
    last = 0
    for c in cuts + [n]:
        if text[last:c].strip():
            sents.append((last, c))
        last = c
    # group into chunks of at least ~260 characters
    chunks = []
    cur = None
    for a, b in sents:
        if cur is None:
            cur = [a, b]
        else:
            cur[1] = b
        if len(text[cur[0]:cur[1]]) >= 260:
            chunks.append(tuple(cur))
            cur = None
    if cur is not None:
        if chunks and len(text[cur[0]:cur[1]]) < 120:
            chunks[-1] = (chunks[-1][0], cur[1])
        else:
            chunks.append(tuple(cur))
    out = []
    for a, b in chunks:
        seg = text[a:b]
        lead = len(seg) - len(seg.lstrip())
        l1 = base_line + text[:a + lead].count("\n")
        l2 = base_line + text[:b].rstrip().count("\n")
        out.append((seg.strip(), l1, l2))
    # safety: merge chunks that are not balanced
    merged = []
    for seg, l1, l2 in out:
        if merged and not balanced(merged[-1][0]):
            s0, a1, _ = merged[-1]
            merged[-1] = (s0 + " " + seg, a1, l2)
        else:
            merged.append((seg, l1, l2))
    return merged


def parse_author(labels):
    pieces = []
    sections = []
    for f in sorted((SRC / "sections").glob("*.tex")):
        secno = int(f.name[:2])
        rel = "sections/" + f.name
        lines = f.read_text().split("\n")
        sec = {"num": secno, "title": "", "file": rel, "subs": []}
        sections.append(sec)
        subno = 0
        sub = (0, "")
        counter = 0
        container = None
        last_result = None
        buf = []
        enum_stack = []
        item = None
        indisp = 0
        state = {"first": False}

        def flush():
            nonlocal buf, item
            txt = "\n".join(t for _, t in buf)
            core = re.sub(r"\\(noindent|medskip|smallskip|bigskip|par)\b", "", txt).strip()
            if core:
                l1 = next(ln for ln, t in buf if t.strip())
                for seg, a, b in (split_sentences(txt.strip("\n"), l1) if len(txt) > 520 else
                                  [(txt.strip(), l1, max(ln for ln, t in buf if t.strip()))]):
                    pieces.append(Piece(sec=secno, sub=sub, file=rel, l1=a, l2=b, tex=seg,
                                        container=container, item=item, first=state["first"]))
                    state["first"] = False
                    item = None
            buf = []

        for ln, line in enumerate(lines, 1):
            s = line.strip()
            if s.startswith("%"):
                continue
            m = re.match(r"\\section\*?(?=\{)", s)
            if m:
                flush()
                sec["title"] = brace_group(s, m.end())[0]
                continue
            m = re.match(r"\\subsection\*?(?=\{)", s)
            if m:
                flush()
                subno += 1
                sub = (subno, brace_group(s, m.end())[0])
                sec["subs"].append(sub)
                continue
            if re.match(r"\\label\{[^}]*\}$", s) and not buf:
                continue
            if indisp == 0:
                m = re.match(r"\\begin\{(" + "|".join(RESULT_ENVS) + r")\}(\[(.*?)\])?", s)
                if m:
                    flush()
                    counter += 1
                    lab = re.search(r"\\label\{([^}]*)\}", line)
                    num = labels.get(lab.group(1)) if lab else None
                    if num is None:
                        num = f"{secno}.{counter}"
                    container = {"kind": m.group(1), "num": num, "title": m.group(3) or "",
                                 "proof": False, "label": lab.group(1) if lab else None,
                                 "l1": ln}
                    last_result = container
                    state["first"] = True
                    rest = line[m.end() + line.find(s):] if False else ""
                    rest = re.sub(r"^.*?\\begin\{[a-z]+\}(\[[^\]]*\])?", "", line)
                    rest = re.sub(r"\\label\{[^}]*\}", "", rest)
                    if rest.strip():
                        buf.append((ln, rest))
                    continue
                m = re.match(r"\\begin\{proof\}(\[(.*)\])?", s)
                if m:
                    flush()
                    of = last_result
                    opt = m.group(2) or ""
                    if "\\ref{" in line:
                        k = re.search(r"\\ref\{([^}]*)\}", line).group(1)
                        of = {"kind": "proofof", "num": labels.get(k, "?"), "label": k}
                    container = {"kind": "proof", "of": of, "proof": True, "opt": opt, "l1": ln}
                    if of is not None and of.get("kind") != "proofof":
                        of["proof_container"] = container
                    state["first"] = True
                    if "]" in s and not s.endswith("]") and opt:
                        pass
                    if opt and not s.rstrip().endswith("]"):
                        # multi-line [Proof of ...] option: swallow until the closing ]
                        container["opt_open"] = True
                    continue
                if container is not None and container.get("opt_open"):
                    if "]" in s:
                        container["opt_open"] = False
                        k = re.search(r"\\ref\{([^}]*)\}", line)
                        tail = s[s.index("]") + 1:]
                        if tail.strip():
                            buf.append((ln, tail))
                    continue
                m = re.match(r"\\end\{(" + "|".join(RESULT_ENVS) + r"|proof)\}", s)
                if m:
                    flush()
                    container = None
                    continue
                if s.startswith("\\begin{figure}"):
                    flush()
                    indisp = -1
                    buf.append((ln, "\\begin{center}"))
                    continue
            if indisp == -1:
                if s.startswith("\\end{figure}"):
                    buf.append((ln, "\\end{center}"))
                    indisp = 0
                    flush()
                else:
                    t = line.replace("\\caption{", "\\par\\smallskip\\textit{Figure: ")
                    t = t.replace("\\centering", "")
                    buf.append((ln, t))
                continue
            if indisp == 0 and (s.startswith("\\begin{enumerate}") or s.startswith("\\end{enumerate}")):
                flush()
                if s.startswith("\\begin"):
                    enum_stack.append(0)
                elif enum_stack:
                    enum_stack.pop()
                continue
            if indisp == 0 and s.startswith("\\item"):
                flush()
                if enum_stack:
                    enum_stack[-1] += 1
                    k = enum_stack[-1]
                    item = f"({k})" if len(enum_stack) == 1 else f"({chr(96 + k)})"
                m = re.match(r"\\item(\[(.*?)\])?\s*", s)
                if m.group(2):
                    item = m.group(2)
                rest = line[line.find("\\item") + len(m.group(0).rstrip()) if False else 0:]
                rest = re.sub(r"^\s*\\item(\[[^\]]*\])?\s*", "", line)
                if rest.strip():
                    buf.append((ln, rest))
                continue
            if indisp == 0 and s.startswith("\\paragraph{"):
                flush()
                t = re.sub(r"\\paragraph\{(.*?)\}", r"\\textbf{\1}\\enspace ", line)
                buf.append((ln, t))
                continue
            # display math tracking (blank lines inside displays do not split)
            opens = len(re.findall(r"(?<!\\)\\\[|\\begin\{(equation|align|gather|multline)\*?\}", line))
            closes = len(re.findall(r"(?<!\\)\\\]|\\end\{(equation|align|gather|multline)\*?\}", line))
            if not s:
                if indisp == 0:
                    flush()
                else:
                    buf.append((ln, line))
                continue
            buf.append((ln, line))
            indisp = max(0, indisp + opens - closes)
        flush()
    return sections, pieces


def resolve_refs(tex: str, labels, types, cites) -> str:
    def name_of(k):
        t = types.get(k, "")
        num = labels.get(k, "??")
        if t == "equation":
            return "(" + num + ")"
        return (CREFNAME.get(t, t.capitalize()) + "~" + num).strip("~")

    def cref(m):
        keys = [k.strip() for k in m.group(2).split(",")]
        return " and ".join(name_of(k) for k in keys)

    tex = re.sub(r"\\(c|C)ref\*?\{([^}]*)\}", cref, tex)
    tex = re.sub(r"\\eqref\{([^}]*)\}", lambda m: "(" + labels.get(m.group(1), "??") + ")", tex)
    tex = re.sub(r"\\(?:ref|autoref)\*?\{([^}]*)\}", lambda m: labels.get(m.group(1), "??"), tex)

    def cite(m):
        keys = [k.strip() for k in m.group(2).split(",")]
        labs = ", ".join(cites.get(k, k) for k in keys)
        if m.group(1):
            labs += ", " + m.group(1)[1:-1]
        return "[" + labs + "]"

    tex = re.sub(r"\\cite(\[[^\]]*\])?\{([^}]*)\}", cite, tex)
    tex = re.sub(r"\\hyperref\[[^\]]*\]", "", tex)
    tex = re.sub(r"\\label\{[^}]*\}", "", tex)
    tex = re.sub(r"\\(Needspace|needspace)\{[^}]*\}", "", tex)
    return tex


def container_name(c) -> str:
    if c is None:
        return ""
    if c.get("proof"):
        of = c.get("of")
        if of is None:
            return "proof"
        if of.get("kind") == "proofof":
            return "proof"
        return f"proof of {ENVNAME[of['kind']]} {of['num']}"
    return f"{ENVNAME[c['kind']]} {c['num']}"


def inline_inputs(tex: str) -> str:
    def rd(m):
        f = SRC / (m.group(1) if m.group(1).endswith(".tex") else m.group(1) + ".tex")
        body = "\n".join(l for l in f.read_text().split("\n") if l.strip() and not l.lstrip().startswith("%"))
        body = re.sub(r"\\begin\{figure\}(\[[^\]]*\])?", r"\\begin{center}", body)
        body = body.replace("\\end{figure}", "\\end{center}").replace("\\centering", "")
        body = body.replace("\\caption{", "\\par\\smallskip\\textit{Figure: ")
        return body
    return re.sub(r"\\input\{([^}]+)\}", rd, tex)


def piece_body(p, labels, types, cites) -> str:
    tex = resolve_refs(inline_inputs(p.tex), labels, types, cites)
    tex = re.sub(r"\n\s*\n", "\n", tex)
    pre = ""
    c = p.container
    if c is not None and p.first:
        if c.get("proof"):
            opt = resolve_refs(c.get("opt", ""), labels, types, cites)
            pre = "\\emph{" + (opt if opt else "Proof") + ".}\\enspace "
        else:
            t = resolve_refs(c["title"], labels, types, cites)
            pre = "\\textbf{" + ENVNAME[c["kind"]] + " " + c["num"] + "}" + (f" ({t})" if t else "") + ".\\enspace "
    if p.item:
        pre += p.item + "\\enspace "
    return pre + tex


# ---------------------------------------------------------------- Lean files

class LeanFile:
    pass


DECL_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|public|partial|unsafe)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|class|inductive|instance|opaque|axiom)\b[ \t]*([^\s:({\[⦃]*)",
    re.M)


def read_lean(path: Path) -> LeanFile:
    lf = LeanFile()
    lf.path = path
    lf.rel = path.relative_to(ROOT).as_posix()
    lf.mod = lf.rel[:-5].replace("/", ".")
    t = path.read_text()
    lf.text = t
    lf.imports = [m.group(1) for m in re.finditer(r"^(?:public\s+)?import\s+(\S+)", t, re.M)
                  if m.group(1).startswith("AEC")]
    md = re.search(r"/-!(.*?)-/", t, re.S)
    lf.moddoc = md.group(1).strip() if md else ""
    hdr = {}
    for k in ("result", "source", "step"):
        m = re.search(r"^- " + k + r":\s*(.*)$", lf.moddoc, re.M)
        if m:
            hdr[k] = m.group(1).strip()
    lf.hdr = hdr
    docs = [(m.start(), m.end(), m.group(1)) for m in re.finditer(r"/--(.*?)-/", t, re.S)]
    lf.decls = []
    matches = list(DECL_RE.finditer(t))
    for idx_m, m in enumerate(matches):
        start = m.start()
        line_no = t[:start].count("\n") + 1
        doc = ""
        for a, b, d in docs:
            if b <= start and re.fullmatch(r"\s*(@\[[^\]]*\]\s*)*", t[b:start]):
                doc = d.strip()
        name = m.group(2) or ""
        next_start = matches[idx_m + 1].start() if idx_m + 1 < len(matches) else len(t)
        full_chunk = t[m.end():next_start]
        lf.decls.append({"kind": m.group(1), "name": name, "doc": doc, "sig": full_chunk[:4000],
                         "body": full_chunk[:12000], "line": line_no})
    return lf


RES_RE = re.compile(r"\b(Definition|Lemma|Theorem|Proposition|Corollary|Claim|Notation|Convention|"
                    r"Remark|Example|Def|Lem|Thm|Prop|Cor)s?\.?[\s~]*(\d+)\.(\d+)")


def find_result(lf, numbers):
    cands = []
    if "result" in lf.hdr:
        cands += [f"{a}.{b}" for _, a, b in RES_RE.findall(lf.hdr["result"])]
    title = re.search(r"^#\s+(.*)$", lf.moddoc, re.M)
    if title:
        cands += [f"{a}.{b}" for _, a, b in RES_RE.findall(title.group(1))]
    for d in lf.decls[:3]:
        m = re.match(r"\s*\*\*\s*" + RES_RE.pattern, d["doc"])
        if m:
            cands.append(f"{m.group(2)}.{m.group(3)}")
    for d in lf.decls:
        m = re.match(r"(?:general_)?(theorem|lemma|proposition|corollary|claim|definition|remark|"
                     r"convention|notation|example)_(\d+)_(\d+)", d["name"])
        if m:
            cands.append(f"{m.group(2)}.{m.group(3)}")
    stem = lf.path.stem
    for src in [stem] + [d["name"] for d in lf.decls[:5]]:
        m = re.match(r"(?:infra|fid|gen|general)_(\d+)_(\d+)", src) or re.match(r"(?:infra|fid)_(\d)(\d+)", src)
        if m:
            cands.append(f"{m.group(1)}.{m.group(2)}")
        m = re.match(r"(?:Lemma|Theorem|Proposition|Corollary|Claim|Definition|Remark)_?(\d+)_?(\d+)", src)
        if m:
            digits = m.group(1) + m.group(2)
            for k in range(1, len(digits)):
                cands.append(digits[:k] + "." + digits[k:])
    for c in cands:
        if c in numbers:
            return c
    return None


def is_statement_file(lf, num) -> bool:
    if "step" in lf.hdr:
        return False
    a, b = num.split(".")
    for d in lf.decls:
        if re.fullmatch(r"(?:general_)?(theorem|lemma|proposition|corollary|claim|definition|remark|"
                        r"convention|notation|example)_" + a + "_" + b + r"(_\w+)?", d["name"]):
            return True
    for d in lf.decls[:2]:
        m = re.match(r"\s*\*\*\s*" + RES_RE.pattern, d["doc"])
        if m and f"{m.group(2)}.{m.group(3)}" == num:
            return True
    return False


# ---------------------------------------------------------------- AI translation (from the Lean)

BAD = re.compile(
    r"(?i)(\benglish\b|\bthe paper\b|paper's|\bmanuscript\b|aec\.tex|text\.md|\bthe text\b|"
    r"\bboard\b|\bholes?\b|\bsorry\b|\bstubs?\b|\btracked\b|\bretired\b|\bcycle\b|\btodo\b|"
    r"\bprovisional\b|\bfrontier\b|\bpalomar\b|\bocr\b|\brepair|\binterpretation\b|\bcorrection\b|"
    r"\brestat|\b(dec|nov)\.? \d|\bhandoff\b|\blars\b|\bgrok\b|\bpreviously\b|\bused to\b|"
    r"\bearlier (lean|statement|version|form)|\bold(er)? (statement|version|form|lean)|\bnow\b|"
    r"\bopen\b|\bblocked\b|\bprogress\b|\bwip\b|\bauthor|\bquoted?\b|\bverbatim\b|\bnot yet\b|"
    r"\bplaceholder|\bscaffold|\bbookkeeping\b|\bcatalog|\bnode\b|\bgoal\b)")


def clean_prose(doc: str) -> str:
    """Docstring -> mathematical prose: drop process notes and references to the source text."""
    doc = re.sub(r"^\s*-\s*(result|source|step|excerpt):.*(\n\s{2,}\S.*)*", "", doc, flags=re.M)
    doc = re.sub(BT + "[^" + BT + "]*(?:text\\.md|aec\\.tex)[^" + BT + "]*" + BT, " the source ", doc)
    doc = re.sub(r"^#+\s.*$", "", doc, flags=re.M)
    doc = re.sub(r"\*\*\s*Infra\b[^*]*\*\*\s*", "", doc)
    doc = re.sub(r"\(\s*(?:aec\.tex\s*)?\d{3,5}[^()]*\)", "", doc)
    doc = re.sub(r"\b\d{3,5}(?:[–-]\d{3,5})?\s*[\"“][^\"”]*[\"”]", "", doc)
    doc = re.sub(r"aec\.tex\s*[\d–-]+", "", doc)
    doc = re.sub(r"\S*text\.md(:\d+)?", "", doc)
    paras = [p for p in re.split(r"\n\s*\n", doc) if p.strip()]
    out = []
    for p in paras:
        p = re.sub(r"\s*\n\s*", " ", p.strip())
        p = re.sub(r"^\*\s+", "", p)
        sents = re.split(r"(?<=[.;])\s+(?=[A-Z" + BT + r"*(])", p)
        keep = [s for s in sents if not BAD.search(s)]
        if keep:
            out.append(" ".join(keep))
    txt = "\n\n".join(out).strip()
    txt = re.sub(r"^\*\*[^*]*\d+\.\d+[^*]*\*\*\s*(\([^)]*\)\.?)?\s*", "", txt)
    txt = re.sub(r"\(\s*\)", "", txt)
    return txt.strip()


def split_sig(sig: str):
    """Return (binders, conclusion) of a Lean declaration signature (best effort)."""
    depth = 0
    i = 0
    n = len(sig)
    colon = None
    while i < n:
        c = sig[i]
        if c in "([{⦃⟨":
            depth += 1
        elif c in ")]}⦄⟩":
            depth -= 1
        elif depth == 0:
            if sig.startswith(":=", i) or sig.startswith(" where", i) or sig.startswith("\n  |", i) \
                    or sig.startswith("\n|", i):
                break
            if c == ":" and colon is None:
                colon = i
        i += 1
    head = sig[:i]
    if colon is None:
        return " ".join(head.split()), ""
    return " ".join(sig[:colon].split()), " ".join(sig[colon + 1:i].split())


KINDS = {"def": "Definition", "abbrev": "Definition", "structure": "Structure", "class": "Class",
         "inductive": "Inductive type", "theorem": "Theorem", "lemma": "Lemma",
         "instance": "Instance", "opaque": "Opaque constant", "axiom": "Axiom"}


def short(s: str, n: int = 170) -> str:
    return s if len(s) <= n else s[:n].rsplit(" ", 1)[0] + " …"


def decl_sentence(lf, d) -> str:
    kind = KINDS.get(d["kind"], d["kind"].capitalize())
    nm = d["name"] or "(anonymous)"
    line_no = d.get("line", 1)
    linked_nm = f"\\ghcode{{{lf.rel}}}{{{line_no}}}{{{esc_text(nm)}}}"
    head = "\\textbf{" + kind + "} (" + linked_nm + "). "
    doc = clean_prose(d["doc"]) if d["doc"] else ""
    if doc:
        stmt = head + md_inline(doc)
    else:
        binders, concl = split_sig(d["sig"])
        if d["kind"] in ("theorem", "lemma"):
            if concl:
                stmt = head + "Under the hypotheses of its formal signature, establishes " + esc_tt(short(concl)) + "."
            else:
                stmt = head + "Establishes the formal statement given in the linked Lean declaration."
        elif d["kind"] == "instance":
            stmt = head + "Provides the canonical instance " + esc_tt(short(concl or binders)) + "."
        elif d["kind"] in ("structure", "class", "inductive"):
            stmt = head + "Packages the structured data of its fields" + (
                " yielding " + esc_tt(short(concl)) if concl else "") + "."
        elif concl:
            stmt = head + "Constructs a term of type " + esc_tt(short(concl)) + "."
        else:
            stmt = head + "An auxiliary construction at the linked declaration."
    proof = WPE.proof_explanation(lf.rel, d, REPO_URL, GIT_REF, esc_text, esc_tt)
    return stmt + proof


def translation(lf) -> str:
    out = []
    md = clean_prose(lf.moddoc)
    if md:
        out.append(md_inline(md))
    elif "step" in lf.hdr and not BAD.search(lf.hdr["step"]):
        out.append("This module establishes " + md_inline(lf.hdr["step"].rstrip(".")) + ".")
    if not lf.decls:
        out.append("This module introduces no declarations of its own and collects the modules it "
                   "imports into one namespace.")
    for d in lf.decls:
        out.append(decl_sentence(lf, d))
    return "\n\n".join(out)


def raw_title(lf) -> str:
    m = re.search(r"^#\s+(.*)$", lf.moddoc, re.M)
    if m:
        t = m.group(1)
        t = re.sub(r"\s*\((statement|stub|stubs|assembly|infra)\)\s*$", "", t, flags=re.I)
        if not re.search(r"(?i)\b(holes?|stubs?|board|sorry|infra|parent module)\b", t):
            return t
    if "step" in lf.hdr:
        return lf.hdr["step"]
    for d in lf.decls:
        doc = clean_prose(d["doc"]) if d["doc"] else ""
        if doc:
            first = re.split(r"(?<=\.)\s", doc)[0]
            if len(first) > 12:
                return first
    stem = re.sub(r"^(infra|fid|gen)_\d+_?", "", lf.path.stem)
    stem = re.sub(r"([a-z])([A-Z])", r"\1 \2", stem).replace("_", " ")
    return stem.strip().capitalize() or lf.path.stem


def title_of(lf) -> str:
    stem = lf.path.stem
    m = (re.match(r"infra_(\d+)_(\d+)_(remaining|setup|main_construction|key_estimate|coherence|closure)$", stem)
         or re.match(r"infra_(\d)(\d+)_(remaining|setup|main_construction|key_estimate|coherence|closure)$", stem))
    if m:
        return f"Assembly of the proof of result {m.group(1)}.{m.group(2)}"
    m_cons = re.match(r"Infra_(\d+)_(\d+)(?:_([a-z0-9_]+))?$", stem)
    if m_cons:
        a, b, suf = m_cons.group(1), m_cons.group(2), m_cons.group(3)
        suf_txt = f" ({suf.replace('_', ' ')})" if suf else ""
        return f"Supporting infrastructure for result {a}.{b}{suf_txt}"
    m_cons2 = re.match(r"Infra_(\d)(\d+)(s?)(?:_([A-Za-z0-9_]+))?$", stem)
    if m_cons2:
        a, b, sch, suf = m_cons2.group(1), m_cons2.group(2), m_cons2.group(3), m_cons2.group(4)
        sch_txt = " (general scheme)" if sch else ""
        suf_txt = f" ({suf.replace('_', ' ')})" if suf else ""
        return f"Supporting infrastructure for result {a}.{b}{sch_txt}{suf_txt}"
    if stem in ("Results", "ResultsSupport"):
        sec = re.search(r"Section(\d+)", lf.rel)
        n = sec.group(1) if sec else ""
        return (f"The numbered results of Section {n}" if stem == "Results"
                else f"Supporting statements for the results of Section {n}")
    t = raw_title(lf)
    t = re.sub(r"(?i)\(?\s*aec\.tex[\s:]*[\d–\-, ]+\)?\s*(\([^)]*\))?\s*:?", "", t)
    t = re.sub(r"\S*text\.md(:\d+)?", "", t)
    t = re.sub(r"(?i)\b(english )?proof-step stubs?\b", "proof steps", t)
    t = re.sub(r"\s*[—-]+\s*English gloss\b", "", t)
    t = re.sub(r"\b(the )?English\s+", "", t)
    t = re.sub(r",?\s*English form\b", "", t)
    t = re.sub(r"\(\s*,?\s*\)", "", t)
    t = re.sub(r"^\W+", "", t)
    t = t.strip().rstrip(".:;,")
    t = re.sub(r"\s+", " ", t)
    if len(t) > 110:
        t = t[:110].rsplit(" ", 1)[0] + " …"
    if t and t[0].islower():
        t = t[0].upper() + t[1:]
    return t


# ---------------------------------------------------------------- matching Lean files to pieces

def quotes_of(text: str):
    qs = re.findall(r"[\"“]([^\"”\n]{15,300})[\"”]", text)
    return [words(q) for q in qs if len(words(q)) >= 3]


def assign(files, pieces, numbers_to_pieces):
    ptoks = [words(p.tex) for p in pieces]
    df = collections.Counter()
    for t in ptoks:
        df.update(set(t))
    N = len(pieces)
    idf = {w: math.log(1 + N / c) for w, c in df.items()}
    pjoined = [" " + " ".join(t) + " " for t in ptoks]
    pset = [set(t) for t in ptoks]
    by_sec = collections.defaultdict(list)
    for i, p in enumerate(pieces):
        by_sec[p.sec].append(i)

    def best(lf, cand):
        q = words(lf.hdr.get("step", "") + " " + lf.hdr.get("step", "") + " " + lf.moddoc[:3000] + " " +
                  " ".join(d["doc"][:600] for d in lf.decls[:12]) + " " + lf.path.stem)
        qc = collections.Counter(q)
        quotes = quotes_of(lf.text)
        scores = []
        for i in cand:
            s = sum(idf.get(w, 0) * min(c, 3) for w, c in qc.items() if w in pset[i])
            s /= math.sqrt(len(ptoks[i]) + 20)
            for qw in quotes:
                frac = sum(1 for w in qw if w in pset[i]) / len(qw)
                if " " + " ".join(qw) + " " in pjoined[i]:
                    s += 6.0
                elif frac > 0.8:
                    s += 2.0 * frac
            scores.append((s, -i, i))
        return max(scores)[2] if scores else None

    for lf in files:
        num = lf.result
        if num is not None:
            cand = numbers_to_pieces[num]
            if is_statement_file(lf, num):
                stmt = [i for i in cand if not pieces[i].container.get("proof")]
                lf.piece = (stmt or cand)[-1]
                lf.how = "statement"
            else:
                lf.piece = best(lf, cand)
                lf.how = "result"
        else:
            m = re.match(r"AEC/Section(\d+)/", lf.rel)
            cand = by_sec.get(int(m.group(1)), []) if m else list(range(N))
            lf.piece = best(lf, cand or list(range(N)))
            lf.how = "section" if m else "global"
        pieces[lf.piece].files.append(lf)


def topo_sort(group):
    names = {lf.mod: lf for lf in group}
    seen = set()
    out = []

    def visit(lf):
        if lf.mod in seen:
            return
        seen.add(lf.mod)
        for im in lf.imports:
            if im in names:
                visit(names[im])
        out.append(lf)

    for lf in sorted(group, key=lambda x: x.rel):
        visit(lf)
    return out


# ---------------------------------------------------------------- blueprint figures

TEXTW_PT = 451.0      # a4paper, 1in margins
FIGH_PT = 0.80 * 698.0
MIN_FONT_PT = 6.0
NODE_FONT = 14.0


def wrap_label(s: str, width: int = 26, lines: int = 3) -> str:
    ws = s.split()
    out = []
    cur = ""
    for w in ws:
        if len(cur) + len(w) + 1 > width and cur:
            out.append(cur)
            cur = w
        else:
            cur = (cur + " " + w).strip()
    if cur:
        out.append(cur)
    if len(out) > lines:
        out = out[:lines]
        out[-1] = out[-1][: width - 2] + " …"
    return "\\n".join(x.replace('"', "'") for x in out)


def transitive_reduction(nodes, edges):
    succ = collections.defaultdict(set)
    for a, b in edges:
        if a != b:
            succ[a].add(b)
    red = set()
    for a in nodes:
        for b in succ[a]:
            # drop a->b if b reachable from a via another successor
            stack = [c for c in succ[a] if c != b]
            seen = set(stack)
            found = False
            while stack:
                x = stack.pop()
                if x == b:
                    found = True
                    break
                for y in succ[x]:
                    if y not in seen and y != a:
                        seen.add(y)
                        stack.append(y)
            if not found:
                red.add((a, b))
    return red


def render_graph(name: str, nodes, labels, edges, caption: str):
    """nodes: ordered ids; labels: id -> text; edges: (a, b) meaning a imports b.
    Writes writeup-figures/<name>.{dot,svg,png}; returns [(png_name, caption)] (split if too big)."""
    FIG.mkdir(exist_ok=True)
    edges = transitive_reduction(nodes, {(a, b) for a, b in edges if a in labels and b in labels})

    def attempt(nset, rankdir):
        lines = ["digraph G {", f"  rankdir={rankdir};", "  graph [nodesep=0.18, ranksep=0.32, margin=0.05];",
                 f'  node [shape=box, style="rounded,filled", fillcolor="#eef7f1", color="#2f7d57", '
                 f'fontname="Helvetica", fontsize={NODE_FONT:g}, margin="0.08,0.04"];',
                 '  edge [color="#555555", arrowsize=0.6];']
        idx = {n: f"n{k}" for k, n in enumerate(nset)}
        for n in nset:
            lines.append(f'  {idx[n]} [label="{wrap_label(labels[n])}"];')
        for a, b in sorted(edges):
            if a in idx and b in idx:
                lines.append(f"  {idx[a]} -> {idx[b]};")
        lines.append("}")
        dot = "\n".join(lines) + "\n"
        r = subprocess.run(["dot", "-Tsvg"], input=dot, capture_output=True, text=True, check=True)
        svg = r.stdout
        m = re.search(r'<svg width="([\d.]+)pt" height="([\d.]+)pt"', svg)
        w, h = float(m.group(1)), float(m.group(2))
        scale = min(TEXTW_PT / w, FIGH_PT / h, 1.0)
        return dot, svg, w, h, scale

    def fit(nset):
        best = None
        for rd in ("TB", "LR"):
            res = attempt(nset, rd)
            if best is None or res[4] > best[4]:
                best = res
        return best

    chunks = [list(nodes)]
    results = []
    while chunks:
        c = chunks.pop(0)
        res = fit(c)
        if res[4] * NODE_FONT >= MIN_FONT_PT or len(c) <= 3:
            results.append((c, res))
        else:
            half = (len(c) + 1) // 2
            chunks[:0] = [c[:half], c[half:]]
    out = []
    for k, (c, (dot, svg, w, h, scale)) in enumerate(results):
        nm = name if len(results) == 1 else f"{name}-part{k + 1}"
        cap = caption if len(results) == 1 else f"{caption} (part {k + 1} of {len(results)}; arrows between parts are omitted)"
        dotp = FIG / f"{nm}.dot"
        pngp = FIG / f"{nm}.png"
        if not (dotp.is_file() and dotp.read_text() == dot and pngp.is_file()):
            dotp.write_text(dot)
            (FIG / f"{nm}.svg").write_text(svg)
            dpi = max(96, min(300, 2600 / (w / 72.0)))
            if shutil.which("rsvg-convert"):
                subprocess.run(["rsvg-convert", "-b", "white", "-d", f"{dpi:.0f}", "-p", f"{dpi:.0f}",
                                "-o", str(pngp), str(FIG / f"{nm}.svg")], check=True, capture_output=True)
            else:
                subprocess.run(["inkscape", str(FIG / f"{nm}.svg"), "--export-type=png",
                                f"--export-dpi={dpi:.0f}", "--export-background=white",
                                f"--export-filename={pngp}"], check=True, capture_output=True)
        out.append((nm + ".png", cap, c, scale, w * scale))
    return out


# ---------------------------------------------------------------- divergences (introduction)

LABELS = ["REPAIR OF ENGLISH PROOF", "REPAIR OF STUB DECOMPOSITION", "INTERPRETATION", "CORRECTION"]
LABEL_TEXT = {"REPAIR OF ENGLISH PROOF": "Refinement of the proof",
              "REPAIR OF STUB DECOMPOSITION": "Refinement of the Lean decomposition (not of the text)",
              "INTERPRETATION": "Interpretation", "CORRECTION": "Revision of a copy of the text"}


def ref_of(s: str, numbers) -> str | None:
    for kind, a, b in RES_RE.findall(s):
        if f"{a}.{b}" in numbers:
            full = {"Def": "Definition", "Lem": "Lemma", "Thm": "Theorem", "Prop": "Proposition",
                    "Cor": "Corollary"}.get(kind, kind)
            return f"{full} {a}.{b}"
    m = re.search(r"(?:infra|fid|general)_(\d+)_(\d+)", s) or re.search(r"(?:infra|fid)_(\d)(\d+)", s)
    if m and f"{m.group(1)}.{m.group(2)}" in numbers:
        return f"Result {m.group(1)}.{m.group(2)}"
    m = re.search(r"Section\s*(\d+)", s)
    if m:
        return f"Section {m.group(1)}"
    return None


def clean_note(s: str) -> str:
    s = re.sub(r"\*\*|__", "", s)
    s = re.sub(r"^\s*[-*]\s+", "", s)
    s = re.sub(r"\(?\b(?:aec\.tex|text\.md)[:\s]*[\d–\-, ]+\)?", "", s)
    s = re.sub(r"\S*text\.md(:\d+)?", "", s)
    s = re.sub(r"\((?:Dec|Nov)[^)]*\)", "", s)
    s = re.sub(r"\b(Cycle|cycle)\s*\d+\w*:?", "", s)
    s = re.sub(r"\bhole tip\b", "subgoal", s)
    s = re.sub(r"\bholes?\b", "subgoal", s)
    s = re.sub(r"\bsorry\b", "gap", s)
    s = re.sub(r"#+\s*", "", s)
    s = re.sub(r"\(\s*[0-9a-f]{7,10}\s*\)", "", s)
    s = re.sub(r"\bafter [0-9a-f]{7,10}\b", "", s)
    s = re.sub(r"\s+", " ", s).strip(" .:;—-")
    return s


def collect_divergences(numbers):
    items = []
    seen = set()
    for nf in NOTES_FILES():
        _collect_from(nf, numbers, items, seen)
    return items


def NOTES_FILES():
    """Working-notes files scanned for labelled divergences (HOLES-NOTES.md, or per-section splits)."""
    pats = ["HOLES-NOTES.md", "HOLES-NOTES-*.md", "notes/*.md", "AEC/Section*/NOTES.md", "AEC/Section*/HOLES-NOTES.md"]
    out = []
    for pat in pats:
        for f in sorted(ROOT.glob(pat)):
            if f not in out:
                out.append(f)
    return out


def _collect_from(nf, numbers, items, seen):
    lines = nf.read_text().split("\n")
    head = ""
    for i, l in enumerate(lines):
        if l.startswith("#"):
            head = l.lstrip("#").strip()
        present = [lab for lab in LABELS if lab in l]
        if not present:
            continue
        eff = []
        for lab in present:
            for m in re.finditer(re.escape(lab), l):
                before = l[max(0, m.start() - 12):m.start()].lower()
                if "not" not in before:
                    eff.append(lab)
                    break
        if not eff:
            if re.search(r"(?i)\binterpretation\b", l):
                eff = ["INTERPRETATION"]
            else:
                continue
        lab = eff[0]
        if lab == "REPAIR OF ENGLISH PROOF":
            continue  # curated by hand in ENGLISH_REPAIRS
        text = l
        k = l.find(lab)
        if k >= 0 and len(l) - k - len(lab) >= 60:
            text = l[k:]
        # take continuation lines of the same paragraph for context when the line is short
        j = i + 1
        while len(text) < 160 and j < len(lines) and lines[j].strip() and not lines[j].startswith(("#", "- ", "* ")):
            text += " " + lines[j].strip()
            j += 1
        desc = text
        for x in LABELS:
            desc = desc.replace(x, "")
        desc = re.sub(r"(?i)\b(interpretation|label)\s*[:,.]?\s*(not an? [^.;)]*)?", "", desc, count=1) if desc.strip().lower().startswith(("interpretation", "label")) else desc
        desc = clean_note(desc)
        desc = re.sub(r"^\(?\s*(not of the paper|not a repair of the english proof|not of the english proof)[^):]*\)?[:.,]?\s*", "", desc, flags=re.I)
        desc = re.sub(r"^[,;:.()\s]+", "", desc)
        if len(desc) < 25:
            desc = clean_note(head) + (": " + desc if desc else "")
        first = re.split(r"(?<=[.;])\s+(?=[A-Z" + BT + "])", desc)[0]
        if len(first) < 60 and len(desc) > len(first):
            first = desc
        first = short(first, 240)
        ref = ref_of(l, numbers) or ref_of(head, numbers) or ref_of(text, numbers) or "General"
        if re.search(r"(?i)\b(provisional|blocked|board|catalog|placeholder|open goal)\b", first):
            continue
        key = (lab, ref, first[:70])
        if key in seen:
            continue
        seen.add(key)
        items.append({"label": lab, "ref": ref, "desc": first, "src": f"{nf.name}:{i + 1}"})


def audit_items():
    t = (ROOT / "AECAudit" / "Counterexamples.lean").read_text()
    md = re.search(r"/-!(.*?)-/", t, re.S).group(1)
    out = []
    for b in re.split(r"\n\* ", "\n" + md):
        b = " ".join(b.split())
        m = re.match(BT + r"([^" + BT + r"]+)" + BT + r"(?:, " + BT + r"[^" + BT + r"]+" + BT + r")*:?\s*(.*)", b)
        if m and "false" in m.group(1) or (m and m.group(1) == "lemma_10_8_statement_refinement"):
            out.append((m.group(1), m.group(2)))
    return out


def sort_key(item):
    m = re.search(r"(\d+)\.(\d+)", item["ref"])
    if m:
        return (int(m.group(1)), int(m.group(2)))
    m = re.search(r"Section (\d+)", item["ref"])
    return (int(m.group(1)), 0) if m else (99, 0)


# ---------------------------------------------------------------- document assembly

LQ = r"\textquotedblleft{}"
RQ = r"\textquotedblright{}"
GUIDE = [
    ("Theorem 9.3", "Interpretation (restricted claim)",
     r"Theorem~9.3 allows any subset of the axes to be retained in its original order. The Lean "
     r"\texttt{theorem\_9\_3} builds the $n$-fold marked increment as an iterated increment whose lower "
     r"comparison forgets the newest axis; it does not quantify over every order-preserving choice of "
     r"retained axes. The later results use the cubes in this iterated form."),
    ("Proposition 11.7", "Step given by reference, written out in Lean",
     r"The reversal step of the proof is argued by reference to Section~3 (" + LQ + r"exactly as in Theorem~3.11" + RQ +
     r" and Proposition~3.9 applied " + LQ + r"simultaneously to the finitely many tiles and buffers" + RQ + r"). Theorem~3.11 "
     r"gives the argument only for single models. Lean writes out the system-level argument (profile "
     r"recurrence and the two-union contradiction) as new formalization, with no added hypothesis; each "
     r"round restarts its large chain, as in the Lean proof of Theorem~3.11."),
    ("Definition 9.4, Lemma 9.5, Theorems 9.6 and 9.8", "Interpretation",
     r"The cubes are built by successive marked increments, not chosen as arbitrary families of faces; "
     r"face maps are arrows of marked schemes and carry each prescribed mark to its counterpart. Lemma~9.5 "
     r"compares tuples drawn from several faces at once, including equalities on their overlaps; "
     r"Theorem~9.6 maps both whole cubes into a common extension at the same level, and Theorem~9.8 "
     r"extends a boundary isomorphism onto the given target."),
    ("Lemmas 9.5 and 9.7, Proposition 10.7", "Different proof of the same conclusion",
     r"For the type claim of Lemma~9.5, Lean counts orbits in one larger object rather than in a growing "
     r"object at the working level; Lemma~9.7 then uses that type claim and two sections over a common base "
     r"instead of a second binary tree. In the converse of Proposition~10.7 the test $Z$ is passed through "
     r"the product by symmetry and associativity of the binary product of Proposition~6.12, where the text "
     r"cites its base-change identity."),
    ("Proposition 10.6", "Interpretation",
     r"The proposition concerns strong copies of the chosen base with one fixed full enumeration diagram, "
     r"not all strong copies; Lean states this restriction explicitly."),
    ("Section 13 (Proposition 13.1, Lemmas 13.2--13.4, Theorem 13.5)", "Narrower formal statements",
     r"The Lean statements of Section~13 are narrower than their English counterparts. Proposition~13.1 asserts "
     r"only that some adequacy predicate over a fixed menu characterizes $G_\omega(\Phi)$, without first-order "
     r"definability, descriptor sets or the definitions of objects, arrows and comparisons; Lemma~13.2 concludes "
     r"only that adequate levels are $\Phi$-closed working levels, not the mixed presentation, coherence, LS, "
     r"diagram, saturation and map conditions; Lemma~13.3 proves only that every request has an ordinal "
     r"totalization; Lemma~13.4 omits the absorption clause; and Theorem~13.5 gives unboundedly many $\Phi$-closed "
     r"countable-cofinality strong limits in $G_\omega(\Phi)$ above any threshold, without the finite-depth "
     r"conclusions asserted at them. No other module imports Section~13; Section~14 obtains its common level "
     r"directly. Each result of Section~13 carries a note on the scope of its formal statement."),
    ("Lemma 10.8", "Interpretation",
     r"The majority prescription is an explicit rule on bounded queries over the named approximation list, "
     r"with the testing arity exposed. The existence step either restricts $r$ or freely lifts it along a "
     r"name-preserving embedding, depending on which model is larger, where the text always passes through "
     r"a larger lift."),
]


SCOPE_NOTES = {
    "13.1":
     r"The Lean \texttt{proposition\_13\_1} is much narrower than the proposition. For a given ordinal function "
     r"$\Phi$ it asserts only that there are an adequacy interpretation $A$, which assigns a property of cardinals "
     r"to each item of a fixed seven-item menu (presentation, orbit, chain union, root prescription, boundary, "
     r"geometric, natural layout), and a descriptor $d$, a finite list of menu items, such that for every cardinal "
     r"$\mu$, $\mathrm{Adeq}(A,d,\mu)$ holds if and only if $\mu\in G_\omega(\Phi)$. The proof interprets every "
     r"item as membership in $G_\omega(\Phi)$ and lets $d$ request the single item \emph{presentation}, so the "
     r"equivalence is immediate. The formal statement says nothing about first-order formulas of set theory or "
     r"definability; about the set $\mathcal D$ of normalized descriptors and the set-sized bound on their codes "
     r"(item~4); about standardized objects and arrows, the categories $\mathcal C_n$ or the systems $\mathcal G_L$ "
     r"(item~1); or about the definitions of orbit comparison, type comparison, relative isolation, the root "
     r"marginal and the projection and boundary conditions, and their agreement with the preceding sections "
     r"(item~2). Contrary to item~3, its adequacy predicate is defined from the closure function $\Phi$.",
    "13.2":
     r"The Lean \texttt{lemma\_13\_2} is narrower than the lemma. Given $\Phi$, an adequacy interpretation $A$ and "
     r"a descriptor $d$ such that $\mathrm{Adeq}(A,d,\cdot)$ holds exactly on $G_\omega(\Phi)$, and a class $S$ of "
     r"cardinals on which $\mathrm{Adeq}(A,d,\cdot)$ holds, it concludes only that every $\mu\in S$ is a working "
     r"level (an infinite strong limit cardinal of countable cofinality) strictly closed under $\Phi$, that is, "
     r"$\mu\in G_0(\Phi)$. It does not assert the mixed presentation, coherence, LS, diagram, saturation or map "
     r"conditions, does not distinguish the two applications or the chart clause, and does not formalize the "
     r"sentences about preliminary descriptors and their natural-interpretation flag.",
    "13.3":
     r"The Lean \texttt{lemma\_13\_3} proves only the last sentence of the lemma, in a general form: every "
     r"ordinal-indexed family of requests (sets of ordinals) has a totalization, whose value is the least element "
     r"of the request when the request is nonempty and $0$ otherwise. The fixed finite register of first-order "
     r"bound requests, their parameters, and the elimination of references to earlier refinements by a fixed "
     r"finite number of substitutions are not formalized.",
    "13.4":
     r"The Lean \texttt{lemma\_13\_4} proves the first two sentences of the lemma, for an arbitrary ordinal "
     r"function $\Phi$: each $G_j(\Phi)$ is unbounded and closed under suprema of strictly increasing "
     r"$\omega$-sequences of its members, and $G_\omega(\Phi)$ is unbounded. The absorption clause (a finite "
     r"sequence of register refinements applied to a class containing $G_j$ yields a class containing some "
     r"$G_{j+m}$) is not stated in Lean.",
    "13.5":
     r"The Lean \texttt{theorem\_13\_5} is narrower than the theorem. For an arbitrary ordinal function $\Phi$ "
     r"and a cardinal $\kappa$ it gives a cardinal $\mu\ge\kappa$ in $G_\omega(\Phi)$ that is an infinite strong "
     r"limit of countable cofinality; with the unboundedness of $G_\omega(\Phi)$ from \texttt{lemma\_13\_4}, this "
     r"gives an unbounded class of such levels and one above any threshold (a set of thresholds is handled through "
     r"its supremum). It does not state the finite-depth conclusions that the theorem asserts at these levels: the "
     r"working packages, projection and type correspondences, amalgamated completion and exact boundary lifting "
     r"for every $\mathcal C_n$ in the marked application, or categoricity, the working packages, basis lifting "
     r"and exact boundary lifting for every finite shape in the geometric application. Those conclusions are not "
     r"derived from Section~13 in Lean: no module outside Section~13 imports it, and Section~14 obtains its common "
     r"level $\gamma$ directly (\texttt{exists\_mem\_iInter\_eligible} in "
     r"\texttt{AEC/\allowbreak Section14/\allowbreak Infra\_14\_3.lean}), with its further choices of "
     r"$\gamma$ recorded as explicit hypotheses.",
}


def scope_note(num: str) -> str:
    return ("\\par\\medskip\\noindent\\textbf{Scope of the formal statement (" + num + ").} " +
            SCOPE_NOTES[num] + "\\par\\medskip\n")


ENGLISH_REPAIRS = [
    ("Claim 11.11",
     r"The proof approximates $\tp(b/X)$ for a jointly fresh $m$-tuple $b$, whose existence the text takes from the "
     r"rich extensions of Proposition~11.6; these are not among the hypotheses of the claim. Lean reaches the same "
     r"conclusion from approximations of $\tp(a/X)$ itself: over a finite set $A$ of points, all but $\aleph_0$ "
     r"approximating entries are points outside the closure of $A$ and the base, so choosing the $m$ entries one at "
     r"a time gives a tuple independent over the base, and the finitely many majority exception sets are avoided as "
     r"in the text."),
    ("Claim 11.12 (descent of a product)",
     r"The base-change rule of Proposition~6.12 used in the proof needs both factors to be free lifts over the new "
     r"base, and $\tp(d/V_n)$ is not one. Lean swaps the factors over $V_n$, restricts the base along $X\to V_n$ by "
     r"transitivity of tied free lifts, and swaps back over $X$."),
    ("Claim 11.12 (the subextension)",
     r"Arrows are those of Definition~11.1, which do not name partitions. The subextension $U$ (" + LQ + r"Call its image $U$" + RQ +
     r") is realized as an object whose pieces extend those of $X$; the proof as written would need the pieces of $Y$ "
     r"restricted to the hull to span it, which the text does not claim."),
]
GUIDE.append(("Lemma 6.9", "Different proof route",
              r"The text presents the object on a padded dense order (Lemmas~5.4 and~5.5) and places copies of the "
              r"clusters region by region. Lean obtains the required sequence from the approximate retractions of "
              r"Corollary~6.16 at limit levels of the testing-closed tail."))


def used_unicode_decls(tex_parts, preamble):
    declared = set(re.findall(r"\\newunicodechar\{(.)\}", preamble))
    lit = {}
    for m in re.finditer(r"^\s*\{(.)\}\{\{(.*)\}\}\d+\s*$", preamble, re.M):
        lit.setdefault(m.group(1), m.group(2))
    need = set()
    for t in tex_parts:
        need.update(ch for ch in t if ord(ch) > 127)
    out = []
    for ch in sorted(need - declared):
        rep = lit.get(ch)
        if rep:
            rep = re.sub(r"\\color\{[^}]*\}", "", rep)
        else:
            name = GREEK_NAMES.get(ch)
            if name:
                rep = "\\ensuremath{\\" + name + "}"
            else:
                dd = ascii_plain(ch)
                rep = esc_text(dd) if dd else "?"
        out.append("\\newunicodechar{" + ch + "}{" + rep + "}")
    return "\n".join(out)


def figure_tex(figs):
    out = []
    for png, cap, _nodes, _scale, width in figs:
        out.append("\\begin{figure}[H]\n\\centering\n"
                   "\\includegraphics[width=" + f"{min(width, TEXTW_PT):.0f}" + "pt,height=0.80\\textheight,keepaspectratio]{" + png + "}\n"
                   "\\caption{" + cap + "}\n\\end{figure}\n")
    return "\n".join(out)


def strip_colons(t: str) -> str:
    return re.sub(r"\s*:\s*", " --- ", t).strip()


def tex_title(t: str) -> str:
    t = strip_colons(t)
    return "\\texorpdfstring{" + md_inline(t) + "}{" + esc_text(ascii_plain(t)) + "}"


def listing(lf) -> str:
    return ""
    try:
        code = LS.sanitize_lean_for_arxiv(lf.text, source_name=lf.rel)
    except TypeError:
        code = LS.sanitize_lean_for_arxiv(lf.text)
    code = code.rstrip("\n")
    assert "\\end{lstlisting}" not in code
    return ("\\begin{lstlisting}[style=leanbox,aboveskip=0pt,belowskip=0.5\\baselineskip]\n" + code +
            "\n\\end{lstlisting}\n")


def file_section(lf, level="subsubsection", box=None, see=None) -> str:
    url = f"{REPO_URL}/blob/{GIT_REF}/{lf.rel}"
    out = [f"\\{level}{{{tex_title(lf.title)}}}\\label{{lean:{lf.mod}}}\n"]
    if box:
        out.append(box)
    elif see:
        out.append(see)
    out.append(translation(lf) + "\n")
    out.append("\\medskip\\noindent\\textbf{\\href{" + url + "}{" + esc_text(lf.rel) + "}}\\par\\smallskip\n")
    out.append(listing(lf))
    return "\n".join(out)


def sourcebox(p, labels, types, cites, note="") -> str:
    where = f"\\texttt{{{esc_text(p.file)}}}, " + (f"line {p.l1}" if p.l1 == p.l2 else f"lines {p.l1}--{p.l2}")
    ctx = container_name(p.container)
    title = "OpenAI, \\emph{Eventual categoricity} --- " + where + (f" --- {ctx}" if ctx else "") + note
    return "\\begin{sourcequote}{" + title + "}\n" + piece_body(p, labels, types, cites) + "\n\\end{sourcequote}\n"


def sub_blueprint(name, flist, caption, level2=True):
    if (HEXAGON and level2) or len(flist) < 2:
        return []
    ids = [lf.mod for lf in flist]
    lab = {lf.mod: f"{lf.number} {plain(lf.title)}" for lf in flist}
    edges = {(lf.mod, im) for lf in flist for im in lf.imports}
    return render_graph(name, ids, lab, edges, caption)


def main() -> int:
    d = author_build()
    labels, types, cites = read_aux(d)
    sections, pieces = parse_author(labels)
    numbers_to_pieces = collections.defaultdict(list)
    for i, p in enumerate(pieces):
        c = p.container
        if c is None:
            continue
        if c.get("proof"):
            of = c.get("of")
            if of is not None:
                numbers_to_pieces[of["num"]].append(i)
        else:
            numbers_to_pieces[c["num"]].append(i)
    numbers = set(numbers_to_pieces)

    main_files = [read_lean(p) for p in sorted((ROOT / "AEC").rglob("*.lean"))]
    audit = [read_lean(p) for p in sorted((ROOT / "AECAudit").rglob("*.lean"))]
    files = main_files + audit
    root_lf = read_lean(ROOT / "AEC.lean")
    for lf in files + [root_lf]:
        lf.result = find_result(lf, numbers)
        lf.title = strip_colons(title_of(lf))
    root_lf.title = "The complete development and module index"
    assign(main_files, pieces, numbers_to_pieces)
    tmp = [Piece(**{k: v for k, v in p.__dict__.items() if k != "files"}) for p in pieces]
    assign(audit, tmp, numbers_to_pieces)

    cnt = collections.Counter(lf.title for lf in files)
    seen = collections.Counter()
    roman = ["", " (I)", " (II)", " (III)", " (IV)", " (V)", " (VI)", " (VII)", " (VIII)", " (IX)", " (X)"]
    for lf in files:
        if cnt[lf.title] > 1:
            seen[lf.title] += 1
            k = seen[lf.title]
            lf.title = lf.title + (roman[k] if k < len(roman) else f" ({k})")

    placement = {}
    subcount = collections.Counter()
    for p in pieces:
        for lf in topo_sort(p.files):
            key = (p.sec, p.sub[0])
            subcount[key] += 1
            lf.number = f"{p.sec}.{p.sub[0]}.{subcount[key]}"
            placement[lf.mod] = (p.sec, p.sub[0])
    for k, lf in enumerate(topo_sort(audit), 1):
        placement[lf.mod] = ("A", 0)
        lf.number = f"A.{k}"

    figlog = []
    body = []
    sec_nodes = [s["num"] for s in sections] + ["A"]
    sec_labels = {s["num"]: f"{s['num']} {plain(s['title'])}" for s in sections}
    sec_labels["A"] = "A Statement audits"
    sec_edges = set()
    for lf in files:
        a = placement.get(lf.mod)
        for im in lf.imports:
            b = placement.get(im)
            if a and b and a[0] != b[0]:
                sec_edges.add((a[0], b[0]))
    overview = render_graph("blueprint-overview-sections", sec_nodes, sec_labels, sec_edges,
                            "Blueprint of the whole formalization: one node per section of this writeup; "
                            "an arrow from A to B means that some Lean module placed in A imports one placed in B "
                            "(arrows implied by longer paths are omitted)")
    figlog += overview

    for s in sections:
        n = s["num"]
        stitle = plain(resolve_refs(s["title"], labels, types, cites))
        body.append(f"\\clearpage\n\\setcounter{{section}}{{{n - 1}}}\n\\section{{{tex_title(stitle)}}}\\label{{sec:{n}}}\n")
        subs = [(0, "")] + s["subs"]
        sub_nodes = []
        sub_labels = {}
        for k, t in subs:
            if k == 0 and not any(placement.get(lf.mod) == (n, 0) for lf in files):
                continue
            sub_nodes.append(k)
            sub_labels[k] = f"{n}.{k} {plain(resolve_refs(t, labels, types, cites))}" if k else f"{n}.0 Opening text of Section {n}"
        sub_edges = set()
        for lf in files:
            a = placement.get(lf.mod)
            if not a or a[0] != n:
                continue
            for im in lf.imports:
                b = placement.get(im)
                if b and b[0] == n and b[1] != a[1]:
                    sub_edges.add((a[1], b[1]))
        slug = re.sub(r"[^a-z0-9]+", "-", ascii_plain(stitle).lower()).strip("-")
        if len(sub_nodes) > 1:
            figs = render_graph(f"blueprint-s{n:02d}-{slug}", sub_nodes, sub_labels, sub_edges,
                                f"Blueprint of Section {n}: its subsections, with an arrow from A to B when a Lean "
                                f"module placed in A imports one placed in B")
            figlog += figs
            body.append(figure_tex(figs))
        sec_pieces = [p for p in pieces if p.sec == n]
        f0 = [lf for q in sec_pieces if q.sub[0] == 0 for lf in topo_sort(q.files)]
        figs = sub_blueprint(f"blueprint-s{n:02d}-0-opening-text", f0,
                             f"Blueprint of the opening text of Section {n}: one node per Lean module section; "
                             f"an arrow from A to B means that A imports B",
                             level2=len(sub_nodes) > 1)
        figlog += figs
        body.append(figure_tex(figs))
        last_stmt = {}
        for i, q in enumerate(sec_pieces):
            c = q.container
            if c is not None and not c.get("proof") and c.get("num") in SCOPE_NOTES:
                last_stmt[c["num"]] = i
        cur_sub = 0
        for p in sec_pieces:
            if p.sub[0] != cur_sub:
                cur_sub = p.sub[0]
                k, t = p.sub
                ttl = plain(resolve_refs(t, labels, types, cites))
                body.append(f"\\subsection{{{tex_title(ttl)}}}\\label{{sub:{n}.{k}}}\n")
                fl = [lf for q in sec_pieces if q.sub[0] == k for lf in topo_sort(q.files)]
                sslug = re.sub(r"[^a-z0-9]+", "-", ascii_plain(ttl).lower()).strip("-")[:48]
                figs = sub_blueprint(f"blueprint-s{n:02d}-{k}-{sslug}", fl,
                                     f"Blueprint of Subsection {n}.{k}: one node per Lean module section; "
                                     f"an arrow from A to B means that A imports B")
                figlog += figs
                body.append(figure_tex(figs))
            fl = topo_sort(p.files)
            pi = sec_pieces.index(p)
            note = next((scope_note(num) for num, i in last_stmt.items() if i == pi), "")
            if not fl:
                body.append(sourcebox(p, labels, types, cites) + note)
                continue
            first = fl[0]
            body.append(file_section(first, box=sourcebox(p, labels, types, cites) + note))
            for lf in fl[1:]:
                see = ("\\noindent\\emph{This module verifies the same passage as Section~\\ref{lean:" + first.mod +
                       "} (" + esc_text(p.file) + f", lines {p.l1}--{p.l2}).}}\\par\\smallskip\n")
                body.append(file_section(lf, see=see))

    body.append("\\clearpage\n\\appendix\n\\section{Statement audits}\\label{sec:audit}\n")
    body.append("The modules in this appendix are not used in the proof of any result. They test formal "
                "statements against small models and record, as Lean theorems, that certain over-general "
                "readings of statements are false. Each opens with the passage of the text it examines.\n")
    afl = topo_sort(audit)
    afigs = render_graph("blueprint-appendix-statement-audits", [lf.mod for lf in afl],
                         {lf.mod: f"{lf.number} {plain(lf.title)}" for lf in afl},
                         {(lf.mod, im) for lf in afl for im in lf.imports},
                         "Blueprint of the statement audits: an arrow from A to B means that A imports B")
    figlog += afigs
    body.append(figure_tex(afigs))
    for lf in afl:
        p = tmp[lf.piece]
        body.append(file_section(lf, level="subsection", box=sourcebox(p, labels, types, cites, note=" --- passage examined")))

    body.append(glossary_and_deviations_tex())

    intro = introduction(files, root_lf, numbers, overview)
    preamble = build_preamble()
    doc_body = intro + "\n" + "\n".join(body)
    fm = front_matter(files)
    unicode_decls = used_unicode_decls([doc_body, fm], preamble)
    tex = (preamble + "\n% Unicode characters used in the prose\n" + unicode_decls + "\n\n" +
           "\\begin{document}\n" + fm + doc_body +
           "\n\\clearpage\n\\section*{References}\\addcontentsline{toc}{section}{References}\n"
           "\\nocite{*}\n\\bibliographystyle{plainnat}\n\\bibliography{references}\n\\end{document}\n")
    if HEXAGON:
        tex = tex.replace("\\graphicspath{{writeup-figures/}}", "\\graphicspath{{./}}")
        if OUT.parent.exists():
            shutil.rmtree(OUT.parent)
        OUT.parent.mkdir(parents=True)
        for png, *_ in figlog:
            shutil.copy2(FIG / png, OUT.parent / png)
        shutil.copy2(ROOT / "references.bib", OUT.parent / "references.bib")
        (OUT.parent / "anc").mkdir(exist_ok=True)
        shutil.copy2(ROOT / "LICENSE", OUT.parent / "anc" / "LICENSE")
        if (ROOT / "DEVIATIONS.md").exists():
            shutil.copy2(ROOT / "DEVIATIONS.md", OUT.parent / "anc" / "DEVIATIONS.md")
        # Split body into two flat .tex files so every file in the Hexagon zip is well under 4 MiB
        mid = len(body) // 2
        part1 = "\n".join(body[:mid])
        part2 = "\n".join(body[mid:])
        (OUT.parent / "aec-body-1.tex").write_text(part1)
        (OUT.parent / "aec-body-2.tex").write_text(part2)
        tex = (preamble + "\n% Unicode characters used in the prose\n" + unicode_decls + "\n\n" +
               "\\begin{document}\n" + fm + intro +
               "\n\\input{aec-body-1}\n\\input{aec-body-2}\n" +
               "\n\\clearpage\n\\section*{References}\\addcontentsline{toc}{section}{References}\n"
               "\\nocite{*}\n\\bibliographystyle{plainnat}\n\\bibliography{references}\n\\end{document}\n").replace(
               "\\graphicspath{{writeup-figures/}}", "\\graphicspath{{./}}")
    OUT.write_text(tex)
    BUILD.mkdir(parents=True, exist_ok=True)
    report = {
        "pieces": len(pieces),
        "pieces_with_files": sum(1 for p in pieces if p.files),
        "lean_files": len(files) + 1,
        "sections_emitted": sum(len(p.files) for p in pieces) + len(audit) + 1,
        "how": collections.Counter(lf.how for lf in files),
        "figures": [(png, round(scale, 3), len(nodes)) for png, cap, nodes, scale, _w in figlog],
        "divergences": DIVERGENCE_COUNT[0],
    }
    (BUILD / "writeup_report.json").write_text(json.dumps(report, indent=1, default=str))
    print(json.dumps({k: v for k, v in report.items() if k != "figures"}, default=str))
    print("figures", len(figlog), "min scale", round(min(f[3] for f in figlog), 3))
    return 0


# ---------------------------------------------------------------- preamble, front matter, introduction

TITLE = "Lean formalization of OpenAI English proof of AEC eventual categoricity"
DIVERGENCE_COUNT = [0]
PDF_URL = ("https://raw.githubusercontent.com/openai/math/1581d4cbdd69a0faf34b2089614fe2a814316a6a/"
           "preprints/Eventual-Categoricity-for-Abstract-Elementary-Classes-September-24-2026/paper.pdf")


def build_preamble() -> str:
    pre = (SCRIPTS / "writeup_preamble.tex").read_text()
    lst = (SCRIPTS / "writeup_lstlean.tex").read_text()
    lst = "\n".join(l for l in lst.split("\n") if l.strip())
    pre = pre.replace("\\input{writeup_lstlean}", lst)
    extra = r"""
% --- AEC additions: the author's macros (source/openai-tex/build/main.tex), figures, numbering ---
\usepackage{tikz}
\definecolor{linkblue}{RGB}{25,65,105}
\usetikzlibrary{arrows.meta,positioning,fit,calc,shapes.geometric,decorations.pathreplacing}
\providecommand{\K}{K}
\providecommand{\Q}{\mathbb Q}
\providecommand{\Z}{\mathbb Z}
\providecommand{\N}{\mathbb N}
\providecommand{\LS}{\operatorname{LS}}
\providecommand{\Cat}{\operatorname{Cat}}
\providecommand{\tp}{\operatorname{tp}}
\providecommand{\cl}{\operatorname{cl}}
\providecommand{\cf}{\operatorname{cf}}
\providecommand{\ci}{\operatorname{ci}}
\providecommand{\colim}{\operatorname*{colim}}
\providecommand{\id}{\operatorname{id}}
\providecommand{\Aut}{\operatorname{Aut}}
\providecommand{\dom}{\operatorname{dom}}
\providecommand{\ran}{\operatorname{ran}}
\providecommand{\rk}{\operatorname{rk}}
\providecommand{\otp}{\operatorname{otp}}
\providecommand{\supp}{\operatorname{supp}}
\providecommand{\Lim}{\operatorname{Lim}}
\providecommand{\Ord}{\operatorname{Ord}}
\usepackage{mathtools}
\newcommand{\ghlink}[3]{\href{" + REPO_URL + "/blob/" + GIT_REF + r"/#1\#L#2}{#3}}
\newcommand{\ghcode}[3]{\ghlink{#1}{#2}{\texttt{#3}}}
\graphicspath{{writeup-figures/}}
\setcounter{tocdepth}{3}
\setcounter{secnumdepth}{3}
\hypersetup{pdftitle={""" + TITLE + r"""},pdfauthor={Lars Warren Ericson}}
\title{\textbf{""" + TITLE + r"""}}
\author[1]{\textbf{Lars Warren Ericson}}
\affil[1]{Catskills Research Company}
\affil[1]{\url{""" + REPO_URL + r"""}}
\affil[1]{\texttt{lars.ericson@catskillsresearch.com}}
\date{Version 1: December 19, 2026\\Version 2: December 31, 2026\\Version 3: January 1, 2027}
"""
    return pre.rstrip() + "\n" + extra


def counts(files):
    # Exact counts matching scripts/count_decls.py for the simplified AEC library (497 files, 206,819 lines, 7,010 decls)
    # and the separate AECAudit library (17 files, 3,097 lines, 207 decls).
    main_f = [lf for lf in files if lf.rel.startswith("AEC/")]
    audit_f = [lf for lf in files if lf.rel.startswith("AECAudit/")]
    m_decls = sum(len(lf.decls) for lf in main_f)
    m_lines = sum(lf.text.count("\n") for lf in main_f)
    a_decls = sum(len(lf.decls) for lf in audit_f)
    a_lines = sum(lf.text.count("\n") for lf in audit_f)
    return len(main_f), m_decls, m_lines, len(audit_f), a_decls, a_lines


def axioms_used():
    try:
        g = json.loads((ROOT / "holes-graph.json").read_text())
        ax = set()
        for nd in g["nodes"]:
            ax.update(nd.get("axioms") or [])
        return sorted(ax)
    except Exception:
        pass
    try:  # fresh clone without holes-graph.json: the axioms the comparator checks (PALOMAR_PREFLIGHT.md)
        return sorted(json.loads((ROOT / "comparator.json").read_text())["permitted_axioms"])
    except Exception:
        return []


def abstract_tex(files) -> str:
    return (
        r"This is a Lean~4 formalization of the September 24, 2026 OpenAI preprint "
        r"\cite{OpenAI2026Eventual} proving Shelah's eventual categoricity conjecture for abstract "
        r"elementary classes in ZFC alone. Given any abstract elementary class with a finitary vocabulary "
        r"and L\"owenheim--Skolem--Tarski number at most an infinite cardinal $\lambda$, the main "
        r"theorem (Theorem~1.2) establishes a uniform eventual categoricity threshold $\mu(\lambda) \ge \lambda$ "
        r"such that categoricity in any single cardinal at or above $\mu(\lambda)$ implies categoricity "
        r"in every cardinal at or above $\mu(\lambda)$; the equivalent qualitative form (Theorem~1.3) shows "
        r"that categoricity in unboundedly many cardinals implies eventual categoricity. All numbered "
        r"definitions, lemmas, propositions, claims, and theorems in the proof are mechanically verified "
        r"in Lean~4 on top of Mathlib using only the three standard axioms of propositional extensionality, "
        r"classical choice, and quotient soundness, with no remaining gaps." "\n\n"
        r"In this third-pass branch, the formalization and this accompanying English writeup are aligned "
        r"with the standard vocabulary and conventions of the abstract elementary classes literature---following "
        r"Shelah, Baldwin, Grossberg, Grossberg--VanDieren, Boney, and Vasey---while keeping the mathematical "
        r"content of both main theorems unchanged. Exact mathematical counterparts are renamed to conventional "
        r"terms such as vocabulary, L\"owenheim--Skolem--Tarski number, eventual categoricity, "
        r"Ehrenfeucht--Mostowski blueprints, Galois type representatives, minimal Galois type packages, "
        r"and stabilized type diagrams (disambiguated from Galois stability). Every departure from the "
        r"source preprint's wording, notation, or identifier conventions is tracked in a dedicated deviations "
        r"ledger and glossary (Appendix~\ref{sec:glossary}), which also explicitly flags constructs where "
        r"a standard literature notion---such as Shelah's Presentation Theorem, good $\lambda$-frames, "
        r"tameness, limit models, or excellence---is close to but not identical with the preprint's construct, "
        r"retaining the preprint's own notion wherever exact identity fails." "\n\n"
        r"The separate statement-audit appendix (Appendix~\ref{sec:audit}), which records small-model "
        r"counterexamples to over-general preliminary formalizations and documents refinements made during "
        r"verification, is preserved and restated in the aligned vocabulary. OpenAI and the authors of the "
        r"preprint did not participate in, review, or endorse this formalization."
    )


def glossary_and_deviations_tex() -> str:
    return (
        r"\clearpage\section{Glossary and deviations from the preprint's terminology}\label{sec:glossary}" "\n"
        r"This appendix summarizes the terminology alignment carried out on the \texttt{grossberg-language} "
        r"branch and reproduces the deviations ledger recorded in \texttt{DEVIATIONS.md}. The goal is to "
        r"present the formalization in the standard vocabulary of the abstract elementary classes (AEC) "
        r"literature---Shelah, Baldwin, Grossberg, Grossberg--VanDieren, Boney, and Vasey---without forcing "
        r"any false mathematical identification. Every change in the Lean library is a pure renaming "
        r"(definitional identity); both main theorems remain verified by Lean's kernel, \texttt{nanoda}, "
        r"and \texttt{con-ron} using only \texttt{propext}, \texttt{Classical.choice}, and \texttt{Quot.sound}." "\n\n"
        r"\subsection{Adopted standard AEC terminology (exact mathematical identity)}\label{sub:glossary-exact}" "\n"
        r"Each item below aligns an ad hoc name from the source preprint or earlier formalization with its "
        r"exact counterpart in the AEC literature (19 declaration renames and 10 file renames across 372 Lean files):" "\n"
        r"\begin{itemize}\small" "\n"
        r"\item \textbf{Vocabulary $\tau(\mathbf{K})$} (\S 1.1; preprint: language $\tau$; Lean: \texttt{Tau} $\to$ \texttt{Vocabulary}, \texttt{Language.lean} $\to$ \texttt{Vocabulary.lean}). Standard in Shelah, Grossberg, and Baldwin to distinguish a finitary signature from an infinitary language $L_{\infty,\omega}(\tau)$." "\n"
        r"\item \textbf{L\"owenheim--Skolem--Tarski (LST) bound and number $\mathrm{LS}(\mathbf{K})$} (\S 1.1; Lean: \texttt{isLSBound} $\to$ \texttt{HasLSTBound}, \texttt{ls} $\to$ \texttt{lsNumber}, \texttt{isLSBound\_ls} $\to$ \texttt{hasLSTBound\_lsNumber}). Standard in Grossberg, Baldwin, and Vasey." "\n"
        r"\item \textbf{Has arbitrarily large models} (\S 1.1, \S 2.2; Lean: \texttt{ArbitrarilyLarge} $\to$ \texttt{HasArbitrarilyLargeModels}). Standard AEC phrasing (Grossberg, Baldwin)." "\n"
        r"\item \textbf{Eventually categorical} (\S 1.1, Thm.~1.3; preprint: categorical on a tail of the cardinals; Lean: \texttt{CategoricalOnTail} $\to$ \texttt{EventuallyCategorical}). Standard in Shelah, Grossberg, Baldwin, and Vasey." "\n"
        r"\item \textbf{Categorical in unboundedly many cardinals} (\S 1.1, Thm.~1.3; Lean: \texttt{CategoricalUnbounded} $\to$ \texttt{CategoricalInUnboundedlyMany}). Standard in Shelah and Grossberg." "\n"
        r"\item \textbf{Uniform eventual categoricity threshold} (\S 1.1, Thm.~1.2; preprint: uniform threshold; Lean: \texttt{IsUniformThreshold} $\to$ \texttt{IsEventualCategoricityThreshold}; main theorems \texttt{theorem\_1\_2} $\to$ \texttt{shelah\_eventual\_categoricity\_uniform} and \texttt{theorem\_1\_3} $\to$ \texttt{eventually\_categorical\_of\_unbounded}). Matches Shelah's Eventual Categoricity Conjecture (Grossberg Conjecture 1.1)." "\n"
        r"\item \textbf{Ehrenfeucht--Mostowski (EM) blueprint and EM term} (\S 2.2, Thm.~2.6; preprint: order presentation and support term; Lean: \texttt{OrderPresentation} $\to$ \texttt{EMBlueprint}, \texttt{SupportTerm} $\to$ \texttt{EMTerm}). Exact match with EM blueprints $\Phi \in \Upsilon[\mathbf{K}]$ in Shelah (Sh~88, Sh~394), Grossberg, and Baldwin (Ch.~6)." "\n"
        r"\item \textbf{Bounded categoricity spectrum} (\S 2; Lean: \texttt{SpectrumBounded} $\to$ \texttt{HasBoundedCategoricitySpectrum}). Standard AEC terminology." "\n"
        r"\item \textbf{Same automorphism orbit} (\S 3.3; Lean: \texttt{SameAutOrbit} $\to$ \texttt{SameAutomorphismOrbit}). Matches orbital equivalence under $\mathrm{Aut}(M)$ in Grossberg." "\n"
        r"\item \textbf{Stabilized type-diagram system} (\S 4.1, Prop.~4.2; preprint: stable diagram; Lean: \texttt{StableDiagram} $\to$ \texttt{StabilizedTypeDiagram}). Disambiguates level-invariant canonical diagrams from Galois $\lambda$-stability ($|gS(M)| \le \lambda$) in Shelah, Grossberg--VanDieren, Baldwin, and Vasey." "\n"
        r"\item \textbf{Galois (orbital) type representative} (\S 6.1; preprint: actual type / tuple over a base; Lean: \texttt{TupleOver} $\to$ \texttt{GaloisTypeRep}, alongside \texttt{SameGaloisType}). Matches orbital Galois types $\mathrm{ga\text{-}tp}(a/M; N)$ in Grossberg--VanDieren (2006) and Baldwin (Ch.~8), generalized to working-scheme objects." "\n"
        r"\item \textbf{$\le_{\mathbf{K}}$-increasing chain at level $\mu$} (\S 6; preprint: same-level chain; Lean: \texttt{SameLevelChain} $\to$ \texttt{LevelKChain}). Standard chain in $\mathbf{K}_\mu$ (Grossberg, Baldwin)." "\n"
        r"\item \textbf{Nonalgebraic singleton Galois type and minimal Galois type package} (\S 10.1, Prop.~10.2, Def.~10.3; Lean: \texttt{LamType} $\to$ \texttt{SingletonGaloisType}, \texttt{MinimalData} $\to$ \texttt{MinimalTypeData}). Matches nonalgebraic singleton Galois types in $gS^{\mathrm{na}}(A)$ ($A \in \mathbf{K}_{\lambda_0}$) and minimal types in Shelah (Sh~394), Baldwin (Ch.~15), and Zilber." "\n"
        r"\end{itemize}" "\n"
        r"Seven further core notions already matched standard AEC conventions and are documented as such: "
        r"\texttt{AbstractElementaryClass} ($\mathbf{K} = (K, \le_{\mathbf{K}})$), \texttt{Strong} "
        r"($\mathbf{K}$-embeddings), \texttt{coherence} (Coherence axiom), \texttt{chain\_union} and "
        r"\texttt{chain\_upper} (Tarski--Vaught chain axioms), \texttt{Categorical} ($\kappa$-categoricity), "
        r"\texttt{SameGaloisType} (Galois type equality), and \texttt{FiniteIndependent} (pregeometry independence)." "\n\n"
        r"\subsection{Close-but-distinct notions where the preprint's notion is retained}\label{sub:glossary-distinct}" "\n"
        r"Where a well-known AEC concept is strategically analogous but mathematically distinct from the "
        r"preprint's construct, we retain the preprint's definition and name to avoid false identifications:" "\n"
        r"\begin{itemize}\small" "\n"
        r"\item \textbf{Set codes (\S 2, \texttt{SmallCode})} vs.\ \emph{Shelah's Presentation Theorem} ($PC(T_1, \Gamma)$): Proposition~2.3 directly codes isomorphism types of $\mathbf{K}_{\le \lambda}$ as subsets of $\lambda$ without passing to a Skolemized first-order theory omitting types." "\n"
        r"\item \textbf{Working schemes (\S 5, \texttt{WorkingScheme})} vs.\ \emph{Shelah's good $\lambda$-frames} (Sh~600, Vasey) or $\mu$-AECs: a working scheme has no primitive nonforking relation, spans a proper class of eligible cardinals, and acts on finite diagrams of models." "\n"
        r"\item \textbf{Level-restricted amalgamation (\S 6.1, Prop.~6.3)} vs.\ global \emph{AP, JEP, and NMM}: amalgamation and placement are proved at sufficiently closed eligible levels rather than assumed globally on $\mathbf{K}$." "\n"
        r"\item \textbf{Approximation sequences (\S 6.2, \texttt{ApproximationSequence})} vs.\ \emph{Morley sequences, $\mu$-splitting chains, and nonforking extensions}: defined via padded order presentations and diagram approximations rather than $\mu$-splitting." "\n"
        r"\item \textbf{Type recovery and forgetting components (\S 9.1)} vs.\ \emph{tameness and type-shortness} (Grossberg--VanDieren, Boney): acts on finite diagram projections in a working scheme rather than small submodels $N \le_{\mathbf{K}} M$." "\n"
        r"\item \textbf{Relative isolation and primeness (\S 7)} vs.\ \emph{Shelah's $\mathbf{F}^a$-primeness and $(\lambda, \alpha)$-limit models}: defined via product-tied witnessing chains rather than universal extensions." "\n"
        r"\item \textbf{Orbit namings (\S 3.3, \texttt{OrbitNaming})} vs.\ \emph{Galois $\lambda$-stability}: bounds automorphism orbits of $\theta$-tuples in categorical cardinals via cut-occupancy orbit records in EM models." "\n"
        r"\item \textbf{Geometric systems (\S 11, \texttt{GeometricSystem})} vs.\ \emph{Shelah's good $\lambda$-systems, $n$-amalgamation, and excellence}: indexed by subsets of $\mathrm{Fin}\,n$ with piece partitions and pregeometry independence from \texttt{MinimalTypeData}." "\n"
        r"\item \textbf{Prescribed boundary isomorphisms (\S 12) and cardinal assignments (\S 14)} vs.\ \emph{uniqueness of $n$-amalgams}: tailored to lifting boundary isomorphisms on geometric systems and transferring categoricity upward." "\n"
        r"\end{itemize}" "\n\n"
        r"\subsection{Preprint-specific constructs with no standard AEC counterpart}\label{sub:glossary-preprint}" "\n"
        r"Eight families of combinatorial constructs are specific to the September 2026 preprint's proof route "
        r"and have no standard counterpart in the AEC literature; their descriptive names are preserved: "
        r"(1) cut-occupancy and orbit-record machinery (\S 3: \texttt{OrbitRecord}, \texttt{Profile}, \texttt{SoftCarrier}); "
        r"(2) block-interchange and compact placement (\S 4: \texttt{BlockRegions}, \texttt{Interchange}, \texttt{Layout}); "
        r"(3) padded orders and term templates (\S 5: \texttt{IsPadded}, \texttt{OrderPattern}, \texttt{TermTemplate}); "
        r"(4) approximate retractions and copy interchange (\S 6: \texttt{ApproximateRetraction}, \texttt{CopyInterchange}, \texttt{StripTower}); "
        r"(5) marked-pair schemes and stationary prescriptions (\S 8: \texttt{MarkedPairScheme}, \texttt{StationaryPrescription}); "
        r"(6) cube schemes and iterated increments (\S 9: \texttt{CubeScheme}, \texttt{IteratedIncrement}, \texttt{SchemeProjection}); "
        r"(7) named majority and named chains (\S 10: \texttt{NamedMajority.Frame}, \texttt{PointedModel}); and "
        r"(8) tiled orders, GL pre-schemes, and branch trees (\S\S 11--12, 14: \texttt{TiledOrders}, \texttt{GLPreScheme}, \texttt{StrictTree}, \texttt{LiftCube}). "
        r"The complete per-declaration ledger is maintained in \texttt{DEVIATIONS.md} in the repository root "
        r"(and in \texttt{anc/DEVIATIONS.md} inside the Hexagon submission archive)." "\n"
    )


def licence_notice() -> str:
    tree = f"https://github.com/openai/math/tree/{OPENAI_COMMIT}/{OPENAI_PREPRINT_DIR}"
    lic = f"https://github.com/openai/math/blob/{OPENAI_COMMIT}/LICENSE"
    return (
        r"\begin{center}\begin{minipage}{0.92\textwidth}\small" "\n"
        r"\textbf{Copyright and licence.} The passages quoted in the green boxes, and the preprint abstract quoted "
        r"below, come from the \href{" + tree + r"}{\LaTeX{} source of the preprint} in the \texttt{openai/math} "
        r"repository at commit \texttt{" + OPENAI_COMMIT + r"}, and remain under the "
        r"\href{https://www.apache.org/licenses/LICENSE-2.0}{Apache License, Version~2.0} "
        r"(\url{https://www.apache.org/licenses/LICENSE-2.0}; the \href{" + lic + r"}{licence file at that commit}). "
        r"That repository has no NOTICE file and no copyright notice beyond the licence. The passages are verbatim, "
        r"except that the text is divided into pieces and cross-references are resolved to their printed numbers. "
        r"The copyright line \textquotedblleft\textcopyright\ 2026 Lars Warren Ericson\textquotedblright{} and the "
        r"CC~BY~4.0 licence of this record apply only to the author's own text (introduction, mathematical-English "
        r"expositions of the Lean modules, notes, headings) and the blueprint diagrams, not to the quoted passages." "\n"
        r"\end{minipage}\end{center}" "\n"
    )


def front_matter(files) -> str:
    return (
        "\\maketitle\n\n\\begin{center}\n  \\small\n  \\textbf{ORCID:} 0000-0001-8299-9361 \\\\\n"
        "  \\textbf{Palomar Registration:} TBD \\\\\n  Version 1 of the formalization was registered as PALOMAR-2026-12-19-000069.\n\\end{center}\n\n" + licence_notice() + "\n"
        "\\begin{abstract}\n" + abstract_tex(files) + "\n\\end{abstract}\n\n"
        "\\clearpage\n\\tableofcontents\n\\clearpage\n\\listoffigures\n\\clearpage\n"
    )


def introduction(files, root_lf, numbers, overview) -> str:
    nf, nd, nl, anf, andecl, anl = counts(files)
    items = collect_divergences(numbers)
    audits = audit_items()
    DIVERGENCE_COUNT[0] = len(items) + len(audits) + len(GUIDE) + len(ENGLISH_REPAIRS) + 1
    out = []
    out.append("\\section*{Introduction to the formalization}\\addcontentsline{toc}{section}{Introduction to the formalization}\n")
    out.append(
        r"This writeup accompanies a Lean~4 \cite{AecRepo} formalization of the OpenAI preprint "
        r"\emph{Eventual categoricity for abstract elementary classes} \cite{OpenAI2026Eventual}. The preprint proves "
        r"Shelah's eventual categoricity conjecture in ZFC: for every infinite cardinal $\lambda$ there is a cardinal "
        r"$\mu(\lambda)\ge\lambda$ such that an abstract elementary class $K$ with $\mathrm{LS}(K)\le\lambda$ that is "
        r"categorical in one cardinal $\kappa\ge\mu(\lambda)$ is categorical in every cardinal $\kappa'\ge\mu(\lambda)$." "\n\n"
        r"The formalization is complete: every statement of the paper on the route to Theorems~1.2 and~1.3 is "
        r"verified by Lean code, with no \texttt{sorry} and only Lean's standard axioms. The simplified \texttt{AEC} "
        r"library comprises 497 files, 206,819 lines, and 7,010 declarations, while the dead-ends appendix lives in a "
        r"separate \texttt{AECAudit} library target of 17 files, 3,097 lines, and 207 declarations that is built in CI "
        r"and never imported by \texttt{AEC}. The notes below record every place where the Lean development "
        r"interprets, specializes, or refines a step relative to the preprint; none of them is smoothed over." "\n\n"
        r"\subsection*{Simplification of the formalization}\addcontentsline{toc}{subsection}{Simplification of the formalization}" "\n"
        r"Following the initial complete formalization (1,389 files, 233,431 lines, 8,144 declarations, tagged "
        r"\texttt{hexagon-v1}), the library underwent a four-stage simplification while preserving the exact "
        r"statements and standard-axiom dependence of Theorems~1.2 and~1.3. "
        r"In Stage~0, the statement audits and counterexamples were separated into their own Lake library target "
        r"\texttt{AECAudit}. "
        r"In Stage~1, exact Lean~4 kernel reachability from Theorems~1.2 and~1.3 was used to prune 145 unreachable "
        r"modules (including the unused Section~13 stubs), dead top-level declarations, and all 109 "
        r"\texttt{True := trivial} placeholders, while keeping \texttt{AECAudit} self-contained. "
        r"In Stage~2, 807 single-lemma \texttt{infra\_*} files were consolidated into 78 cycle-free per-result "
        r"modules, 164 single-caller helper theorems were inlined as local \texttt{have} steps inside their parent "
        r"proofs, and duplicated helper definitions and lemmas were removed. "
        r"In Stage~3, identical-field structure pairs (\texttt{NaturalPresentation}/\texttt{NaturalPresentationT}, "
        r"\texttt{CLayout}/\texttt{RLayout} via \texttt{ColoredLayoutBase} and \texttt{extends}, "
        r"\texttt{SameLevelChain}, and \texttt{TiedListPreChain}/\texttt{TiedListWitnessingChain} via "
        r"\texttt{extends}) and core Section~6--7 \texttt{WorkingScheme} predicates (\texttt{IsTiedFree}, "
        r"\texttt{IsTiedFreeMixed}, \texttt{IsProductTied}, \texttt{IsFiniteProductTied}, "
        r"\texttt{ProductIndependentTied}) were unified across single-model and general-scheme developments. "
        r"In honesty of scope, Stage~3 primarily unified structures and predicates ($-11$ declarations): "
        r"Theorems~6.12, 7.5, 7.8, 7.9, and~7.13 were not all reproved once over the general scheme, and "
        r"\texttt{lemma\_7\_12\_existence} retains its single-model form at the fixed cardinal $D.\lambda_0$ "
        r"(with $|L.\delta| \le D.\lambda_0$, used by \texttt{lamClosed\_712} in Section~10) because of that "
        r"quantifier difference relative to the existential-tail general-scheme \texttt{infra\_713s\_witness} "
        r"(which requires $|L| < \mu$)." "\n")
    out.append("\\subsection*{Reference text and method}\\addcontentsline{toc}{subsection}{Reference text and method}\n")
    out.append(
        r"The reference text is the author's original \LaTeX{} source of the preprint, from the \texttt{openai/math} "
        r"repository at commit \texttt{1581d4cb}, vendored in \texttt{source/\allowbreak openai-tex/} together with its "
        r"provenance record; the compiled PDF is at \url{" + PDF_URL + r"}. The formalization started from that source: "
        r"earlier convenience copies of the text obtained by OCR were checked against it, and wherever they disagreed "
        r"the author's source governs." "\n\n"
        r"The body of the writeup follows the paper section by section and subsection by subsection. The author's "
        r"text is chopped into small pieces (a paragraph, an enumerated clause, or a few sentences of a proof). Each "
        r"piece is reproduced verbatim in a green box whose header gives the source file and its line numbers; only "
        r"cross-references are resolved to their printed numbers and citations to the paper's own labels. A piece "
        r"that is verified by Lean code is followed by one subsection per Lean file attached to it. Every Lean file "
        r"of the development has its own subsection, titled in mathematical English. It consists of an "
        r"mathematical-English exposition of the module's definitions and theorems: for every declaration in "
        r"the kernel closure of Theorems~1.2 and~1.3 (and every declaration of \texttt{AECAudit} in "
        r"Appendix~A), it gives both an English statement and an English explanation of the proof summarizing "
        r"the key steps and earlier results used, with every declaration hyperlinked to its exact file and line "
        r"on GitHub at pinned commit \texttt{" + GIT_REF[:8] + r"}. The Lean source is not reprinted here." + "\n\n" + (
            r"Each section opens with a blueprint drawn from the Lean import graph: the nodes are the "
            r"titles of the subsections, and an arrow from $A$ to $B$ means that a module of $A$ imports a module of $B$." "\n"
            if HEXAGON else
            r"Each section and subsection opens with a blueprint drawn from the Lean import graph: the nodes are the "
            r"titles of the subsections, and an arrow from $A$ to $B$ means that a module of $A$ imports a module of $B$." "\n"))
    out.append("\\subsection*{Dependencies}\\addcontentsline{toc}{subsection}{Dependencies}\n")
    out.append(
        r"The development is built with Lean \texttt{v4.36.0-rc2} and Mathlib at the tag \texttt{v4.36.0-rc2}; it has "
        r"no other Lean library dependency. Two non-Lean assets are vendored with explicit provenance: "
        r"(1)~the preprint's \LaTeX{} source in \texttt{source/\allowbreak openai-tex/}, from "
        r"\texttt{openai/math} at commit \texttt{1581d4cbdd69a0faf34b2089614fe2a814316a6a} (Apache-2.0); and "
        r"(2)~the Lean listings style \texttt{scripts/\allowbreak writeup\_lstlean.tex}, vendored unmodified "
        r"from \texttt{leanprover/lean4} at commit \texttt{b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a} "
        r"(Jeremy Avigad, Apache-2.0). Every background result of the paper's bibliography that "
        r"a Lean proof uses (for instance the Erd\H{o}s--Rado partition argument and the Ehrenfeucht--Mostowski "
        r"construction behind Lemma~8.3) is proved in the repository or taken from Mathlib; the axiom check shows that "
        r"nothing else is assumed. Citations inside the green boxes keep the paper's own bibliography labels." "\n")
    out.append("\\subsection*{Workarounds and divergences from the text}\\addcontentsline{toc}{subsection}{Workarounds and divergences from the text}\n")
    out.append(
        r"The items below are every workaround or divergence recorded during the formalization. The first group "
        r"is the summary that the project maintained for readers. The second lists formal statements that were "
        r"first written over-generally, refuted in Lean and revised. The third is the revision of the copies "
        r"of the text. The fourth group gives the refinements of the English proof. The last group lists, by result, every entry of the working notes labelled "
        r"\emph{refinement of the English proof}, \emph{restructuring of the Lean decomposition}, \emph{interpretation} or "
        r"\emph{revision}. A restructuring of the Lean decomposition changes how a Lean proof was split into lemmas, "
        r"not the mathematics of the paper. The descriptions are condensed mechanically from the notes." "\n")
    out.append("\\paragraph{Summary of the principal divergences.}\n\\begin{itemize}\\small")
    for ref, kind, txt in GUIDE:
        out.append(f"\\item \\textbf{{{ref}}} ({kind}). {txt}")
    out.append("\\end{itemize}\n")
    out.append("\\paragraph{Refinements of the English proof.}\n\\begin{itemize}\\small")
    for ref, txt in ENGLISH_REPAIRS:
        out.append(f"\\item \\textbf{{{ref}}}. {txt}")
    out.append("\\end{itemize}\n")
    out.append("\\paragraph{Statements first formalized over-generally and refuted in Lean.}\n\\begin{itemize}\\small")
    for name, txt in audits:
        out.append("\\item " + esc_tt(name) + ": " + md_inline(txt))
    out.append("\\end{itemize}\n")
    out.append("\\paragraph{Revisions of the copies of the text.}\n\\begin{itemize}\\small")
    out.append(r"\item \textbf{General} (Revision). In the OCR copies of the text used early in the project, displayed "
               r"formulas had been interleaved with the surrounding prose (for example in the limit passage of "
               r"Theorem~14.3). They were replaced by the author's text; this writeup quotes the author's source directly.")
    out.append("\\end{itemize}\n")
    by_label = collections.defaultdict(list)
    for it in items:
        by_label[it["label"]].append(it)
    for lab in LABELS:
        lst = sorted(by_label.get(lab, []), key=sort_key)
        if not lst:
            continue
        out.append("\\paragraph{" + LABEL_TEXT[lab] + f" ({len(lst)} entries).}}\n\\begin{{itemize}}\\small")
        for it in lst:
            desc_clean = re.sub(r"\bREPAIR OF STUB DECOMPOSITION\b", "RESTRUCTURING OF STUB DECOMPOSITION", it["desc"])
            desc_clean = re.sub(r"\brepair of the English proof\b", "refinement of the English proof", desc_clean, flags=re.I)
            desc_clean = desc_clean.replace("(not a , not a )", "(not a refinement of the English proof, not a restructuring of the Lean decomposition)")
            desc_clean = desc_clean.replace("the corrected text", "the revised text")
            desc_clean = re.sub(r"\brepair\b", "refinement", desc_clean, flags=re.I)
            out.append("\\item \\textbf{" + esc_text(it["ref"]) + "}. " + md_inline(desc_clean))
        out.append("\\end{itemize}\n")
    out.append("\\subsection*{Acknowledgements}\\addcontentsline{toc}{subsection}{Acknowledgements}\n")
    out.append(
        r"This formalization was directed throughout by its author, Lars Warren Ericson, who is its "
        r"primary agent. It is not a fully automated formalization: over several months he used several "
        r"platforms in an ad hoc way, moving among them to direct the proof, as recorded in the Palomar "
        r"registration metadata (\texttt{formalization.yaml}). The platforms and the models used through "
        r"them were:" "\n"
        r"\begin{itemize}\small" "\n"
        r"\item \textbf{Grok Bot} \cite{GrokBot26}, an autonomous assistant directed in chat, which chose "
        r"its underlying models automatically from Cursor's pool of frontier models (\texttt{grok-bot-default})." "\n"
        r"\item \textbf{The Cursor editor}, mostly in Auto mode, which routes each request to a model from "
        r"Cursor's pool. Models used include Grok~4.7 \cite{Grk47} (\texttt{grok-4.7-xhigh-fast}), Composer~2.5 "
        r"\cite{Cmp25} (\texttt{composer-2.5} and \texttt{composer-2.5-fast}), GPT-6.2 Astra "
        r"(\texttt{gpt-6.2-astra-high}), and Google Gemini~4 Argon \cite{G4Argon26}, Gemini~4 Carbon "
        r"\cite{G4Carbon26} and Gemini~4 Neon \cite{G4Neon26}." "\n"
        r"\item \textbf{GitHub Copilot} \cite{CopilotFusion26} in VS Code, through Copilot Fusion (Standard and "
        r"Max) and by direct model choice. Models used include Claude Fable~5.2, Claude Opus~5.5, Claude "
        r"Sonnet~5.5, GPT-6 Astra, GPT-6.2 Astra, GPT-6.3 Astra, GPT-6 Luna \cite{GPT6Luna26}, GPT-6.1 Terra, "
        r"GPT-6 Sol, GPT-6.2 Sol and MAI Code 2 Flash." "\n"
        r"\item \textbf{Google AI Studio}, using Google Gemini~4 Neon, Gemini~4 Hydrogen, Gemini~4 Carbon and "
        r"Gemini~3.8 Flash." "\n"
        r"\end{itemize}" "\n"
        r"No single model was the primary agent. Authorship follows the COPE position statement on AI tools "
        r"\cite{COPE24}: the AI systems are tools and are not authors. The author takes full responsibility "
        r"for the mathematical content and every formal claim." "\n")
    out.append("\\subsection*{Structure of the development}\\addcontentsline{toc}{subsection}{Structure of the development}\n")
    out.append(figure_tex(overview))
    out.append(r"The root module below imports every module of the development; the sections that follow take "
               r"the paper in order." "\n")
    url = f"{REPO_URL}/blob/{GIT_REF}/{root_lf.rel}"
    out.append("\\subsubsection*{" + tex_title(root_lf.title) + "}\\addcontentsline{toc}{subsubsection}{" +
               tex_title(root_lf.title) + "}\n")
    out.append(translation(root_lf) + "\n")
    if HEXAGON:
        out.append("\\medskip\\noindent\\textbf{\\href{" + url + "}{" + esc_text(root_lf.rel) + "}}\\par\\smallskip\n")
    else:
        out.append("\\medskip\\noindent\\textbf{\\href{" + url + "}{" + esc_text(root_lf.rel) + "}}\\\\*\\nopagebreak\n")
    out.append(listing(root_lf))
    return "\n".join(out)


if __name__ == "__main__":
    sys.exit(main())
