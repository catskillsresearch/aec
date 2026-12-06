#!/usr/bin/env python3
"""Split each open board tip into its own Lean module.

Architecture (avoids import cycles with sibling defs):
  ParentSupport.lean  — original parent minus tip theorems (keeps defs/setup/assemble/paper)
  infra_*.lean        — tip only; imports ParentSupport
  Parent.lean         — thin re-export: imports Support + all tip modules

Wait — assemble lives in Support and calls tips → Support would need tips → cycle.

Correct architecture:
  ParentSupport.lean  — defs + setup stubs + proved helpers (no tips, no assemble, no paper goals)
  infra_*.lean        — tip; imports Support
  Parent.lean         — imports Support + tips; contains assemble + paper theorems

Heuristic for "assemble/paper" vs "support":
  - Tip decls (open board ids) → tip files
  - Decl named *_assemble, or paper-ish names matching lemma_/theorem_/proposition_/
    corollary_/claim_ followed by section numbers, OR that reference a tip in body → Parent
  - Everything else that appears before/around → Support

Simpler heuristic used here:
  Split parent into contiguous segments by tip removal:
  - Support = full original with tip decls deleted, AND with assemble+paper blocks moved out
  - We identify assemble as `theorem infra_*_assemble` and paper as the next theorem after
    each assemble that is NOT infra_*.

Actually the most reliable approach used below:
  1. Support = original parent with ONLY the tip theorem decls removed (keep assemble/paper).
  2. Tip files import Support — but then Parent can't be Support if it needs to import tips
     for assemble to resolve... Unless assemble stays in a third file.

Final layout:
  `FooSupport.lean` = original Foo with tip theorems removed (assemble stays, still calls tips)
  NO — assemble in Support references tips not in scope.

  `FooSupport.lean` = original with tips AND assemble AND paper-goal theorems removed
  `infra_tip.lean`  = tip, imports FooSupport
  `Foo.lean`        = imports FooSupport + tips; contains assemble + paper only

Identification of paper+assemble blocks to keep in Foo.lean:
  For each tip id `infra_X_remaining` or general tip, find:
    - theorem infra_X_assemble (if any)
    - the following paper theorem (lemma_/theorem_/proposition_/corollary_/claim_) if present
  For tips without assemble (e.g. infra_82_exists_general): only the tip moves out;
    assemble stays in Foo and must live in Foo.lean (not Support).

So FooSupport = everything except tips and except decls that reference tip names.
Foo.lean = tips' assemble wrappers + paper + anything that calls a tip.

Automated: 
  Support = original minus tip spans minus any theorem whose body text contains a tip id
           as a whole-word identifier.
  Foo.lean = those removed non-tip theorems (assemble/paper) + imports support + tips
"""
from __future__ import annotations

import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BOARD = ROOT / "holes-graph.json"


def module_name(path: Path) -> str:
    return ".".join(path.relative_to(ROOT).with_suffix("").parts)


def extract_public_imports(text: str) -> list[str]:
    return re.findall(r"(?m)^public import (\S+)", text)


def parent_open_line(text: str) -> str:
    m = re.search(r"(?m)^open .+$", text)
    return ("\n" + m.group(0) + "\n") if m else "\n"


def find_decl_span(text: str, name: str) -> tuple[int, int] | None:
    m = re.search(rf"(?m)^(theorem|def|lemma)\s+{re.escape(name)}\b", text)
    if not m:
        return None
    decl_start = m.start()
    before = text[:decl_start]
    start = decl_start
    stripped = before.rstrip()
    if stripped.endswith("-/"):
        idx = stripped.rfind("/-")
        if idx >= 0 and before[len(stripped) :].strip() == "":
            start = idx
    rest = text[m.end() :]
    # Stop before next top-level decl OR next doc-comment (belongs to next decl).
    m2 = re.search(
        r"(?m)^(?:/--|theorem|def|lemma|structure|inductive|class|instance|abbrev|opaque|"
        r"end\b|namespace\b|section\b|public import |import |module\b|/-!)",
        rest,
    )
    end = m.end() + m2.start() if m2 else len(text)
    body = text[start:end].rstrip() + "\n"
    return start, start + len(body)


def find_all_top_decls(text: str) -> list[tuple[str, str, int, int]]:
    """List (kind, name, start, end) for top-level theorem/def/lemma including docs."""
    out = []
    for m in re.finditer(r"(?m)^(theorem|def|lemma)\s+(\S+)\b", text):
        kind, name = m.group(1), m.group(2)
        # strip signature junk from name (e.g. foo.{u} unlikely)
        name = re.match(r"[A-Za-z0-9_'.]+", name).group(0)
        sp = find_decl_span(text, name)
        if sp:
            out.append((kind, name, sp[0], sp[1]))
    return out


TIP_HEADER = """module

{imports}

/-!
# Hole tip `{tip_id}`

Single open tip: this module ends with the hole theorem.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false
{open_line}
"""

FOOTER = """
end
end AEC
"""


def strip_module_wrapper_body(text: str) -> str:
    """Extract content inside namespace AEC ... end (decls only), best-effort."""
    # Drop module header through open line; keep from first /-- or theorem after open.
    m = re.search(
        r"(?ms)^(?:open .+\n)?\n*((?:/--|/-!|theorem|def|lemma|structure).*)\nend\nend AEC\s*$",
        text,
    )
    if m:
        return m.group(1).rstrip() + "\n"
    # Fallback: between namespace section and final ends
    m2 = re.search(r"(?ms)set_option linter\.unusedVariables false\n(?:open .+\n)?\n(.*)\nend\nend AEC\s*$", text)
    if m2:
        return m2.group(1).rstrip() + "\n"
    return text


SUPPORT_HEADER = """module

{imports}

/-!
# Support module for hole tips (defs / setup / helpers)

Tip theorems live in `infra_*.lean` modules that import this file.
Assemble and paper goals live in the parent Results/Steps module.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false
{open_line}
"""


def tip_path(tip_id: str, section: int | None, old_file: str) -> Path:
    if section is not None:
        sec_dir = ROOT / "AEC" / f"Section{section}"
    else:
        sec_dir = (ROOT / old_file).parent
    return sec_dir / f"{tip_id}.lean"


def support_path(old_file: str) -> Path:
    p = Path(old_file)
    return p.with_name(p.stem + "Support.lean")


def strip_lean_comments(text: str) -> str:
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    text = re.sub(r"--[^\n]*", "", text)
    return text


def uses_name(decl_text: str, names: set[str]) -> bool:
    code = strip_lean_comments(decl_text)
    for nid in names:
        if re.search(rf"(?<![A-Za-z0-9_]){re.escape(nid)}(?![A-Za-z0-9_])", code):
            return True
    return False


def is_paper_name(name: str) -> bool:
    return bool(
        re.match(
            r"^(lemma|theorem|proposition|corollary|claim|general_theorem|general_lemma|"
            r"general_proposition)_\d",
            name,
        )
    )


def main() -> None:
    board = json.loads(BOARD.read_text(encoding="utf-8"))
    opens = [n for n in board["nodes"] if n.get("status") == "open"]
    by_file: dict[str, list[dict]] = {}
    for n in opens:
        by_file.setdefault(n["file"], []).append(n)

    for old_rel, tips in sorted(by_file.items()):
        old_path = ROOT / old_rel
        text = old_path.read_text(encoding="utf-8")
        imports = extract_public_imports(text)
        open_line = parent_open_line(text)
        tip_ids = {n["id"] for n in tips}

        # Spans for tips
        tip_spans: list[tuple[dict, int, int, str]] = []
        for n in tips:
            sp = find_decl_span(text, n["id"])
            if not sp:
                raise SystemExit(f"missing {n['id']} in {old_rel}")
            tip_spans.append((n, sp[0], sp[1], text[sp[0] : sp[1]]))

        # Decls that belong in the parent (assemble + paper), not Support.
        all_decls = find_all_top_decls(text)
        tip_name_set = tip_ids
        # Seed: tip-referencing decls, *_assemble, paper-numbered goals.
        keep_names: set[str] = set()
        for kind, name, start, end in all_decls:
            if name in tip_name_set:
                continue
            body = text[start:end]
            if (
                name.endswith("_assemble")
                or is_paper_name(name)
                or uses_name(body, tip_ids)
            ):
                keep_names.add(name)
        # Close under references among non-tip decls (paper → assemble → tip).
        changed = True
        while changed:
            changed = False
            for kind, name, start, end in all_decls:
                if name in tip_name_set or name in keep_names:
                    continue
                body = text[start:end]
                if uses_name(body, keep_names):
                    keep_names.add(name)
                    changed = True

        parent_keep_spans: list[tuple[int, int, str, str]] = []
        for kind, name, start, end in all_decls:
            if name in keep_names:
                parent_keep_spans.append((start, end, name, text[start:end]))

        # Support = original with tip decls and parent_keep decls removed
        remove = [(s, e) for _, s, e, _ in tip_spans] + [(s, e) for s, e, _, _ in parent_keep_spans]
        remove.sort(key=lambda x: x[0], reverse=True)
        support_text = text
        for s, e in remove:
            support_text = support_text[:s] + support_text[e:]
        support_text = re.sub(r"\n{3,}", "\n\n", support_text)

        # Rewrite support as its own module (same imports, new name)
        supp_rel = support_path(old_rel)
        supp_path = ROOT / supp_rel
        # Reuse support_text but it still has `module` + old structure — good enough if we
        # only deleted decls. Module name is path-determined.
        # Ensure no leftover tip imports.
        supp_path.write_text(support_text, encoding="utf-8")
        print(f"  support {supp_rel}")

        # Tip files import support module
        supp_mod = module_name(supp_path)
        for n, _, _, decl in tip_spans:
            tpath = tip_path(n["id"], n.get("section"), old_rel)
            content = (
                TIP_HEADER.format(
                    imports=f"public import {supp_mod}",
                    tip_id=n["id"],
                    open_line=open_line,
                )
                + decl.strip()
                + "\n"
                + FOOTER
            )
            tpath.write_text(content, encoding="utf-8")
            n["file"] = str(tpath.relative_to(ROOT))
            print(f"  tip {n['file']} ({len(decl)} chars)")

        # Parent = imports support + tips + kept assemble/paper decls
        tip_imports = "\n".join(
            f"public import {module_name(tip_path(n['id'], n.get('section'), old_rel))}"
            for n in sorted(tips, key=lambda x: x["id"])
        )
        # Header: import support + tips (not original deep imports — come via support)
        # But assemble may need same opens; import support is enough if public.
        kept_bodies = [b for _, _, _, b in sorted(parent_keep_spans, key=lambda x: x[0])]
        # Also keep module docstring / section banners from original? Minimal: just decls.
        parent_body = "\n".join(b.rstrip() for b in kept_bodies) + ("\n" if kept_bodies else "")
        # Preserve non-decl prose (/-! blocks) that aren't part of removed decls — optional.
        parent_new = f"""module

public import {supp_mod}
{tip_imports}

/-!
# Parent module (assemble + paper goals)

Hole tips are in separate `infra_*.lean` modules. Shared defs/setup live in
`{supp_rel.name}`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false
{open_line}
{parent_body}
end
end AEC
"""
        old_path.write_text(parent_new, encoding="utf-8")
        print(f"  parent {old_rel} ({len(kept_bodies)} assemble/paper decls)")

    BOARD.write_text(json.dumps(board, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
    print("updated board file paths")


if __name__ == "__main__":
    main()
