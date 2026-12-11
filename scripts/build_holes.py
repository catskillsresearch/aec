#!/usr/bin/env python3
# Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
# Released under Apache-2.0 license as described in file LICENSE.
"""Build the proof-hole board for the AEC (eventual categoricity) formalization.

Ported from the WeakPathwiseIto / Ananova–Cont 2026 board (scripts/build_holes.py),
including the transitive-blocked rule: a node is open only when every hard
predecessor is done (followed transitively). Soft edges are drawn but do not
affect status.

The node catalog, labels, files, details, and hard/soft edges come from the
existing AEC board (holes-graph.json). They are not rediscovered from Lean
module imports, because this formalization's prove-first order is the paper's
logical dependency graph (infra tips, fidelity gaps), not the Lean import graph.
Verification state is the node-id list in holes-verified.json (seeded from the
done marks at the time of the port).

Status:
  * done     = listed in holes-verified.json, and every hard predecessor is done;
  * open     = not done, every hard predecessor is done, and a concrete
               start step is recorded in the catalog;
  * blocked  = some hard predecessor is not done;
  * deferred = every hard predecessor is done, but no reviewed start step
               is recorded yet;
  * provisional = the declaration checks and has no sorry of its own, but it
                  is not done: it is waiting on a hard predecessor, or its only
                  non-standard axiom is sorryAx from a lemma it calls.
                  Hidden with the done nodes;
  * idk      = pinned "Blocked (IDK)": English audit stopped (don't-understand);
                not open work. Set node flag `"idk": true` in the catalog.

Outputs: HOLES.md, holes-graph.json, holes-edges.txt, and the JSON embedded
into holes.html.

    python3 scripts/axioms_check.py   # optional, after lake build
    python3 scripts/build_holes.py
    scripts/serve_holes.sh            # http://127.0.0.1:8771/holes.html
"""
from __future__ import annotations

import json
import re
from collections import Counter, defaultdict
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LIB = "AEC"
LEAN_ROOT = ROOT / LIB
OUT_JSON = ROOT / "holes-graph.json"
OUT_HTML = ROOT / "holes.html"
OUT_MD = ROOT / "HOLES.md"
OUT_EDGES = ROOT / "holes-edges.txt"
AXIOMS_JSON = ROOT / "holes-axioms.json"
VERIFIED_JSON = ROOT / "holes-verified.json"
HTML_EMBED_MARKER = "/*HOLES_GRAPH_JSON*/"

SORRY_RE = re.compile(r"(?<![A-Za-z0-9_])sorry(?![A-Za-z0-9_])")
STATUSES = ("open", "blocked", "deferred", "provisional", "done", "idk")
PAPER = ("Eventual categoricity for abstract elementary classes "
         "(Shelah’s eventual categoricity conjecture, formalized in Lean 4)")
TAG = "TRANSITIVE-BLOCKED"
IDK_TAG = "BLOCKED (IDK). "
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def load_verified() -> set[str]:
    if not VERIFIED_JSON.exists():
        raise SystemExit(f"missing {VERIFIED_JSON}; seed it from the previous done set")
    data = json.loads(VERIFIED_JSON.read_text(encoding="utf-8"))
    return set(data.get("verified") or data.get("ids") or [])


def strip_lean_comments(text: str) -> str:
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    text = re.sub(r"--[^\n]*", "", text)
    return text


def repo_sorry_count() -> int:
    total = 0
    if not LEAN_ROOT.exists():
        return 0
    for p in LEAN_ROOT.rglob("*.lean"):
        text = strip_lean_comments(p.read_text(encoding="utf-8", errors="replace"))
        total += len(SORRY_RE.findall(text))
    return total


def kind_of(nid: str) -> str:
    if nid.startswith("infra_"):
        return "infra"
    if nid.startswith("fid_"):
        return "fid"
    if nid.startswith("audit_"):
        return "audit"
    return "goal"


def strip_status_tag(detail: str) -> str:
    if not detail:
        return ""
    detail = re.sub(r"^" + TAG + r" on [^.]+\. ", "", detail)
    if detail.startswith(IDK_TAG):
        detail = detail[len(IDK_TAG):]
    return detail


HIDDEN_STATUSES = {"done", "provisional"}


def hide_done_columns(nodes, edges):
    """Board columns of the Hide Done view, ALAP layout (Lars, Dec 2).

    Show open/blocked nodes; contract hard edges through hidden nodes.
    ASAP depth = longest path from a source (column 1 = no shown predecessor).  Each node is then
    placed exactly one column before its earliest-column dependent (as late as possible); a node
    with no dependent keeps its ASAP column.  Column 1 is the frontier.  Returns {id: column}.
    """
    shown = {n["id"] for n in nodes if n["status"] not in HIDDEN_STATUSES}
    succ = defaultdict(list)
    for e in edges:
        if e.get("kind") == "soft":
            continue
        succ[e["from"]].append(e["to"])
    ssucc = {u: set() for u in shown}
    for u in shown:
        seen, stack = set(), list(succ[u])
        while stack:
            v = stack.pop()
            if v in seen:
                continue
            seen.add(v)
            if v in shown:
                if v != u:
                    ssucc[u].add(v)
            else:
                stack.extend(succ[v])
    spred = {v: set() for v in shown}
    for u, vs in ssucc.items():
        for v in vs:
            spred[v].add(u)
    asap, alap = {}, {}

    def early(v):
        if v not in asap:
            asap[v] = 1
            asap[v] = 1 + max((early(u) for u in spred[v]), default=0)
        return asap[v]

    def late(v):
        if v not in alap:
            alap[v] = min(late(w) for w in ssucc[v]) - 1 if ssucc[v] else early(v)
        return alap[v]

    return {v: max(early(v), late(v)) for v in shown}


def build():
    if not OUT_JSON.exists():
        raise SystemExit(f"missing {OUT_JSON}; the AEC board catalog is required")
    prev = json.loads(OUT_JSON.read_text(encoding="utf-8"))
    raw_nodes = prev["nodes"]
    raw_edges = prev["edges"]
    verified = load_verified()
    axioms: dict[str, list[str]] = {}
    kinds: dict[str, str] = {}
    if AXIOMS_JSON.exists():
        _ax = json.loads(AXIOMS_JSON.read_text(encoding="utf-8"))
        axioms = _ax.get("axioms", {})
        kinds = _ax.get("kinds", {})

    nodes: dict[str, dict] = {}
    for n in raw_nodes:
        i = n["id"]
        node = dict(n)  # preserve label, section, file, detail, path, flags, …
        node["kind"] = kind_of(i)
        node["paperGoal"] = node["kind"] == "goal"
        node["paper"] = node.get("label") or i
        node["sectionTitle"] = (
            f"Section {node['section']}" if node.get("section") not in (None, "") else ""
        )
        node["verified"] = i in verified
        node["sorryCount"] = node.get("sorryCount") or 0
        node["holes"] = node.get("holes") or []
        node.pop("retiredBlocker", None)
        if node.get("status") == "retired":
            node["status"] = "blocked"
        if i in axioms:
            node["axioms"] = axioms[i]
            node["declKind"] = kinds.get(i)
        nodes[i] = node

    hard_preds: dict[str, set[str]] = defaultdict(set)
    soft_edges: list[tuple[str, str]] = []
    hard_edges: list[tuple[str, str]] = []
    for e in raw_edges:
        a, b = e["from"], e["to"]
        kind = e.get("kind") or "hard"
        if kind == "soft":
            soft_edges.append((a, b, e.get("note")))
        else:
            hard_preds[b].add(a)
            hard_edges.append((a, b, e.get("note"), kind))

    status: dict[str, str] = {}
    memo_done: dict[str, bool] = {}

    def is_done(i: str, stack: tuple[str, ...] = ()) -> bool:
        if i in memo_done:
            return memo_done[i]
        if i not in nodes:
            memo_done[i] = False
            return False
        # Axiom-checked nodes with no sorryAx are done once deps are done,
        # even if not (yet) in the VERIFIED list.
        ax = nodes[i].get("axioms")
        # A node whose declaration depends on sorryAx or a non-standard axiom is
        # never done, even if listed in VERIFIED.
        if ax is not None and not set(ax) <= STANDARD_AXIOMS:
            memo_done[i] = False
            return False
        # Axiom-clean *theorems* count as verified without a VERIFIED entry; an
        # axiom-clean def/structure (e.g. a Prop-valued statement) does not.
        axiom_ok = (ax is not None and nodes[i].get("declKind") in ("theorem", "lemma"))
        if i not in verified and not axiom_ok:
            memo_done[i] = False
            return False
        if i in stack:
            memo_done[i] = False
            return False
        ok = all(is_done(p, stack + (i,)) for p in hard_preds[i])
        memo_done[i] = ok
        return ok

    for i, n in nodes.items():
        if is_done(i):
            status[i] = "done"
        else:
            preds_done = all(is_done(p) for p in hard_preds[i])
            status[i] = "open" if preds_done else "blocked"

    # Provisional: the proof checks and has no sorry of its own, but it is not
    # done. That includes a finished proof whose only extra axiom is sorryAx
    # inherited from a lemma it calls. Those stay off the board with the done nodes.
    inherited_axioms = STANDARD_AXIOMS | {"sorryAx"}
    for i, n in nodes.items():
        if status[i] not in ("open", "blocked"):
            continue
        ax = n.get("axioms")
        clean = ax is None or set(ax) <= STANDARD_AXIOMS
        own_sorry = n["sorryCount"] != 0
        checks = ax is not None and n.get("declKind") in ("theorem", "lemma")
        if own_sorry or not checks:
            if status[i] == "blocked" and not own_sorry and clean and i in verified:
                status[i] = "provisional"
            continue
        inherited = set(ax) <= inherited_axioms and "sorryAx" in set(ax)
        if status[i] == "blocked" and clean:
            status[i] = "provisional"
        elif inherited:
            status[i] = "provisional"

    # Pinned Blocked (IDK): English audit stopped; keep out of the open queue.
    for i, n in nodes.items():
        if n.get("idk") and status[i] != "done":
            status[i] = "idk"
        elif status[i] == "open" and not (n.get("startStep") or "").strip():
            status[i] = "deferred"

    prev_status = {n["id"]: n.get("status") for n in raw_nodes}
    PROV_TAG = "PROVISIONAL (proof checks, no sorry of its own; waiting on dependencies or a sorry lemma). "

    for i, n in nodes.items():
        n["status"] = status[i]
        n["deps"] = sorted(hard_preds[i])
        n["blockers"] = (
            [] if status[i] == "done" else
            sorted(d for d in hard_preds[i] if not is_done(d))
        )
        detail = strip_status_tag(n.get("detail") or "")
        old_prov = "PROVISIONAL (verified or axiom-clean; waiting on dependencies). "
        for tag in (PROV_TAG, old_prov):
            while detail.startswith(tag):
                detail = detail[len(tag):]
        if status[i] == "idk":
            n["detail"] = IDK_TAG + detail
        elif status[i] == "blocked" and n["blockers"] and prev_status.get(i) == "open":
            n["detail"] = (
                f"{TAG} on {', '.join(n['blockers'])}. " + detail
            )
        elif status[i] == "provisional":
            n["detail"] = (
                PROV_TAG + detail
            )
        else:
            n["detail"] = detail

    counts = {s: sum(1 for n in nodes.values() if n["status"] == s) for s in STATUSES}
    goal_ids = [i for i, n in nodes.items() if n["kind"] == "goal"]
    infra_ids = [i for i, n in nodes.items() if n["kind"] != "goal"]
    def subcounts(ids):
        return {s: sum(1 for i in ids if nodes[i]["status"] == s) for s in STATUSES}

    goal_counts = subcounts(goal_ids)
    sub_counts = subcounts(infra_ids)

    edges_out = []
    for a, b, note, kind in hard_edges:
        e = {"from": a, "to": b, "kind": kind or "hard"}
        if note:
            e["note"] = note
        edges_out.append(e)
    for a, b, note in soft_edges:
        e = {"from": a, "to": b, "kind": "soft"}
        if note:
            e["note"] = note
        edges_out.append(e)

    flipped = []
    for i, n in nodes.items():
        old, new = prev_status.get(i), n["status"]
        if old != new:
            flipped.append({"id": i, "from": old, "to": new})

    notes = list(prev.get("notes") or [])
    port_note = (
        "Board engine ported from Ananova–Cont / WeakPathwiseIto on 2026-12-02: "
        "scripts/build_holes.py recomputes status from the transitive hard-predecessor "
        "graph and reviewed startStep annotations. Difficulty scores are a separate "
        "selection heuristic. Labels, files, details, and hard/soft edges are the "
        "existing AEC catalog. Verification state is holes-verified.json. "
        "The previous long-form HOLES.md narrative is in HOLES-NOTES.md. "
        "Serve with scripts/serve_holes.sh (default http://127.0.0.1:8771/holes.html)."
    )
    if not any("2026-12-02" in str(x) and "Ananova" in str(x) for x in notes):
        notes = [port_note] + notes

    # Difficulty scores (holes-difficulty.json: id -> {score, tier, tierName, reason, features}).
    DIFF_JSON = ROOT / "holes-difficulty.json"
    difficulty_counts = {}
    if DIFF_JSON.exists():
        dd = json.loads(DIFF_JSON.read_text(encoding="utf-8"))
        for i, n in nodes.items():
            if n["status"] in ("open", "blocked", "deferred", "idk"):
                if i in dd:
                    n["difficulty"] = dd[i]
                else:
                    print("warning: no difficulty entry for", n["status"], i)
        tiers = ("T1", "T2", "T3", "T4", "T5")
        difficulty_counts = {
            s: {t: sum(1 for n in nodes.values()
                       if n["status"] == s and n.get("difficulty", {}).get("tier") == t)
                for t in tiers}
            for s in ("open", "blocked", "deferred", "idk")}

    return {
        "updated": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "paper": PAPER,
        "sorryCount": repo_sorry_count(),
        "doneCount": counts["done"],
        "counts": counts,
        "goalCounts": goal_counts,
        "subgoalCounts": sub_counts,
        "legend": {
            "open": "Every hard predecessor is done and a concrete start step is recorded",
            "blocked": "Waiting on a hard predecessor that is not done (transitive)",
            "deferred": "No unfinished hard predecessors, but a concrete start step has not been reviewed",
            "provisional": "Proof checks and has no sorry of its own; waiting on unfinished dependencies or on sorryAx from a lemma it calls. Hidden with done nodes",
            "done": "Listed in holes-verified.json and every hard predecessor is done",
            "idk": "Blocked (IDK): English audit stopped (don't-understand); pinned via catalog flag idk=true",
        },
        "notes": notes,
        "statusChanges": flipped,
        "difficultyCounts": difficulty_counts,
        "nodes": [nodes[i] for i in sorted(nodes)],
        "edges": edges_out,
    }


def write_md(data):
    nodes = data["nodes"]
    c = data["counts"]
    by = {n["id"]: n for n in nodes}
    L = [
        "# Proof holes (AEC / eventual categoricity)",
        "",
        "A **done** node is verified or axiom-clean with its hard prerequisites satisfied. "
        "An unfinished tip is **open** only when all its hard prerequisites are satisfied "
        "and the catalog records a concrete, reviewed first step. A node with satisfied "
        "prerequisites but no reviewed first step is **deferred**, not green. Difficulty "
        "scores are a heuristic for choosing among open tasks; they do not determine readiness. "
        "Soft edges do not affect status. The previous long-form narrative (statement audits, "
        "counterexamples, cascade notes) is in [`HOLES-NOTES.md`](HOLES-NOTES.md).",
        "",
        f"**Updated:** {data['updated']}\\",
        f"**`sorry` tokens in `AEC/`:** {data['sorryCount']} · "
        f"{c.get('open', 0)} open · {c.get('blocked', 0)} blocked · "
        f"{c.get('deferred', 0)} deferred · "
        f"{c.get('idk', 0)} idk · "
        f"{c.get('done', 0)} done + {c.get('provisional', 0)} provisional · "
        f"{len(nodes)} nodes.",
        "",
        "**Live board:** [`holes.html`](holes.html) (graph embedded; or "
        "`scripts/serve_holes.sh` → http://127.0.0.1:8771/holes.html).",
        "",
        "```bash",
        "python3 scripts/axioms_check.py  # optional, after lake build → holes-axioms.json",
        "python3 scripts/build_holes.py   # refreshes HOLES.md, holes-graph.json, holes-edges.txt, holes.html",
        "python3 scripts/check_board_view.py",
        "scripts/serve_holes.sh           # http://127.0.0.1:8771/holes.html",
        "```",
        "",
        "## Status changes on last rebuild",
        "",
    ]
    ch = data.get("statusChanges") or []
    if ch:
        L += ["| Id | Was | Now |", "|---|---|---|"]
        for x in ch:
            L.append(f"| `{x['id']}` | {x['from']} | {x['to']} |")
    else:
        L.append("_None._")
    L += ["", "## Open now", ""]
    opens = [n for n in nodes if n["status"] == "open"]
    if opens:
        L += ["| Node | Kind | Label | File | Start here | Blocked by |",
              "|---|---|---|---|---|---|"]
        for n in opens:
            L.append(
                f"| `{n['id']}` | {n['kind']} | {n.get('label') or ''} | "
                f"`{n.get('file') or '—'}` | {n.get('startStep') or ''} | "
                f"{', '.join('`'+b+'`' for b in n.get('blockers') or [])} |"
            )
    else:
        L.append("_None._")
    deferred = [n for n in nodes if n["status"] == "deferred"]
    L += ["", "## Deferred (needs a reviewed first step)", ""]
    if deferred:
        L += ["| Node | Label | File | Why it is deferred |", "|---|---|---|---|"]
        for n in deferred:
            reason = n.get("deferReason") or "No concrete start step has been reviewed yet."
            L.append(
                f"| `{n['id']}` | {n.get('label') or ''} | "
                f"`{n.get('file') or '—'}` | {reason} |"
            )
    else:
        L.append("_None._")
    L += ["", "## Blocked (IDK)", ""]
    idks = [n for n in nodes if n["status"] == "idk"]
    if idks:
        L += ["| Node | Kind | Label | File | Detail |", "|---|---|---|---|---|"]
        for n in idks:
            det = (n.get("detail") or "").replace("|", "\\|")
            if len(det) > 160:
                det = det[:157] + "..."
            L.append(
                f"| `{n['id']}` | {n['kind']} | {n.get('label') or ''} | "
                f"`{n.get('file') or '—'}` | {det} |"
            )
    else:
        L.append("_None._")
    L += ["", "## Paper results", "",
          "A done row certifies the Lean statement at the scope shown. In particular, "
          "a Path A result does not prove the paper's claim for arbitrary working schemes. "
          "See the [6.15–7.13 package scope](HOLES-NOTES.md#sections-615713-package-scope), "
          "[mixed-level primeness (7.9)](HOLES-NOTES.md#theorem-79-scope), "
          "[tied freeness over a witnessing chain (7.11)](HOLES-NOTES.md#lemma-711-scope), "
          "[chain existence and whole-list uniqueness (7.12)](HOLES-NOTES.md#lemma-712-scope), and "
          "[lifting, continuity and realization of bounded lists (7.13)](HOLES-NOTES.md#theorem-713-scope).", ""]
    L += ["| Status | Node | Label | File | Blocked by |", "|---|---|---|---|---|"]
    for n in nodes:
        if n["kind"] == "goal":
            L.append(
                f"| {n['status']} | `{n['id']}` | {n.get('label') or ''} | "
                f"`{n.get('file') or '—'}` | "
                f"{', '.join('`'+b+'`' for b in n.get('blockers') or [])} |"
            )
    # sections
    L += ["", "## All nodes by section", ""]
    def sec_key(s):
        try:
            return (0, int(s))
        except (TypeError, ValueError):
            return (1, str(s))
    sections = sorted({n.get("section") for n in nodes if n.get("section") is not None},
                      key=sec_key)
    for sec in sections:
        group = [n for n in nodes if n.get("section") == sec]
        L += [f"### Section {sec}", ""]
        if str(sec) == "8":
            L += ["[Lemma 8.4 witness scope](HOLES-NOTES.md#lemma-84-witness-scope): "
                  "`infra_84_thin_witness` is proved on tails with uniformly small lists "
                  "determining the queried entries over the base. This covers relative generators, "
                  "base-realized marks and all empty prescriptions. The unrestricted "
                  "designated-witness Prop remains unproved: the whole-host tester need not "
                  "return parameters in U and C. The scoped theorem does not discharge "
                  "Lemma 8.4 or its use in Lemma 8.5.", ""]
        L += ["| Status | Node | Kind | Label | Blocked by |", "|---|---|---|---|---|"]
        for n in group:
            L.append(
                f"| {n['status']} | `{n['id']}` | {n['kind']} | {n.get('label') or ''} | "
                f"{', '.join('`'+b+'`' for b in n.get('blockers') or [])} |"
            )
        L.append("")
    OUT_MD.write_text("\n".join(L) + "\n", encoding="utf-8")


def write_edges(data):
    hard = [e for e in data["edges"] if e.get("kind") != "soft"]
    soft = [e for e in data["edges"] if e.get("kind") == "soft"]
    L = [
        f"# Nodes: (see holes-graph.json)  Hard edges: {len(hard)}  Soft edges: {len(soft)}",
        "# Convention: FROM --> TO means the English proof of TO requires FROM.",
        "# Status uses hard edges only, transitively. Regenerated by scripts/build_holes.py.",
        "",
    ]
    for e in sorted(hard, key=lambda e: (e["from"], e["to"])):
        L.append(f"{e['from']} --> {e['to']}")
    if soft:
        L.append("")
        L.append("# Soft edges (drawn, not used for status)")
        for e in sorted(soft, key=lambda e: (e["from"], e["to"])):
            L.append(f"# soft: {e['from']} --> {e['to']}")
    OUT_EDGES.write_text("\n".join(L) + "\n", encoding="utf-8")


def embed_html(data):
    if not OUT_HTML.exists():
        raise SystemExit("holes.html is missing; copy the viewer template first")
    html = OUT_HTML.read_text(encoding="utf-8")
    pat = re.compile(r"const EMBEDDED_HOLES_GRAPH = .*?; " + re.escape(HTML_EMBED_MARKER), re.S)
    blob = json.dumps(data, ensure_ascii=False, separators=(",", ":")).replace("</", "<\\/")
    new = f"const EMBEDDED_HOLES_GRAPH = {blob}; {HTML_EMBED_MARKER}"
    html, k = pat.subn(lambda _m: new, html)
    if k != 1:
        raise SystemExit(f"holes.html: embed marker not found or not unique (k={k})")
    OUT_HTML.write_text(html, encoding="utf-8")


def main():
    data = build()
    cols = hide_done_columns(data["nodes"], data["edges"])
    for n in data["nodes"]:
        if n["id"] in cols:
            n["column"] = cols[n["id"]]
    by_id = {n["id"]: n for n in data["nodes"]}
    def open_cols(exclude_remaining: bool) -> dict[str, int]:
        return {
            i: c for i, c in cols.items()
            if by_id.get(i, {}).get("status") == "open"
            and (not exclude_remaining or not i.endswith("_remaining"))
        }
    oc = open_cols(True) or open_cols(False)
    if oc:
        m = min(oc.values())
        data["frontier"] = sorted(i for i, c in oc.items() if c == m)
    else:
        data["frontier"] = []
    data["columnCount"] = max(cols.values(), default=0)
    OUT_JSON.write_text(json.dumps(data, ensure_ascii=False, indent=1) + "\n", encoding="utf-8")
    write_md(data)
    write_edges(data)
    embed_html(data)
    c = data["counts"]
    g, sc = data["goalCounts"], data["subgoalCounts"]
    print(
        f"{sum(1 for n in data['nodes'] if n['kind']=='goal')} paper results, "
        f"{sum(1 for n in data['nodes'] if n['kind']!='goal')} infra/fid/audit, "
        f"{data['sorryCount']} sorry; "
        f"all {c['open']} open / {c['blocked']} blocked / "
        f"{c.get('deferred', 0)} deferred / {c.get('idk', 0)} idk / "
        f"{c['done']} done + {c['provisional']} provisional; "
        f"goals {g['open']} open / {g['blocked']} blocked / {g['done']} done; "
        f"infra {sc['open']} open / {sc['blocked']} blocked / {sc['done']} done"
    )
    ch = data.get("statusChanges") or []
    print(f"status changes vs previous catalog: {len(ch)}")
    for x in ch:
        print(f"  {x['from']} -> {x['to']}: {x['id']}")


if __name__ == "__main__":
    main()
