#!/usr/bin/env python3
# Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
"""Generate mathematical-English statements, proof explanations, and pinned GitHub
line links for declarations in AEC and AECAudit using kernel metadata."""
from __future__ import annotations

import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
META_PATH = ROOT / '.build' / 'aec' / 'writeup_meta.json'

_META_CACHE = None
_BY_FILE_SHORT = None

PAPER_RES_RE = re.compile(
    r'^(?:general_)?(theorem|lemma|proposition|corollary|claim|definition|remark|convention|notation|example)_(\d+)_(\d+)(?:_.*)?$'
)

# Common foundational type-formers that add noise if listed in every proof's dependency list
BOILERPLATE_DEPS = {
    'AEC.AbstractElementaryClass', 'AEC.Model', 'AEC.Model.card', 'AEC.lsNumber',
    'AEC.SystemShape', 'AEC.SystemObject', 'AEC.SystemArrow', 'AEC.SystemArrow.comp',
    'AEC.SystemArrow.mapOcc', 'AEC.Occurrence', 'AEC.WorkingScheme',
    'AEC.SingleModelData', 'AEC.SingleModelData.scheme', 'AEC.SingleModelData.eligible',
    'AEC.oneVertexShape', 'AEC.TupleOver', 'AEC.SameGaloisType',
    'AEC.GeometricSystem', 'AEC.GeometricArrow', 'AEC.Admissible',
    'AEC.CategoricalUnbounded', 'AEC.CategoricalOnTail', 'AEC.MinimalData',
    'AEC.IsWorkingPackage', 'AEC.IsWorkingPackageCore', 'AEC.EligibleSubclass',
    'AEC.TermTemplate', 'AEC.SupportTerm', 'AEC.OrderPresentation',
    'AEC.IsPointed', 'AEC.GeometricSystem.IsPointed', 'AEC.PointedSystemMap',
}


def load_meta():
    global _META_CACHE, _BY_FILE_SHORT
    if _META_CACHE is not None:
        return _META_CACHE, _BY_FILE_SHORT
    if not META_PATH.exists():
        _META_CACHE, _BY_FILE_SHORT = {}, {}
        return _META_CACHE, _BY_FILE_SHORT
    data = json.loads(META_PATH.read_text())
    by_fs = {}
    for full_name, info in data.items():
        f = info['file']
        short = full_name.split('.')[-1]
        by_fs.setdefault((f, short), []).append((full_name, info))
        # Also index by suffix without leading AEC.
        if full_name.startswith('AEC.'):
            by_fs.setdefault((f, full_name[4:]), []).append((full_name, info))
    _META_CACHE, _BY_FILE_SHORT = data, by_fs
    return _META_CACHE, _BY_FILE_SHORT


def lookup_decl(rel: str, name: str, line: int):
    data, by_fs = load_meta()
    cands = by_fs.get((rel, name)) or by_fs.get((rel, name.split('.')[-1])) or []
    if not cands:
        return None, None
    if len(cands) == 1:
        return cands[0]
    # Pick closest line number
    cands.sort(key=lambda pair: abs((pair[1].get('line') or 0) - line))
    return cands[0]


def pretty_dep_name(full_name: str) -> str:
    short = full_name[4:] if full_name.startswith('AEC.') else full_name
    base = short.split('.')[-1]
    m = PAPER_RES_RE.match(base)
    if m:
        kind, a, b = m.group(1).capitalize(), m.group(2), m.group(3)
        return f'{kind}~{a}.{b}'
    return short


def dep_priority(full_name: str, info: dict | None) -> tuple:
    short = full_name[4:] if full_name.startswith('AEC.') else full_name
    base = short.split('.')[-1]
    is_paper = 0 if PAPER_RES_RE.match(base) else 1
    is_thm = 0 if (info and info.get('kind') == 'theorem') else 1
    is_infra = 1 if base.startswith('infra_') else 0
    return (is_paper, is_thm, is_infra, len(short), short)


def extract_proof_moves(body: str) -> list[str]:
    moves = []
    if re.search(r'\b(Ordinal\.induction|WellFounded\.induction|WellFoundedLT|induction\b)', body):
        if 'Ordinal' in body or 'WellFounded' in body or 'IsSuccLimit' in body:
            moves.append('transfinite induction')
        else:
            moves.append('induction')
    if re.search(r'\b(by_contra|absurd|False\.elim)\b', body):
        moves.append('arguing by contradiction')
    if re.search(r'\b(by_cases|split_ifs)\b', body) or len(re.findall(r'^\s*\|\s+', body, re.M)) >= 2:
        moves.append('case analysis')
    if re.search(r'\b(exists_directed_union|HasChainUnions|chain_union|colim)\b', body):
        moves.append('taking a directed union along the chain')
    if re.search(r'\b(amalgam|Amalgam|IsSaturated|saturated)\b', body):
        moves.append('amalgamation and saturation')
    if re.search(r'\b(Classical\.choose|Choice|WellOrdering)\b', body):
        moves.append('the axiom of choice')
    if re.search(r'\b(refine\s+⟨|use\s+|exact\s+⟨)\b', body) and not moves:
        moves.append('constructing the required witness directly')
    return moves[:3]


def extract_key_haves(body: str) -> list[str]:
    # Named local have steps that carry mathematical content (e.g. inlined infra_* or descriptive names)
    names = []
    for m in re.finditer(r'^\s+have\s+([A-Za-z][A-Za-z0-9_]{4,})\b', body, re.M):
        nm = m.group(1)
        if nm.startswith(('h_', 'h1', 'h2', 'h3', 'h0', 'hx', 'hy', 'hz', 'hf', 'hg', 'he', 'ha', 'hb', 'hc')):
            continue
        if nm not in names:
            names.append(nm)
    return names[:4]


def proof_explanation(rel: str, decl: dict, repo_url: str, git_ref: str, esc_text, esc_tt) -> str:
    """Return a concise mathematical-English explanation of the proof/construction."""
    data, _ = load_meta()
    full_name, info = lookup_decl(rel, decl['name'], decl.get('line', 0))
    kind = decl['kind']
    body = decl.get('body', '')

    # Collect ranked meaningful earlier results from the kernel dependency set
    dep_items = []
    if info:
        raw_deps = [d for d in info.get('deps', []) if d not in BOILERPLATE_DEPS and d != full_name]
        # Prefer theorem/lemma dependencies first, then non-boilerplate defs
        ranked = sorted(raw_deps, key=lambda d: dep_priority(d, data.get(d)))
        thm_deps = [d for d in ranked if (data.get(d) or {}).get('kind') == 'theorem']
        other_deps = [d for d in ranked if (data.get(d) or {}).get('kind') != 'theorem']
        chosen = (thm_deps[:6] if thm_deps else other_deps[:4])
        for d in chosen:
            di = data.get(d)
            label = pretty_dep_name(d)
            is_paper = bool(PAPER_RES_RE.match(d.split('.')[-1]))
            if di and di.get('file') and di.get('line'):
                if is_paper:
                    dep_items.append(f"\\ghlink{{{di['file']}}}{{{di['line']}}}{{{label}}}")
                else:
                    dep_items.append(f"\\ghcode{{{di['file']}}}{{{di['line']}}}{{{esc_text(label)}}}")
            else:
                dep_items.append(label if is_paper else esc_tt(label))

    if kind in ('theorem', 'lemma'):
        moves = extract_proof_moves(body)
        haves = extract_key_haves(body)
        parts = []
        if len(body.splitlines()) <= 3 and len(dep_items) == 1:
            return f' \\emph{{Proof.}} Follows directly from {dep_items[0]}.'
        if moves:
            parts.append('Proved by ' + ' and '.join(moves))
        elif dep_items:
            parts.append('Established directly')
        else:
            parts.append('Established by unfolding the definitions and algebraic simplification')
        if dep_items:
            if len(dep_items) == 1:
                parts[-1] += f', invoking {dep_items[0]}.'
            else:
                parts[-1] += ', combining ' + ', '.join(dep_items[:-1]) + ' and ' + dep_items[-1] + '.'
        else:
            parts[-1] += '.'
        if haves:
            h_str = ', '.join(esc_tt(h) for h in haves)
            parts.append(f'Key intermediate steps include {h_str}.')
        return ' \\emph{Proof.} ' + ' '.join(parts)
    elif kind in ('def', 'abbrev'):
        if dep_items:
            if len(dep_items) == 1:
                return f' \\emph{{Construction.}} Built from {dep_items[0]}.'
            return ' \\emph{Construction.} Built from ' + ', '.join(dep_items[:-1]) + ' and ' + dep_items[-1] + '.'
        return ''
    return ''
