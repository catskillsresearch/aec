# Proof holes (BFS dependency order)

Inventory of Lean `sorry` holes in this repository, ordered **prove-first**: Layer 0
are holes with no remaining unfinished prerequisites; later layers wait on earlier
ones. Apex theorems 1.2 and 1.3 are **last**.

**Count:** 40 `sorry`, 0 `admit`.
Sections **2**, **3**, **4**, and **13** have no holes.

**Dependency basis:** paper/logical order from `dependencies.mermaid`
(`A --> B` means B waits on A), reconciled with the current hole set, plus
within-section paper numbering and Lean `Results`→`Results` imports
(S7–S11 on S5/S6).

**Note on Lean-import BFS:** A module-only BFS among hole-bearing `Results.lean`
files would place S1, S12, and S14 in Layer 0 because those stubs do not import
later Results. That ranking is wrong for prove-first work; this file uses the
logical order instead.

**Reconciliation with `dependencies.mermaid`:** The mermaid “Presentations”
subgraph (Lemmas 2.1–2.5, Theorem 2.6, Proposition 2.3 converse) is **filled**
(Section 2 has no `sorry`). Those nodes are omitted from the cluster DAG below.
Section 13 is complete and was never on that chain.

---

## Counts by section

| Section | Holes | File |
|--------:|------:|------|
| 1 | 2 | `AEC/Section1/Results.lean` (2) |
| 2 | 0 | — |
| 3 | 0 | — |
| 4 | 0 | — |
| 5 | 0 | — |
| 6 | 0 | — |
| 7 | 2 | `AEC/Section7/Lemma72Mixed.lean` (1), `AEC/Section7/MixedTiedLift.lean` (1) |
| 8 | 5 | `AEC/Section8/Results.lean` (5) |
| 9 | 6 | `AEC/Section9/Results.lean` (6) |
| 10 | 9 | `AEC/Section10/Results.lean` (9) |
| 11 | 7 | `AEC/Section11/Results.lean` (7) |
| 12 | 4 | `AEC/Section12/Results.lean` (4) |
| 13 | 0 | — |
| 14 | 4 | `AEC/Section14/Results.lean` (4) |
| **Total** | **39** | |

The table is the previous `Results.lean` rollup. The live count of declarations using
`sorry` is **32** (48 at the start of the overnight run). `WorkingScheme.exists_approximationSequence`
was retired (unused; Lemma 6.9 is `SingleModelData.exists_approximationSequence`).
Statement audit: `AEC/Audit/TinyAEC.lean` builds `tinyAEC` (empty language, at most one
element per model); `AEC/Audit/Counterexamples.lean` refutes unconditional Prop 10.2, the old
4th clause of Lemma 11.2, the old Lemma 10.8 statement (when a new realization exists),
unconditional Thm 9.3 (`emptyAEC`), and Thms 9.8, 11.9, 12.2, 14.3 for arbitrary face families /
geometric systems. `AEC/Section5/EmptiedScheme.lean` shows `IsWorkingPackage` is vacuous for
object-free schemes; Thm 8.6, Thm 9.3, Prop 10.6, Prop 11.7 have sorry-free degenerate proofs that way (counted as NOT done; board flag `degenerate`); Prop 11.6 is proved degenerately on a constant
geometric system (now with `[CategoricalUnbounded K]`).
`AEC/Audit/AllSets.lean` builds the AEC of all sets (chain unions are direct limits) and
`AllSetsMinimal.lean` a `MinimalData` on it; they refute Prop 10.7 as stated and the original
point-set hypotheses of Thm 10.9 / Cor 10.10 (restated to `P(B) = f[P(A)]`).
Overnight additions: `AEC/Audit/EqPattern.lean` (an `OrderPresentation` and a `StableDiagram` on the
AEC of all sets) refutes Lemma 12.6 as formalized and the original form of Lemma 12.5 (restated:
query type `ι` inside the hypothesis); `AEC/Audit/BoundaryGlue.lean` refutes Lemma 12.3 and
`AEC/Audit/FaceGlue.lean` refutes Lemma 9.7 (tops may glue faces along a non-face overlap);
`AEC/Audit/Counterexamples.lean` also refutes Claims 11.10 and 11.13 as formalized;
`AEC/Audit/PredSets.lean` (sets with a unary predicate + `MinimalData`) refutes the
unconditional Corollary 14.4 (restated with `[CategoricalUnbounded K]`).
**Degenerate closures are NOT counted as done** (board flag `degenerate`, status blocked):
Thm 8.6, Prop 9.1, Cor 9.2, Thm 9.3, Thm 9.6, Lem 10.1, Prop 10.6, Prop 11.6, Prop 11.7,
Claim 11.12 (the last via `AEC/Section11/Repiece.lean`). Each carries a proposed honest
restatement in `holes-graph.json`, as does every refuted-as-formalized node.
`AEC/Audit/NoPairs.lean` (a `MinimalData` with no independent pairs) refutes Lemma 10.4 and
Theorem 10.5 as stated: the abstract `productCopies` needs more axioms.

---

## Main-path assessment (Nov 19, 2026): Sections 6-7 for a general working package

Priority (Lars, Nov 19): reach `theorem_1_2` / `theorem_1_3`. `infra_72_mixed_level` is proved English-exact (AVA-8, Dec 2) and is used by `infra_82_comparison_single`. On the main path besides 8.3: English Lemmas 8.2–8.5 (general-scheme calculus still missing), `infra_82_mixed_reflection`.

**Size of the generalization.**
- Already general: Section 6 up to 6.13 (`lemma_6_1`, `lemma_6_9`, `theorem_6_10`, `lemma_6_11_untied`, `proposition_6_12/13_untied`) is stated over a `WorkingScheme`.
- `SingleModelData`-specific: `proposition_6_15`, `corollary_6_16`, `lemma_6_17` and all of Section 7 (`lemma_7_2` … `theorem_7_13`). Also 6.3-6.7, which are stated for `K`-model presentations with `[CategoricalUnbounded K]` rather than for scheme objects.
- Scale: Section 6 has 32 files and about 19.2k lines, 22 of them mentioning `SingleModelData`. Section 7 has 59 files and about 28.5k lines, 52 of them mentioning it. Together that is roughly 1,400 uses of `P.E`/`P.D`/`P.g`/`P.tester`, over 1,000 of them in Section 6, about 320 in `FreshStrip.lean` alone.
- The heavy dependence is concentrated in three places:
  - (a) Presentation combinatorics: `E.obj`, `E.map`, supports, fresh strips (6.15, 6.16).
  - (b) Level closure: `infra_615_closed`, `infra_78_closedTail`, pad recursion, which are closure points of `{D.t, g}`.
  - (c) Testing bounds: `P.tester` (Prop 4.8) and `P.D` (Prop 4.2).
- Section 7 mostly goes through `P.scheme`, `TupleOver`, `SameGaloisType`, `AllDominated` and Section 6 results. Once 6.15-6.17 and the level closures are abstract, it ports by changing the parameter: oneVertexShape becomes `S`, and `P.scheme` becomes `W`.

**Prerequisite gap in Def 5.2.** `IsWorkingPackage` currently has four parts: `HasChainUnions ∧ HasMixedDownward ∧ IsSaturated ∧ SatisfiesExhaustion`. It does not include `HasPresentations`, and `HasPresentations` itself only asks for vertexwise isomorphism plus some permitted arrow per order embedding. The paper's Def 5.2(2) asks for more:
- objects are finite-support label terms on `I`;
- `F(f)` arrows are induced by substitution, including across levels;
- every object is isomorphic to a well-ordered presentation;
- diagrams on term lists are natural (5.2(3), last sentence).

6.15/6.16 (fresh strip, approximate retractions) and 8.3 (`F = C`'s template) use exactly this. So the first step is a faithful restatement: add a presentation clause with finite supports, natural `F(f)` arrows and natural term diagrams to `IsWorkingPackage`. Then re-prove it for `P.scheme` in `proposition_5_6` (`E` is an `OrderPresentation`, so the supports exist) and add it to `theorem_8_6`'s output. For the output, 8.3's `F^b` comes from `EM83.FinPieces` and has finite supports (`infra_83_finite_support`).

**Can the 8.3 single machinery be restated generically?** Partly.
- The proved generic layer carries over unchanged:
  - the arrow-gluing lemmas: `arrow_of_cover`, `arrow_of_substructure_cover`, `arrow_of_chain`;
  - the list tower: `embed_of_lists`, `infra_83_list_realizations`, `nested_lists`, `range_pieces`, `pieces_transport`;
  - the sample/colour layer (`Hull83`, `EM83.FinPieces`, `pairTemplate83`), apart from `P.E`, `P.scheme` and oneVertexShape.
- What is tied to `SingleModelData`:
  - the sample languages: `pairLangM*`, `LS83`, built from `P.E` labels;
  - `infra_75_place` / `dominated_of_primeness_at` (Prop 7.5 / Section 7);
  - the closed-level sets.
- Once Sections 6-7 and Def 5.2(2) are generic, these follow by replacing `P.E` with `W.template` (finite-support labels) and oneVertexShape with `S`. The shape change matters because objects become systems rather than single models; most lemmas are per-vertex.
- Estimate: about 30-50% of the 8.3 files touched, mostly signatures.

**`infra_82_mixed_reflection` for general W.** The paper's proof (8.2 text, line 34) uses only package clauses:
1. a large pair isomorphism;
2. mixed saturation in the underlying scheme (`IsSaturated`, whose witness may be at a larger level);
3. small-level homogeneity (diagram equality iff structural isomorphism, a `WorkingScheme` field).

It does not use Sections 6-7 or the `both_off` cross-level Galois transitivity. The board's current note ("both hosts large: the both_off obstruction") reflects the `P.scheme` Galois-type formulation. Restated with W's `DiagramEq` and proved from `IsSaturated` plus homogeneity, it looks directly provable and generic. Recommended as the next independent tip.

**Fastest order to `theorem_8_6`.**
1. Faithful Def 5.2(2) presentation clause in `IsWorkingPackage`, re-proved for `P.scheme`.
2. `infra_82_mixed_reflection`, generic over W (package clauses only).
3. Finish `infra_83_lemma_8_3_full_single` for `P.scheme`: list isolation plus mark realization, the current tip.
4. Abstract the level closure. Replace `infra_615_closed` / `infra_78_closedTail` with a `ClosedLevels W` predicate given by the bound functions used in 6.15-7.13; Theorem 13.5 bookkeeping supplies it.
5. Port 6.15-6.17 to `W.template` (the largest single job, about 6-8k lines touched), then Section 7 by reparametrization.
6. Restate 8.2-8.5 over W and reuse the single proofs.
7. `theorem_8_6` assembly: Lemma 8.5 unions plus 8.3 template plus 8.2.

Steps 1-3 are small or medium. Steps 4-5 are the bulk: weeks of cycles at the current rate. Alternative considered: code marked pairs as single models of an expanded AEC `K^b` and reuse `SingleModelData` verbatim. It is not viable as stated, because `K^b` must be an AEC at all cardinalities (chains, LS), while marked pairs are only defined at eligible levels. The paper deliberately works with schemes for this reason.

## Fidelity gaps (audit Nov 19, 2026)

Rule (Lars): Lean statements must match the paper text 100%. Scope: paper-numbered nodes that are hard-edge ancestors of `theorem_1_2`/`theorem_1_3`, plus the goal theorems. Method: keyword audit of every such node's board record and Lean docstring (omitted / not stated / not formalized / demoted / degenerate / Path A packaging / weaker), plus a direct check of `theorem_1_2`, `theorem_1_3` against the text. **This is not yet a line-by-line comparison of all ~100 statements.** Each gap is a tracked tip (node `fid_*`, status open, hard edge to the affected node).

| Tip | Affected | Gap |
|---|---|---|
| `fid_52_presentation_clause` | `proposition_5_6`, `theorem_8_6` | Def 5.2(2) presentation clause missing from IsWorkingPackage: HasPresentations is not a conjunct, and as stated it only gives vertexwise isos + some permitted arrow per order embedding. Paper: elements are labels on finite increasing lists (finite support), substitution along order embeddings induces the arrow (incl. mixed levels), every object iso to a well-ordered presentation, natural term diagrams (5.2(3) last sentence). RULED (Lars Nov 19): restate faithfully, later window. **DONE Nov 26**: `HasTermPresentations` (`PresentationClause.lean`) is a conjunct of `IsWorkingPackage`; `SingleModelData.isWorkingPackage` proves it (`SingleModelPresentation.lean`). Opens `infra_57_named_term_presentations`. |
| `fid_523_natural_term_diagrams` | `proposition_5_6`, `proposition_5_7` | Def 5.2(3) last sentence (natural term diagrams, also across levels) missing from `IsWorkingPackage`; found Nov 26 while generalizing 6.15. (**open**) |
| `SingleModelData.hasTermPresentations` | Def 5.2(2) presentation clause (HasTermPresentations: finite-support term data, F(I) objects, substitution arrows incl. mixed levels, every object iso to a presentation) for the single-model scheme | [`SingleModelPresentation.lean`](AEC/Section5/SingleModelPresentation.lean) (**done**, cycle 555) |
| `fid_67_general_package` | Lemmas 8.2–8.5 (general scheme) | **Done only at the [proved package scope](#sections-615713-package-scope).** The unrestricted Sections 6–7 calculus for arbitrary schemes remains unproved; it is tracked on the English Lemma 8.2–8.5 tips themselves, not as a separate board tip. |
| `fid_72_mixed_sentence` | `lemma_7_2` | lemma_7_2: the English last sentence (A at a smaller level than B) is not in the Lean statement (it is infra_72_mixed_level, off-path because nothing downstream uses it). Under the 100%-fidelity rule the statement must include it; needs a ruling on fidelity vs. off-path proof work. |
| `fid_75_clauses` | `proposition_7_5` | proposition_7_5: English clause 3 (product freeness from X), mixed-level targets, and prescribed extra tuple matches are demoted (not in the statement); also SingleModelData/same-level packaging. **Nov 26 partial**: clause 1 mixed targets (ν ≥ µ) and clause 3 now in `proposition_7_5`; open: prescribed bounded tuple match riders of clauses 1–2. **DONE Nov 26**: prescribed-match riders of clauses 1–2 added (`AllDominated.append`). |
| `AllDominated.append` | Prop 7.5 riders: all-dominated over X+b gives all-dominated over X+(b,x) for bounded x (prescribed bounded tuple match in clauses 1-2) | [`PrescribedMatch.lean`](AEC/Section7/PrescribedMatch.lean) (**done**, cycle 563) |
| `fid_79_clauses` | `theorem_7_9` | theorem_7_9: omitted from the statement: the bounded-mark generalization ('more generally ... /b/ <= theta') and the primeness clause. **DONE Nov 26 (verified)**: both clauses are in `theorem_7_9` since cycle 95 (bounded Def 7.7 marginal; primeness into any ambient at ν ≥ μ). |
| `fid_86_marked_arrows` | `theorem_8_6` | theorem_8_6: the correspondence of W' permitted arrows with MarkedArrows is not yet stated (and 'fixed template F^b' / mixed arrows between output levels should be checked against the English). |
| `fid_91_free_products` | `proposition_9_1` | proposition_9_1: witnessed free products and commutation with isomorphisms are not stated. **Stated** as clause (4) (`IsProduct`); the untied notion is degenerate, see `fid_91_tied_free_lifts`. |
| `fid_91_tied_free_lifts` | `proposition_9_1` | Clauses (3)-(4) use the untied `IsFreeLift` / `IsProduct`. `Audit.isFreeLift_iff_sameGaloisType_restrict` ([`FreeFromVacuous.lean`](AEC/Audit/FreeFromVacuous.lean)) shows `IsFreeLift` is just its restriction clause in every working scheme, so (3) only says restrictions correspond and (4) only that "`joint` has marginals `p` and `q`" corresponds. Restate with the tied `General.IsTiedFreeMixed` / `General.IsProductTied`. (**open**) |
| `fid_93_def91_iterated` | `theorem_9_3` | **DONE**: `CubeScheme.IteratedIncrement` formalizes Def 9.1/8.1; `theorem_9_3` requires it (properness only if `AddsNewEntry`). Proof of 9.3 still open. |
| `fid_95_joint_boundary` | `lemma_9_5`, `infra_9_6_above` | lemma_9_5 proves only single-face transport. Before the joint form, `BoundaryMap` needs repair: it records only compatible strong face maps, while the paper's boundary maps are arrows of `C_{\|s\|}` and preserve marks. A face map moving the newest mark falsifies the joint Lemma 9.5 and the current `infra_9_6_above`. (**open**) |
| `fid_105_clause2` | `theorem_10_5` | theorem_10_5: clause (2)'s preservation under strong maps is omitted from the statement. |
| `fid_106_freelift` | `proposition_10_6` | proposition_10_6: the free-lift clauses for p^B along (mixed) pointed arrows are not yet stated. |
| `fid_108_clause3` | `lemma_10_8` | lemma_10_8: clause 3 (the prescription recurs at arbitrarily large single-model levels) is not stated. |
| `fid_46_packaging` | `lemma_4_6` | **Verified, no gap (Nov 19):** registered statement uses `BlockRegions` (convex regions, two adjacent blocks each) = English. Original concern: lemma_4_6: board notes the DisjointBlockSwap/OrderIso packaging is degenerate (orderIso_swaps_blocks_empty); the done proof goes through the English pipeline (BlockRegions/LexTree). Verify the registered lemma_4_6 statement is the English one, not the degenerate packaging. |

Checked and matching the text: `theorem_1_2` (via `IsUniformThreshold`: for infinite λ, μ(λ) ≥ λ, every K with LS(K) ≤ λ, categorical at one κ ≥ μ(λ) ⇒ at all κ' ≥ μ(λ)), `theorem_1_3` (`CategoricalUnbounded K → CategoricalOnTail K`). The untied 6.11/6.12/6.13/6.17 wrappers are degenerate but are not the registered nodes (the registered nodes are the tied, faithful forms).

## Off-path nodes (Nov 19, 2026)

Ruling (Lars): prove only what `theorem_1_2` / `theorem_1_3` use. The nodes below are not hard-edge ancestors of either goal theorem; they are kept (not deleted) and get no further work. Field `path` in `holes-graph.json` is `off` for them, `main` otherwise.

- `audit_7_12_vacuous` (done)
- `infra_610_chart_of_B` (done)
- `infra_610_chart_support` (done)
- `infra_610_choose_chi` (done)
- `infra_610_free_root` (done)
- `infra_610_hPlace_empty` (done)
- `infra_610_hPlace_full` (done)
- `infra_610_isFreeLift_same_galois` (done)
- `infra_610_majority_matches_root` (done)
- `infra_610_majority_qPres` (done)
- `infra_610_move_query` (done)
- `infra_610_moved_majority` (done)
- `infra_610_param_freeing_qPres` (done)
- `infra_610_place_z_as_free_lift` (done)
- `infra_610_place_z_prop49` (done)
- `infra_610_placement_mu_hull` (done)
- `infra_610_placement_root_on_B` (done)
- `infra_610_placement_saturate_to_B` (done)
- `infra_610_pull_root_agrees_free_ref` (done)
- `infra_610_pull_z_to_B` (done)
- `infra_610_qPres_inl_matches_empty` (done)
- `infra_610_reflect_joint_eB` (done)
- `infra_610_reflected_matches_chartRoot` (done)
- `infra_610_root_galois` (done)
- `infra_610_root_majority` (done)
- `infra_610_same_galois` (done)
- `infra_610_same_galois_tests_chartRoot` (done)
- `infra_610_transport_joint` (done)
- `infra_612_finiteLevel_copy` (done)
- `infra_612_finiteLevel_exists` (done)
- `infra_612_isProductTied_copy` (done)
- `infra_612_tiedFreeMixed_copy` (done)
- `infra_612_tied_assoc` (done)
- `infra_612_tied_assoc_copies` (done)
- `infra_612_tied_base_change` (done)
- `infra_612_tied_base_change_copies` (done)
- `infra_612_tied_exists_witness_aux` (done)
- `infra_612_tied_finite` (done)
- `infra_612_tied_indep_copies` (done)
- `infra_612_tied_indep_same_level` (done)
- `infra_612_tied_independence` (done)
- `infra_612_tied_symm_copies` (done)
- `infra_612_tied_symm_core` (done)
- `infra_612_tied_symmetry` (done)
- `infra_69_chart_iso` (done)
- `infra_69_diagram_transport` (done)
- `infra_69_pad_exists_closed` (done)
- `infra_69_place_type` (done)
- `infra_69_transfer_tuple` (done)
- `infra_712_products_transfer` (done)
- `infra_712_trans_level` (done)
- `infra_712u_reduce` (done)
- `infra_72_ext_align_mixed` (done)
- `infra_72_level_hull` (done)
- `infra_72_marginal_over_A_mixed` (done)
- `infra_72_mixed_differing_test` (done)
- `infra_72_mixed_level` (done)
- `infra_72_mixed_tied_unique` (done)
- `infra_72_tiedFreeMixed_of_sameGalois` (done)
- `infra_72_tiedFree_restrict_factor` (done)
- `infra_72_tied_of_isolated_mixed` (done)
- `infra_78_cross_level_galois` (done)
- `infra_78_def77_bounded_marks` (done)
- `infra_78_def77_meet_of_closed` (done)
- `infra_78_general_of_closed_def77` (done)
- `infra_78_tuple_amalgam_large_cat` (done)
- `infra_78_tuple_amalgam_large_categorical` (done)
- `infra_82_lemma_8_2_single` (done)
- `infra_82_pointed_all` (done)
- `infra_83_lemma_8_3_weak_single` (done)
- `lemma_6_4` (done)
- `lemma_6_5` (done)
- `proposition_6_12` (done)
- `proposition_6_3` (done)
- `proposition_7_5_product_free` (done)

## Remaining hole clusters (prove-first DAG)

```mermaid
flowchart TD
  subgraph L0 [L0 Foundations]
    S4["Section 4: Lem 4.5 … Thm 4.11"]
  end
  subgraph L1 [L1 Schemes start]
    S5["Section 5: Prop 5.6–5.8"]
  end
  subgraph L2 [L2]
    S6["Section 6: 0 sorry"]
  end
  subgraph L3to6 [L3–L6]
    S7["Section 7"]
    S8["Section 8"]
    S9["Section 9"]
    S10["Section 10"]
  end
  subgraph L7 [L7 Geometry systems]
    S11["Section 11"]
  end
  subgraph L8 [L8]
    S12["Section 12"]
  end
  subgraph L9 [L9 Transfer]
    S14["Section 14"]
  end
  subgraph L10 [L10 Apex]
    T12["Theorem 1.2"]
    T13["Theorem 1.3"]
  end
  S4 --> S5 --> S6 --> S7 --> S8 --> S9 --> S10
  S5 --> S8
  S5 --> S9
  S5 --> S10
  S6 --> S8
  S6 --> S9
  S6 --> S10
  S10 --> S11 --> S12 --> S14 --> T12
  S14 --> T13
```

Within a layer, siblings are listed in paper number order.

---

## BFS layers (individual holes)

### L0 — Independent foundations (0 open)

No unfinished Results prerequisites. Section 3 is complete (Theorem 3.11 closed by the
`θ⁺ · a^θ` renaming kill); Section 4 (the diagrams/orbits stack) is complete (Theorem 4.11 closed
by the countable tower of Lemma 4.10 lifts into one categorical `E(J)`).

**Live board:** [`holes.html`](holes.html) + [`holes-graph.json`](holes-graph.json).
Edge **B→A** means the English proof of A requires B (no soft/narrative-only edges).
Blue = done; green = open; grey = blocked. No separate failed status unless a
counterexample refutes the program.

**Dependency rule:** edge B→A only if the English proof of A requires B, or A
needs an explicit Lean infra subgoal B (not a paper-number chain).

**Blocked (split):** `infra_78_mixed_level_isolation` — **grokbot cycle 31:** split into tracked sub-tips (`infra_78_fixed_list_eventually_free` **done**; `infra_78_same_level_type_amalgam` **done** (cycle 32), `infra_78_nonfree_extension_tied` **done** (cycle 33); `infra_78_bookkeeping_closure` split (cycle 34: `infra_78_mixed_ls_pair` **done**; `infra_78_code_copies_bounded` **done** (cycle 35); `infra_78_copies_persist_at_limits` **done** (cycle 36); `infra_78_bookkeeping_assembly` split (cycle 37: `infra_78_cardinal_closure` **done**; `infra_78_bookkeeping_sets_construction` split (cycle 38: `infra_78_bookkeeping_sets_abstract` **done**; cycle 39: `infra_78_bookkeeping_sets_instantiate` **done** ([`Bookkeeping.lean`](AEC/Section7/Bookkeeping.lean)), closing `infra_78_bookkeeping_sets_construction`; `infra_78_bookkeeping_req1_high_cof` / `req2_high_cof` now **open**; the matrix composition law and continuity at limits are tracked outputs of `infra_78_matrix_construction`; cycle 40: `infra_78_bookkeeping_req1_high_cof` **done** (with `Infra78Matrix.CompLaw` as explicit hypothesis); cycle 41: `infra_78_bookkeeping_req2_high_cof` **done** (with `CompLaw` + `ContAtLimits`), closing `infra_78_bookkeeping_assembly` and `infra_78_bookkeeping_closure`; `infra_78_matrix_construction` now **open**; cycle 42: `infra_78_matrix_construction` split (`infra_78_bookkeeping_stage_local` **done**, `infra_78_matrix_successor_step` / `infra_78_matrix_limit_step` open, `infra_78_matrix_recursion` blocked); cycle 43: `infra_78_matrix_successor_step` **done** ([`SuccessorStep.lean`](AEC/Section7/SuccessorStep.lean)), `infra_78_matrix_recursion` now blocked only on `infra_78_matrix_limit_step`; cycle 44: `infra_78_matrix_limit_step` split (`infra_78_chain_union_kappa` **done** ([`LimitStep.lean`](AEC/Section7/LimitStep.lean)), `infra_78_limit_pair` / `infra_78_limit_invariant5` open; cycle 45: `infra_78_limit_pair` **done**, identity law `Infra78Matrix.IdLaw` tracked on `infra_78_matrix_construction`; cycle 46: `infra_78_limit_invariant5` **done** for `|b| < cf δ` (all finite marks), bounded marks at small cofinality = paper's Def 7.7 hypothesis tracked as `infra_78_def77_bounded_marks`; `infra_78_matrix_limit_step` open (assembly); cycle 47: `infra_78_matrix_limit_step` **done**, `infra_78_matrix_recursion` now **open**; cycle 48: `infra_78_matrix_recursion` split (`infra_78_recursion_succ_stage` **done** ([`MatrixRecursion.lean`](AEC/Section7/MatrixRecursion.lean)), `infra_78_recursion_plumbing` open, `infra_78_recursion_outputs` blocked; cycle 49: `infra_78_recursion_plumbing` split (`infra_78_coherent_chain_engine` **done** ([`ChainEngine.lean`](AEC/Section7/ChainEngine.lean)), `infra_78_engine_matrix_instantiate` open; cycle 50: `infra_78_engine_matrix_instantiate` split (`infra_78_pair_chain_matrix` **done** ([`MatrixEngine.lean`](AEC/Section7/MatrixEngine.lean)), `infra_78_matrix_operators` open; cycle 51: `infra_78_matrix_operators` split (`infra_78_matrix_mark_ops` **done** ([`MatrixOperators.lean`](AEC/Section7/MatrixOperators.lean)), `infra_78_matrix_bookkeeping_ops` open; cycle 52: `infra_78_matrix_bookkeeping_ops` split (`infra_78_cand_coverage` **done**, coverage = all `S_i`-lists per the paper, `infra_78_rnext_closure` open; cycle 53: `infra_78_rnext_closure` **done** ([`RnextClosure.lean`](AEC/Section7/RnextClosure.lean): closure for the new pair, sizes, forward closure, continuity, pair closure, `S_i ≠ ∅`, requirements 1/2), closing `infra_78_matrix_bookkeeping_ops`, `infra_78_matrix_operators`, `infra_78_engine_matrix_instantiate` and `infra_78_recursion_plumbing`; `infra_78_recursion_outputs` now **open**; cycle 54: `infra_78_recursion_outputs` **done** ([`RecursionOutputs.lean`](AEC/Section7/RecursionOutputs.lean): seeds with base `X_0` and identity base map, (5) at every stage by induction incl. limits on the engine's cocone, `b ⊆ S_k`, `I_p ⊆ R_k`, failing-list property at every stage), closing `infra_78_matrix_recursion` and `infra_78_matrix_construction`; `infra_78_isolated_stage` now **open**; cycle 55: `infra_78_isolated_stage` split (`infra_78_isolated_stage_core` **done** ([`IsolatedStage.lean`](AEC/Section7/IsolatedStage.lean): Fodor contradiction for `cIdx`-lists, local character in the whole `ρ⁺`-union), `infra_78_isolated_stage_padding` open (shorter lists by padding / subtuple projection); cycle 56: `infra_78_isolated_stage_padding` **done** (pad with a point `p_i(x_i) ∈ S_i`, competitor padded with the same base point added to the fragment, injective diagram reindexing only), closing `infra_78_isolated_stage`; `infra_78_theta_shrink` now **open**; cycle 57: `infra_78_theta_shrink` split — `infra_78_theta_union` **done**, `infra_78_theta_chain` **open**, `infra_78_theta_free_identity` **open** (tied `IsTiedFreeMixed`); theta_shrink **blocked**; cycle 57b: `infra_78_theta_chain` **done** (+`infra_78_theta_chain_rc`), theta_shrink blocked on `infra_78_theta_free_identity`; cycle 58: `infra_78_theta_free_identity` **done** (tied), `infra_78_theta_shrink_inj` **done** (repetition-free `(b,c)`), `infra_78_theta_shrink_repeats` **open**, theta_shrink blocked on it; cycle 59: list-indexed requirement 2 → `infra_78_theta_shrink_repeats` **done**, `infra_78_theta_shrink` **done**, `infra_78_isolation_transfer` **open**; new open obligation `infra_78_theta_shrink_closure_level` (`λ ≤ σ` not implied by Lean `proposition_7_8` as stated); cycle 60: `infra_78_theta_shrink_closure_level` **done** via the better-closed existential tail `infra_78_closedTail` (paper: closure uniform in bounded arities, θ not fixed before the level; no hypothesis added to 7.8); cycle 61: `infra_78_isolation_transfer` split — `infra_78_isolation_over_A`, `infra_78_anchor_iso` **done**; `infra_78_marginal_anchor`, `infra_78_iso_rename` **open**; correction: the matrix level is chosen after θ, so λ ≤ σ is met by σ := λ; `infra_78_closedTail` remains the 7.8 tail (Lemma 7.6 closure at every θ < λ)))))))); open: `infra_78_bookkeeping_sets_instantiate`); blocked: `infra_78_bookkeeping_req1_high_cof`, `infra_78_bookkeeping_req2_high_cof`)); blocked: `infra_78_matrix_construction`, `infra_78_isolated_stage`, `infra_78_theta_shrink`, `infra_78_isolation_transfer`); the full claim stays tracked. **grokbot_02:** mixed-level tied freeness and Lemma 7.6 for `ν ≤ μ` are now proved (`infra_78_tied_free_lift_mixed` in `MixedTiedLift.lean`, `infra_78_lemma_7_6_mixed` in `MixedDescent.lean`); what remains is the `ρ⁺` matrix argument itself; its stationary combinatorics are done (`infra_78_stationary_combinatorics`: `infra_78_stationary_high_cof`, `infra_78_bounded_in_earlier_stage`, `infra_78_stationary_fixed_list`). **Audit (grokbot_02):** the untied `IsFreeFrom` is vacuous (`AEC/Audit/FreeFromVacuous.lean`: it holds whenever the restriction has an approximation sequence), so `lemma_6_11` and `proposition_6_13` were demoted to degenerate/NOT done (`proposition_6_13` is now restated with `IsTiedFree` and **done** in `AEC/Section6/LocalCharacterTied.lean`), and the fixed-list local-character contradiction is split off as open tip `infra_78_tied_local_character` (tied local character + base monotonicity), now **done** (`infra_78_tied_local`, with the testing reduction `infra_78_tiedFree_of_upTo`), so `infra_78_mixed_level_isolation` is open again. Follow-up audit: `proposition_6_12`, `lemma_6_17` and `infra_78_finite_continuity` also rest on the untied notion and were demoted to degenerate/NOT done (tied restatements proposed in `holes-graph.json`; `infra_78_finite_continuity` is now restated with `IsTiedFree` and **done**). Hard-edge counts in `holes-edges.txt` and `holes-graph.json` reconciled (4 file-only edges added to the JSON). Earlier notes: Proposition 7.8 shrinks a level-`κ` matrix `X_i ≤ Y_i` (`ρ⁺` stages, Fodor) to level-`λ` pairs `A ≤ U` and applies Lemma 7.6 with `A` at level `λ < κ`; the Lean tied-freeness / move / descent infrastructure is same-level only (`infra_73_move_iso` is a structural iso). Needed: mixed-level tied freeness and Lemma 7.6 for `ν < μ`. `proposition_7_8` is **blocked** on it (and its Lean statement, over an arbitrary `WorkingScheme`, should first be restated for `SingleModelData`). **Done this round:** `infra_76_arbitrary_fragment` / `lemma_7_6_tied` ([`TiedDescent.lean`](AEC/Section7/TiedDescent.lean): English Lemma 7.6 for an arbitrary isolating fragment along a tied-free lift; symmetry of the tied answer `infra_76_tied_majority`, fragment = an approximation list of `tp(W/A)`). `infra_73_block_restriction` ([`BlockRestriction.lean`](AEC/Section7/BlockRestriction.lean): block presentation `A ≅ E(σ⁺ ×ₗ μ)`, `J₀` = sequence supports ∪ a `χ₀⁺` reservoir per block, placements of `q` and `q'` (Prop 4.9 with `χ^σ = χ`), a block `b` met by neither placement, `A* = E(J₀ ∪ b)` with `g : A ≅ A*` fixing the sequence, differing tests moved inside `b` into the reservoir); hence `infra_73_alt2_tied_marginal` and the unconditional English uniform shrink `proposition_7_3_uniform`. **Done this run:** `infra_610_tied_free_lift` ([`TiedFreeLift.lean`](AEC/Section7/TiedFreeLift.lean)), `infra_73_tied_of_isolated` (restated: `hMargFree : IsFreeLift` → `hMargTied : IsTiedFree` on the `u`-marginal; the old form was false), `infra_72_over_B_isolation`, `lemma_7_2` (English form `lemma_7_2_tied`), `objectOfEmptyChain` sorry removed (`lemma_5_4` gains `hObj`). `lemma_7_6` done (English form `lemma_7_6_tied`). `proposition_7_5` stays done. `infra_78_finite_continuity` done (Def 7.7 for finite marks via the tied Prop 6.13).

**Definition 5.2 repairs (made for Proposition 5.6).** The planned statement of Proposition 5.6 (a working package with an object at every eligible level) was refutable from the definitions; each obstruction was checked in Lean before the repair.
1. `WorkingScheme.diagram_iso` is now for lists with `#α < μ`, and `WorkingScheme.diagram_preserved` for lists with `#α < μ` and `#α < ν` (`AEC/Section5/WorkingScheme.lean`). Unbounded, the two fields applied to the list of all occurrences of an object made every permitted arrow between objects at one level vertexwise bijective; the stable diagram `D` only controls bounded lists. `diagram_refl`, `diagram_symm`, `diagram_trans`, `diagram_reindex`, `diagram_restrict`, `diagram_empty` are unchanged.
2. `IsSaturated.saturated` now assumes `∀ i, ext (Sum.inl i) = base i` (`AEC/Section5/PackageClauses.lean`): the witness extends the list whose diagram is that of the actual list. Before, `ext` was unrelated to `base` and `xs`, and the clause failed for a constant `ext` over an injective `xs`.
3. `HasChainUnions.union` now assumes the cocone condition `∀ i j, SystemArrow.comp (le i j) (toZ j) = toZ i` in its universal property (`AEC/Section5/PackageClauses.lean`). This repair was not planned: after 1 and 2 the statement was still refutable, since for a two-element constant family the clause identified any two permitted arrows `X → Z`, which with mixed downward closure refutes every package that has an object.

Callers: `namedWorkingScheme` now takes `hι : #ι < μ0`, `hTail : ∀ μ ∈ T, μ0 ≤ μ`, `hinf : ∀ μ ∈ T, ℵ₀ ≤ μ` (a bounded list together with the names is bounded); `named_index_lt_of_tail` and `sum_mk_lt_of_lt` moved to `NamedWorkingScheme.lean`. Props 5.7, 5.8, 5.9 remain proved without `sorry`.

**Known residual in `HasChainUnions`.** The clause quantifies over arrows `le i j` for *every* ordered pair `(i, j)`, composing strictly, so its families consist of mutually inverse isomorphisms; with the cocone condition the clause holds in every scheme (take `U := obj i₀`). A faithful clause would index `le` over `i ≤ j` in a directed order. It was left unchanged (minimal repairs); the real content for single models is `SingleModelData.exists_directed_union`. Re-index the clause when Sections 6–11 first need a chain union.

**Lemma 6.1 is done, with a repaired statement** (`AEC/Section6/ParameterOrbits.lean`). The bare-scheme statement was refutable (`DiagramEq` may be equality of lists). Assuming a working package with presentations is not enough: `IsWorkingPackage` and `HasPresentations` do not make the automorphisms of the vertex models, which Lemma 4.5 produces, structural isomorphisms of the scheme (counterexample pattern, not formalized: isomorphisms that preserve a colouring by more than `χ` colours). The statement now has:
1. `hiso : AssemblesStructIso W b` (new definition): at every object there is a set `B` of at most `b` occurrences such that strong vertex automorphisms fixing `B` and commuting with the specified maps are the vertex maps of a structural isomorphism. The English bound `b` and `hb : b + σ < χ` are kept.
2. `hχ : ls K + 2^(2^σ) ≤ χ`, the bound of Lemma 4.5, `hcat : ∀ μ ∈ W.eligible, Categorical K μ`, and `[CategoricalUnbounded K]`.
3. `hedge : ∀ i j, ¬ S.specified i j`: the shape has no specified map. Lemma 4.5 gives vertex automorphisms one vertex at a time, and they need not commute with the maps of a system. Any finite number of vertices is covered. A one-vertex hypothesis was not used: it is not needed, and it does not suffice for this proof (one vertex with a specified map to itself).

`IsWorkingPackage` and `HasPresentations` are not hypotheses; the proof does not use them. `hiso` holds for the Prop 5.6 scheme with `b = 0` (`SingleModelData.assemblesStructIso`, from `assemblesStructIso_bijective`) and for the Prop 5.7 named scheme with `b + #names` (`WorkingScheme.assemblesStructIso_named`). `SingleModelData.exists_parameter_orbit_reps` is the lemma for the Prop 5.6 scheme with no scheme hypothesis left. `proposition_5_6` does not export `hedge`, `hcat` or `hiso` for its existential scheme: callers of Lemma 6.1 use `SingleModelData.scheme` directly, or the statement of Prop 5.6 has to be extended. Shapes with specified maps remain open for Lemma 6.1 (they need orbits of system automorphisms, not of vertex automorphisms). Hard edge `4.5 → 6.1` added; Prop 6.3 is done (PlacedTester packaging); Lemma 6.4 is done; Lemma 6.5 is done (next paragraph).

**Lemma 6.5 is done, with a repaired statement** (`AEC/Section6/PlacedComparisons.lean`). The old Lean form had `SameGaloisType` (scheme amalgamation) on the left of the iff; that is Theorem 6.6, and English Lemma 6.5 says its argument "does not require an amalgamation relation on types". Its `g` was only monotone (the iff fails for small `g`), and a bare `WorkingScheme` has no presentation in which to place a tuple. The statement is now at the level of a presentation, like Prop 6.3 and Lemma 6.4: `hL : ClosedLevel K E D g μ`, `I` a well-order of size `μ`, `A = E(I)`, and tuples `d₀`, `d₁` of length at most `σ < μ` in strong `μ`-extensions `B₀`, `B₁` of `A`. It has three clauses:
1. existence: some placement over `I` lifts the bounded diagrams of `d₀` (`Placement.LiftsBounded`), from `exists_boundedDiagramLift` (Lemma 4.10);
2. uniqueness: two such placements agree over all of `A` (`Placement.AgreeOn … Set.univ`), from `Placement.LiftsBounded.agreeOn_univ`. This clause is not in the planned statement; it is the English sentence "unique as a diagram over all of `A`";
3. testing: for lifts `P₀` of `d₀` and `P₁` of `d₁`, `P₀.AgreeOn E D P₁ Set.univ` iff the diagrams of `d₀` and `d₁` agree at the bounded levels `ρ < μ` over all `p : β → A` with `#β ≤ g σ + ls K` (the right side of Theorem 4.11 (2)). `←` is `agreeOn_univ_of_tests` (the placed tester). `→` is new, `Placement.LiftsBounded.same_of_agreeOn`: equal comparisons make `P₀` lift `d₁` as well (`Placement.LiftsBounded.of_agreeOn`), so both tuples have the diagram of its placed tuple; it holds for every bounded query, without the bound on `#β`.

`σ` is any infinite bound on the length, in place of `|v| + ℵ₀`. The separate hypothesis `hg : PlacedTester K E D g` of the planned statement is omitted, since it is the field `hL.tester`. `hs₁ : K.Strong incl₁` is kept but not used by the proof (a comparison of `d₁` is a hypothesis of clause 3). The last sentence of the English statement (other natural parameter layouts) is not formalized: `NaturalParameterLayout` has no placement data. Hard edges `4.10 → 6.5`, `4.8 → 6.5` and `6.3 → 6.5` added (the English proof says Proposition 6.3 identifies the full placed comparisons; in Lean its `PlacedTester` is the tester of `ClosedLevel`); `6.4 → 6.5` stays hard (the English proof applies Lemma 6.4, and the Lean proof reaches the same `compact_placement` through Lemma 4.10). Theorem 6.6 is done (next paragraph). By hard edges alone `lemma_5_4`, `lemma_5_5`, `proposition_5_8`, `proposition_5_9` and `lemma_6_1` do not reach the apex (`lemma_6_1` has only the soft edge to `proposition_6_3`); the header of `holes-edges.txt` now says so.

**Theorem 6.6 is done, with a repaired statement.** The old Lean form quantified over a bare `WorkingScheme` with unconstrained `g` and ad-hoc vertex matching (`SameGaloisType` / scheme amalgamation), which is refutable. It is now the presentation-level packaging of `ClosedLevel.amalgamation` and `ClosedLevel.tuple_amalgamation_iff` under `hL : ClosedLevel K E D g μ`: strong `μ`-extensions of a `μ`-model amalgamate, and an amalgam identifying two bounded tuples exists iff their diagrams agree on parameter queries of size at most `g(σ) + ℓ` at levels `ρ < μ`. The English ω-tower / Lem 6.4–6.5 argument is already the engine of Theorem 4.11 (2); Section 6 numbering packages that. Hard edge `4.11 → 6.6`; `6.5 → 6.6` softened (English narrative). Corollary 6.7 is done (next paragraph).

**Corollary 6.7 is done, with a repaired statement** (`AEC/Section6/LargerLevelRealization.lean`). The old Lean form quantified over a bare `WorkingScheme` (`Tail` / `SystemArrow` / `permitted`) with no closed levels, strongness, sizes or testing bound for the Theorem 4.11 engine to use, and it had neither the prescribed tuple nor the type clause of the English statement. It is now at the level of a presentation, like Theorem 6.6, under two closed levels `hν : ClosedLevel K E D g ν`, `hμ : ClosedLevel K E D g μ`, `ν < μ`, for a strong `f : A → B` of `ν`-models and a strong `i : A → N` into a `μ`-model. It has three clauses:
1. realization: a strong `F : B → N` with `F ∘ f = i` (`exists_strong_embedding_into_larger_base`, the empty tuple in clause 2);
2. prescribed tuple: for `d : α → B`, `z : α → N` with `#α < ν`, if the diagrams of `(d, f p)` and `(z, i p)` agree at the bounded levels `ρ < ν` over all `p : β → A` with `#β ≤ g(#α ⊔ ℵ₀) + ls K`, there is such an `F` with `F ∘ d = z` (`exists_strong_embedding_into_larger`);
3. actual `ν`-types: a tuple `x : α → N` with `#α < ν` lies in a strong `ν`-submodel `B'` of `N` containing `A`, and the diagrams of `(x, i p)` in `N` and of its copy in `B'` agree at every bounded level `ρ < ν` (`exists_actual_nu_type`: exact-size strong hull, coherence, `D.of_strong`).

Proof of clause 2. Identify `N` with its chart `E(Below μ)` (categoricity at `μ`). The images of `A` and `z` are at most `ν` terms, so they lie in `N₀ = E(S)` for a suborder `S ⊆ Below μ` of size `ν` (`exists_suborder_cover`), and `A → N₀` is strong by coherence. `B` and `N₀` are `ν`-sized strong extensions of `A` whose tuples pass the tests, so Theorem 4.11 (2) at `ν` (`ClosedLevel.exists_tuple_amalgam`) gives a `ν`-sized amalgam `P` over `A` identifying `d` with `z`. Now `N₀ → N` is an order map of the presentation and `μ ≥ t(ν)` is a categoricity cardinal, so the countable tower of Theorem 4.11 at the source level `ν` (`exists_strong_embedding_over`, with target chart `J = Below μ`) embeds `P` into `N` over `N₀`; the target is not enlarged. The English proof runs the exhaustion of Theorem 6.6 directly into `N`: it places each new tuple in a chart of `N` and uses saturation at `μ` to realize the joint diagram of the placed tuple, `A` and the previously assigned list back in `N`. That saturation step is not formalized. A direct Lean version by lift extensions was tried and not closed: a lift found over the chart of `A` lives in a presentation `E(J₁)`, and `D.exists_transport` into `N` matches the previously assigned list but not the image of `A`; fixing all of `A` would take a comparison of length `ν` between its images in `N` and in `E(J₁)`, and `D.of_strong` from the `ν`-model `A` does not give one (`t(ν) > ν`). Passing through `N₀ = E(S)` makes the inclusion into `N` an order map, where the level-`ν` comparisons of Theorem 4.11 apply. Hard edge `4.11 → 6.7`; `6.6 → 6.7` softened (the English proof reuses the exhaustion of Theorem 6.6; the Lean proof calls `ClosedLevel.exists_tuple_amalgam` and `exists_strong_embedding_over`, not `theorem_6_6`). Soft edge `corollary_6_7 → lemma_6_9` (English 6.9 does not use Cor 6.7). Theorem 6.10 is unblocked (hard `lemma_6_9 → theorem_6_10`).

**Lemma 6.9 is done for `SingleModelData`.** The chain is `infra_69_recursion_tail`, then `infra_69_assemble` at a same-level tuple `p.ν = μ`. Theorem 6.10 is restated the same way. `stationary_free_extension_exists` packages `IsFreeLift` by amalgamating `p`'s host with `B` and pushing majority values along the `B` leg. A single head in `B` for every parameter list is retired (`qPres_empty_joint_on_I`, `preserves_atomic`). Per-query realization is `qPres_empty_free`. Demoted: `same_head`. Soft-pad placeRoot / global `placement_to_B` stay retired. Majority uniqueness is proved. No constant-family alternate.

**Lemma 6.11 has a sorry-free same-level `SingleModelData` proof (demoted grokbot_02: degenerate, untied `IsFreeFrom` conclusion is vacuous).** `infra_611_fresh_code` builds a Lemma 6.9 code for `p = q.restrict`. The given sequence and that code meet in `infra_611_bridge` (`infra_610_majority_eq_type`, `infra_610_majority_unique`). `infra_611_code_majority` transports the majority onto `q ↾ Z`. Parameter queries are moved by `infra_610_move_query` (`infra_611_image_agree`); `infra_610_same_galois` is the testing criterion. `IsFreeFrom` is that `IsFreeLift`. Mixed `ν < μ` is deferred. Proposition 6.12 is done for same-level existence and anchored independence. Proposition 6.13 (**demoted grokbot_02: degenerate, its untied `IsFreeFrom` conclusion is vacuous**) has sorry-free same-level local character and continuity (`SameLevelChain`, stage-trapped Lemma 6.9 code, `infra_611_isFreeFrom`, `infra_613_freeFrom_trans`). Hard board edges into §7: `proposition_7_8`, `lemma_7_11`, `theorem_7_13` (Def 7.7 / local character). Soft only to `proposition_6_15`. Mixed levels stay deferred. Proposition 6.15 is done for the two-sided strip (`G = P.E`); `infra_615_terminal` is the one-sided specialization. Corollary 6.16 is done for `SingleModelData` (μ blocks on `lvlOrder μ ×ₗ (ℕ ×ₗ lvlOrder μ)`, middle-strip exhaustion postcomposed back onto `A`). Lemma 6.17 has a sorry-free mixed `ν ≤ μ` proof (`DescentRetraction.lean`) but is demoted (grokbot_02: untied `IsFreeLift` conclusion, degenerate). `infra_610_tied_free_lift` done. Open tip: `infra_78_mixed_level_isolation` (blocks `proposition_7_8`). Lemma 7.2 English-complete (`lemma_7_2_tied`); Prop 7.3 English uniform green (`proposition_7_3_uniform`); Lemma 7.6 English green (`lemma_7_6_tied`); Path A Lean Results stay green.

**Wired (intended use, reach apex):** `5.6 → 9.3, 10.2`; `5.7 → 9.3, 10.6, 10.8`;
`2.3 → 1.2`; `3.11 → 4.2, 5.8`; `4.2 → 4.9, 4.10, 4.11`; `4.3 → 4.10, 4.11`; `4.5 → 6.1`; `4.6 → 4.9`; `4.7 → 4.8, 12.5`; `4.8 → 4.10, 4.11, 6.3, 6.5`; `4.10 → 4.11, 6.5`; `6.3 → 6.5`; `6.4 → 6.5`; `4.11 → 5.6, 6.6, 6.7`; `infra_69_place_on_fills → infra_69_assemble → 6.9` (hard; 6.9 done for `SingleModelData`); `infra_610_move_query → infra_610_free_root / infra_610_param_freeing_qPres → infra_610_chart_support → infra_610_moved_majority → infra_610_root_majority + infra_610_root_galois → infra_610_chart_prescriptions → infra_610_place_prescriptions → infra_610_majority_of_placement → infra_610_majority_prescription → infra_610_place_on_B → stationary_free_extension_exists → 6.10` with `infra_610_majority_matches_root → infra_610_majority_prescription` and `infra_610_galois_tests_of_placement → infra_610_majority_prescription` with `infra_610_closed_level → infra_610_same_galois → infra_610_isFreeLift_same_galois` (hard restore tip; majority path soft on same_galois; E5 tipport / moved_majority / root_majority done; E5d′/E5e reflected done; `IsFreeLift` majority-only)
Full hard-edge list: [`holes-edges.txt`](holes-edges.txt). Target: every Results/paper
node reaches Thm 1.2 or 1.3; completed work should admit dead-code analysis of each edge.

| Decl | Title | Location |
|------|-------|----------|
| `theorem_3_11` | Theorem 3.11 | `AEC/Section3/Results.lean` (**done**: no `sorryAx`; recurring-profile pigeonhole `exists_asymmetric_common_setup` in `ReversalKill.lean`, Prop 3.9 alignment, `θ⁺ · a^θ` kill `exists_killed_copy` in `RenamingKill.lean` via chains of strong self-maps `selfChainRec`) |
| `proposition_4_3` | Proposition 4.3 | `AEC/Section4/Results.lean` (**done**: `prop43_hull_back_and_forth` in `Prop43BAF.lean`; hull back-and-forth on `HullMatch` stages, uses the new `StableDiagram.trans` field) |
| `lemma_4_5` | Lemma 4.5 | `AEC/Section4/Results.lean` (**done**: no `sorryAx`; mixed S⊕new occupancy closed in `fingerprint_same_order_and_occupancy`) |
| `lemma_4_6` | Lemma 4.6 | `AEC/Section4/BlockInterchange.lean` (**done**: English tree/repeat/orbit via `BlockRegions` + `lemma_4_5_with_E`; `DisjointBlockSwap` packaging is degenerate) |
| `lemma_4_7` | Lemma 4.7 | `AEC/Section4/Results.lean` (**done**: `type_u_witness_set_param`) |
| `proposition_4_8` | Proposition 4.8 | `AEC/Section4/Results.lean` (**done**: no `sorryAx`; `g σ = max ℵ₀ σ`, test set = joint support `testingSet`; `sameNaturalDiagram_restrict_iff` via the cut-lex amalgam `exists_linearOrder_amalgam` in `UniformTesting.lean`. Statement changes: `DiagramsDifferOnSubset` now compares the restrictions of the given placements, and the hypothesis `ℵ₀ ≤ σ` was added since `StableDiagram.of_strong` is only available for infinite `σ`) |
| `proposition_4_9` | Proposition 4.9 | `AEC/Section4/Results.lean` (**done**: no `sorryAx`; English support-profile obstruction `compact_placement` in `CompactPlacement.lean`: profiles over `S_X` (`SameProfile`, `SupportProfile.ofTerms`, at most `χ` codes `mk_profileCode_le`), no-event continuations `exists_inert_continuation`, no-event comparison by Lemma 4.6 on the slots `sameNaturalDiagram_of_sameProfile_noEvent`, local realizability by Prop 4.2 `exists_local_placement`, `σ⁺` stages with at most `σ` new events. Statement changes: added `[CategoricalUnbounded K]`, `ℵ₀ ≤ σ`, the natural-parameter clause `hnat` and the coherence clause `hcoh`; possibility needs no hypothesis since the prescription for `p` is the diagram of the tuple `q p` of `E(I)`) |
| `lemma_4_10` | Lemma 4.10 | `AEC/Section4/Results.lean` (**done**: no `sorryAx`; `boundedDiagramLift` in `BoundedDiagramLift.lean`: cofinal `χ = 2^(κ ⊔ σ)`, prescription `(φ ∘ d, p)` for a strong `φ : B → E(I)` fixing `p` (`exists_paramFixing`), `compact_placement` at `χ` (`exists_placement_lifting`), agreement of two lifts on `≤ g(σ)` positions (`agreeOn_of_lifts`) and hence everywhere by the placed tester, uniqueness `Placement.LiftsBounded.agreeOn_univ`, restriction `Placement.LiftsBounded.reindex`; the placed tester is the English Prop 4.8 over the base, `exists_placedTester` in `PlacedTesting.lean` (`FrozenData`, `Layout`, Lemma 4.7), exposed as `proposition_4_8_over_base`. Statement changes: the old statement was vacuous (each test clause assumed `D.t μ ≤ Model.card B` with `Model.card B = μ < D.t μ`); the lift clauses are now at bounded levels `ρ < μ`, `J` is produced with `D.t μ ≤ ‖E(J)‖`, uniqueness is the level-`μ` comparison over all of `A`; added `[CategoricalUnbounded K]`, `hcat : Categorical K μ`, `ℵ₀ ≤ σ`, `hg : PlacedTester K E D g`) |
| `theorem_4_11` | Theorem 4.11 | `AEC/Section4/Results.lean` (**done**: no `sorryAx`; `S` = closure points `μ > ℓ` of `{t, g}`, unbounded by `exists_closurePoint_ge` and categorical by Prop 4.3 (`categorical_of_closurePoint`) in `ClosedLevels.lean`. `ClosedLevelAmalgam.lean`: `A ≅ E(I)`, `I` of order type `μ`; `G = E(J)` of a categoricity size `≥ t(μ)`; `LiftsTuple` (a tuple of `E(J)` lifting the bounded diagrams over `A`), one step `exists_lift_extension` (Lemma 4.10 lift, uniqueness at level `μ`, transport into `G` by `StableDiagram.exists_transport`), countable tower of small strong submodels `exists_strong_tower`, each lifted stage strong by `to_strong` (`exists_strong_of_liftsTuple`), union `exists_strong_of_nat_exhaustion`, giving `exists_strong_embedding_over` and the amalgams `exists_amalgam_of_common_lift` / `exists_amalgam_of_agreeOn`; clause 2 from the placed tester `agreeOn_univ_of_tests` and necessity `StableDiagram.same_of_amalgam`. `ClosedLevelTypes.lean`: clauses `ClosedLevel.amalgamation`, `ClosedLevel.tuple_amalgamation_iff`, `ClosedLevel.singleton_types`; singleton codes = label + cuts of the finite support in `I` (`Placement.singletonCode`, `mk_singletonCode_le`, `Placement.AgreeOn.of_sameProfile_univ`). Statement changes: added `[CategoricalUnbounded K]`, `E : OrderPresentation K`, `hg : PlacedTester K E D g` (replacing monotone `g`); clause 2: added `ℵ₀ ≤ σ`, and the old right side, vacuous under `D.t μ ≤ Model.card Bᵢ`, is now the tests at the bounded levels `ρ < μ` over **all** parameter lists `p : β → A` with `#β ≤ g σ + ls K` (`β` is quantified inside the iff: with one fixed `β` the iff fails for small `β`; `+ ls K` because `PlacedTester` bounds positions of `I`, and `≤ g(σ)` positions support `≤ g(σ) + ℓ` elements); clause 3: the old form compared `x, y ∈ A` under `g₀ = g₁` on `A`, which forces `x = y` and is satisfied by any injection `A → μ`; now `code B f x` for elements of all `μ`-extensions `(B, f)` of `A`, with equal codes iff an amalgam over `A` identifies them (the old form is the case `B₀ = B₁ = A`)) |

Section 4 is complete: Theorem 4.11, its last hole, is done (hard deps 4.2, 4.3, 4.8, 4.10 closed).

### L1 — Section 5 after diagrams (0 open)

Proposition 5.6 is done (single-model working package on the closure points of `{t, g}` above `ℓ`). The former seed-object hole `objectOfEmptyChain` is closed: it now takes the hypothesis `hObj : ∀ μ hμ, Nonempty (W.Object μ hμ)` (the existence half of Definition 5.2(2), not recorded by `HasPresentations`), which `lemma_5_4` takes and `proposition_5_6` supplies for single models. Section 5 has no `sorry`.

| Decl | Title | Location |
|------|-------|----------|
| `proposition_5_6` | Proposition 5.6 | `AEC/Section5/Results.lean` (**blocked** on `fid_523_natural_term_diagrams` (CASCADE-BLOCKED); proof sorry-free, was done: no `sorryAx`; `SingleModelData.scheme` in `SingleModelScheme.lean` and `SingleModelData.isWorkingPackage` in `SingleModelPackage.lean`. One vertex; objects at `μ` = `K`-structures on the carrier `μ.ord.ToType` in `K` (`SMObject`); arrows = strong maps; eligible = closure points of `{D.t, g}` above `ls K`; `E` from `exists_orderPresentation_of_categoricalUnbounded`, with `CategoricalUnbounded K` from `D`. `DiagramEq` compares two lists by `D.same` inside the presentation `E(ρ)` at every eligible `ρ` above both levels and the length, after canonical charts (`chart`, `push`); for lists bounded at both levels it is `D.same` in the models (`diagramEq_iff_sameD`); `diagram_iso` by Prop 4.3. Saturation `exists_saturation`: a Prop 4.3 automorphism of `E(max μ ν)` moves the base of the witness onto the actual list, then a strong hull of size `μ`. Statement changes: inputs stay `(K) (D) (g)`; the conclusion is now `∃ S W, IsWorkingPackage W ∧ HasPresentations W W.template ∧ (∀ μ hμ, Nonempty (W.Object μ hμ)) ∧ Nonempty S.Vertex ∧ Subsingleton S.Vertex ∧ (∀ κ, ∃ μ, κ ≤ μ ∧ μ ∈ W.eligible) ∧ ∀ μ ∈ W.eligible, IsClosurePoint {D.t, g} μ`, the hypotheses that Proposition 5.7 consumes. Needed the Definition 5.2 repairs above. Feeds Thm 9.3, Prop 10.2) |
| `infra_single_model_scheme` | Single-model WorkingScheme | `AEC/Section5/SingleModelScheme.lean` (**done**: `oneVertexShape`, `SMObject`, `SingleModelData`, `SingleModelData.DiagramEq`, `SingleModelData.scheme`; no `sorry`) |
| `infra_single_model_package` | Single-model package clauses | `AEC/Section5/SingleModelPackage.lean` (**done**: `nonempty_object`, `hasPresentations`, `hasMixedDownward`, `isSaturated`, `satisfiesExhaustion`, `hasChainUnions`, `isWorkingPackage`, `exists_directed_union`; no `sorry`) |
| `proposition_5_7` | Proposition 5.7 | `AEC/Section5/Results.lean` (**blocked** on `fid_523_natural_term_diagrams` (CASCADE-BLOCKED); proof sorry-free, was done: no `sorryAx`; re-proved Nov 26 with Def 5.2(2) in `IsWorkingPackage` via `infra_57_named_term_presentations`; `exists_named_realization_of_arrow` via `wellOrder_arrow` + `diagram_preserved` in `NamedRealizationExistence.lean`; packaged with `namedWorkingScheme` / `isWorkingPackage_namedWorkingScheme` on `eligibleTail (μ0 ⊔ ℵ₀)`; the named scheme takes `#ι < μ0` and the tail bounds after the Definition 5.2 repairs) |
| `infra_57_named_term_presentations` | Prop 5.7, presentation clause (Def 5.2(2)) for the named package | [`Results.lean`](AEC/Section5/Results.lean) (**done**, cycle 561: `WorkingScheme.hasTermPresentations_named` in `NamedPresentation.lean`, template `H ↦ F(I0 ⊕ₗ H)` with split labels `TermTemplate.FiniteSupport.withFixedSupport`) |
| `WorkingScheme.isWorkingPackageCore_withTemplate` | Prop 5.7 proof: replacing the template (withTemplate) keeps the four non-presentation clauses; the named scheme gets template F.withFixedSupport I0 | [`NamedPresentation.lean`](AEC/Section5/NamedPresentation.lean) (**done**, cycle 560) |
| `TermTemplate.FiniteSupport.withFixedSupport` | Prop 5.7 proof: split labels over J make H ↦ F(J ⊕ₗ H) a finite-support term template (Def 5.2(2) term data for the named template; splitPattern, splitPos_pair) | [`FixedSupportTerms.lean`](AEC/Section5/FixedSupportTerms.lean) (**done**, cycle 559) |
| `splitRealize_map` | Prop 5.7 proof: split-label realization in F(J ⊕ₗ H) is surjective (splitRealize_surjective) and substitution along H ↪o H' is F(id ⊕ f) (splitRealize_map) | [`FixedSupportTerms.lean`](AEC/Section5/FixedSupportTerms.lean) (**done**, cycle 558) |
| `exists_split` | Prop 5.7 proof: every increasing list on J ⊕ₗ H splits as fixed J-positions then H-positions (SplitLabel, splitPos, splitPos_strictMono, sumLexEmbedRight_splitPos); first piece of the split-label finite supports of F(J+H) | [`FixedSupportTerms.lean`](AEC/Section5/FixedSupportTerms.lean) (**done**, cycle 557) |
| `infra_template_fixed_support` | Template F(J+H) | `AEC/Section5/TermTemplate.lean` (**done**: `withFixedSupport`, `sumLexEmbedRight` / `sumLexEmbedLeftIncl`, `fixedSupportArrow`) |
| `infra_eligible_reclass` | Convention 5.3 tails / Lim | `AEC/Section5/EligibleSubclass.lean` (**done**: `eligibleTail`, `EligibleSubclass.tail` / `lim` / `aboveNamingThreshold`) |
| `infra_named_working_scheme` | Named WorkingScheme ctor | `AEC/Section5/NamedWorkingScheme.lean` (**done**: `WorkingScheme.IsStructIso` + `namedWorkingScheme` packer; no `sorry`) |
| `infra_named_working_package` | Named package transfer | `AEC/Section5/NamedPackageTransfer.lean` (**done**: `isWorkingPackage_namedWorkingScheme`; no `sorry`) |
| `objectOfEmptyChain` | Seed object at eligible level | `AEC/Section5/Results.lean` (**done**: takes `hObj` instead of a `sorry`; `lemma_5_4` gains `hObj`; `infra_69_present_padded`/`infra_69_chart_iso` use `A` itself and no longer call `lemma_5_4`) |
| `proposition_5_8` | Proposition 5.8 | `AEC/Section5/Results.lean` (**done**: Lean residual via `diagram_iso` + `structural_iso`) |

### L2 — Section 6 unlock (Lem 6.9 infra board + package)

Waits on Section 5 working package. Lean: later Results import this module.

| Decl | Title | Location |
|------|-------|----------|
| `lemma_6_1` | Lemma 6.1 | `AEC/Section6/Results.lean` (**done**: no `sorryAx`; `WorkingScheme.exists_parameter_orbit_reps` in `ParameterOrbits.lean`: Lemma 4.5 at each vertex over the parameters and the exceptional occurrences (`exists_vertexwise_orbit_reps`), `AssemblesStructIso`, `W.diagram_iso` for the list of length `≤ χ < μ`; tail = eligible levels above `χ` and the threshold of Lemma 4.5. Statement changes: added `[CategoricalUnbounded K]`, `hedge`, `hcat`, `hχ`, `hiso : AssemblesStructIso W b`; `b` and `b + σ < χ` kept; see the paragraph above) |
| `proposition_6_3` | Proposition 6.3 | `AEC/Section6/Results.lean` (**done**: no `sorryAx`; `exists_layoutTestingFunction` in `LayoutTesting.lean` packages `exists_placedTester` as `TestingFunction layout` with `g.g σ = max σ g0 σ`. Statement repair: dropped `SameGaloisType`/`Tail`/`WorkingScheme` (English placed comparisons; amalgamation is Lem 6.5); inputs `[CategoricalUnbounded K]`, `E`, `D`, `layout`. Softened false `6.1→6.3` and `6.3→6.4`; hard `4.8→6.3`, `4.7→6.3`) |
| `lemma_6_4` | Lemma 6.4 | `AEC/Section6/Results.lean` (**done**: no `sorryAx`; alias of `proposition_4_9` / `compact_placement`. Statement repair: presentation-level with `hnat`/`hcoh`; dropped bare `WorkingScheme` and unused `b`; `hχ = ls K + σ < χ`. Hard `4.9→6.4`) |
| `lemma_6_5` | Lemma 6.5 | `AEC/Section6/Results.lean` (**done**: no `sorryAx`; `placedComparisons` in `PlacedComparisons.lean`: `exists_placedComparison` (`exists_boundedDiagramLift`), `placedComparison_unique` (`Placement.LiftsBounded.agreeOn_univ`), `placedComparison_agree_iff_tests` (← `agreeOn_univ_of_tests`, → `Placement.LiftsBounded.same_of_agreeOn`). Statement repair: dropped `SameGaloisType`/`Tail`/`WorkingScheme` and the monotone-only `g`; presentation-level under `ClosedLevel K E D g μ`, with existence, uniqueness over all of `A`, and the testing iff at bounded levels `ρ < μ` with `#β ≤ g σ + ls K`. Hard `4.10→6.5`, `4.8→6.5`, `6.3→6.5`; `6.4→6.5` kept hard) |
| `theorem_6_6` | Theorem 6.6 | `AEC/Section6/Results.lean` (**done**: no `sorryAx`; packages `ClosedLevel.amalgamation` and `ClosedLevel.tuple_amalgamation_iff`. Statement repair: dropped bare `WorkingScheme`/`SameGaloisType`/unconstrained `g`; presentation-level under `ClosedLevel K E D g μ`. Hard `4.11→6.6`; soft `6.5→6.6`) |
| `corollary_6_7` | Corollary 6.7 | `AEC/Section6/Results.lean` (**done**: no `sorryAx`; `exists_strong_embedding_into_larger`, `exists_strong_embedding_into_larger_base`, `exists_actual_nu_type` in `LargerLevelRealization.lean`: chart `N ≅ E(Below μ)`, suborder `S` of size `ν` covering the images of `A` and the tuple (`exists_suborder_cover`), `ClosedLevel.exists_tuple_amalgam` at `ν`, then `exists_strong_embedding_over` at `ν` into the chart of `N`. Statement repair: dropped bare `WorkingScheme`/`Tail`/`SystemArrow`; presentation-level under `ClosedLevel` at `ν < μ`, with realization, prescribed tuple (tests `#β ≤ g(#α ⊔ ℵ₀) + ls K` at `ρ < ν`) and actual `ν`-types. Hard `4.11→6.7`; soft `6.6→6.7`) |
| `infra_55_one_point_cut` | Infra: one-point cut | `AEC/Section5/OrderPatternRealization.lean` (**done**) |
| `infra_55_enumerate_added` | Infra: enumerate added | `AEC/Section5/OrderPatternRealization.lean` (**done**) |
| `infra_55_pattern_realize` | Infra: pattern realize | `AEC/Section5/OrderPatternRealization.lean` (**done**: was `order_pattern_realized_over_old`) |
| `infra_69_present_padded` | Infra: present padded | `AEC/Section6/UniformApproximations.lean` (**done**) |
| `infra_69_chart_iso` | Infra: chart iso | `AEC/Section6/UniformApproximations.lean` (**done**) |
| `infra_69_place_type` | Infra: place type | `AEC/Section6/UniformApproximations.lean` (**done**: placement ≤τ on the IsPadded well-ordered skeleton; that skeleton does not fill cuts) |
| `infra_69_pad_recursion` | Infra: σ⁺ profile recursion | `AEC/Section6/PaddedPlacement.lean` (**done**: `β₀`, `2^β+σ+b`, suprema at limits) |
| `infra_69_pad_recursion_closed` | Infra: recursion below the level | `AEC/Section6/PaddedPlacement.lean` (**done**: the hypothesis, not a `{D.t,g}`-closure theorem) |
| `infra_69_pad_exists_closed` | Infra: recursion-closed levels | `AEC/Section6/PaddedPlacement.lean` (**done**: cofinality-`ℵ₀` strong limits above one full recursion) |
| `infra_69_pad_downset` | Infra: down-set profile code | `AEC/Section6/PaddedPlacement.lean` (**done**: no `leastElt`; equal codes are `SameProfile`) |
| `infra_69_pad_count` | Infra: down-set profile count | `AEC/Section6/PaddedPlacement.lean` (**done**: at most `2^{\|S\|+σ+b}`) |
| `infra_69_pad_stage_card` | Infra: σ⁺ stage cardinals | `AEC/Section6/PaddedPlacement.lean` (**done**: stages and their union stay under the recursion) |
| `infra_69_pad_obstruction` | Infra: padded profile obstruction | `AEC/Section6/PaddedPlacement.lean` (**done**: `σ⁺` first-time events; reuses inert continuation, no-event comparison, event codes, local placement) |
| `infra_69_place_on_fills` | Infra: place on cut-filling chart | `AEC/Section6/UniformApproximations.lean` (**done**: under `infra_69_pad_recursion_closed`; one `Placement` over the padded chart lifting joints of size at most `max σ τ`) |
| `infra_69_shared_supports` | Infra: shared supports | `AEC/Section6/UniformApproximations.lean` (**done**) |
| `infra_69_cut_clusters` | Infra: cut clusters | `AEC/Section6/UniformApproximations.lean` (**done**) |
| `infra_69_separators` | Infra: separators | `AEC/Section6/UniformApproximations.lean` (**done**) |
| `infra_69_include_shared` | Infra: include shared | `AEC/Section6/UniformApproximations.lean` (**done**) |
| `infra_69_anchor_bound` | Infra: anchor bound | `AEC/Section6/UniformApproximations.lean` (**done**) |
| `infra_69_slot_assignment` | Infra: slot assignment | `AEC/Section6/UniformApproximations.lean` (**done**) |
| `infra_69_disjoint_regions` | Infra: disjoint regions | `AEC/Section6/UniformApproximations.lean` (**done**) |
| `infra_69_copy_cluster` | Infra: copy cluster | `AEC/Section6/UniformApproximations.lean` (**done**) |
| `infra_69_richness_arity` | Infra: richness arity | `AEC/Section6/UniformApproximations.lean` (**done**) |
| `infra_69_interpret_copies` | Infra: interpret copies | `AEC/Section6/UniformApproximations.lean` (**done**) |
| `infra_69_choose_supports` | Infra: choose supports | `AEC/Section6/UniformApproximations.lean` (**done**) |
| `infra_69_whole_block_diff` | Infra: whole-block diff | `AEC/Section6/UniformApproximations.lean` (**done**) |
| `infra_69_no_internal_hits` | Infra: no internal hits | `AEC/Section6/UniformApproximations.lean` (**done**) |
| `infra_69_lem61_off_hits` | Infra: Lem 6.1 off hits | `AEC/Section6/UniformApproximations.lean` (**done**: `SameNaturalDiagram` by `lemma_4_6_blockInterchange` on `ChartOffHit` / `CopyInterchange` in `OffHitBlock.lean`. Statement narrowed: the scheme sentence is `OffHitCopyDiagramEq`) |
| `infra_69_off_hit_diagramEq` | Infra: off-hit DiagramEq | `AEC/Section6/UniformApproximations.lean` (**done**: `OffHitCopyDiagramEq` on `SingleModelData`. `ChartOffHit.readCopy` is the occurrence reading of `movedJoint`; `Placement.Lifts`, `SameNaturalDiagram.same`, and `diagramEq_iff_sameD` give `D(vᵢ, Z) = p↾Z`. Caller supplies `hplaced` and `hread`) |
| `infra_69_hit_bound` | Infra: hit bound | `AEC/Section6/UniformApproximations.lean` (**done**) |
| `infra_69_finitary_exceptions` | Infra: finitary exceptions | `AEC/Section6/UniformApproximations.lean` (**done**) |
| `infra_69_subtuple_uniform` | Infra: subtuple uniform | `AEC/Section6/UniformApproximations.lean` (**done**) |
| `infra_69_uniformity_bounds` | Infra: uniformity bounds | `AEC/Section6/UniformApproximations.lean` (**done**) |
| `infra_69_assemble` | Infra: assemble approx seq | `AEC/Section6/UniformApproximations.lean` (**done** under `infra_69_pad_recursion_closed`: `present_padded`, chart equivalence, `place_on_fills`, `support_copy_sequence`) |
| `infra_69_recursion_tail` | Infra: recursion-closed tail | `AEC/Section6/UniformApproximations.lean` (**done**: eligible levels closed under `{D.t, g}` and under the `σ⁺` profile recursion at every smaller test size) |
| `infra_69_transfer_tuple` | Infra: push occurrences | `AEC/Section6/UniformApproximations.lean` (**done**: occurrence list along a carrier equivalence) |
| `infra_69_diagram_transport` | Infra: diagram transport | `AEC/Section6/UniformApproximations.lean` (**done** inside `P.scheme`: carrier equiv → permitted bijective arrow → `DiagramEq`) |
| `lemma_6_9` | Lemma 6.9 | `AEC/Section6/Results.lean` (**done** for `SingleModelData` on `infra_69_recursion_tail`, by `infra_69_assemble`) |
| `infra_610_move_query` | Infra: move query B→A | `AEC/Section6/StationaryFreeExtension.lean` (**done**: saturate over concat, `diagram_iso` pullback into `A`) |
| `infra_610_chart_of_B` | Infra: E5a chart of B | `AEC/Section6/StationaryFreeExtension.lean` (**done**) |
| `infra_610_choose_chi` | Infra: E5a′ power-fixed χ | `AEC/Section6/StationaryFreeExtension.lean` (**done**) |
| `infra_610_free_root` | Infra: E5a″ empty-good free-root | `AEC/Section6/StationaryFreeExtension.lean` (**done**) |
| `infra_610_param_freeing_qPres` | Infra: E5b legacy param-freeing q/hnat/hcoh | `AEC/Section6/StationaryFreeExtension.lean` (**done**; retired from support) |
| `infra_610_majority_qPres` | Infra: E5b majority-valued q/hnat/hcoh/hinr | `AEC/Section6/StationaryFreeExtension.lean` (**done**) |
| `infra_610_chart_support` | Infra: E5c support package | `AEC/Section6/StationaryFreeExtension.lean` (**done**: majority `qPres`, `χ = seq.τ`) |
| `infra_610_moved_majority` | Infra: E5d moved majority | `AEC/Section6/StationaryFreeExtension.lean` (**done**) |
| `infra_610_majority_matches_root` | Infra: E5d′ match majority to placed root | `AEC/Section6/StationaryFreeExtension.lean` (**done**: reflected `eB∘qPres`; `diagram_refl`) |
| `infra_610_root_majority` | Infra: E5d″ root majority field | `AEC/Section6/StationaryFreeExtension.lean` (**done**: packaging of `moved_majority`) |
| `infra_610_root_galois` | Infra: E5e placed-root Galois tests | `AEC/Section6/StationaryFreeExtension.lean` (**done**: reflected `eB∘qPres` RHS; majority transport; no Thm 6.6) |
| `infra_610_chart_prescriptions` | Infra: E5 assembler | `AEC/Section6/StationaryFreeExtension.lean` (**done**) |
| `infra_610_place_prescriptions` | Infra: E6 Lem 6.4 place prescriptions | `AEC/Section6/StationaryFreeExtension.lean` (**done**: `proposition_4_9` + chart-root `TupleOver` over `B` with `q.ν = μ`) |
| `infra_610_majority_of_placement` | Infra: majority clause after placement | `AEC/Section6/StationaryFreeExtension.lean` (**done**: packaging of chart-root `hmajority`) |
| `infra_610_galois_tests_of_placement` | Infra: E7 Galois diagram tests | `AEC/Section6/StationaryFreeExtension.lean` (**done**: unfold chart-root packaging of `data.hgalois`) |
| `infra_610_majority_prescription` | Infra: E5–E7 assembler | `AEC/Section6/StationaryFreeExtension.lean` (**done**: amalgam `IsFreeLift`) |
| `infra_610_place_on_B` | Infra: place majority on B | `AEC/Section6/StationaryFreeExtension.lean` (**done**: packaging wrapper of `infra_610_majority_prescription`) |
| `infra_610_closed_level` | Infra: ClosedLevel for `P.g` | `AEC/Section6/StationaryFreeExtension.lean` (**done**: `ClosedLevel.of_closurePoint P.tester`; `SingleModelData` carries `PlacedTester`) |
| `infra_610_same_galois` | Infra: SameGaloisType free lift | `AEC/Section6/StationaryFreeExtension.lean` (**done**) |
| `infra_610_place_z_prop49` | Infra: Prop 4.9 z/hPlace package | `AEC/Section6/StationaryFreeExtension.lean` (**done**) |
| `infra_610_hPlace_empty` | Infra: empty hPlace z~qPres0 | `AEC/Section6/StationaryFreeExtension.lean` (**done**) |
| `infra_610_hPlace_full` | Infra: full hPlace joint | `AEC/Section6/StationaryFreeExtension.lean` (**done**) |
| `infra_610_qPres_inl_matches_empty` | Infra: qPres head ~ empty via hcoh | `AEC/Section6/StationaryFreeExtension.lean` (**done**) |
| `infra_610_placement_mu_hull` | Infra: μ-hull of chart∪z in E(J) | `AEC/Section6/StationaryFreeExtension.lean` (**done**) |
| `infra_610_pull_z_to_B` | Infra: pull zN into B | `AEC/Section6/StationaryFreeExtension.lean` (**done**) |
| `infra_610_transport_joint` | Infra: per-param transport joint into B | `AEC/Section6/StationaryFreeExtension.lean` (**done**) |
| `infra_610_qPres_empty_free` | Infra: type-good push realizes qPres on B | `AEC/Section6/StationaryFreeExtension.lean` (**done**: E4 majority uniqueness) |
| `infra_610_pull_root_agrees_free_ref` | Infra: per-query freeness wrapper | `AEC/Section6/StationaryFreeExtension.lean` (**done**: wrapper of `qPres_empty_free`) |
| `infra_610_placement_saturate_to_B` | Infra: per-query prescription on B | `AEC/Section6/StationaryFreeExtension.lean` (**done**: type-good push) |
| `infra_610_placement_root_on_B` | Infra: Lem 6.4 placement root on B | `AEC/Section6/StationaryFreeExtension.lean` (**done**: per query) |
| `infra_610_reflect_joint_eB` | Infra: reflect joint E(I)→B | `AEC/Section6/StationaryFreeExtension.lean` (**done**) |
| `infra_610_reflected_matches_chartRoot` | Infra: reflected prescription realized on B | `AEC/Section6/StationaryFreeExtension.lean` (**done**: per-query head) |
| `infra_610_place_z_as_free_lift` | Infra: Galois tests of p vs eB∘qPres | `AEC/Section6/StationaryFreeExtension.lean` (**done**: `hgalois`) |
| `infra_610_isFreeLift_same_galois` | Infra: IsFreeLift via amalgam | `AEC/Section6/StationaryFreeExtension.lean` (**done**: amalgam + majority transport) |
| `stationary_free_extension_exists` | Infra: free-lift existence | `AEC/Section6/StationaryFreeExtension.lean` (**done**: amalgam `IsFreeLift`) |
| `theorem_6_10` | Theorem 6.10 | `AEC/Section6/Results.lean` (**done** for `SingleModelData`) |
| `lemma_6_11` | Lemma 6.11 | `AEC/Section6/AverageDescentTied.lean` (**done**; no `sorry`. Restated to the full English `ν ≤ μ` with tied conclusion `IsTiedFreeMixed`; `ν = μ` by `infra_611_tied`, `ν < μ` by `infra_611_tied_mixed`. Old degenerate wrapper renamed `lemma_6_11_untied`) |
| `infra_611_tied` | Lemma 6.11 same level (tied) | `AEC/Section7/TiedLocalCharacter.lean` (**done**; no `sorry`) |
| `infra_611_tied_mixed` | Lemma 6.11 mixed `ν < μ` (tied) | `AEC/Section6/AverageDescentTied.lean` (**done**; no `sorry`: level-`ν` realization of `q ↾ A`, its mixed tied free lift, Theorem 6.6 at `μ`) |
| `proposition_6_12` | Proposition 6.12 | `AEC/Section6/ProductTied.lean` (**restated to the full English** with tied products `IsProductTied`/`IsFiniteProductTied`: existence, independence, symmetry, associativity, permutation invariance, projections, base change, across levels; **done** cycle 93, sorry-free: (2)–(7) restated to the actual-μ-type copy form per Cor 6.7 and proved. Old degenerate wrapper renamed `proposition_6_12_untied`) |
| `infra_612_tied_exists` | Prop 6.12 (1) existence | `AEC/Section6/ProductTied.lean` (**done**; no `sorry`) |
| `infra_612_tied_independence` | Prop 6.12 (2) independence | `AEC/Section6/ProductTied.lean` (**done** cycle 93: clause 2 restated to the English actual-μ-type form (Cor 6.7) — any μ-level copies of two products have one Galois type — and proved by `infra_612_tied_indep_copies`; the old common-top form was stronger than the English) |
| `infra_612_tied_indep_level_joints` | Prop 6.12 (2), joints at A's level, x/y any level | `AEC/Section6/ProductTied.lean` (**done**; no `sorry`) |
| `infra_612_tied_indep_copies` | Prop 6.12 (2), mu-level copies of joints at any level | `AEC/Section6/ProductTied.lean` (**done**; no `sorry`) |
| `infra_612_same_galois_left_large` | Thm 6.6 testing criterion, first host at any level | [`GaloisCrossLevel.lean`](AEC/Section6/GaloisCrossLevel.lean) (**done**, cycle 67; sub-presentation `E(I)` of the chart, level-`μ` amalgam, `exists_strong_embedding_over`) |
| `infra_612_exists_level_copy` | level-`μ` copy of a tuple hosted at any level (direct witness) | [`GaloisCrossLevel.lean`](AEC/Section6/GaloisCrossLevel.lean) (**done**, cycle 67) |
| `infra_612_galois_trans_cross_level_of_base_end` | Galois transitivity via a mu-level middle, one end at mu | [`GaloisCrossLevel.lean`](AEC/Section6/GaloisCrossLevel.lean) (**done**, cycle 67; `_right_base`, `_left_base`) |
| `infra_612_tied_indep_same_level` | Prop 6.12 (2) independence, single level | `AEC/Section6/ProductTied.lean` (**done**; no `sorry`) |
| `infra_612_tied_symmetry` | Prop 6.12 (3) symmetry | `AEC/Section6/ProductTied.lean` (**done** cycle 93: restated to the actual-μ-type copy form, `infra_612_tied_symm_copies` via `infra_612_tied_symm_core`; at-level case is a corollary) |
| `infra_612_tied_symm_level_joints` | Prop 6.12 (3) symmetry, joints at A's level | `AEC/Section6/ProductTied.lean` (**done**; no `sorry`) |
| `infra_612_tied_assoc` | Prop 6.12 (4) associativity | `AEC/Section6/ProductTied.lean` (**done** cycle 93: restated to the actual-μ-type copy form, `infra_612_tied_assoc_copies` via `infra_612_isProductTied_copy`; at-level case is a corollary) |
| `infra_612_tied_assoc_level_joints` | Prop 6.12 (4) associativity, products at A's level | `AEC/Section6/ProductTied.lean` (**done**; no `sorry`) |
| `infra_612_tied_finite` | Prop 6.12 (5,6) finite products | `AEC/Section6/ProductTied.lean` (**done** cycle 93: restated to the actual-μ-type copy form, partial products μ-types; `infra_612_finiteLevel_copy`) |
| `infra_612_tied_finite_perm_level` | Prop 6.12 (5) permutation invariance, products at A's level | `AEC/Section6/ProductTied.lean` (**done**; no `sorry`) |
| `infra_612_tied_finite_proj_level` | Prop 6.12 (6) projections, products at A's level | `AEC/Section6/ProductTied.lean` (**done**; no `sorry`) |
| `infra_612_tied_base_change` | Prop 6.12 (7) base change | `AEC/Section6/ProductTied.lean` (**done** cycle 93: restated to the actual-type copy form, `infra_612_tied_base_change_copies` via `infra_612_tiedFreeMixed_copy`) |
| `infra_612_tied_base_change_level_joints` | Prop 6.12 (7) base change, joints at base levels | `AEC/Section6/ProductTied.lean` (**done**; no `sorry`) |
| `proposition_6_13` | Proposition 6.13 | `AEC/Section6/LocalCharacterTied.lean` (**done**, honest tied restatement: local character `infra_78_tied_local` and continuity `infra_78_tied_continuity` with `IsTiedFree`; no `sorry`. Old untied wrapper renamed `proposition_6_13_untied` in `Section6/Results.lean`, degenerate) |
| `infra_78_tiedFree_trans` | Transitivity of tied freeness | `AEC/Section7/TiedLocalCharacter.lean` (**done**; no `sorry`) |
| `infra_615_terminal` | Infra: terminal fresh strip | `AEC/Section6/FreshStrip.lean` (**done**; demoted from false paper 6.15 close) |
| `proposition_6_15` | Proposition 6.15 | `AEC/Section6/Results.lean` (**done** for the two-sided strip, `G = P.E`; `FreshStrip.lean`) |
| `corollary_6_16` | Corollary 6.16 | `AEC/Section6/Results.lean` (**done** for `SingleModelData`: `μ`-indexed approximate retractions; `ApproxRetractionProof.lean`) |
| `lemma_6_17` | Lemma 6.17 | `AEC/Section6/DescentRetractionTied.lean` (**done**; no `sorry`. Restated to the English with tied conclusion `IsTiedFreeMixed`; proof via mixed Lemma 6.11 `infra_611_tied_mixed` and Corollary 6.7. Old degenerate wrapper renamed `lemma_6_17_untied`) |

(`lemma_6_14` is proved, widened to χ-indexed queries plus a fixed `T★`, and is a hard dependency of `proposition_6_15`. `lemma_6_1` is done and stays in the table for its statement changes.)

### L3 — Section 7 (4 sorry)

Lean: imports `AEC.Section6.Results`.

| Decl | Title | Location |
|------|-------|----------|
| `lemma_7_2` | Lemma 7.2 | `AEC/Section7/Results.lean` (**blocked** on `fid_72_mixed_sentence` (CASCADE-BLOCKED); proof sorry-free, was done: Path A `lemma_7_2`; English form `lemma_7_2_tied` via `infra_72_over_B_isolation` under tied-free `u`-marginal) |
| `proposition_7_3` | Proposition 7.3 | `AEC/Section7/Results.lean` (done: Path A dichotomy green; English uniform shrink `proposition_7_3_uniform` in `BlockRestriction.lean` = `proposition_7_3_uniform_of_block` + `infra_73_block_restriction`) |
| `proposition_7_5` | Proposition 7.5 | `AEC/Section7/Results.lean` (**blocked** on `proposition_7_3`, `infra_75_product_free_level` (CASCADE-BLOCKED); proof sorry-free, was done: clauses 1–2) |
| `lemma_7_6` | Lemma 7.6 | `AEC/Section7/Results.lean` (done: Path A push-only green; English arbitrary-fragment form `lemma_7_6_tied` in `TiedDescent.lean`) |
| `proposition_7_8` | Proposition 7.8 | `AEC/Section7/Results.lean` (**blocked** on `lemma_7_6`, `proposition_7_3` (CASCADE-BLOCKED); proof sorry-free, was done, cycle 67, statement unchanged: `infra_78_closedTail` + `infra_78_marginal_general_level`; no `sorryAx`); cycle 95: restated with the English "more generally" bounded-mark clause (Def 7.7 hypothesis), proved by `infra_78_general` |
| `theorem_7_9` | Theorem 7.9 | `AEC/Section7/Results.lean` (**blocked** on `proposition_7_8`, `infra_79_primeness_same_level`, `infra_79_existence`, `infra_79_primeness_mixed` (CASCADE-BLOCKED); proof sorry-free, was done; cycle 95: restated to include the English "More generally this holds for a bounded marginal satisfying Definition 7.7" clause (existence + embedding, ambient at any level `ν ≥ μ`), proved by `infra_79_existence_general` and bounded primeness; axioms clean) |
| `infra_79_existence` | Thm 7.9 existence of an all-dominated realization | [`RetractionPair.lean`](AEC/Section7/RetractionPair.lean) (**blocked** on `infra_79_existence_of_parts` (CASCADE-BLOCKED); proof sorry-free, was done, cycle 72; `infra_79_existence_of_parts` on `infra_79_tail` + `infra_79_retraction_pair`; statement `infra_79_existence_statement` unchanged) |
| `infra_79_primeness_same_level` | Thm 7.9 embedding into a same-level ambient | [`Theorem79.lean`](AEC/Section7/Theorem79.lean) (**blocked** on `proposition_7_5` (CASCADE-BLOCKED); proof sorry-free, was done, cycle 68; `infra_612_galois_trans_mid_any` + `infra_75_embed`) |
| `infra_79_primeness_mixed` | Thm 7.9 embedding into an ambient above the level of `X` | [`Theorem79.lean`](AEC/Section7/Theorem79.lean) (**blocked** on `infra_79_primeness_same_level` (CASCADE-BLOCKED); proof sorry-free, was done, cycle 69; level-`μ` copy `N0 → N`, `infra_612_galois_trans_last_base`, `infra_75_embed`) |
| `infra_612_exists_level_copy_arrow` | level-`μ` copy of a tuple with its arrow into the original host | [`Theorem79.lean`](AEC/Section7/Theorem79.lean) (**done**, cycle 69) |
| `infra_612_galois_trans_last_base` | Galois transitivity, last host at `μ`, first and middle at any level | [`Theorem79.lean`](AEC/Section7/Theorem79.lean) (**done**, cycle 69) |
| `infra_79_assemble` | Thm 7.9 from its parts | [`Theorem79.lean`](AEC/Section7/Theorem79.lean) (**done**, cycle 68) |
| `infra_612_galois_trans_mid_any` | Galois transitivity, ends at `μ`, middle at any level | [`Theorem79.lean`](AEC/Section7/Theorem79.lean) (**done**, cycle 68) |
| `infra_79_lift_isolate` | Thm 7.9 lift to a closed `λ > ν`, Prop 7.8 there with `θ = ν` | [`Theorem79Existence.lean`](AEC/Section7/Theorem79Existence.lean) (**blocked** on `proposition_7_8` (CASCADE-BLOCKED); proof sorry-free, was done, cycle 70; presentation arrow, `infra_78_tied_free_lift_mixed`, `infra_78_marginal_general_level`) |
| `infra_79_tiedFreeMixed_right_congr` | mixed tied freeness along a Galois type of the upper tuple | [`Theorem79Existence.lean`](AEC/Section7/Theorem79Existence.lean) (**done**, cycle 70) |
| `infra_79_descent` | Thm 7.9 descent: isolation over `A` to all-dominated over `A' + b'` | [`Theorem79Existence.lean`](AEC/Section7/Theorem79Existence.lean) (**blocked** on `lemma_7_6` (CASCADE-BLOCKED); proof sorry-free, was done, cycle 70; tied Lemma 6.17 + mixed Lemma 7.6 `infra_78_tied_descent_mixed`) |
| `infra_79_identify` | Thm 7.9 `φ : X ≅ A'` carrying the marginal of `b'` to `p` | [`Theorem79Existence.lean`](AEC/Section7/Theorem79Existence.lean) (**done**, cycle 70; `infra_78_tied_at_mixed` sequence + `infra_78_marginal_identify_level`) |
| `infra_79_existence_of_parts` | Thm 7.9 existence clause from tail + retraction pair | [`Theorem79Existence.lean`](AEC/Section7/Theorem79Existence.lean) (**blocked** on `infra_79_lift_isolate`, `infra_79_descent` (CASCADE-BLOCKED); proof sorry-free, was done, cycle 70; tail `infra_78_closedTail ∩ infra_615_closed`) |
| `infra_79_retraction_pair` | Thm 7.9 level-`ν` pair `A' ≤ U'` closed under `ν` Cor 6.16 retractions | [`RetractionPair.lean`](AEC/Section7/RetractionPair.lean) (**done**, cycle 72; `ν` of the `λ` Cor 6.16 retractions, `ω`-chain of `infra_78_mixed_ls_pair` stages (`Classical.epsilon`), `infra_78_factor_arrow` chain arrows, `infra_78_theta_union` over `ULift ℕ`) |
| `infra_79_tail` | Thm 7.9 tail: `infra_78_closedTail ∩ infra_615_closed` unbounded | [`Theorem79Existence.lean`](AEC/Section7/Theorem79Existence.lean) (**done**, cycle 71; witness `⨆ n, infra_78_closedTower P κ n` is in both sets by `infra_78_closedTower_sup_mem` (`ClosureLevel.lean`); no `ω`-sup closure assumed) |
| `lemma_7_11` | Lemma 7.11 | `AEC/Section7/Results.lean` (**blocked** on `theorem_7_9`, `infra_711_successor` (CASCADE-BLOCKED); proof sorry-free, was done, cycle 83; tied statement unchanged since cycle 73, matches the English; proof `infra_711_induction P (infra_711_successor P)`; `#print axioms`: propext, Classical.choice, Quot.sound) |
| `infra_711_tied_chain` | Def 7.10 tied list-linked chain | [`TiedListChain.lean`](AEC/Section7/TiedListChain.lean) (**done**, cycle 73; `free` = tied `tp(bᵢ/Mᵢ) = tp(bᵢ/A)^fr`) |
| `infra_711_limit` | Lemma 7.11 limit step | [`Lemma711Limit.lean`](AEC/Section7/Lemma711Limit.lean) (**done**, cycle 73b; stages below `j` as a `SameLevelChain` via `Ordinal.enum`, union `M_j`; second clause of the tied Prop 6.13) |
| `infra_711_successor` | Lemma 7.11 successor step | [`Lemma711Successor.lean`](AEC/Section7/Lemma711Successor.lean) **done** (cycle 83; `infra_711_successor` = `infra_711_successor_of_product` ∘ `infra_711_succ_product`, axioms clean) |
| `infra_711_succ_assembly` | 7.11 successor from the product over `Mᵢ` | **done** (cycle 80) |
| `infra_711_succ_product` | 7.11 successor: tied product of `tp(x/Mᵢ)`, `tp(bᵢ/Mᵢ)` | **done** (cycle 83; `infra_711_succ_product` from pair + base change, axioms clean) |
| `infra_711_succ_pair` | 7.11: `(x, bᵢ)` has tied products with selections below `i` | **done** (cycle 83; `infra_711_succ_pair`, axioms clean) |
| `infra_711_succ_base_change` | 7.11: products lift freely to `Mᵢ` | **done** (cycle 83; `infra_711_succ_base_change`, axioms clean) |
| `infra_711_succ_product_glue` | 7.11: product over `Mᵢ` from its parts | **done** (cycle 81) |
| `infra_75_product_free_level` | Prop 7.5(3) tied, actual coupling, level joints | [`ProductFreeLevel.lean`](AEC/Section7/ProductFreeLevel.lean) (**blocked** on `lemma_7_2`, `infra_75_free_eval_level` (CASCADE-BLOCKED); proof sorry-free, was done, cycle 80: `infra_75_product_free_level`; levels also closed at `infra_75_wide P σ`) |
| `infra_75_tests_reduction` | Prop 7.5(3) level: testing reduction | [`ProductFreeLevel.lean`](AEC/Section7/ProductFreeLevel.lean) (**done**, cycle 77; `infra_75_tiedFree_of_tests`, `infra_75_product_free_level_of_eval`; bounded tests via `infra_73_differing_test`, no amalgam) |
| `infra_75_free_eval_level` | Prop 7.5(3) level: free evaluation on bounded tests | **done** (cycle 80: glue of `infra_75_eval_product` + `infra_75_eval_project`) |
| `infra_75_eval_product` | 7.5(3) (i)-(iii): x has tied product with (b,Z) over X, every bounded test Z | **done** (cycle 80: `infra_75_eval_product` via `infra_75_product_extend`; level-μ amalgam + Lemma 7.2 tied, no large amalgam) |
| `infra_75_eval_project` | 7.5(3) (iv): symmetry + projection give free evaluation | **done** (cycle 79: `infra_75_eval_project` via `infra_75_eval_one`; symmetry at arity `infra_75_wide P σ`; the level 7.5(3) statements now also assume closure at that arity) |
| `infra_75_free_eval_glue` | free evaluation from the two steps | **done** (`infra_75_free_eval_of_parts`) |
| `infra_612_finiteLevel_exists` | Prop 6.12 (5,6) soundness: level-form finite products exist | `AEC/Section6/ProductTied.lean` (**done** cycle 93; soft edge into `proposition_6_12`) |
| `proposition_7_5_product_free` | Prop 7.5(3), paper clause (tail of sufficiently closed levels) | `AEC/Section7/ProductFreeLevel.lean` (**blocked** on `infra_75_product_free_level` (CASCADE-BLOCKED); proof sorry-free, was done cycle 93) |
| `infra_711_induction` | Lemma 7.11 induction assembly | [`Lemma711Induction.lean`](AEC/Section7/Lemma711Induction.lean) (**done**, cycle 75; `lemma_7_11` from `infra_711_successor_statement`; first stage via `infra_711_tiedFree_of_bijective`, limit via tied 6.13) |
| `lemma_7_12` | Lemma 7.12 | `AEC/Section7/Results.lean` (**blocked** on `lemma_7_11`, `lemma_7_12_existence`, `lemma_7_12_uniqueness`, `lemma_7_12_bounded` (CASCADE-BLOCKED); proof sorry-free, was done, cycle 89: sorry-free, axioms propext / Classical.choice / Quot.sound; restated cycle 76 to the tied notions: `ProductIndependentTied`, `TiedListWitnessingChain`) |
| `lemma_7_12_existence` | Lemma 7.12(1) | done (cycle 87/88): lemma_7_12_existence + lemma_7_12_existence_tail (tail infra_712_levels) |
| `infra_712_prechain` | 7.12(1) pre-chain construction | **done** (cycle 86; `infra_712_prechain_of_recursion P (infra_712_recursion P)`) |
| `infra_712_succ` | 7.12(1) successor step | **done** (cycle 85c; `infra_712_succ` via level-wise `infra_79_existence_at` + `infra_79_primeness_same_level`; axioms clean) |
| `infra_712_limit` | 7.12(1) limit step | **done** (cycle 85d; `infra_712_limit` via `infra_78_chain_union_kappa`; axioms clean) |
| `infra_712_recursion` | 7.12(1) recursion assembly | [`Lemma712Recursion.lean`](AEC/Section7/Lemma712Recursion.lean) (**blocked** on `infra_712_succ` (CASCADE-BLOCKED); proof sorry-free, was done, cycle 86; strong subsets of `L.host` via the chain engine; factor arrows strong by coherence; axioms clean) |
| `infra_712_free_marks` | 7.12(1) all marks free | done (cycle 87): AEC/Section7/Lemma712Products.lean |
| `infra_712_free_step` | 7.12(1) one freeness step | done (cycle 87): AEC/Section7/Lemma712Products.lean |
| `infra_712_products` | 7.12(1) products of `bᵢ` with earlier marks | done (cycle 87): AEC/Section7/Lemma712Products.lean |
| `infra_712_products_level` | 7.12: plain finite tied products → level | [`Lemma712Products.lean`](AEC/Section7/Lemma712Products.lean) (**done**, cycle 86; level copies + one-amalgam pullback; axioms clean) |
| `lemma_7_12_uniqueness` | Lemma 7.12(2) | done (cycle 89): lemma_7_12_of_marks + infra_712u_marks |
| `lemma_7_12_bounded` | Lemma 7.12(2), bounded individual tuples | **done** (cycle 90, sorry-free; `TupleList.FiniteEach` refactor) |
| `infra_712b_free_pull` | 7.12(2) bounded: `free_pull_of_lt` | **done** (cycle 90) |
| `infra_712b_chain_succ` | 7.12(2) bounded: successor step at arity `max(#idx, ℵ₀) < μ` | **done** (cycle 90) |
| `theorem_7_13` | Theorem 7.13 | `AEC/Section7/Results.lean` (**blocked** on `lemma_7_12`, `infra_713_realize` (CASCADE-BLOCKED); proof sorry-free, was done, cycle 94, sorry-free: lift, continuity, realize; restated cycle 90 to tied notions; Def 7.7 tail ⊆ `infra_78_closedTail` per ruling (a)) |
| `infra_713_unique_short` | Thm 7.13 (1a), `|δ| ≤ μ` | **done** (cycle 90, `Theorem713.lean`) |
| `infra_713_unique_long` | Thm 7.13 (1a), `|δ| > μ` | **done** (cycle 91, `infra_713_unique`) |
| `infra_713_lift` | Thm 7.13 (1b) | **done** (cycle 92: both halves proved) |
| `infra_713_lift_pi` | Thm 7.13 (1b-i), tied free lift is PI | **done** (cycle 92, `infra_713_lift_pi_permitted`; (1b) now assumes `permitted f`, as the English extension `B ≥ X`) |
| `infra_713_tiedFree_reindex` | finite projections of tied free lifts | **done** (cycle 92, `TiedFreeProject.lean`) |
| `infra_713_productTied_congr_joint` | tied product: replace the joint by a same-Galois level joint | **done** (cycle 92, `Theorem713Products.lean`) |
| `infra_713_tied_exists_level` | tied product exists with a level joint | **done** (cycle 92, `Theorem713Products.lean`) |
| `infra_713_productTied_base_change` | binary tied product under tied free base change (level) | **done** (cycle 92, `Theorem713Products.lean`) |
| `infra_713_finite_base_change` | finite level tied product under tied free base change | **done** (cycle 92, `Theorem713Products.lean`) |
| `infra_713_pi_core` | finite products from tied free factor/selection lifts | **done** (cycle 92, `Theorem713.lean`) |
| `infra_713_lift_det` | Thm 7.13 (1b-ii), determined by finite data | **done** (cycle 92, `infra_713_lift_det_permitted`) |
| `infra_713_tiedFree_of_finite` | tied freeness of a bounded PI list from its finite subtuples | **done** (cycle 92, `Theorem713.lean`; toward `infra_713_continuity`) |
| `infra_713_continuity` | Thm 7.13 (2), tied Def 7.7 | **done** (cycle 93: same-level + higher levels) |
| `infra_713_finite_continuity_level` | level-wise finite tied continuity from `X₀` | **done** (cycle 93) |
| `infra_713_continuity_same_level` | Thm 7.13 (2), level `μ' = μ` | **done** (cycle 93) |
| `infra_713_continuity_up` | Thm 7.13 (2), levels `μ' > μ` (mixed base) | **done** (cycle 93, via `infra_713_continuity_up_of_pi_mixed`) |
| `infra_713_lift_pi_mixed` | Thm 7.13 (1b) across levels: mixed tied free lift of a PI list is PI | **done** (cycle 93; no cross-level transitivity needed) |
| `infra_713_productTied_base_change_mixed` / `infra_713_finite_base_change_mixed` / `infra_713_tiedFreeMixed_base_sameGalois` | mixed base change and source transfer | **done** (cycle 93) |
| `infra_713_tied_move_mixed` | mixed tied move | **done** (cycle 93) |
| `infra_713_tiedFree_reindex_mixed` | finite projections of mixed tied free lifts | **done** (cycle 93) |
| `infra_713_realize` | Thm 7.13 (3) | [`Prop78General.lean`](AEC/Section7/Prop78General.lean) (**blocked** on `infra_713_realize_finite` (CASCADE-BLOCKED); proof sorry-free, was done, cycle 94: finite + infinite cases) |
| `infra_713_realize_finite` | Thm 7.13 (3), finite list | **done** (cycle 93, via Thm 7.9 at the level) |
| `infra_713_realize_infinite` | Thm 7.13 (3), infinite list | [`Prop78General.lean`](AEC/Section7/Prop78General.lean) (**done**, cycle 94, from `infra_79_general`) |
| `infra_79_general` | Thm 7.9 general form (bounded marginal with Def 7.7) | [`Prop78General.lean`](AEC/Section7/Prop78General.lean) (**done**, cycle 94: `infra_79_existence_at_bounded` + `infra_79_general_primeness`) |
| `infra_78_general` | Prop 7.8 general form (bounded mark with Def 7.7, `|b| ≤ θ`) | [`Prop78General.lean`](AEC/Section7/Prop78General.lean) (**done**, cycle 94: `infra_78_general` from `infra_78_general_of_tail_meet` + `infra_78_def77_tail_meet`) |
| `infra_78_general_small_cof` | Prop 7.8 general: invariant (5) at limits with `cf δ ≤ |b|` via Def 7.7 | **done** (cycle 93: `infra_78_rc_inv5_all_def77`, `infra_78_limit_inv5_cocone_def77`, `infra_78_matrix_limit_step_def77`, cancellation `infra_78_tiedFree_cancel`, `infra_78_chain_stage_free`, `infra_78_rc_stage_seed`) |
| `infra_78_general_assembly` | Prop 7.8 general: matrix assembly for bounded marks | **done** (cycle 93: `infra_78_general_assembly_closed`, Def 7.7 at every closed matrix level) |
| `infra_78_def77_tail_meet` | Def 7.7 tail vs the matrix closure tail | [`Prop78General.lean`](AEC/Section7/Prop78General.lean) (**done**, cycle 94; ruling (a): `SatisfiesContinuityTied` requires `T ⊆ infra_78_closedTail P`, English "every sufficiently closed eligible level"; supplied by `infra_713_continuity` with `T = infra_712_levels P`) |

### L4 — Section 8 (5 sorry)

Lean: imports `Section5.Results` and `Section6.Results`. Soft paper chain after S7.

| Decl | Title | Location |
|------|-------|----------|
| `lemma_8_2` | Lemma 8.2 | `AEC/Section8/Results.lean:76` (restated to the English, cycle 95) |
| `infra_82_marked_pair_exists` | Lemma 8.2 (1), Prop 5.6 scheme: every object sits in a marked pair | [`MarkedPairExists.lean`](AEC/Section8/MarkedPairExists.lean) (**blocked** on `theorem_7_9` (CASCADE-BLOCKED); proof sorry-free, was done, cycle 94) |
| `infra_82_pair_extend` | Lemma 8.2 (2), Prop 5.6 scheme: base embedding extends to a marked-pair arrow | [`MarkedPairExists.lean`](AEC/Section8/MarkedPairExists.lean) (**done**, cycle 94: `infra_82_pair_extend_same_level`) |
| `infra_82_lemma_8_2_single` | Lean `lemma_8_2` statement for `W := P.scheme` | [`MarkedPairExists.lean`](AEC/Section8/MarkedPairExists.lean) (**blocked** on `infra_82_marked_pair_exists` (CASCADE-BLOCKED); proof sorry-free, was done, cycle 94; `lemma_8_2` itself, over an arbitrary scheme, stays open) |
| `infra_81_prescription_iso` | Def 8.1 prescription commutes with isomorphisms | `AEC/Section8/StationaryPrescription.lean` (**done**, cycle 95: `StationaryPrescription.CommutesWithIso` hypothesis predicate) |
| `infra_82_mixed_reflection` | Lemma 8.2 clause (5), mixed-level reflection | `AEC/Section8/Results.lean` (blocked; both_off for `P.scheme`) |
| `infra_82_iso_single` | Lemma 8.2 clause (2) pair iso for `P.scheme` | [`PairIsoSingle.lean`](AEC/Section8/PairIsoSingle.lean) (**done**, cycle 95) |
| `infra_82_pointed_single` | Lemma 8.2 clause (3) pointed iff for `P.scheme` | [`PairPointedSingle.lean`](AEC/Section8/PairPointedSingle.lean) (**done**, cycle 95) |
| `infra_82_iso_any` | Lemma 8.2(2) for `P.scheme` at every level | [`PairIsoSingle.lean`](AEC/Section8/PairIsoSingle.lean) (**done**, cycle 95) |
| `infra_83_single_parts` | Lemma 8.3 for `P.scheme`: template, values, same-size arrows, pairs are values | [`Lemma83Single.lean`](AEC/Section8/Lemma83Single.lean) (**done**, cycle 95) |
| `infra_83_order_arrows_mixed` | Lemma 8.3(2) cross-level order arrows for `P.scheme` | [`Lemma83Single.lean`](AEC/Section8/Lemma83Single.lean) (**done**, cycle 95) |
| `infra_82_pair_extend_mixed` | Cross-level marked-pair extension for `P.scheme` | [`Lemma83Single.lean`](AEC/Section8/Lemma83Single.lean) (**done**, cycle 95) |
| `infra_83_lemma_8_3_full_single` | Lemma 8.3 for `P.scheme`, faithful (cycle 101) form `Lemma83Conclusion` | [`Lemma83Single.lean`](AEC/Section8/Lemma83Single.lean) (open, cycle 101; stated with sorry) |
| `infra_83_lemma_8_3_weak_single` | Weaker cycle-95 form of Lemma 8.3 for `P.scheme` (vertexwise isos only) | [`Lemma83Single.lean`](AEC/Section8/Lemma83Single.lean) (**done**, cycle 95; weaker than the English) |
| `infra_83_lemma_8_3_single` | Lean `lemma_8_3` statement for `W := P.scheme` | [`MarkedPairExists.lean`](AEC/Section8/MarkedPairExists.lean) (**blocked** on `infra_82_marked_pair_exists` (CASCADE-BLOCKED); proof sorry-free, was done, cycle 94, categoricity; `lemma_8_3` itself stays open) |
| `infra_85_lemma_8_5_single` | Lean `lemma_8_5` statement for `W := P.scheme` | [`MarkedPairExists.lean`](AEC/Section8/MarkedPairExists.lean) (**done**, cycle 94, categoricity + pair extension; audit: Lean 8.5 lacks the chain/union clause, restatement needed) |
| `infra_82_orbit_preservation_single` | Lemma 8.2(4) for `P.scheme`: same-level arrows preserve pair orbits (under Def 8.1 `CommutesWithIso` + `TiedAlong`) | [`TiedAlong.lean`](AEC/Section8/TiedAlong.lean) (**done**, cycle 97) |
| `infra_82_orbit_criterion_single` | Lemma 8.2(4) reduction for `P.scheme`: base automorphism criterion | [`PairOrbitSingle.lean`](AEC/Section8/PairOrbitSingle.lean) (**done**, cycle 96) |
| `infra_82_mark_type_auto_single` | Lemma 8.2(4) for `P.scheme`: base automorphisms keep tp(b/X) | [`PairOrbitSingle.lean`](AEC/Section8/PairOrbitSingle.lean) (**done**, cycle 96) |
| `infra_82_base_homogeneity_single` | Lemma 8.2(4) for `P.scheme`: bounded diagram homogeneity in the base | [`PairOrbitSingle.lean`](AEC/Section8/PairOrbitSingle.lean) (**done**, cycle 96) |
| `infra_82_marked_arrow_ext_single` | Lemma 8.2(4) for `P.scheme`: marked arrows extend tp(b,t/X) | [`PairOrbitSingle.lean`](AEC/Section8/PairOrbitSingle.lean) (**done**, cycle 96) |
| `infra_82_orbit_diagram_single` | Lemma 8.2(4) for `P.scheme`: diagram transport | [`PairOrbitSingle.lean`](AEC/Section8/PairOrbitSingle.lean) (**done**, cycle 96) |
| `infra_82_orbit_base_auto_single` | Lemma 8.2(4) for `P.scheme`: the base automorphism | [`PairOrbitSingle.lean`](AEC/Section8/PairOrbitSingle.lean) (**done**, cycle 96) |
| `infra_82_orbit_preservation_of_tied_single` | Lemma 8.2(4) for `P.scheme` given tied mark freeness (tail `infra_615_closed`) | [`PairOrbitSingle.lean`](AEC/Section8/PairOrbitSingle.lean) (**done**, cycle 96) |
| `infra_82_base_homogeneity_cross_single` | Lemma 8.2(5) for `P.scheme`: homogeneity between two bases | [`PairOrbitSingle.lean`](AEC/Section8/PairOrbitSingle.lean) (**done**, cycle 96) |
| `infra_82_orbit_diagram_cross_single` | Lemma 8.2(5) for `P.scheme`: diagram transport between two pairs | [`PairOrbitSingle.lean`](AEC/Section8/PairOrbitSingle.lean) (**done**, cycle 96) |
| `infra_82_comparison_single` | Lemma 8.2(5) for `P.scheme`: comparisons preserved and reflected | [`ReflectSingle.lean`](AEC/Section8/ReflectSingle.lean) (**done**, cycle 99) |
| `infra_82_mark_type_iso_single` | Lemma 8.2(5) for `P.scheme`: base isomorphisms carry the mark type | [`PairOrbitSingle.lean`](AEC/Section8/PairOrbitSingle.lean) (**done**, cycle 96) |
| `infra_72_ext_align_mixed` | Lemma 7.2 mixed, step (b): `hExt` alignment across levels | [`Lemma72Mixed.lean`](AEC/Section7/Lemma72Mixed.lean) (**done**, cycle 96) |
| `infra_72_tiedFreeMixed_of_sameGalois` | Lemma 7.2 mixed, step (d): mixed tied freeness transfers along equal types over `B` | [`Lemma72Mixed.lean`](AEC/Section7/Lemma72Mixed.lean) (**done**, cycle 96) |
| `infra_72_marginal_over_A_mixed` | Lemma 7.2 mixed, step (a): same `u`-marginal over `A` (bounds at `A`'s level only) | [`Lemma72Mixed.lean`](AEC/Section7/Lemma72Mixed.lean) (**done**, cycle 97) |
| `infra_72_level_hull` | Level-`ν` hull between `A` and `B` containing a small list (for the mixed `tied_answer`) | [`Lemma72Mixed.lean`](AEC/Section7/Lemma72Mixed.lean) (**done**, cycle 97) |
| `infra_72_tiedFree_restrict_factor` | Mixed tied freeness restricts to a level-`ν` factor `A → B₀ → B` | [`Lemma72Mixed.lean`](AEC/Section7/Lemma72Mixed.lean) (**done**, cycle 97) |
| `infra_72_tied_of_isolated_mixed` | Lemma 7.2 mixed tied step (bounds at `A`'s level only) | [`Lemma72Mixed.lean`](AEC/Section7/Lemma72Mixed.lean) (**done**, cycle 97) |
| `infra_72_mixed_differing_test` | Lemma 7.2 mixed: testing over `B` at any eligible level | [`Lemma72Mixed.lean`](AEC/Section7/Lemma72Mixed.lean) (**done**, AVA-8) |
| `infra_72_mixed_tied_unique` | Lemma 7.2 mixed: uniqueness of mixed tied-free extensions, bounds at `A`'s level | [`Lemma72Mixed.lean`](AEC/Section7/Lemma72Mixed.lean) (**done**, AVA-8) |
| `infra_72_mixed_level` | Lemma 7.2 last sentence, English-exact | [`Lemma72Mixed.lean`](AEC/Section7/Lemma72Mixed.lean) (**done**, AVA-8) |
| `infra_82_mark_tied_along_mixed` | Tied freeness of the mark along marked arrows, mixed levels | [`TiedAlong.lean`](AEC/Section8/TiedAlong.lean) (**done**, cycle 98) |
| `infra_82_mark_positional_mixed` | Marked arrows' mark maps are positional up to type (mixed levels; input to 8.2(5)) | [`TiedAlong.lean`](AEC/Section8/TiedAlong.lean) (**done**, cycle 98) |
| `infra_82_mark_transport_cross_single` | Mark transport between pairs at a larger level (with `infra_82_markedComp`) | [`ComparisonSingle.lean`](AEC/Section8/ComparisonSingle.lean) (**done**, cycle 98) |
| `infra_82_comparison_preservation_single` | Lemma 8.2(5) for P.scheme, preservation direction | [`ComparisonSingle.lean`](AEC/Section8/ComparisonSingle.lean) (**done**, cycle 98) |
| `infra_82_mark_reflect_single` | Lemma 8.2(5) reflection: mark marginal transported to the small level | [`ComparisonSingle.lean`](AEC/Section8/ComparisonSingle.lean) (**done**, cycle 98) |
| `infra_82_reflect_small_realization` | 8.2(5) reflection: realize the transported approximation list inside the small base | [`ReflectSingle.lean`](AEC/Section8/ReflectSingle.lean) (**done**, cycle 99) |
| `infra_82_reflect_type_transport` | 8.2(5) reflection: small isomorphism transports the joint type | [`ReflectSingle.lean`](AEC/Section8/ReflectSingle.lean) (**done**, cycle 99) |
| `infra_82_saturate_inside` | Saturation realized inside the object (8.2(5) reflection) | [`ReflectSingle.lean`](AEC/Section8/ReflectSingle.lean) (**done**, cycle 99) |
| `infra_82_isolated_fixing_iso` | Isolated types invariant under base self-arrows fixing the fragment | [`ReflectSingle.lean`](AEC/Section8/ReflectSingle.lean) (**done**, cycle 99) |
| `infra_82_reflect_realize_single` | 8.2(5) reflection core: large-base lists realized in the small pair with the same joint diagram | [`ReflectSingle.lean`](AEC/Section8/ReflectSingle.lean) (**done**, cycle 99) |
| `infra_82_comparison_reflection_single` | 8.2(5) reflection for P.scheme (N-orbit equality implies M-orbit equality) | [`ReflectSingle.lean`](AEC/Section8/ReflectSingle.lean) (**done**, cycle 99) |
| `infra_82_diagram_iso_cross` | Cross-system diagram_iso at equal levels (bijective permitted iso matching lists) | [`ReflectSingle.lean`](AEC/Section8/ReflectSingle.lean) (**done**, cycle 99) |
| `infra_82_diag_eq_transfer` | Equal entries transfer along DiagramEq at equal levels | [`ReflectSingle.lean`](AEC/Section8/ReflectSingle.lean) (**done**, cycle 99) |
| `infra_84_joint_C_extension_single` | Lemma 8.4 (P.scheme): joint tests with a fixed bounded U-part extend in the C-part | [`Lemma84Single.lean`](AEC/Section8/Lemma84Single.lean) (**done**, cycle 99) |
| `infra_84_U_part_bound` | Lemma 8.4 (P.scheme): uniform bound on the U-part of joint tests (natural layout (8)) | [`Lemma84Single.lean`](AEC/Section8/Lemma84Single.lean) (open, cycle 99) |
| `infra_84_testing_of_common_base` | Lemma 8.4 (P.scheme): joint testing through a common generated object D | [`Lemma84Single.lean`](AEC/Section8/Lemma84Single.lean) (**done**, cycle 99) |
| `infra_84_layout_amalgam` | Lemma 8.4 (P.scheme): bounded joint diagrams of the natural layout (8) agree with those in T′; this is not a common object below T and T′ | [`Layout84Assembly.lean`](AEC/Section8/Layout84Assembly.lean) (**done**, 2026-12-05) |
| `infra_84_layout_diagrams_of_type` | Layout (8), diagram level: equal types over C give equal bounded joint diagrams | [`Layout84Single.lean`](AEC/Section8/Layout84Single.lean) (**done**, cycle 100) |
| `infra_84_layout_diagrams_single` | Layout (8) for Lemma 8.4: bounded joint diagrams of U (with mark) and C agree in T, T' | [`Layout84Single.lean`](AEC/Section8/Layout84Single.lean) (**done**, cycle 100) |
| `infra_84_strip_realize_single` | Cor 6.7 strip step for Lemma 8.4 (diagram level): A_{H'} realized inside C over A | [`Layout84Single.lean`](AEC/Section8/Layout84Single.lean) (**done**, cycle 100) |
| `infra_84_two_segment_tester` | Prop 6.3 for the two-segment layout (8): template-only placed testing bound | [`Layout84Single.lean`](AEC/Section8/Layout84Single.lean) (**done**, cycle 100) |
| `infra_84_two_segment_placement` | Lemma 6.4 over the two-segment layout (8) | [`Layout84Single.lean`](AEC/Section8/Layout84Single.lean) (**done**, cycle 100) |
| `infra_84_layout_one_ambient` | Layout (8): equal layout diagrams move T' comparisons into one ambient | [`Layout84Single.lean`](AEC/Section8/Layout84Single.lean) (**done**, cycle 100) |
| `infra_84_local_realization_single` | Layout (8): bounded tests realized locally at level nu over A | [`Layout84Single.lean`](AEC/Section8/Layout84Single.lean) (**done**, cycle 100) |
| `infra_84_two_segment_witness` | Layout (8): small placed witness split into U-part and A_{H'}-part | [`Layout84Single.lean`](AEC/Section8/Layout84Single.lean) (**done**, cycle 100) |
| `infra_84_layout_type_determined` | Layout (8): Lemma 7.2 determines the joint type of (U-tuple, b) over A_{H'} or C | [`Layout84Single.lean`](AEC/Section8/Layout84Single.lean) (**done**, cycle 100) |
| `infra_84_two_segment_placed_comparison` | Lemma 6.5 over the two-segment layout (8) | [`Layout84Single.lean`](AEC/Section8/Layout84Single.lean) (**done**, cycle 100) |
| `infra_84_layout_testing_presented` | Layout (8): testing over the presented two-segment layout (template-only bound) | [`Layout84Single.lean`](AEC/Section8/Layout84Single.lean) (**done**, cycle 100) |
| `infra_84_closedLevel_single` | Eligible levels of P are closed levels of its presentation data | [`Layout84Single.lean`](AEC/Section8/Layout84Single.lean) (**done**, cycle 100) |
| `infra_84_same_relevel_single` | Change of bound for D.same at an eligible size | [`Layout84Single.lean`](AEC/Section8/Layout84Single.lean) (**done**, cycle 100) |
| `infra_84_layout_testing_single_presented` | Layout (8) testing for P over the presented two-segment layout (SameD form) | [`Layout84Single.lean`](AEC/Section8/Layout84Single.lean) (**done**, cycle 100) |
| `infra_84_scheme_diagramEq_iff_sameD` | Bridge: P.scheme diagrams are canonical-bound D-diagrams | [`Layout84Single.lean`](AEC/Section8/Layout84Single.lean) (**done**, cycle 100) |
| `infra_84_local_realization_sameD` | Layout (8): bounded test in T as a D-diagram at level nu over A | [`Layout84Single.lean`](AEC/Section8/Layout84Single.lean) (**done**, cycle 100) |
| `infra_84_object_testing_single` | Layout (8) testing over a level-nu base object via a two-segment chart | [`Layout84Single.lean`](AEC/Section8/Layout84Single.lean) (**done**, cycle 100) |
| `infra_84_sameD_of_eq` | Pointwise rewriting in D-diagram equality | [`Layout84Single.lean`](AEC/Section8/Layout84Single.lean) (**done**, cycle 100) |
| `infra_84_object_witness_single` | Layout (8): small witness of a disagreement over a level-nu base | [`Layout84Single.lean`](AEC/Section8/Layout84Single.lean) (**done**, cycle 100) |
| `infra_84_U_tests_single` | Lemma 8.4 (P.scheme): tests from U alone, uniform bound (C-free part) | [`Layout84Single.lean`](AEC/Section8/Layout84Single.lean) (**done**, cycle 100) |
| `infra_84_U_tests_single'` | Lemma 8.4 (P.scheme): U-only tests, uniform bound, chart discharged | [`Layout84Single.lean`](AEC/Section8/Layout84Single.lean) (**done**, cycle 100) |
| `infra_84_testing_of_small_common_base` | Lemma 8.4 (P.scheme): joint testing through a common generated base at level nu | [`Layout84Single.lean`](AEC/Section8/Layout84Single.lean) (**done**, cycle 100) |
| `infra_84_UA_tests_single` | Lemma 8.4 (P.scheme): joint tests with C-part in A, uniform bound | [`Layout84Single.lean`](AEC/Section8/Layout84Single.lean) (**done**, cycle 100) |
| `infra_84_term_generation_single` | Lemma 8.4 (P.scheme): bounded lists are term values over bounded generator positions | [`TermGen84Single.lean`](AEC/Section8/TermGen84Single.lean) (**done**, cycle 101) |
| `infra_84_transfer_of_agreeOn` | Lemma 8.4 (P.scheme): agreement on generators transfers to term parameters | [`TermGen84Single.lean`](AEC/Section8/TermGen84Single.lean) (**done**, cycle 101) |
| `infra_84_agreeOn_of_generator_tests` | Lemma 8.4 (P.scheme): generator tests give placed agreement on the generators | [`TermGen84Single.lean`](AEC/Section8/TermGen84Single.lean) (**done**, cycle 101) |
| `infra_84_transfer_of_agreeOn_values` | Lemma 8.4 (P.scheme): agreement on S transfers to parameters in E(S) | [`TermGen84Single.lean`](AEC/Section8/TermGen84Single.lean) (**done**, cycle 101) |
| `infra_84_generator_transfer_iff` | Lemma 8.4 (P.scheme): bounded generator tests iff all tests over the generated sub-presentation | [`TermGen84Single.lean`](AEC/Section8/TermGen84Single.lean) (**done**, cycle 101) |
| `infra_84_range_map_subset` | Order presentations: images of E(A) lie in the generated sub-presentation | [`TermGen84Single.lean`](AEC/Section8/TermGen84Single.lean) (**done**, cycle 101) |
| `infra_84_two_segment_generated` | Lemma 8.4 (P.scheme): both segments lie in the jointly generated sub-presentation | [`TermGen84Single.lean`](AEC/Section8/TermGen84Single.lean) (**done**, cycle 101) |
| `infra_84_pair_bounded_generation` | Lemma 8.4 (P.scheme): bounded generation in the two-segment presentation | [`TermGen84Single.lean`](AEC/Section8/TermGen84Single.lean) (**done**, cycle 101) |
| `infra_84_pair_generator_tests_agree` | Lemma 8.4 (P.scheme): bounded generator tests over the segments give full placed agreement | [`TermGen84Single.lean`](AEC/Section8/TermGen84Single.lean) (**done**, cycle 101) |
| `infra_83_template_presents_pair` | Lemma 8.3 audit: F^b(I) must present the marked pair itself (edge/mark-compatible isos) | [`Results.lean`](AEC/Section8/Results.lean) (**done**, cycle 101: restated as `Lemma83Conclusion`) |
| `infra_84_mixed_tests_of_amalgam` | Lemma 8.4 (P.scheme): mixed-term tests from a common amalgam over the pair | [`TermGen84Single.lean`](AEC/Section8/TermGen84Single.lean) (**done**, cycle 101) |
| `infra_84_agree_of_amalgam` | Lemma 8.4 (P.scheme): placed agreement from a common amalgam over the pair | [`TermGen84Single.lean`](AEC/Section8/TermGen84Single.lean) (**done**, cycle 101) |
| `infra_84_tests_of_sameGaloisType` | Lemma 8.4: equal Galois types give all bounded tests over the base | [`TermGen84Single.lean`](AEC/Section8/TermGen84Single.lean) (**done**, cycle 101) |
| `infra_84_layout_tests_determined` | Lemma 8.4 (P.scheme): Lemma 7.2 determines the layout tests | [`TermGen84Single.lean`](AEC/Section8/TermGen84Single.lean) (**done**, cycle 101) |
| `infra_84_layout_agree_single` | Lemma 8.4 (P.scheme): layout extensions have the same placed comparison over the presented pair | [`TermGen84Single.lean`](AEC/Section8/TermGen84Single.lean) (**done**, cycle 101) |
| `infra_84_layout_agree_presented` | Lemma 8.4 (P.scheme): two-segment chart of the layout object with placed agreement | [`TermGen84Single.lean`](AEC/Section8/TermGen84Single.lean) (**done**, cycle 101) |
| `infra_84_segment_chart_of_diagramEq` | Lemma 8.4 (P.scheme): segment-compatible chart from a diagram condition | [`TermGen84Single.lean`](AEC/Section8/TermGen84Single.lean) (**done**, cycle 101) |
| `infra_83_clause3_single` | Lemma 8.3 (P.scheme): faithful clause (3) for any values of the right levels | [`Lemma83Single.lean`](AEC/Section8/Lemma83Single.lean) (**done**, cycle 101) |
| `infra_83_samples` | Lemma 8.3 proof (P.scheme): samples X = F(J) <= Y ~ F(Z) inside L = F(J+W) | [`Lemma83Single.lean`](AEC/Section8/Lemma83Single.lean) (**done**, cycle 102) |
| `infra_83_hull_extraction` | Lemma 8.3 proof (P.scheme): homogeneous finite hulls give the pair template F^b | [`Lemma83Single.lean`](AEC/Section8/Lemma83Single.lean) (open, cycle 101) |
| `infra_83_template_strong` | Lemma 8.3 proof (P.scheme): template values and order maps are componentwise strong | [`OrderColimit83.lean`](AEC/Section8/OrderColimit83.lean) (**done**, cycle 108) |
| `infra_83_bounded_arity_free` | Lemma 8.3 proof (P.scheme): bounded-arity mark realizes p and free extension (7) | [`Lemma83Single.lean`](AEC/Section8/Lemma83Single.lean) (open, cycle 101) |
| `infra_83_all_dominated` | Lemma 8.3 proof (P.scheme): template values are all-dominated | [`Lemma83Single.lean`](AEC/Section8/Lemma83Single.lean) (open, cycle 101) |
| `infra_83_marked_pair_transport` | Lemma 8.3 proof (P.scheme): marked pairs invariant under an onto arrow of the upper object (realizes + all-domination) | [`MarkedPairTransport.lean`](AEC/Section8/MarkedPairTransport.lean) (**done**, cycle 109) |
| `infra_83_marked_sub_pair` | Lemma 8.3 proof (P.scheme): sub-pairs of marked pairs containing the mark are marked (realizes + all-dominated) | [`MarkedPairTransport.lean`](AEC/Section8/MarkedPairTransport.lean) (**done**, cycle 109) |
| `infra_83_conclusion_of_marked_values` | Lemma 8.3 proof (P.scheme): faithful conclusion from a pair template whose values are marked pairs (clauses (1)-(3), realEq) | [`Lemma83Assembly.lean`](AEC/Section8/Lemma83Assembly.lean) (**done**, cycle 109) |
| `infra_83_dominated_of_realizes_onto` | Lemma 8.3 proof (P.scheme): realizing mark + onto prime arrow over X gives all-domination | [`MarkedPairTransport.lean`](AEC/Section8/MarkedPairTransport.lean) (**done**, cycle 109) |
| `infra_83_realizes_descend` | Lemma 8.3 proof (P.scheme): realizing the prescribed type descends along pair arrows, across levels | [`MarkedPairTransport.lean`](AEC/Section8/MarkedPairTransport.lean) (**done**, cycle 109) |
| `infra_83_values_realize_down` | Lemma 8.3 proof (P.scheme): realizing p propagates down the pair template along order embeddings | [`Lemma83Assembly.lean`](AEC/Section8/Lemma83Assembly.lean) (**done**, cycle 109) |
| `infra_83_conclusion_of_realizing_onto_values` | Lemma 8.3 proof (P.scheme): faithful conclusion from template values that realize p and have onto prime arrows | [`Lemma83Assembly.lean`](AEC/Section8/Lemma83Assembly.lean) (**done**, cycle 109) |
| `infra_83_values_realize_of_cofinal` | Lemma 8.3 proof (P.scheme): values realize p everywhere once they do on a cofinal class of levels | [`Lemma83Assembly.lean`](AEC/Section8/Lemma83Assembly.lean) (**done**, cycle 109) |
| `infra_83_full_single_reduction` | Lemma 8.3 (P.scheme): faithful conclusion for the constructed template reduced to (R) realizing + (O) onto prime arrows | [`Lemma83Assembly.lean`](AEC/Section8/Lemma83Assembly.lean) (**done**, cycle 109) |
| `infra_83_isolation_descend_pair` | Lemma 8.3 proof (P.scheme): Lemma 7.6 applied to (7) along pair arrows — isolation and all-domination descend | [`Lemma83Isolation.lean`](AEC/Section8/Lemma83Isolation.lean) (**done**, cycle 110) |
| `infra_83_dominated_of_retraction_pair` | Lemma 8.3 proof (P.scheme): (7) via Lemma 6.17 retractions + Lemma 7.6 gives all-domination along a pair arrow | [`Lemma83Isolation.lean`](AEC/Section8/Lemma83Isolation.lean) (**done**, cycle 110) |
| `infra_83_dominated_of_retraction_pair_mixed` | Lemma 8.3 proof (P.scheme): cross-level all-domination from a retraction-carrying arrow into a larger all-dominated pair | [`Lemma83Isolation.lean`](AEC/Section8/Lemma83Isolation.lean) (**done**, cycle 110) |
| `infra_83_marked_of_sample_arrow` | Lemma 8.3 proof (P.scheme): pair with retraction-carrying arrow into a marked sample is marked | [`Lemma83Isolation.lean`](AEC/Section8/Lemma83Isolation.lean) (**done**, cycle 110) |
| `infra_83_conclusion_of_marked_values_idx` | Lemma 8.3 assembly with per-value mark indexing | [`Lemma83Isolation.lean`](AEC/Section8/Lemma83Isolation.lean) (**done**, cycle 111) |
| `infra_83_full_single_of_sample_arrows` | Lemma 8.3 (P.scheme) ⟸ retraction-carrying arrows from template values into marked samples | [`Lemma83Isolation.lean`](AEC/Section8/Lemma83Isolation.lean) (**done**, cycle 111) |
| `infra_83_retraction_subfamily` | ν-sized sub-families of a Cor 6.16 retraction family | [`Lemma83Isolation.lean`](AEC/Section8/Lemma83Isolation.lean) (**done**, cycle 112) |
| `infra_83_full_single_of_sample_families` | Lemma 8.3 (P.scheme) ⟸ arrows into marked samples with ≥ #I good Cor 6.16 retractions | [`Lemma83Isolation.lean`](AEC/Section8/Lemma83Isolation.lean) (**done**, cycle 112) |
| `infra_83_good_of_ret_eval` | good retraction indices from the sample's retraction evaluation | [`Lemma83Isolation.lean`](AEC/Section8/Lemma83Isolation.lean) (**done**, cycle 113) |
| `infra_83_full_single_of_ret_evals` | Lemma 8.3 (P.scheme) ⟸ arrows into ret-expanded samples with ≥ #I good evaluation indices | [`Lemma83Isolation.lean`](AEC/Section8/Lemma83Isolation.lean) (**done**, cycle 113) |
| `infra_83_pair_limit_desc` | compatible piece embeddings of a template pair into a sample pair extend to the EM values | [`Lemma83Isolation.lean`](AEC/Section8/Lemma83Isolation.lean) (**done**, cycle 114) |
| `infra_83_hull_mk_realize` | term-hull elements are terms in the generators | [`Lemma83Isolation.lean`](AEC/Section8/Lemma83Isolation.lean) (**done**, cycle 115) |
| `infra_83_hull_emb_ext` | hull embeddings are determined by the generators | [`Lemma83Isolation.lean`](AEC/Section8/Lemma83Isolation.lean) (**done**, cycle 115) |
| `infra_83_hull_match_compat` | partial matches of hull pieces into a sample are compatible | [`Lemma83Isolation.lean`](AEC/Section8/Lemma83Isolation.lean) (**done**, cycle 116) |
| `infra_83_orderEmbOfFin_placeSucc` | position maps of supports commute with enumerations | [`Lemma83Isolation.lean`](AEC/Section8/Lemma83Isolation.lean) (**done**, cycle 117) |
| `infra_83_bundleOf_placeSucc` | sample bundles agree along support position maps | [`Lemma83Isolation.lean`](AEC/Section8/Lemma83Isolation.lean) (**done**, cycle 117) |
| `infra_83_piece_matches` | compatible partial matches of template pieces into a homogeneous sample | [`Lemma83Isolation.lean`](AEC/Section8/Lemma83Isolation.lean) (**done**, cycle 118) |
| `infra_83_piece_matches_tp` | compatible template-piece matches from bundle families with template colors | [`Lemma83Isolation.lean`](AEC/Section8/Lemma83Isolation.lean) (**done**, cycle 119) |
| `infra_83_bundleOf_orderMap` | bundles along an order embedding | [`Lemma83Isolation.lean`](AEC/Section8/Lemma83Isolation.lean) (**done**, cycle 119) |
| `infra_83_sample_tp_orderMap` | homogeneous samples along `I ↪o S.α` have the template colors | [`Lemma83Isolation.lean`](AEC/Section8/Lemma83Isolation.lean) (**done**, cycle 119) |
| `infra_83_limit_into_sample` | the bundled-piece EM value `F(I)` embeds strongly into a homogeneous sample | [`Lemma83Isolation.lean`](AEC/Section8/Lemma83Isolation.lean) (**done**, cycle 120) |
| `infra_83_pair_into_sample` | the template pair `F_X(I) ≤ F_Y(I)` maps strongly into a homogeneous sample | [`Lemma83Isolation.lean`](AEC/Section8/Lemma83Isolation.lean) (**done**, cycle 121) |
| `infra_83_pair_into_sample_along` | template pair of `I` into a homogeneous sample along `I ↪o S.α` | [`Lemma83Isolation.lean`](AEC/Section8/Lemma83Isolation.lean) (**done**, cycle 122) |
| `infra_83_subLang_limit_into_sample` | sublanguage template value of `I` into the `L₀`-reduct of a homogeneous sample | [`Lemma83Isolation.lean`](AEC/Section8/Lemma83Isolation.lean) (**done**, cycle 123) |
| `infra_83_mix_hullVal_match` | sample matches of the sublanguage X/Y pieces commute with the mixed sort map | [`Lemma83Isolation.lean`](AEC/Section8/Lemma83Isolation.lean) (**done**, cycle 124) |
| `infra_83_mix_pair_into_sample` | the mixed sublanguage template pair `X_I ≤ Y_I` maps strongly into a homogeneous sample | [`Lemma83Isolation.lean`](AEC/Section8/Lemma83Isolation.lean) (**done**, cycle 125) |
| `infra_83_mix_pair_into_sample_along` | mixed template pair into a homogeneous sample along `I ↪o S.α` | [`Lemma83Isolation.lean`](AEC/Section8/Lemma83Isolation.lean) (**done**, cycle 126) |
| `infra_83_wellOrder_into_saturated` | well-orders of size `< κ` embed into `κ`-order-saturated orders | [`Lemma83Isolation.lean`](AEC/Section8/Lemma83Isolation.lean) (**done**, cycle 127) |
| `infra_83_mix_pair_into_saturated_sample` | mixed template pair of a small well-order into an order-saturated homogeneous sample | [`Lemma83Isolation.lean`](AEC/Section8/Lemma83Isolation.lean) (**done**, cycle 128) |
| `infra_83_good_of_closure` | good evaluation indices from closure of Y_I under ret and the sort intersection Y_I ∩ X = X_I | [`Lemma83Isolation.lean`](AEC/Section8/Lemma83Isolation.lean) (**done**, cycle 129) |
| `infra_83_piece_matches_bounded` | bounded-arity compatible matches of template pieces into a sample homogeneous through n | [`Lemma83Isolation.lean`](AEC/Section8/Lemma83Isolation.lean) (**done**, cycle 130) |
| `infra_83_piece_matches_bounded_along` | Bounded-width pieces along an arbitrary order map e : D -> S.alpha into a sample homogeneous only through arity n: pieces on supports of size <= n embed compatibly, generators to moved bundles (with infra_83_sample_tp_orderMap_bounded) | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 174) |
| `infra_83_sgt_of_piece_arrow` | Galois-type match from an arrow of a piece: a sub-object Y_u of Y_I over X_I containing the tuple d, with h : Y_u -> U over toA, gives tp(j(d)/X_I) = tp(h(d)/A)|toA (Galois transitivity at the base level); no arrow of Y_I | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 175) |
| `infra_83_marked_of_piece_arrows` | Marked from piece arrows: per bounded c, a piece Y_u of Y' over X' holding a preimage d of (b,c), h : Y_u -> N.Y over toA carrying the mark part to N.b o tau, and >= nu Cor 6.16 indices with retraction images of h(d) in toA[X'] (Galois match via infra_83_sgt_of_piece_arrow) | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 176) |
| `infra_83_sample_X_embedding` | In a sample-like structure (g : N = F(Jp), X = g^-1 F(emb)[F(J)]), every order embedding e : J0 -> J gives a tau-embedding F(J0) -> N with image in X (g o phi = F(emb) o F(e)); g is a tau-isomorphism (infra_83_sample_tauEquiv) | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 179) |
| `infra_83_sample_pair_square` | Pair square into a sample-like structure along order maps: e0 : J0 -> J, e : Z0 -> Jp, i0 : J0 -> Z0 with e0;emb = i0;e give tau-embeddings phiX : F(J0) -> N (into X), phiY : F(Z0) -> N with phiY o F(i0) = phiX | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 180) |
| `infra_83_square_extension` | Order maps for the pair square by saturation: a strictly increasing partial map on matched positions D (containing i0[J0], agreeing with emb o e0) extends to e : Z0 -> Jp with e0;emb = i0;e when Jp is kappa-order-saturated and #Z0 < kappa | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 181) |
| `infra_83_eX_bijective` | In ret-sample data the X-identification eX : F(J) -> X is bijective (surjective + F o incl o eX = F(emb) injective) | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 182) |
| `infra_83_ret_sample_tau` | RetSampleLike strengthened: eX a strong (bijective) tau-embedding F(J) -> X and F a strong tau-embedding Y -> F(Jp); re-verified on the real samples (infra_83_pairMS3_coherent_colors); exposed by infra_83_ret_sample_tau | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 183) |
| `infra_83_sample_toA` | Carrier map of toA: for e0 : J0 -> J, eX o F(e0) : F(J0) -> X of a ret-sample is a strong tau-embedding with F(incl(phi x)) = F(emb)(F(e0) x) | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 184) |
| `infra_83_toA_arrow` | toA as a scheme arrow: a template-side base X' identified with F(J0) by a strong tau-embedding psi and an order map e0 : J0 -> J into a ret-sample give SystemArrow toA : X' -> M.X with F(incl(toA x)) = F(emb)(F(e0)(psi x)) | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 185) |
| `infra_83_piece_arrow_factor` | Piece arrow h by factoring: a strong tau-embedding gY : Y_u -> F(Jp) with image in F[M.Y] factors as F o h for a scheme arrow h : Y_u -> M.Y (strongness by AEC coherence) | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 186) |
| `infra_83_square_of_F` | The pair square inclu;h = toA;incl as scheme arrows from the F(Jp) readings F(h(inclu x)) = F(incl(toA x)) (F injective); supplies hh of infra_83_sgt_of_piece_arrow | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 187) |
| `infra_83_piece_match_arrows` | Arrow part of one bounded-list match: with X' = F(J0) via strong psi, e0 : J0 -> J, and a piece Y_u >= X' mapping strongly into F(Jp) inside F[M.Y] and agreeing on X' with F(emb) o F(e0) o psi, there are scheme arrows toA : X' -> M.X, h : Y_u -> M.Y forming the pair square with F o h = gY | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 188) |
| `infra_83_mark_clause` | Mark clause of one bounded-list match: if h reads the template mark positions as the sample mark values (F(h(m k)) = F(markY M k)), then with the sample's position identification tau, h carries the mark part to M.b o tau | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 190) |
| `infra_83_one_match_of_piece` | One bounded-list match assembled from template-side piece data: from ret-sample data and a piece X' <= Y_u with strong psi : X' -> F(J0), strong gY : Y_u -> F(Jp) inside F[M.Y] agreeing on X', an L0 reading of gY, the sort intersection and mark positions read as markY, get toA, h, tau with the square, mark and count clauses | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 191) |
| `infra_83_piece_mark_reading` | Mark reading of a piece from mark constants: if template marks are constants of the piece, mN embeds the piece into the sample, the sample reads the constants through g as F(markY M k), and gY = g o mN, then gY (m k) = F(markY M k) | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 197) |
| `infra_83_tau_embedding_of_reading` | tau-embedding gY of a piece from its pair-language match: if the piece's L-structure reducts along phi to its L'-structure and g carries the phi-reduct of the sample to B, then g o mN is an L'-embedding | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 198) |
| `infra_83_hull_image_closed` | Image of a hull piece stays in a closed set: if every element of the piece is a term in generators v, mN is an L-embedding, and T is closed under L-functions and contains mN(v i), then mN[A] is inside T (the range clause gY x in F[M.Y] from the Y-copy closure) | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 199) |
| `infra_83_gY_strong_of_FZ` | Strongness of gY from a Y_H = F(Z_H) identification: if the piece is identified with F(Z0) by a strong psiY and gY = F(eZ) o psiY for an order embedding eZ, then gY is strong | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 200) |
| `infra_83_piece_XH_of_chart` | X-sort reading of a piece from its chart: if gY[Y_u] meets the X-copy W exactly in the chart copy C and C lies in gY[X'], then every point of gY[Y_u] in W comes from X' (hXH of piece_meet) | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 201) |
| `infra_83_expansion_transport` | Transport of a pair-language expansion along a tau-isomorphism: if A0's L-structure has phi-reduct its L'-structure and e : A0 = A as L'-structures, the induced L-structure on A has phi-reduct the L'-structure of A (hAf/hAr of piece_clauses_of_match for scheme values) | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 203) |
| `infra_83_piece_object` | Template piece between X' and Y' holding a small set: for incl' : X' -> Y' at level nu and at most nu points s of Y', a scheme object Y_u at level nu with inclu : X' -> Y_u, j : Y_u -> Y', inclu ; j = incl', j[Y_u] containing every s i (LS at exact cardinality, coherence) | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 204) |
| `infra_83_piece_with_tuple` | Template piece holding a preimage of a small tuple: for incl' : X' -> Y' and at most nu occurrences w of Y' (e.g. seqJoint b c), a piece X' <= Y_u <= Y' and a tuple d of Y_u with j(d) = w | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 205) |
| `infra_83_mark_positions` | Mark positions of a piece tuple: every tuple d of a one-vertex piece indexed by Fin n + cIdx has d (inl a) = <*, m a> with m k := (d (inl k)).2 (hdm of the piece data) | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 206) |
| `infra_83_piece_for_list` | Piece, preimage and mark positions for one bounded list: for incl' : X' -> Y', a mark b indexed by Fin n and a bounded c, a piece X' <= Y_u <= Y', a preimage d of (b, c) and mark positions m with d (inl a) = <*, m a> (hj, hjd, hdm of the piece data) | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 210) |
| `infra_83_dominated_of_local_arrows` | All-domination from per-list arrows into isolating pairs: if for every bounded c an arrow h_c : Y -> Y'_c makes tp(h_c(b), h_c(c)/X) isolated relative to h_c(b) over the pushed inclusion, then Y is all-dominated over X + b (local form of dominated_pull for arity removal) | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 207) |
| `infra_83_dominated_of_piece_isolation` | All-domination from isolation on pieces: if for every bounded c a piece X <= Y_u <= Y holds a preimage d of (b, c) with tp(d/X) in Y_u isolated relative to its b-part, then Y is all-dominated over X + b (relIso_push along j) | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 208) |
| `infra_83_marked_of_pieces` | Marked from pieces: X <= Y with mark b is marked once a piece X <= Y0 <= Y holding a preimage of b realizes the prescribed type there (realizes_push) and every bounded c has a piece holding a preimage of (b, c) with relatively isolated type | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 209) |
| `infra_83_realizes_piece_iff` | Prescribed-type clause is local to pieces: for a piece X <= Y0 <= Y holding a preimage b0 of the mark b, b realizes the prescribed type over X in Y iff b0 does in Y0 (realizes_push / realizes_pull) | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 211) |
| `infra_83_relIso_piece_iff` | Relative isolation is local to pieces: for a piece X <= Y_u <= Y holding a preimage d of (b, c), tp(b, c/X) in Y is isolated relative to b iff tp(d/X) in Y_u is (relIso_push / relIso_pull) | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 212) |
| `infra_83_dominated_iff_pieces` | All-domination checked on pieces: Y is all-dominated over X + b iff for every bounded c and every piece X <= Y_u <= Y holding a preimage d of (b, c), tp(d/X) in Y_u is isolated relative to its b-part (pieces exist by piece_with_tuple) | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 213) |
| `infra_83_marked_iff_pieces` | Marked pairs checked on one piece holding the mark: (X <= Y, b) is marked iff b0 realizes the prescribed type in a piece Y0 holding it and every bounded (b, c) type is isolated on every piece holding a preimage | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 214) |
| `infra_83_full_single_of_pieces` | Lemma 8.3 (P.scheme) reduced to realization plus isolation on pieces: Lemma83Conclusion holds once, at every closed-tail well-order I, the template mark realizes the prescribed type and every bounded (mk_I, c) type is isolated on some piece X_I <= Y_u <= Y_I holding a preimage | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 215) |
| `infra_83_retSample_Y_link` | Sample F linked to its Y-copy: RetSampleLike strengthened (verified on the real samples, where the Y-copy F o iota has the range of F) so that F[M.Y], read through g, is closed under the Y-language (hT of piece_clauses_of_match) | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 216) |
| `infra_83_piece_of_suborder` | A piece Y_u = F(Z_u) from a sub-order: if Y' is identified with F(Z) by a tau-iso phi, sZ : Z0 <-o Z with |F(Z0)| = nu, and phi o incl' lands in F(sZ)[F(Z0)], then there is a piece X' <= Y_u <= Y' with a strong psiY : Y_u -> F(Z0) and phi o j = F(sZ) o psiY | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 217) |
| `infra_83_dominated_of_primeness` | Arity removal reduced to constructive primeness: on the Theorem 7.9 tail, Y is all-dominated over X + b (finite b) once Y maps over X onto b' into every all-dominated V over X + b' with tp(b'/X) = tp(b/X) (Theorem 7.9 existence + dominated_pull); no arity bound on c | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 218) |
| `infra_83_dominated_iff_primeness` | All-domination iff constructive primeness on the Theorem 7.9 tail: for finite b, Y is all-dominated over X+b iff Y maps over X (b to b') into every all-dominated V over X+b' with the same type; so full_single_of_primeness loses nothing | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 227) |
| `infra_83_dominated_iff_primeness_at` | Pointwise at every closed level: all-domination of a finite mark iff constructive primeness (forward by infra_79_primeness_same_level, backward by dominated_of_primeness_at) | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 229) |
| `infra_83_full_single_of_dominated` | Lemma 8.3 from the pair-language templates once, at each closed well-ordered level, the template mark realizes the prescription and is all-dominated over X_I (equivalent to the primeness form) | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 228) |
| `infra_83_full_single_of_dominated_target` | Lemma 8.3 from the templates once, at each closed well-ordered level, the template mark realizes the prescription and Y_I maps over X_I into some V where the image of the mark is all-dominated (pulled back by dominated_pull) | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 230) |
| `infra_83_full_single_of_realization_target` | Lemma 8.3 from the templates once, at each closed well-ordered level, Y_I maps over X_I into some V where the image of the template mark realizes the prescription and is all-dominated (both pulled back: realizes_pull, dominated_pull); Theorem 7.9 existence supplies V, the template arrow h remains | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 231) |
| `infra_83_dominated_reindex` | All-domination of a mark is invariant under relabelling its index type by a bijection (via infra_82_isolated_reindex_mark); bridge from Pr.assign indices to the template ULift (Fin n) | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 232) |
| `infra_83_realizes_reindex` | If b' realizes p with identity index maps, b' o e realizes p through the bijection e (companion of dominated_reindex for feeding Theorem 7.9 existence into full_single_of_realization_target) | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 233) |
| `infra_83_full_single_of_template_arrows` | Lemma 8.3 from the templates once, at each closed well-ordered level, Y_I maps over X_I into every all-dominated realization (V,b') of the prescribed type carrying the mark to b' up to a relabelling ULift(Fin n) = idx; Theorem 7.9 existence at closed levels supplies (V,b'), realization and all-domination pulled back. Remaining: the template arrow (constructive primeness of Y_I) | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 234) |
| `infra_83_arrow_of_cover` | Compatible strong embeddings on a strong directed cover of M (images covering M) glue to one strong f : M -> N extending them (via Lemma 2.1 limit in K, M identified with the limit); the union step of the nested-list arity removal | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 236) |
| `infra_83_arrow_of_substructure_cover` | Substructure form of arrow_of_cover: a directed family of strong substructures covering M with compatible strong arrows g_A : A -> N glues to a strong f : M -> N extending each g_A (directed system subSystem83 by inclusion) | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 237) |
| `infra_83_arrow_of_chain` | Recursion-and-union skeleton of the nested-list arity removal: if M is the union of an increasing chain of strong substructures A n and every strong g : A n -> N extends to a strong g' : A (n+1) -> N, then any strong g0 : A 0 -> N extends to a strong f : M -> N | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 238) |
| `infra_83_arrow_of_chain_seq` | Sequence form of arrow_of_chain: compatible strong G n : A n -> N on an exhausting chain of strong substructures glue to a strong f : M -> N extending every G n (lets the chain carry an invariant) | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 242) |
| `infra_83_arrow_of_model_chain_seq` | Sequence form of arrow_of_model_chain: compatible strong G n : A n -> N (G(n+1) o s n = G n) on an exhausting chain of strong pieces glue to a strong f : M -> N with f o e n = G n for all n | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 243) |
| `infra_83_arrow_of_dominated_chain_inv` | Dominated-chain primeness with an invariant: step realizations needed only for arrows g : A n -> V satisfying Inv n g, each Prop 7.5(1) extension re-establishing Inv; the glued F : Y -> V extends g0 and restricts to Inv-arrows on every A n (removes the too-strong all-g realization hypothesis) | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 244) |
| `infra_83_template_arrow_of_chain_inv` | Template arrow (full_single_of_template_arrows hypothesis) from nested-list chain data where step realizations are needed only along an invariant Inv that holds for every first-step arrow over X carrying m to b' and is re-established by each Prop 7.5(1) step | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 245) |
| `infra_83_embed_of_tower` | Prop 7.5(1) along one chosen tower: if Y is exhausted by a countable tower of small strong submodels M n (b in M 0) and each (b, M n) is isolated relative to b over X, Y maps over X into every N realizing tp(b/X) sending b to b'; infra_75_embed with AllDominated replaced by isolation on the given stages (the paper's arity removal with bounded-width stages) | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 246) |
| `infra_83_dominated_of_tower_at` | At a closed level a finite mark b of X <= Y is all-dominated once Y has one exhausting countable tower of small strong submodels M n (b in M 0) with each (b, M n) isolated relative to b over X (embed_of_tower + dominated_of_primeness_at) | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 247) |
| `infra_83_full_single_of_towers` | Lemma 8.3 from the templates once, at each closed well-ordered level, the template mark realizes the prescription and Y_I has one exhausting countable tower of small strong submodels containing the mark whose stages are isolated relative to the mark over X_I | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 248) |
| `infra_83_dominated_of_tower_matches_at` | At a closed level a finite mark is all-dominated once Y has an exhausting countable tower of small strong submodels containing it whose stage lists (b, M n) each have a sample match (toA into a sample base at a closed level >= mu, mu retractions almost fixing A, retraction images of the matched list in toA[X], type over X = restricted sample type, sample type isolated relative to the mark): isolation_of_matched_tuple per stage + dominated_of_tower_at | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 249) |
| `infra_83_dominated_of_small_pieces_at` | At a closed level a finite mark b is all-dominated if every small strong submodel M of Y containing b has (b, M) isolated relative to b over X (tower from exists_strong_tower, countable cofinality; then dominated_of_tower_at) | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 250) |
| `infra_83_dominated_iff_small_pieces_at` | At a closed level, all-domination of a finite mark iff isolation (relative to the mark, over X) of (b, M) for every small strong submodel M of Y containing b; the small-pieces reduction loses nothing | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 251) |
| `infra_83_full_single_of_small_pieces` | Lemma 8.3 from the templates once, at each closed well-ordered level, the template mark realizes the prescription and every small strong submodel of Y_I holding the mark is isolated relative to it over X_I (exact form of the remaining all-domination input) | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 252) |
| `infra_83_witness_strong` | List-based tower, strongness: a Galois match (b,s) ~ (b',s') over X gives one strong amalgam (galois_common); hence for a strong witness submodel W of Y inside the list s, a -> s'(phi a) is a strong embedding W -> N (factor through the amalgam + coherence) | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 253) |
| `infra_83_list_realizations` | List-based tower, realizations: for small lists s n of Y with each (b, s n) isolated relative to b over X and N realizing tp(b/X), there are realizations s' n in N matching (b, s n) over X for every n and consistent along entries repeated in s (n+1) (iterated infra_75_place; no strong-submodel stages) | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 254) |
| `infra_83_embed_of_lists` | List-based tower (Prop 7.5(1) without strong-submodel stages): if Y is covered by a directed family of strong witness substructures each inside one of nested small lists s n, and every (b, s n) is isolated relative to b over X, then Y maps over X into every N realizing tp(b/X), b to b' (element-wise map from consistent realizations; strong on each witness via the Galois amalgam; glued by arrow_of_substructure_cover) | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 255) |
| `infra_83_dominated_of_lists_at` | At a closed level a finite mark is all-dominated once Y is covered by a directed family of strong witness substructures, each inside one of nested small lists s n with (b, s n) isolated relative to b over X (embed_of_lists + dominated_of_primeness_at) | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 256) |
| `infra_83_nested_lists` | Nested bounded-width lists from an exhaustion D n (size < mu) of the index set: with pieces Piece J over finite J of size <= lam < mu covering Y, the lists of elements in a piece over <= n indices of D n are small, nested, and absorb every piece (entries of list n have width <= n) | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 257) |
| `infra_83_dominated_of_bounded_lists_at` | At a closed level, with strong monotone finite-support pieces Piece J (size <= lam < mu) covering Y and an exhaustion D n of the indices, the mark is all-dominated once each nested bounded-width list (elements over <= n indices of D n) is isolated with the mark relative to it over X (nested_lists + dominated_of_lists_at) | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 258) |
| `infra_83_range_pieces` | Strong embeddings e J : A J -> M from members of size <= lam, indexed by finite sets, with increasing ranges covering M give monotone strong covering pieces Piece J := range (e J) of size <= lam (the piece data of dominated_of_bounded_lists_at) | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 260) |
| `infra_83_finPieces_pieces` | Generic EM value F.limit I: if every F.obj k has size <= lam, the pieces range(canon(J ∪ {i0})) for finite J ⊆ I are monotone, size <= lam, strong and covering (template piece data for Y_I ≅ FY.limit I) | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 261) |
| `infra_83_pieces_transport` | Monotone strong covering pieces of size <= lam on M transport to any N ≃ M (images under the iso); moves FY.limit I pieces to Y_I along eY | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 262) |
| `infra_83_template_list_data` | If N ≃ F.limit I for finite pieces of size <= lam, #I = mu >= aleph0, cf mu = aleph0, then N carries an exhaustion D n of I (|D n| < mu) and monotone strong covering finite-support pieces of size <= lam: all data of dominated_of_bounded_lists_at except list isolation | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 263) |
| `infra_83_hull_card_le` | The term hull of v : iota -> M has at most max aleph0 #(iota ⊕ Σ L.Functions) elements (a quotient of L.Term iota): source of the piece-size bound F.obj k <= lam for template_list_data | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 264) |
| `infra_83_hull_card_le_finite` | For a finite tuple the term hull has at most max aleph0 #(Σ L.Functions) elements | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 265) |
| `infra_83_subLangPieces_card` | Every piece of the sublanguage hull pieces subLangPieces (finite pieces of the template X/Y values) has at most max aleph0 #(Σ L0.Functions) elements: the uniform lam for template_list_data | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 266) |
| `infra_83_pair_values_small` | infra_83_pair_values plus the uniform piece bound #(FY.obj k) <= ls K for the template's finite pieces (subLangPieces_card + pairLangM2_functions_le); with ls K < mu this is the lam < mu of template_list_data for Y_I ≅ FY.limit I | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 267) |
| `infra_83_eligible_list_data` | At an eligible #I, a model N ≃ F.limit I with finite pieces of size <= ls K carries an exhaustion D n of I (|D n| < #I) and monotone strong covering finite-support pieces of size <= ls K < #I: every input of dominated_of_bounded_lists_at except list isolation | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 268) |
| `infra_83_pair_template_clauses_small` | pair_template_clauses plus finite pieces FY of size <= ls K with Y_I ≅ FY.limit I at every eligible #I (feeds eligible_list_data for the template Y_I) | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 269) |
| `infra_83_full_single_of_template_lists` | Lemma 8.3 (full_single) reduces to: at each closed well-ordered level, realization of the prescription by the template mark, and isolation (relative to the mark over X_I) of the mark with each nested bounded-width list for any exhaustion D of I and monotone strong covering finite-support pieces of Y_I of size <= ls K; the piece data itself is now supplied by the template | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 270) |
| `infra_83_full_single_of_template_list_matches` | Lemma 8.3 (full_single) reduces to realization of the template mark plus, for every template piece system and n, a sample match of (mark, nestedList n) into an actual sample pair A <= U at a closed level >= #I (toA : X_I -> A, #I almost-fixing retractions, retraction images in toA[X_I], same Galois type along toA, tp(dU/A) isolated rel. mark); isolation discharged via isolation_of_matched_tuple | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 271) |
| `infra_83_tuple_match_of_piece_arrow` | For one tuple c (#c < nu), piece-arrow data into a marked sample pair N (piece Y_u over X' with preimage d of (b,c), h : Y_u -> N.Y over toA, marks to N.b∘tau, >= nu good Cor 6.16 indices) give the matched-tuple datum of isolation_of_matched_tuple: retained retractions, images in toA[X'], Galois type along toA, sample isolation | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 272) |
| `infra_83_full_single_of_template_list_piece_arrows` | Lemma 8.3 (full_single) from realization of the template mark + for every template piece system and n, piece-arrow data for (mark, nestedList n) into a marked sample pair (piece Y_u over X_I with preimage d, h over toA, marks to N.b∘tau, >= #I good Cor 6.16 indices); this is the planned tip infra_83_dominated_of_list_piece_arrows | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 273) |
| `infra_83_full_single_of_template_list_piece_data` | Lemma 8.3 (full_single) from realization + per (D, Piece, n) template-side piece data for (mark, nestedList n) (strong psi : X_I -> F(J0), e0, gY : Y_u -> F(Jp) in F[N.Y], L0-reading with ret = G, sort meet, marks) into a ret-sample marked pair; via infra_83_one_match_of_piece | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 274) |
| `infra_83_full_single_of_bounded_lists` | Lemma 8.3 (full_single) reduces to, at each closed well-ordered level: realization of the prescription by the template mark, plus strong monotone covering finite-support pieces of Y_I of size <= lam < #I over an index type with exhaustion D n (|D n| < #I) such that each nested bounded-width list is isolated with the mark relative to it over X_I | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 259) |
| `infra_83_arrow_of_model_chain` | Abstract-chain form of arrow_of_chain for scheme pieces given as arrows: strong pieces A n with strong steps and strong e n : A n -> M covering M; one-step extensions of strong arrows into N give a strong f : M -> N extending g0 (reduced via ranges of e n) | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 239) |
| `infra_83_arrow_of_dominated_chain` | Constructive primeness along a dominated chain (Prop 7.5(1) per step + union): Y exhausted by pieces A n with steps adding marks c n (< mu) all-dominated over A n; if V realizes each g-pushed type of c n over A n, every arrow A 0 -> V extends to Y -> V | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 240) |
| `infra_83_template_arrow_of_chain` | Template arrow (hypothesis of full_single_of_template_arrows) from nested-list chain data: first piece A0 over X holding the mark (all-dominated, < mu), chain exhausting Y with steps all-dominated and realized in V; then for every (V,f,b') with tp(b'/X)=tp(m/X), Y maps over X into V sending mk to b' (Prop 7.5(1) first step + dominated chain) | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 241) |
| `infra_83_template_arrow_of_dominated` | Converse for full_single_of_template_arrows: an all-dominated mark realizing p gives arrows over X carrying it into every realization (V,b') of p (Theorem 7.9 same-level primeness); so the template-arrow hypothesis is exactly all-domination of the template mark | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 235) |
| `infra_83_dominated_of_primeness_at` | Arity removal via constructive primeness at a closed level: on the Lemma 8.3 tail (closedTail and 615-closed), Y is all-dominated over X + b once Y maps over X onto b' into every all-dominated realization V of tp(b/X) (Theorem 7.9 existence at the level + dominated_pull) | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 219) |
| `infra_83_full_single_of_primeness` | Lemma 8.3 (P.scheme) reduced to realization plus constructive primeness: Lemma83Conclusion holds once at every closed-tail well-order I the template mark realizes the prescribed type and Y_I maps over X_I (carrying the mark) into every all-dominated realization of the mark's type at level #I; no width bound on dominated tuples | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 220) |
| `infra_83_piece_of_support` | A piece Y_u = F(S) on a support set holding given points: for Y' identified with F(Z), S in Z with #S = nu, phi o incl' landing in F(S), and points w with phi-images in F(S), a piece X' <= Y_u <= Y' with strong psiY : Y_u -> F(S), phi o j = F(S -> Z) o psiY, holding every w i (piece_of_suborder now also gives psiY onto) | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 221) |
| `infra_83_finite_support` | Finite supports in F(Z): every element of an order presentation value F(Z) has a finite support s, lying in F(S) for every nonempty S containing s (realize_surjective, realize_map); supplies the support sets of piece_of_support | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 222) |
| `infra_83_support_set` | Support set of size nu for a base set and at most nu points: for T in Z with #T = nu >= aleph0 and at most nu elements x i of F(Z), some S containing T has #S = nu and every x i in F(S) | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 223) |
| `infra_83_FZ_piece_for_list` | F(Z_u) piece for one bounded list: for Y' identified with F(Z), T with #T = nu and phi o incl' in F(T), and at most nu occurrences w, some S containing T with #S = nu, a piece X' <= Y_u <= Y' with strong psiY : Y_u -> F(S), phi o j = F(S -> Z) o psiY, and a preimage d of w | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 224) |
| `infra_83_chart_sub_of_points` | X-chart of a matched piece lies in the image of X' from its points: if gY o inclu = F(emb) o F(e0) o psi with psi onto and every X-chart point of T lies in e0[J0], then F of the chart of T lies in gY[X'] (input (iii), hsub of piece_XH_of_chart) | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 225) |
| `infra_83_full_single_of_piece_arrows` | Lemma83Conclusion for the constructed template from piece arrows of each value: per bounded c, a piece Y_u of Y_I over X_I with a preimage of (mk_I,c), h : Y_u -> N.Y over toA : X_I -> N.X carrying the mark, and >= #I good Cor 6.16 indices | [`Lemma83PieceMatch.lean`](AEC/Section8/Lemma83PieceMatch.lean) (**done**, cycle 177) |
| `infra_83_hull_emb_const` | matches of template hulls carry designated constants (marks) to the sample's constants | [`Lemma83Isolation.lean`](AEC/Section8/Lemma83Isolation.lean) (**done**, cycle 132) |
| `infra_83_hull_emb_term` | matches of template hulls evaluate terms at the matched generators | [`Lemma83Isolation.lean`](AEC/Section8/Lemma83Isolation.lean) (**done**, cycle 132) |
| `infra_83_range_closed` | images of L-embeddings (template matches) are closed under the function symbols | [`Lemma83Isolation.lean`](AEC/Section8/Lemma83Isolation.lean) (**done**, cycle 133) |
| `infra_83_range_closed_binary` | matched Y-images are closed under g(code, -) for codes in the image (hclosed of good_of_closure) | [`Lemma83Isolation.lean`](AEC/Section8/Lemma83Isolation.lean) (**done**, cycle 133) |
| `infra_83_card_codes` | at least #X_I retraction indices have codes in the matched base when codes cover it | [`Lemma83Isolation.lean`](AEC/Section8/Lemma83Isolation.lean) (**done**, cycle 134) |
| `infra_83_good_codes_of_match` | at least #X_I evaluation indices send matched Y_I into matched X_I (closure + sort intersection + eval law + code cover) | [`Lemma83Isolation.lean`](AEC/Section8/Lemma83Isolation.lean) (**done**, cycle 134) |
| `infra_83_ret_term_into_X` | Ret-terms ret(c_i, y), y ∈ F(Y), land in the X-copy F(J) under the Cor 6.16 eval law (paper's (7): ret over the J-skeleton lands in X). | [`Lemma83PairSamplesR.lean`](AEC/Section8/Lemma83PairSamplesR.lean) (**done**, cycle 139) |
| `infra_83_ret_term_fix_finite` | Under the eval law, for finite A ⊆ J only finitely many codes c_i move some F(x), x ∈ A (via infra_83_ret_term_almost_id from Cor 6.16 almost_id). | [`Lemma83PairSamplesR.lean`](AEC/Section8/Lemma83PairSamplesR.lean) (**done**, cycle 140) |
| `infra_83_ret_term_fix_card` | With #index infinite, the codes c_i fixing F(x) for all x in a finite A ⊆ J have full cardinality #index (toward #I ≤ #{good i}). | [`Lemma83PairSamplesR.lean`](AEC/Section8/Lemma83PairSamplesR.lean) (**done**, cycle 141) |
| `infra_83_ret_term_fix_card_mu` | For a marked pair of infinite size μ, the codes fixing F(x) on a finite A ⊆ J number exactly μ. | [`Lemma83PairSamplesR.lean`](AEC/Section8/Lemma83PairSamplesR.lean) (**done**, cycle 142) |
| `infra_83_ret_image_into_X` | Set form: ret(c_i, ·) '' F(Y) ⊆ F(J) for every code under the Cor 6.16 eval law. | [`Lemma83PairSamplesR.lean`](AEC/Section8/Lemma83PairSamplesR.lean) (**done**, cycle 143) |
| `infra_83_ret_good_card_mu` | For infinite μ and finite A ⊆ J, exactly μ codes fix F(A) pointwise and send F(Y) into F(J). | [`Lemma83PairSamplesR.lean`](AEC/Section8/Lemma83PairSamplesR.lean) (**done**, cycle 144) |
| `infra_83_ret_admission` | admission records ret = Cor 6.16 retractions of the sample's marked pair (RetSampleLike / pairMAdmittedS3; verified on the pairR samples by infra_83_pairMS3_coherent_colors) | [`Lemma83SampleLikeY.lean`](AEC/Section8/Lemma83SampleLikeY.lean) (**done**, cycle 145) |
| `infra_83_XH_sort` | X_H := X-sort part of the Y_H term hull (paper: chart sorts of the whole hull); X_H = F(J_H) | [`XSortPieces83.lean`](AEC/Section8/XSortPieces83.lean) (**done**, Dec 2) |
| `infra_83_XH_sort_sample` | Sample level: the Y-language hull of any family meets the X-copy exactly in F of its own X-chart (X_H = F(J_H) for X_H the X-sort of the whole hull) | [`XSortSample83.lean`](AEC/Section8/XSortSample83.lean) (**done**, cycle 155) |
| `infra_83_XH_sort_pieces` | For the template colors, in each piece-k witness sample the Y-hull of the J/Z-coordinates meets the X-copy exactly in F of its own (nonempty) X-chart: the paper's X_H at piece level | [`XSortSample83.lean`](AEC/Section8/XSortSample83.lean) (**done**, cycle 156) |
| `infra_83_bounded_list_match` | bounded list u and r_i(u) positions match a bounded-arity homogeneous sample; partial order maps extend to J_H → J, W_H → W; F embeds X_H into X, u ↦ u* | [`Lemma83RetGood.lean`](AEC/Section8/Lemma83RetGood.lean) (open, cycle 154) |
| `infra_83_arity_removal` | Prop 7.5 arity removal: nested bounded-width lists + constructive primeness give Y_I -> V over X_I+b with V all-dominated; pull back | [`Lemma83TupleDominated.lean`](AEC/Section8/Lemma83TupleDominated.lean) (open, cycle 174) |
| `infra_83_order_extend_linear` | order saturation extends strictly monotone partial maps from any linear order of size < κ (J_H → J, W_H → W) | [`OrderSat83.lean`](AEC/Section8/OrderSat83.lean) (**done**, cycle 157) |
| `infra_83_retr_fix_small` | For Z ⊆ X, all but at most |Z| + ℵ₀ Cor 6.16 retractions fix Z pointwise (paper's (7) majority setup) | [`Lemma83RetGood.lean`](AEC/Section8/Lemma83RetGood.lean) (**done**, cycle 158) |
| `infra_83_retr_majority` | Of κ retained retractions, exactly κ fix a set Z with |Z| + ℵ₀ < κ pointwise (majority setup of (7) with Lemma 6.11) | [`Lemma83RetGood.lean`](AEC/Section8/Lemma83RetGood.lean) (**done**, cycle 159) |
| `infra_83_tied_from_retractions_tuple` | (7) for one tuple: if every retraction image r_i(d) of a tuple d of U lies in toA[A'], tp(d/A) is tied free over its restriction to A' (Lemma 6.11 mixed; no whole-object arrow) | [`Lemma83TupleDescent.lean`](AEC/Section8/Lemma83TupleDescent.lean) (**done**, cycle 160) |
| `infra_83_isolation_of_matched_tuple` | Bounded-arity step for one matched tuple: X_H -> X by toA, u in Y_H identified with u* in the sample (Galois type over X_H), only retraction images of u* in toA[X_H], tp(u*/X) isolated rel b* => tp(u/X_H) isolated rel b (tuple (7) + left congr + mixed Lemma 7.6); no arrow of Y_H | [`Lemma83TupleDominated.lean`](AEC/Section8/Lemma83TupleDominated.lean) (**done**, cycle 165) |
| `infra_83_realizes_of_match` | The mark realizes p_X from a match over the base only: b has the Galois type over X of the restriction along onX of a tuple b' realizing p_X' (Pr.along); no arrow of the upper objects | [`Lemma83TupleDominated.lean`](AEC/Section8/Lemma83TupleDominated.lean) (**done**, cycle 168) |
| `infra_83_dominated_of_matched_tuples` | All-domination of Y' over X'+b from per-bounded-tuple matching data into closed-level sample pairs (identification of (b,c) with u*, retraction images of u* in toA[X'], isolation of tp(u*/A) rel b*); matching may vary with c | [`Lemma83TupleDominated.lean`](AEC/Section8/Lemma83TupleDominated.lean) (**done**, cycle 166) |
| `infra_83_dominated_of_marked_matches` | All-domination of Y' over X'+b from per-bounded-tuple matches into marked sample pairs with Cor 6.16 families (nu indices sending u*=(N.b o tau, c*) into toA[X'], u* identified with (b,c) over X'); isolation from N.dominated | [`Lemma83TupleDominated.lean`](AEC/Section8/Lemma83TupleDominated.lean) (**done**, cycle 167) |
| `infra_83_marked_of_marked_matches` | Template-side pair X'<=Y' with finite b is marked (b realizes p_X' and Y' all-dominated over X'+b) from per-bounded-tuple matches into marked sample pairs with Cor 6.16 families; no arrow of the whole Y' | [`Lemma83TupleDominated.lean`](AEC/Section8/Lemma83TupleDominated.lean) (**done**, cycle 169) |
| `infra_83_marked_of_marked_matches_card` | Marked from bounded matches where each match only needs at least nu Cor 6.16 indices whose images of u* lie in toA[X'] (retain exactly nu: infra_83_pick_retained) | [`Lemma83TupleDominated.lean`](AEC/Section8/Lemma83TupleDominated.lean) (**done**, cycle 170) |
| `infra_83_full_single_of_value_matches` | Lemma83Conclusion for the constructed pair template from bounded-list matches of each value (per bounded c: marked sample N, toA : X_I -> N.X, >= #I Cor 6.16 indices sending u* into toA[X_I], tp(mk_I,c/X_I) = tp(u*/N.X)|toA); no whole-value arrow | [`Lemma83FullMatches.lean`](AEC/Section8/Lemma83FullMatches.lean) (**done**, cycle 173) |
| `infra_83_dominated_of_tuple_retractions` | All-domination along an arrow of pairs into an all-dominated pair from retraction images of each bounded tuple (b,c) only (tuple (7) + host transfer + Lemma 7.6); no whole-object image hypothesis | [`Lemma83TupleDominated.lean`](AEC/Section8/Lemma83TupleDominated.lean) (**done**, cycle 162) |
| `infra_83_descent_of_tuple_retractions` | Thm 7.9 descent step (mixed levels nu<=l, bounded mark) with the whole-object image hypothesis replaced by retraction images of each bounded tuple toU(b',c) only | [`Lemma83TupleDominated.lean`](AEC/Section8/Lemma83TupleDominated.lean) (**done**, cycle 163) |
| `infra_83_marked_of_sample_tuples` | A pair with an arrow of pairs into a marked sample pair is marked (realizes p_X, all-dominated over X+b) given only that the nu retractions send each bounded tuple (b,c) into the image of X | [`Lemma83TupleDominated.lean`](AEC/Section8/Lemma83TupleDominated.lean) (**done**, cycle 164) |
| `infra_83_tied_from_marked_retractions` | (7) in a marked sample pair: nu distinguished Cor 6.16 retraction indices whose images of a tuple d of N.Y lie in toA[A'] give tp(d/N.X) tied free over its restriction to A' | [`Lemma83TupleDescent.lean`](AEC/Section8/Lemma83TupleDescent.lean) (**done**, cycle 161) |
| `infra_83_pairMS3_coherent_colors` | coherent colors over ret-admitted samples (pairMAdmittedS3), witnesses = pairR samples with str | [`Lemma83SampleLikeY.lean`](AEC/Section8/Lemma83SampleLikeY.lean) (**done**, cycle 145) |
| `infra_83_retSampleLike_good` | in a RetSampleLike structure, for finite A ⊆ J exactly μ codes fix F(A) and send F(Y) into F(J) | [`Lemma83SampleLikeY.lean`](AEC/Section8/Lemma83SampleLikeY.lean) (**done**, cycle 148) |
| `infra_83_joint_S3_good` | Joint ret-admitted samples (homogeneous through n, size ≥ κ) live in structures where every finite part of X is fixed by μ codes whose ret-translates send Y into X | [`Lemma83SampleLikeY.lean`](AEC/Section8/Lemma83SampleLikeY.lean) (**done**, cycle 148) |
| `infra_83_card_codes_cofinite` | removing finitely many indices from an infinite bijective preimage keeps its size | [`Lemma83SampleLikeY.lean`](AEC/Section8/Lemma83SampleLikeY.lean) (**done**, cycle 149) |
| `infra_83_ret_good_in` | For infinite T ⊆ J and finite A, at least #T codes lie in T, fix F(A) pointwise and send F(Y) into F(J) (code-cover half of #I ≤ #{good i}) | [`Lemma83SampleLikeY.lean`](AEC/Section8/Lemma83SampleLikeY.lean) (**done**, cycle 149) |
| `infra_83_samples_core` | Lemma 8.3 proof (P.scheme): sample pair with base E(J) embedded into E(J + W) over the base | [`Lemma83Samples.lean`](AEC/Section8/Lemma83Samples.lean) (**done**, cycle 101) |
| `infra_83_samples_order_exists` | Lemma 8.3 proof (P.scheme): the W of the samples exists | [`Lemma83Samples.lean`](AEC/Section8/Lemma83Samples.lean) (**done**, cycle 101) |
| `infra_83_samples_retractions` | Lemma 8.3 proof (P.scheme): retraction family of the samples | [`Lemma83Samples.lean`](AEC/Section8/Lemma83Samples.lean) (**done**, cycle 101) |
| `infra_83_padded_dense_exists` | Lemma 8.3 proof: padded dense orders exist | [`Lemma83Samples.lean`](AEC/Section8/Lemma83Samples.lean) (**done**, cycle 101) |
| `infra_83_samples_strip` | Lemma 8.3 proof (P.scheme): samples for any J, Y into E(J+) over the base (Prop 6.15) | [`Lemma83Samples.lean`](AEC/Section8/Lemma83Samples.lean) (**done**, cycle 101) |
| `infra_83_color_tower` | Lemma 8.3 proof: generic coherent color extraction (Theorem 2.6 tower) | [`HullExtract83.lean`](AEC/Section8/HullExtract83.lean) (**done**, cycle 102) |
| `infra_83_pair_sample_family` | Lemma 8.3 proof: expanded pair samples as a thinning-closed colored sample family | [`HullExtract83.lean`](AEC/Section8/HullExtract83.lean) (**done**, cycle 105: `infra_83_pairM_colors_demand` in [`Lemma83PairDemandM.lean`](AEC/Section8/Lemma83PairDemandM.lean)) |
| `infra_83_template_from_colors` | Lemma 8.3 proof: EM-limit pair template from coherent colors | [`HullExtract83.lean`](AEC/Section8/HullExtract83.lean) (open, cycle 102) |
| `infra_83_order_sat_extension` | Lemma 8.3 proof: order saturation extension lemma | [`OrderSat83.lean`](AEC/Section8/OrderSat83.lean) (**done**, cycle 102) |
| `infra_83_saturated_orders_exist` | Lemma 8.3 proof: saturated padded dense orders at tail levels | [`Lemma83Samples.lean`](AEC/Section8/Lemma83Samples.lean) (**done**, cycle 102) |
| `infra_83_color_tower_section2` | Lemma 8.3 reuse check: Section 2 colors as instance of the generic tower | [`HullExtract83Section2.lean`](AEC/Section8/HullExtract83Section2.lean) (**done**, cycle 102) |
| `infra_83_order_sat_lex` | Lemma 8.3 proof: lex product with a complete well-order preserves order saturation | [`OrderSat83.lean`](AEC/Section8/OrderSat83.lean) (**done**, cycle 102) |
| `infra_83_small_saturated_order` | Lemma 8.3 proof: some κ-order-saturated order exists | [`OrderSat83.lean`](AEC/Section8/OrderSat83.lean) (**done**, cycle 102) |
| `infra_83_order_sat_pilex` | Lemma 8.3 proof: saturation of a lexicographic power | [`OrderSat83.lean`](AEC/Section8/OrderSat83.lean) (**done**, cycle 102) |
| `infra_83_pilex_params` | Lemma 8.3 proof: index and value orders for the lex power | [`OrderSat83.lean`](AEC/Section8/OrderSat83.lean) (**done**, cycle 102) |
| `infra_83_large_saturated_samples` | Lemma 8.3 proof: arbitrarily large order-saturated pair samples | [`Lemma83Samples.lean`](AEC/Section8/Lemma83Samples.lean) (**done**, cycle 102) |
| `infra_83_color_coherence` | Lemma 8.3 proof: coherence of extracted colors under sub-tuple restriction | [`HullExtract83.lean`](AEC/Section8/HullExtract83.lean) (**done**, cycle 102) |
| `infra_83_em_pieces_system` | Lemma 8.3 proof: generic EM directed system from finite pieces | [`EMExtend83.lean`](AEC/Section8/EMExtend83.lean) (**done**, cycle 102) |
| `infra_83_em_extension_generic` | Lemma 8.3 proof: generic EM order presentation from finite pieces | [`EMPresent83.lean`](AEC/Section8/EMPresent83.lean) (**done**, cycle 103) |
| `infra_83_pair_pieces` | Lemma 8.3 proof: finite-piece functors for the pair components | [`OrderColimit83.lean`](AEC/Section8/OrderColimit83.lean) (**done**, cycle 108) |
| `infra_83_em_functor_generic` | Lemma 8.3 proof: functoriality of generic EM values | [`EMExtend83.lean`](AEC/Section8/EMExtend83.lean) (**done**, cycle 102) |
| `infra_83_em_natural_maps` | Lemma 8.3 proof: natural maps of EM values from natural maps of pieces | [`EMExtend83.lean`](AEC/Section8/EMExtend83.lean) (**done**, cycle 102) |
| `infra_83_em_presentation_section2` | Lemma 8.3 reuse check: Section 2 pieces as a generic presentation instance | [`EMPresent83.lean`](AEC/Section8/EMPresent83.lean) (**done**, cycle 103) |
| `infra_83_type_colors` | Lemma 8.3 proof: coherent type colors for samples in an expanded language | [`HullTypes83.lean`](AEC/Section8/HullTypes83.lean) (**done**, cycle 103) |
| `infra_83_type_hull_pieces` | Lemma 8.3 proof: term hulls and template pieces from coherent types (expanded language) | [`HullPieces83.lean`](AEC/Section8/HullPieces83.lean) (**done**, cycle 103) |
| `infra_83_hull_finpieces` | Lemma 8.3 proof: hull pieces with vertex LS witnesses form `FinPieces K` | [`HullReduct83.lean`](AEC/Section8/HullReduct83.lean) (**done**, cycle 103) |
| `infra_83_hull_presentation` | Lemma 8.3 proof: enumerated hull pieces and EM order presentation of expanded samples | [`HullReduct83.lean`](AEC/Section8/HullReduct83.lean) (**done**, cycle 103) |
| `infra_83_sublanguage_hulls` | Lemma 8.3 proof: sort hulls in nested sublanguages, strong inclusions | [`HullSub83.lean`](AEC/Section8/HullSub83.lean) (**done**, cycle 103) |
| `infra_83_sort_pieces_hom` | Lemma 8.3 proof: sublanguage pieces with strong natural maps into the full pieces | [`HullSub83.lean`](AEC/Section8/HullSub83.lean) (**done**, cycle 103) |
| `infra_83_bundled_type_colors` | Lemma 8.3 proof: coherent type colors for bundled (multi-sort) samples | [`HullTypes83.lean`](AEC/Section8/HullTypes83.lean) (**done**, cycle 103) |
| `infra_83_bundled_finpieces` | Lemma 8.3 proof: finite pieces of `K` from bundled samples | [`HullBundle83.lean`](AEC/Section8/HullBundle83.lean) (**done**, cycle 103) |
| `infra_83_bundled_presentation` | Lemma 8.3 proof: EM order presentation of bundled hull pieces | [`HullBundle83.lean`](AEC/Section8/HullBundle83.lean) (**done**, cycle 103) |
| `infra_83_subbundle_hom` | Lemma 8.3 proof: hulls of selected sort coordinates, strong natural inclusion | [`HullBundle83.lean`](AEC/Section8/HullBundle83.lean) (**done**, cycle 103) |
| `infra_83_pieces_hom_comp` | Lemma 8.3 proof: composition of piece transformations and induced template maps | [`HullBundle83.lean`](AEC/Section8/HullBundle83.lean) (**done**, cycle 103) |
| `infra_83_piece_into_sample` | Lemma 8.3 proof: template pieces embed in homogeneous samples at enumerated bundles | [`HullBundle83.lean`](AEC/Section8/HullBundle83.lean) (**done**, cycle 103) |
| `infra_83_joint_demand` | Lemma 8.3 proof: color extraction with size and saturation as one demand | [`HullTypes83.lean`](AEC/Section8/HullTypes83.lean) (**done**, cycle 103) |
| `infra_83_hullstrong_substructures` | Lemma 8.3 proof: strong closed substructures give strong term hulls | [`HullReduct83.lean`](AEC/Section8/HullReduct83.lean) (**done**, cycle 103) |
| `infra_83_vertex_ls_expansion` | Lemma 8.3 proof: LS witness expansion so nonempty closed substructures are strong | [`LSExpansion83.lean`](AEC/Section8/LSExpansion83.lean) (**done**, cycle 104) |
| `infra_83_ls_system` | Lemma 8.3 proof: coherent finite-subset LS system over any index type | [`LSSystem83.lean`](AEC/Section8/LSSystem83.lean) (**done**, cycle 103) |
| `infra_83_directed_cover_strong` | Lemma 8.3 proof: models covered by strong directed systems are strong | [`LSSystem83.lean`](AEC/Section8/LSSystem83.lean) (**done**, cycle 103) |
| `infra_83_hull_closed_strong` | Lemma 8.3 proof: submodels closed under finite LS hulls are strong | [`LSSystem83.lean`](AEC/Section8/LSSystem83.lean) (**done**, cycle 103) |
| `infra_83_chain_ls_expansion` | Lemma 8.3 proof: LS witness expansion respecting a strong chain X ⊆ Y ⊆ L | [`LSNested83.lean`](AEC/Section8/LSNested83.lean) (**done**, cycle 104) |
| `infra_83_ls_expanded_samples` | Lemma 8.3 proof: large samples X ≤ Y ≤ L with L expanded by LS witnesses, X and Y closed | [`Lemma83ExpSamples.lean`](AEC/Section8/Lemma83ExpSamples.lean) (**done**, cycle 104) |
| `infra_83_ls_pair_lang` | Lemma 8.3 proof: HullStrong for further expansions of the LS language; hulls stay in closed sorts | [`LSPairLang83.lean`](AEC/Section8/LSPairLang83.lean) (**done**, cycle 104) |
| `infra_83_ls_presentation` | Lemma 8.3 proof (single sort): order presentation from coherent types of LS-closed expansions | [`LSPairLang83.lean`](AEC/Section8/LSPairLang83.lean) (**done**, cycle 104) |
| `infra_83_pair_sort_chain` | Lemma 8.3 proof: sort chain X → Y → L of bundled hull pieces | [`PairChain83.lean`](AEC/Section8/PairChain83.lean) (**done**, cycle 104) |
| `infra_83_hull_in_sort` | Lemma 8.3 proof: hulls of tuples from a closed strong sort are strong in that sort | [`LSPairLang83.lean`](AEC/Section8/LSPairLang83.lean) (**done**, cycle 104) |
| `infra_83_J_colors` | Lemma 8.3 proof: coherent colors of the J-skeleton in LS-expanded samples | [`Lemma83JColors.lean`](AEC/Section8/Lemma83JColors.lean) (**done**, cycle 104) |
| `infra_83_JZ_colors` | Lemma 8.3 proof: coherent colors of two-sort (J in X, Z in Y) skeleton bundles | [`Lemma83JColors.lean`](AEC/Section8/Lemma83JColors.lean) (**done**, cycle 104) |
| `infra_83_JZ_template` | Lemma 8.3 proof: X → Y template from two-sort skeleton colors | [`Lemma83JColors.lean`](AEC/Section8/Lemma83JColors.lean) (**done**, cycle 104) |
| `infra_83_JZW_template` | Lemma 8.3 proof: X → Y → L template from three-sort skeleton colors | [`Lemma83JColors.lean`](AEC/Section8/Lemma83JColors.lean) (**done**, cycle 104) |
| `infra_83_ret_symbol` | Lemma 8.3 proof: retraction-evaluation symbol in the LS language | [`LSRet83.lean`](AEC/Section8/LSRet83.lean) (**done**, cycle 104) |
| `infra_83_ret_interpretation` | Lemma 8.3 proof: interpret ret by the samples' approximate retraction family | [`Lemma83RetSamples.lean`](AEC/Section8/Lemma83RetSamples.lean) (**done**, cycle 104) |
| `infra_83_ret_template` | Lemma 8.3 proof: X → Y → L template of the retraction-expanded samples | [`Lemma83RetSamples.lean`](AEC/Section8/Lemma83RetSamples.lean) (**done**, cycle 104) |
| `infra_83_label_symbols` | Lemma 8.3 proof: old template labels as function symbols; skeleton generates E(I) | [`LabLang83.lean`](AEC/Section8/LabLang83.lean) (**done**, cycle 104) |
| `infra_83_pair_language` | Lemma 8.3 proof: pair language τ + LS witnesses + ret + template labels | [`PairLang83.lean`](AEC/Section8/PairLang83.lean) (**done**, cycle 104) |
| `infra_83_pair_samples_X` | Lemma 8.3 proof: pair-language samples, X closed and generated by the J-skeleton | [`Lemma83PairSamples.lean`](AEC/Section8/Lemma83PairSamples.lean) (**done**, cycle 104) |
| `infra_83_label_transport` | Lemma 8.3 proof: labels transported along E(I) → N (Y-sort labels) | [`LabLang83.lean`](AEC/Section8/LabLang83.lean) (**done**, cycle 104) |
| `infra_83_pair2_samples` | Lemma 8.3 proof: samples in the two-copy pair language, X and Y closed in the sublanguage | [`Lemma83PairSamples.lean`](AEC/Section8/Lemma83PairSamples.lean) (**done**, cycle 105) |
| `infra_83_sublang_bundle_chain` | Lemma 8.3 proof: sort chain X_H → Y_H (sublanguage) → L_H via bundled subPiecesHom | [`HullSubBundle83.lean`](AEC/Section8/HullSubBundle83.lean) (**done**, cycle 105) |
| `infra_83_pair2_template` | Lemma 8.3 proof: concrete three-sort pair2 template, strong natural X→Y→L | [`Lemma83PairTemplate.lean`](AEC/Section8/Lemma83PairTemplate.lean) (**done**, cycle 105) |
| `infra_83_X_hull_eq_FJ` | Lemma 8.3 proof: X-sort pieces are F(J_H) | [`OrderColimit83.lean`](AEC/Section8/OrderColimit83.lean) (**done**, cycle 108) |
| `infra_83_sublang_mix_hom` | Lemma 8.3 proof: X_H (X-language) → Y_H (Y-language) bundled sort map | [`HullSubMix83.lean`](AEC/Section8/HullSubMix83.lean) (**done**, cycle 105) |
| `infra_83_pair3_samples` | Lemma 8.3 proof: three-copy pair samples (X-, Y-, full labels) | [`Lemma83PairSamples3.lean`](AEC/Section8/Lemma83PairSamples3.lean) (**done**, cycle 105) |
| `infra_83_pair3_template` | Lemma 8.3 proof: three-language template, strong natural X→Y→L | [`Lemma83PairTemplate3.lean`](AEC/Section8/Lemma83PairTemplate3.lean) (**done**, cycle 105) |
| `infra_83_Y_hull_eq_FZ` | Lemma 8.3 proof: Y-sort pieces are F(Z_H) | [`OrderColimit83.lean`](AEC/Section8/OrderColimit83.lean) (**done**, cycle 108) |
| `infra_83_pair3_template_strong` | Lemma 8.3 proof: pair3 template sort maps and order-embedding maps strong and commuting | [`Lemma83PairTemplate3.lean`](AEC/Section8/Lemma83PairTemplate3.lean) (**done**, cycle 105) |
| `infra_83_chart_generation` | Lemma 8.3 proof: S ∩ X = F(J_S) for sets closed under X-labels and representation positions | [`LabRep83.lean`](AEC/Section8/LabRep83.lean) (**done**, cycle 105) |
| `infra_83_rep_language` | Lemma 8.3 proof: representation-position functions and pair languages pairLangR/R2/R3 | [`PairLangR83.lean`](AEC/Section8/PairLangR83.lean) (**done**, cycle 105) |
| `infra_83_pairR_samples` | Lemma 8.3 proof: samples with representation positions; X-closed sets meet X in F(J_S) | [`Lemma83PairSamplesR.lean`](AEC/Section8/Lemma83PairSamplesR.lean) (**done**, cycle 105) |
| `infra_83_pairR_template` | Lemma 8.3 proof: template with representation positions; strong natural X→Y→L | [`Lemma83PairTemplateR.lean`](AEC/Section8/Lemma83PairTemplateR.lean) (**done**, cycle 105) |
| `infra_83_sample_X_hull_eq_FJ` | Lemma 8.3 proof: sample X-language hull of chart points = F(J_H) | [`LabRepHull83.lean`](AEC/Section8/LabRepHull83.lean) (**done**, cycle 105) |
| `infra_83_chart_generation_Y` | Lemma 8.3 proof: S ∩ Y = e(F(Z_S)) via transported labels and representation positions | [`LabRepT83.lean`](AEC/Section8/LabRepT83.lean) (**done**, cycle 105) |
| `infra_83_sample_Y_hull_eq_FZ` | Lemma 8.3 proof: sample Y-language hull = e(F(Z_H)) | [`LabRepHull83.lean`](AEC/Section8/LabRepHull83.lean) (**done**, cycle 105) |
| `infra_83_chart_relations` | Lemma 8.3 proof: chart relations in pairLangR4 and template with them | [`Lemma83PairTemplateR4.lean`](AEC/Section8/Lemma83PairTemplateR4.lean) (**done**, cycle 105) |
| `infra_83_saturation_demand` | Lemma 8.3 proof: coherent colors under the joint size / order-saturation demand | [`Lemma83PairDemand.lean`](AEC/Section8/Lemma83PairDemand.lean) (**done**, cycle 105) |
| `infra_83_mark_language` | Lemma 8.3 proof: mark constants (designated terms) | [`MarkLang83.lean`](AEC/Section8/MarkLang83.lean) (**done**, cycle 105) |
| `infra_83_mark_values` | Lemma 8.3 proof: sample mark values in Y, Y closed under mark constants | [`Lemma83MarkValues.lean`](AEC/Section8/Lemma83MarkValues.lean) (**done**, cycle 105) |
| `infra_83_pairM_template` | Lemma 8.3 proof: template with mark constants and chart relations; strong natural X→Y→L | [`Lemma83PairTemplateM.lean`](AEC/Section8/Lemma83PairTemplateM.lean) (**done**, cycle 105) |
| `infra_83_pairM_colors_demand` | Lemma 8.3 proof: marked template colors under the joint demand | [`Lemma83PairDemandM.lean`](AEC/Section8/Lemma83PairDemandM.lean) (**done**, cycle 105) |
| `infra_83_colors_formula` | Lemma 8.3 proof: colors recording coordinate formulas (witness coordinates are chart points) | [`HullColorsFormula83.lean`](AEC/Section8/HullColorsFormula83.lean) (**done**, cycle 106) |
| `infra_83_X_pieces_setlevel` | Lemma 8.3 proof: sample-like admitted class; X-pieces equal F(J_H) through g | [`Lemma83SampleLike.lean`](AEC/Section8/Lemma83SampleLike.lean) (**done**, cycle 106) |
| `infra_83_X_pieces_iso` | Lemma 8.3 proof: X-pieces τ-isomorphic to F(J_k) | [`Lemma83SampleLike.lean`](AEC/Section8/Lemma83SampleLike.lean) (**done**, cycle 106) |
| `infra_83_pairMS_template` | Lemma 8.3 proof: marked template over sample-like structures with X_k ≅ F(J_k) | [`Lemma83SampleLike.lean`](AEC/Section8/Lemma83SampleLike.lean) (**done**, cycle 106) |
| `infra_83_Y_samplelike` | Lemma 8.3 proof: Y-side sample-like data, Y-hull = e₀(F(Z_H)), colors over S2 | [`Lemma83SampleLikeY.lean`](AEC/Section8/Lemma83SampleLikeY.lean) (**done**, cycle 106) |
| `infra_83_pairMS2_template` | Lemma 8.3 proof: pair template with X_k ≅ F(J_k), Y_k ≅ F(Z_k) | [`Lemma83SampleLikeY.lean`](AEC/Section8/Lemma83SampleLikeY.lean) (**done**, cycle 106) |
| `infra_83_pairMS2_limit_local` | Lemma 8.3 proof: local form of the limit pieces F_X(I), F_Y(I) | [`Lemma83SampleLikeY.lean`](AEC/Section8/Lemma83SampleLikeY.lean) (**done**, cycle 106) |
| `infra_83_pairMS2_Y_pieces_coord` | Lemma 8.3 proof: Y_k ≅ F(Z_k) maps coordinates to skeleton points z a (z injective) | [`Lemma83SampleLikeY.lean`](AEC/Section8/Lemma83SampleLikeY.lean) (**done**, cycle 106) |
| `infra_83_pieces_coord_natural` | Lemma 8.3 proof: piece maps move coordinates to coordinates | [`HullSubBundle83.lean`](AEC/Section8/HullSubBundle83.lean) (**done**, cycle 106) |
| `infra_83_pairMS2_Y_charts_coherent` | Lemma 8.3 proof: coherent coordinate charts of the Y-pieces | [`Lemma83SampleLikeY.lean`](AEC/Section8/Lemma83SampleLikeY.lean) (**done**, cycle 106) |
| `infra_83_pairMS2_Y_chart_maps` | Lemma 8.3 proof: transported Y-piece maps on F(H_k) form a functor moving skeleton coordinates | [`Lemma83SampleLikeY.lean`](AEC/Section8/Lemma83SampleLikeY.lean) (**done**, cycle 106) |
| `infra_83_pairMS2_Y_chart_pieces` | Lemma 8.3 proof: Y-pieces naturally ≅ chart pieces k ↦ F(H_k) | [`Lemma83SampleLikeY.lean`](AEC/Section8/Lemma83SampleLikeY.lean) (**done**, cycle 106) |
| `infra_83_pairMS2_chart_limits` | Lemma 8.3 proof: F_X(I) ≅ F_X^c(I), F_Y(I) ≅ F_Y^c(I) (strong bijective) | [`Lemma83SampleLikeY.lean`](AEC/Section8/Lemma83SampleLikeY.lean) (**done**, cycle 106) |
| `infra_83_chart_order_colors` | Lemma 8.3 proof: chart-order clauses + colors recording two-variable formulas on increasing pairs | [`HullColorsFormula83.lean`](AEC/Section8/HullColorsFormula83.lean) (**done**, cycle 107) |
| `infra_83_chart_coords_increasing` | Lemma 8.3 proof: chart coordinate maps j_k, z_k strictly increasing | [`Lemma83SampleLikeY.lean`](AEC/Section8/Lemma83SampleLikeY.lean) (**done**, cycle 107) |
| `infra_83_pieces_rel_natural` | Lemma 8.3 proof: piece maps preserve and reflect full-language relations of hull elements | [`HullSubBundle83.lean`](AEC/Section8/HullSubBundle83.lean) (**done**, cycle 107) |
| `infra_83_labFun_natural` | Lemma 8.3 proof: label functions natural under E(f) | [`LabLang83.lean`](AEC/Section8/LabLang83.lean) (**done**, cycle 107) |
| `infra_83_X_label_clause` | Lemma 8.3 proof: X-labels act as labFun in X-sample-like structures | [`Lemma83SampleLike.lean`](AEC/Section8/Lemma83SampleLike.lean) (**done**, cycle 107) |
| `infra_83_Y_label_clause` | Lemma 8.3 proof: Y-labels act as e₀ ∘ labFun in Y-sample-like structures | [`Lemma83SampleLikeY.lean`](AEC/Section8/Lemma83SampleLikeY.lean) (**done**, cycle 107) |
| `infra_83_pairMS2_Y_coord_charts` | Lemma 8.3 proof: Y-piece charts characterize skeleton points, chart order and labels | [`Lemma83SampleLikeY.lean`](AEC/Section8/Lemma83SampleLikeY.lean) (**done**, cycle 107) |
| `infra_83_pairMS2_Y_chart_natural` | Y-chart naturality: ε_l ∘ F_Y(e) = E.map h_e ∘ ε_k | [`Lemma83SampleLikeY.lean`](AEC/Section8/Lemma83SampleLikeY.lean) (**done**, cycle 107) |
| `infra_83_pairMS2_Y_chart_functor` | Y-chart order embeddings h_e form a functor | [`Lemma83SampleLikeY.lean`](AEC/Section8/Lemma83SampleLikeY.lean) (**done**, cycle 107) |
| `infra_83_pairMS2_Y_F_pieces` | Y-pieces naturally iso to F∘H (k ↦ F(H_k), e ↦ F(h_e)); limit values identified | [`Lemma83SampleLikeY.lean`](AEC/Section8/Lemma83SampleLikeY.lean) (**done**, cycle 107) |
| `infra_83_orderPieces_hom` | Natural order embeddings induce strong PiecesHom between F-along-order functors | [`Lemma83SampleLikeY.lean`](AEC/Section8/Lemma83SampleLikeY.lean) (**done**, cycle 107) |
| `infra_83_orderPieces_iso_limit` | F faithful on order embeddings; natural order isos identify EM values of F-along-order functors | [`Lemma83SampleLikeY.lean`](AEC/Section8/Lemma83SampleLikeY.lean) (**done**, cycle 107) |
| `infra_83_map_unique_of_surj` | Chart transition order embeddings are unique | [`Lemma83SampleLikeY.lean`](AEC/Section8/Lemma83SampleLikeY.lean) (**done**, cycle 107) |
| `infra_83_orderPieces_cocone` | Order cocones induce strong maps (F∘H)(I) → F(J) | [`Lemma83SampleLikeY.lean`](AEC/Section8/Lemma83SampleLikeY.lean) (**done**, cycle 107) |
| `infra_83_orderPieces_cocone_bij` | Covering order cocones identify (F∘H)(I) with F(J) | [`Lemma83SampleLikeY.lean`](AEC/Section8/Lemma83SampleLikeY.lean) (**done**, cycle 107) |
| `infra_83_pairMS2_Y_limit_of_cocone` | F_Y(I) ≅ F(J) from a covering cocone of the Y-chart orders | [`Lemma83SampleLikeY.lean`](AEC/Section8/Lemma83SampleLikeY.lean) (**done**, cycle 107) |
| `infra_83_order_colimit` | Directed colimit J_I of chart orders: linear order, compatible ι_s, F(ι_s) cover F(J_I) | [`OrderColimit83.lean`](AEC/Section8/OrderColimit83.lean) (**done**, cycle 107) |
| `infra_83_pairMS2_Y_hull_eq_FZ` | F_Y(I) ≅ F(Z_I), Z_I the colimit of the Y-chart orders (pointwise in I) | [`OrderColimit83.lean`](AEC/Section8/OrderColimit83.lean) (**done**, cycle 107) |
| `infra_83_order_colimit_card` | Size bounds for J_I: upper bound via supports, I ↪o J_I from coherent coordinates | [`OrderColimit83.lean`](AEC/Section8/OrderColimit83.lean) (**done**, cycle 107) |
| `infra_83_chart_coord_natural` | Chart transition order embeddings move coordinates: h_e ∘ j_k = j_l ∘ e | [`Lemma83SampleLikeY.lean`](AEC/Section8/Lemma83SampleLikeY.lean) (**done**, cycle 107) |
| `infra_83_hull_eq_coord_embedding` | I ↪o J_I (resp. Z_I) via chart coordinates, with F_X(I) ≅ F(J_I) | [`OrderColimit83.lean`](AEC/Section8/OrderColimit83.lean) (**done**, cycle 107) |
| `infra_83_hull_eq_card` | Chart colimit orders: I ↪o J_I and #J_I ≤ #(Finset I)·LS(K) | [`OrderColimit83.lean`](AEC/Section8/OrderColimit83.lean) (**done**, cycle 107) |
| `infra_83_order_colimit_natural` | J_I universal property and naturality in I (J_f : J_I ↪o J_I') | [`OrderColimit83.lean`](AEC/Section8/OrderColimit83.lean) (**done**, cycle 107) |
| `infra_83_pairMS2_hull_natural` | F_X(I) ≅ F(J_I), F_Y(I) ≅ F(Z_I) naturally in I (squares with F(J_f) commute) | [`OrderColimit83.lean`](AEC/Section8/OrderColimit83.lean) (**done**, cycle 107) |
| `infra_83_pairMS2_c_parametric` | Lemma 8.3 proof: X/Y chart chain parametric in the colors c | [`OrderColimit83.lean`](AEC/Section8/OrderColimit83.lean) (**done**, cycle 108) |
| `infra_83_pairMS2_Y_marks` | Lemma 8.3 proof: marks as designated terms of the Y-template | [`OrderColimit83.lean`](AEC/Section8/OrderColimit83.lean) (**done**, cycle 108) |
| `infra_83_XY_incl_transport` | Lemma 8.3 proof: X ⊆ Y transported to F(J_I) → F(Z_I), natural | [`OrderColimit83.lean`](AEC/Section8/OrderColimit83.lean) (**done**, cycle 108) |
| `infra_83_colim_card_eq` | Lemma 8.3 proof: colimit orders have size \|I\| at tail levels | [`OrderColimit83.lean`](AEC/Section8/OrderColimit83.lean) (**done**, cycle 108) |
| `infra_83_value_object` | Lemma 8.3 proof: template values are scheme objects at level \|I\| | [`OrderColimit83.lean`](AEC/Section8/OrderColimit83.lean) (**done**, cycle 108) |
| `infra_83_value_pair` | Lemma 8.3 proof: template inclusion as an inclusion of scheme objects at level \|I\| | [`OrderColimit83.lean`](AEC/Section8/OrderColimit83.lean) (**done**, cycle 108) |
| `infra_83_value_arrow` | Lemma 8.3 proof: template maps give commuting arrows of the value pairs | [`OrderColimit83.lean`](AEC/Section8/OrderColimit83.lean) (**done**, cycle 108) |
| `infra_83_pair_term_template` | Lemma 8.3 proof: pair template F^b as a TermTemplate on the doubled shape | [`OrderColimit83.lean`](AEC/Section8/OrderColimit83.lean) (**done**, cycle 108) |
| `infra_83_pair_values` | Lemma 8.3 clauses (1)–(2) without the mark: scheme-object values and arrows | [`XSortPieces83.lean`](AEC/Section8/XSortPieces83.lean) (**done**, cycle 108; re-proved from `infra_83_pairMS3_joint` Dec 2) |
| `infra_83_pair_template_clauses` | Lemma 8.3 clauses (1)–(2) unmarked, in Lemma83Conclusion format | [`XSortPieces83.lean`](AEC/Section8/XSortPieces83.lean) (**done**, cycle 108; re-proved from `infra_83_pairMS3_joint` Dec 2) |
| `infra_82_tiedFreeMixed_base_equiv` | Mixed tied freeness under a reindexed change of base tuple | [`TiedAlong.lean`](AEC/Section8/TiedAlong.lean) (**done**, cycle 97) |
| `infra_82_mark_tied_along_single` | Lemma 8.2(4) for `P.scheme`: tied freeness of the mark along arrows (Def 8.1 tied, cycle 97 ruling) | [`TiedAlong.lean`](AEC/Section8/TiedAlong.lean) (**done**, cycle 97) |
| `infra_82_orbit_tail_single` | Lemma 8.2(4) for `P.scheme`: diagonal closure (via `infra_615_closed`) | [`PairOrbitSingle.lean`](AEC/Section8/PairOrbitSingle.lean) (**done**, cycle 96) |
| `infra_82_pointed_all` | Lemma 8.2(3) for `P.scheme` at every level | [`PairPointedSingle.lean`](AEC/Section8/PairPointedSingle.lean) (**done**, cycle 96) |
| `infra_84_base_testing_single` | Lemma 8.4 for `P.scheme`: one-base testing bound | [`Lemma84Single.lean`](AEC/Section8/Lemma84Single.lean) (**done**, cycle 96) |
| `infra_84_diagonal_tail` | Lemma 8.4 uniformity: diagonal recursion tail | [`Lemma84Single.lean`](AEC/Section8/Lemma84Single.lean) (**done**, cycle 96) |
| `infra_84_C_tests_single` | Lemma 8.4 for `P.scheme`: tests from C alone, uniform k(σ) | [`Lemma84Single.lean`](AEC/Section8/Lemma84Single.lean) (**done**, cycle 96) |
| `infra_84_layout_testing_single` | Lemma 8.4 for `P.scheme`: joint tests with U (natural layout (8)) | `AEC/Section8/Lemma84Single.lean` (open, cycle 96) |
| `infra_84_single` | `Lemma84Conclusion P.scheme Pr` (uniform testing bound; no both_off) | `AEC/Section8/Results.lean` (open, cycle 96) |
| `lemma_8_3` | Lemma 8.3 | `AEC/Section8/Results.lean:197` (restated, cycle 101: `Lemma83Conclusion`) |
| `lemma_8_4` | Lemma 8.4 | `AEC/Section8/Results.lean:242` (restated, cycle 95; conclusion `Lemma84Conclusion`) |
| `lemma_8_5` | Lemma 8.5 | `AEC/Section8/Results.lean:255` (restated, cycle 95) |
| `theorem_8_6` |  Theorem 8.6 | `AEC/Section8/Results.lean` (**restated, open**: nonempty objects, doubled shape, marked-pair correspondence) |
**Lemma 8.3 route (cycle 154 plan, from the paper's proof pp. 62–64).** The paper never maps a whole template value into one sample. For a bounded list u of Y_H (≤ q horizontal indices per entry) it matches only the positions of u and of r_i(u) into an actual sample homogeneous at bounded arity, extends these partial order maps to J_H → J, W_H → W by order saturation, and lets F of that order map embed X_H = F(J_H) into X (u ↦ u*). The stationary prescription gives the mark's type; (7) comes from Lemma 6.11 over retained retractions whose images of u* lie in X_H; Lemma 7.6 gives isolation relative to b. All-domination follows by exhausting Y_H with nested bounded lists and Prop 7.5 (arrow Y_H → V). X_H is the X-sort part of the whole hull (both directions of generation), so Y_H ∩ X = X_H holds by definition. Tips: `infra_83_XH_sort` → `infra_83_bounded_list_match` → `infra_83_bounded_arity_free` → `infra_83_all_dominated`.

**Cycles 160–169 (bounded-list consumer side done).** `infra_83_marked_of_marked_matches` (`AEC/Section8/Lemma83TupleDominated.lean`) proves that a template-side pair `X' ≤ Y'` with finite mark `b` is marked (realizes `p_{X'}`, all-dominated over `X' + b`) from per-bounded-tuple matches into marked sample pairs: Lemma 6.11 over ν retained retractions whose images of `u*` lie in `toA[X']` (`infra_83_tied_from_retractions_tuple`), left congruence along the identification `tp(b,c/X') = tp(u*/X)|toA`, mixed Lemma 7.6, and `Pr.along` for the mark. No arrow of a whole template value is used. **Correction (cycle 174):** matches can be produced only for lists whose entries have bounded horizontal width (bounded-arity homogeneity), so for general bounded `c` the Prop 7.5 arity-removal step is still needed (`infra_83_arity_removal`). Remaining: produce the matches (`infra_83_bounded_list_match`, with `infra_83_XH_sort` at template-value level for `toA`).

**Stage audit of `infra_83_bounded_list_match` (2026-12-02, executor).** Checked the interface against the paper's proof (pp. 62–64) before staging it. Findings:
1. *Fixed.* The old piece clauses asked for an `L₀`-embedding of the whole piece `Y_u ⊇ X_I` with `ret` read as `G`, the sort intersection on all of `Y_u`, and the count over all of `Y_u`. That is closure of `Y_u` under the sample's retractions. The paper says the opposite ("closure of the entire small upper object under these retractions is neither claimed nor needed here"): only the tested list `u` and the images `r_i(u)` for the selected `i` are matched. The count is now `hcnt` (`≥ #I` codes whose `G`-translates of the entries of `d` land in `gY[X_I]`); `infra_83_one_match_of_piece` derives the retraction count from it.
2. *Open, needs new content before stage (0) can be a true stub.* (a) The template colors carry only the `pairMAdmittedS2` samples (`Template83.hc`); the `S3` (`RetSampleLike`) joint exists in `infra_83_pairMS3_joint` but is dropped. (b) Extending partial order maps needs the **order saturation of the sample's chart orders** (`J` and the strip/`W` side), retained as one cardinal demand with the sample size. The Lean demand colors (`infra_83_pairM_colors_demand`) cover only the older admitted classes, and the Lean samples take the strip from `infra_615_two_sided` (`ℕ ×ₗ lvlOrder μ`), which is not saturated; only `J` is. The paper takes `W` padded and saturated and uses Proposition 6.15 "in its presentation-invariant form" for it.
3. The tested list's entries have width `≤ n` (`nestedList83`), so the sample arity is a function of `n`; the sample choice does not depend on the template piece.
Proposed stages (data bundled forward, each true for arbitrary earlier witnesses): (0) sample: `S3` joint homogeneous through arity `2n+2` with demand, the `RetSampleLike` data, saturation of `J` and `Jp` above `#I`; (1) template piece: `Yu, inclu, j, d, m`, supports; (2) `ψ`, `e0` (saturation in `J`), `gY`, the square; (3) bounded hull match of the tested list and of `r_i(u)` against `RetSampleLike`; (4) `hcnt` from (3) plus `X_H = X`-sort of the hull; (5) mark reading. Not staged yet: (0) depends on the new content in 2(a)–(b).

**Stage-0 strip content (2026-12-02, executor).** Added and proved the saturated-`W` side of stage 0: `infra_615_strip_transfer` (Prop 6.15 for a prescribed strip `W` containing the standard fibers `ℕ ×ₗ lvlOrder μ`, `G = P.E`; `FreshStripGeneral.lean`), `infra_83_stripSum_saturated` / `infra_83_stripSum_of_saturated` (`J_{≤c} + W + J_{>c}` is `κ`-saturated), `infra_83_saturated_strip` (padded dense `κ`-saturated `W` with `V n` and fiber copy), and `infra_83_samples_saturated_strip` (the `samples_strip` sample with that strip; `Lemma83StripSat.lean`). Proved in one pass, so no sorry stub was committed first. **Fidelity gap, not closed:** the paper's Prop 6.15 allows an *arbitrary* fresh strip (arbitrary arrangement of the countably many substrips); Lean has `infra_615_two_sided` (one specific strip, exposed by Results.lean `proposition_6_15` as an existential) and the transfer form above. The arbitrary-arrangement form would need the `MSeg` tower of `FreshStrip.lean` re-run over an abstract strip (the one-substrip step `infra_615_realize_at_cut` is already abstract). Lemma 8.3 only needs the transfer form because it chooses `W`. **Older-form question (t277u):** the paper states Prop 6.15 once, in the general form, so the specific-strip statement is not a separate paper statement; but `proposition_6_15`, `corollary_6_16`, `infra_83_samples_strip` and the colors chain still depend on `infra_615_two_sided`, so it is **kept** until those are re-pointed; no deletion yet. **Still open in stage 0:** the `S3` (`RetSampleLike`) joint with demand on top of this sample (needs `Template83` extended with the S3 coherent colors; `infra_83_pairMS3_joint` exists but its output is not carried into `Template83`), and the six stage stubs for `infra_83_bounded_list_match` are not yet committed.

**`fid_615_arbitrary_strip` (2026-12-02, Lars t278; padding check t279a).** Prop 6.15 at the paper's strength (arbitrary fresh strip) is a stub in `FreshStripGeneral.lean`, T5, hard edge into `proposition_6_15`, whose Results statement is the paper's form (proved from the stub). It sits in column 3, so it is not worked yet. **Padding check:** the first version assumed each substrip contains a well-ordered subset of size `μ`. The paper does not say so. Prop 6.15 (p. 49) reads: "Insert into J a fresh convex strip of size µ with countably many disjoint convex substrips, each of size µ, and denote the resulting object by A+. Then every same-level extension of A embeds into A+ over A." Its proof says "Let PS be the set of all G-terms on S. ... The natural parameter diagram of PS is the same in A and in G(S ∪ V). The latter is a level object because |V| = µ." Padding appears only in Lemma 5.4 (p. 31): "F (I) is an object whenever I has eligible cardinality µ and contains a well-ordered subset of cardinality µ. We call such an order padded", and in the hypothesis "diagrams of its term lists are natural, including in the order enlargements and padded orders used". Lean's `P.E.obj` is defined for every order, so objecthood needs no padding. The hypothesis is removed from `fid_615_arbitrary_strip` and `proposition_6_15`. **Consequence for the future proof:** `infra_615_realize_at_cut` needs a copy of `lvlOrder μ` in the fiber, which a general substrip need not have; the one-substrip step must be redone as in the paper by model saturation of `G(S ∪ V)` (every element is a term over positions of `S ∪ V`). The cascade turned 21 downstream nodes (`corollary_6_16`, Lemma 7.12/Theorem 7.9/7.13 …) from done to provisional. Plan once proved: re-point `corollary_6_16`, `infra_83_samples_strip` and the colors chain, then delete `infra_615_two_sided` and the nodes tied to it.

**Stage 0, second pass (2026-12-02, executor).** (a) `Template83` now also carries the S3 joint of `infra_83_pairMS3_joint` (`∀ n κ, Joint (TpSampleB pairMAdmittedS3) n c κ`, last conjunct). (b) `infra_83_large_saturated_samples` (moved to `Lemma83StripSat.lean`) is re-pointed from `infra_83_samples_strip` to `infra_83_samples_saturated_strip` and returns the `κ`-saturation of `J⁺`; the conjunct is carried through `ls_expanded`, `ret`, `pair2`, `pair3` and `pairR` samples (last conjunct of each; the colors theorems still call them at `κ := ℵ₀`). **Not done:** the colors *with demand* for S3. The existing `tpB_coherent_colors_demand` has no θ/ρ-formula version, and the demand cardinal is stated through `chartSatM` (the `X`-chart, i.e. `J`); the sample language has no chart for `J⁺` (the strip side is visible only through the skeleton), so a `J⁺`-saturation demand needs a def tied to the `RetSampleLike` witnesses (`J`, `Jp`, `g`) rather than to `N` alone. That design choice (where `W` enters the demand) is what stage 0 of `infra_83_bounded_list_match` waits on; the six stage stubs are not committed. `infra_83_samples_strip` is no longer used by the chain; it goes with the old specific-strip form once `fid_615_arbitrary_strip` is proved.

**Stage-0 demand (2026-12-02, executor; closes the design question of the second pass).** The demand covers `W`: `StripSat83 κ emb` (`Lemma83StripSat.lean`) says the base order `J` and the convex complement `W = J⁺ ∖ emb[J]` are `κ`-order-saturated; `infra_83_samples_saturated_strip` proves it for the saturated strip and the chain (`ls_expanded`, `ret`, `pair2`, `pair3`, `pairR`) now carries `StripSat83 κ emb` (replacing the `J⁺`-saturation conjunct). `RetSampleLikeQ P Pr Q N` is `RetSampleLike` plus a last conjunct `Q emb` on the witness index embedding (`RetSampleLike` itself is unchanged; `.toRet`, `.mono`). The demand cardinal is `retSatS3 P Pr N = sSup {κ ≤ #N | RetSampleLikeQ P Pr (StripSat83 κ) N}`, so it is tied to the `RetSampleLike` witnesses `(J, Jp, emb)` of `N`, not to a chart. `tpB_coherent_colors_formula2_demand` (`HullColorsFormula83.lean`) is the formula2 colors theorem under `TpSampleD`; `infra_83_pairMS3_coherent_colors_demand` instantiates it with `retSatS3` (pairR samples at `κ := max κ ℵ₀`). `S3JointDemand P Pr c` (samples of every size with `#S.α ≤ retSatS3`, homogeneous for `c` at every arity) is carried through `infra_83_pairMS2_coherent_colors`, `infra_83_pairMS3_joint` and is the last conjunct of `Template83` (paired with the plain S3 joint). `infra_83_S3_demand_saturated` extracts, for any arity `n` and `λ`, a homogeneous sample of size `> λ` in a structure with `RetSampleLikeQ (StripSat83 λ)` (take the sample above `λ`, a `κ' > λ` in the sup, and weaken). **Paper wording check** (Lemma 8.3 proof, p. 63): "Choose the sample with order saturation above λ. Extend the partial matches to embeddings of the entire orders J_H, W_H into the respective sample orders." The demand states exactly the saturation of the two sample orders (`J`, `W`) above `λ`; it is independent of the template piece, as in the paper.

**Stage plan for `infra_83_bounded_list_match` after the demand (2026-12-02, executor; stubs not yet committed).** Stage 0 content is now available: `infra_83_S3_demand_saturated` applied to the `S3JointDemand` conjunct of `Template83` gives, for arity `q` and `λ`, a homogeneous sample `S` (`#S.α > λ`, `S.col = tpCode ∘ bundleOf base`) in `N` with `RetSampleLikeQ (StripSat83 λ)`. Because the sample choice does not depend on the template piece, the later stages need its data (`S`, `base`, `N`, `J`, `Jp`, `emb`, `g`, `eX`, `F`, `R`, `code`, `G`, the `StripSat83` witness `W`) as explicit arguments; `RetSampleLikeQ` hides them in an `∃`. The planned stubs therefore bundle them in a structure `SampleData83` (with `Nonempty` supplied by stage 0), then: (1) template piece `Yu, inclu, j, d, m`; (2) `J0, ψ, e0, gY` and the square; (3) bounded hull match of the tested list and of the `r_i(u)` into the sample (order maps extended to `J_H → J`, `W_H → W` by `StripSat83`); (4) `hcnt` from (3); (5) mark reading; the assembly into `ListPieceData83` then needs only a re-bundling. Not committed in this pass.

### L5 — Section 9 (6 sorry)

Lean: imports S5/S6 Results. Unlocks boundary story for later geometry.

| Decl | Title | Location |
|------|-------|----------|
| `proposition_9_1` | Proposition 9.1 | `AEC/Section9/Results.lean` (**restated, open**: explicit SchemeProjection) |
| `corollary_9_2` | Corollary 9.2 | `AEC/Section9/Results.lean` (**restated, open**: explicit SchemeProjection) |
| `theorem_9_3` |  Theorem 9.3 | `AEC/Section9/Results.lean` (**restated, open**: ∃ marked `CubeScheme` with proper increments; emptied-scheme proof retired) |
| `lemma_9_5` | Lemma 9.5 | `AEC/Section9/Results.lean` (**done**: `hpres` along `J.incl`, `h.onFace`, `Kf.incl`, joined by `htrans`; cycle 73: axioms clean, edge `theorem_9_3 --> lemma_9_5` relabelled soft) |
| `theorem_9_6` | Theorem 9.6 | `AEC/Section9/Results.lean` (**restated, open**: marked `CubeScheme`, permitted top arrows into a common same-level object; degenerate proof retired; **blocked** on `theorem_9_3`, whose marked-increment scheme the English proof uses) |
| `lemma_9_7` | Lemma 9.7 | `AEC/Section9/Results.lean` (**restated, open**: marked `CubeScheme`, boundary occurrences, scheme `DiagramEq`) |
| `theorem_9_8` |  Theorem 9.8 | `AEC/Section9/Results.lean` (**restated, open**: marked `CubeScheme`, `IsStructIso` extension agreeing with `h` on proper faces) |

### L6 — Section 10 (9 sorry)

Lean: imports S5/S6 Results. Soft chain after S9; feeds Corollary 10.10 into S11.

| Decl | Title | Location |
|------|-------|----------|
| `lemma_10_1` | Lemma 10.1 | `AEC/Section10/Results.lean` (**restated, open**: honest hypotheses incl. `MinimalData.ProductAxioms`; see board detail) |
| `proposition_10_2` | Proposition 10.2 | `AEC/Section10/Results.lean` (open; **statement change**: now assumes `[CategoricalUnbounded K]`; unconditional form refuted by `AEC.Audit.proposition_10_2_unconditional_false`) |
| `lemma_10_4` | Lemma 10.4 | `AEC/Section10/Results.lean` (**restated, open**: honest hypotheses incl. `MinimalData.ProductAxioms`; see board detail) |
| `theorem_10_5` | Theorem 10.5 | `AEC/Section10/Results.lean` (**restated, open**: honest hypotheses incl. `MinimalData.ProductAxioms`; see board detail) |
| `proposition_10_6` |  Proposition 10.6 | `AEC/Section10/Results.lean` (**restated, open**: honest hypotheses incl. `MinimalData.ProductAxioms`; see board detail) |
| `proposition_10_7` | Proposition 10.7 | `AEC/Section10/Results.lean` (**restated, open**: honest hypotheses incl. `MinimalData.ProductAxioms`; see board detail) |
| `lemma_10_8` | Lemma 10.8 | `AEC/Section10/Results.lean` (**restated, open**: honest hypotheses incl. `MinimalData.ProductAxioms`; see board detail) |
| `theorem_10_9` | Theorem 10.9 | `AEC/Section10/Results.lean` (open; **statement change**: hypothesis now `P(B) = f[P(A)]`; original refuted by `AEC.Audit.theorem_10_9_original_false`) |
| `corollary_10_10` | Corollary 10.10 | `AEC/Section10/Results.lean` (open; **statement change**: hypothesis now `P(B) = f[P(A)]`; original refuted by `AEC.Audit.corollary_10_10_original_false`) |

### L7 — Section 11 (7 sorry)

Lean: imports S5/S6 Results. Soft internal chain:
`claim_11_10 → claim_11_11 → claim_11_12 → claim_11_13 → theorem_11_9`
(`lemma_11_2` former last clause dropped as false for abstract `GeometricSystem`).

| Decl | Title | Location |
|------|-------|----------|
| `lemma_11_2` | Lemma 11.2 | `AEC/Section11/Results.lean` (**done**; **statement change**: false 4th clause dropped, refuted by `AEC.Audit.lemma_11_2_inactive_vertex_false`; cycle 73: axioms clean, edge `corollary_10_10 --> lemma_11_2` relabelled soft) |
| `proposition_11_6` | Proposition 11.6 | `AEC/Section11/Results.lean` (**restated, open**: pointed geometric systems `GeometricSystem.IsPointed D`; see board detail; **blocked** on `theorem_10_5` and `corollary_10_10`, used by the English proof) |
| `proposition_11_7` |  Proposition 11.7 | `AEC/Section11/Results.lean` (**restated, open**: pointed geometric systems `GeometricSystem.IsPointed D`; see board detail) |
| `claim_11_10` | Claim 11.10 | `AEC/Section11/Results.lean` (**restated, open**: pointed geometric systems `GeometricSystem.IsPointed D`; see board detail) |
| `claim_11_11` | Claim 11.11 | `AEC/Section11/Results.lean:306` |
| `claim_11_12` | Claim 11.12 | `AEC/Section11/Results.lean` (**restated, open**: pointed geometric systems `GeometricSystem.IsPointed D`; see board detail) |
| `claim_11_13` | Claim 11.13 | `AEC/Section11/Results.lean` (**restated, open**: pointed geometric systems `GeometricSystem.IsPointed D`; see board detail) |
| `theorem_11_9` |  Theorem 11.9 | `AEC/Section11/Results.lean` (**restated, open**: pointed geometric systems `GeometricSystem.IsPointed D`; see board detail) |

### L8 — Section 12 (4 sorry)

Waits on geometric systems / exact boundary story (soft: fewer-axis lifting).

| Decl | Title | Location |
|------|-------|----------|
| `theorem_12_2` |  Theorem 12.2 | `AEC/Section12/Results.lean` (**restated, open**; see board detail) |
| `lemma_12_3` | Lemma 12.3 | `AEC/Section12/Results.lean` (**restated, open**; see board detail) |
| `lemma_12_5` | Lemma 12.5 | `AEC/Section12/Results.lean` (**restated, open**; see board detail) |
| `lemma_12_6` | Lemma 12.6 | `AEC/Section12/Results.lean` (**restated, open**; see board detail) |

### L9 — Section 14 transfer (4 sorry)

Chain: `lemma_14_2 → theorem_14_3 → corollary_14_4 → theorem_14_5`.

| Decl | Title | Location |
|------|-------|----------|
| `lemma_14_2` | Lemma 14.2 | `AEC/Section14/Results.lean` (**restated, open**: pointed systems linked to the assignment; see board detail) |
| `theorem_14_3` |  Theorem 14.3 | `AEC/Section14/Results.lean` (**restated, open**: pointed systems linked to the assignment; see board detail) |
| `corollary_14_4` | Corollary 14.4 | `AEC/Section14/Results.lean:107` (open; **restated** with `[CategoricalUnbounded K]`; unconditional refuted: `AEC.Audit.Pred.corollary_14_4_unconditional_false`) |
| `theorem_14_5` | Theorem 14.5 | `AEC/Section14/Results.lean:112` |

### L10 — Apex (2 sorry)

Uniform eventual categoricity and the qualitative form. Depend on the transfer
layer (and thus the whole stack).

| Decl | Title | Location |
|------|-------|----------|
| `theorem_1_2` | Theorem 1.2 | `AEC/Section1/Results.lean:22` |
| `theorem_1_3` | Theorem 1.3 | `AEC/Section1/Results.lean:28` |

---

## Layer size check

Counts are standalone `sorry` lines in `AEC/` (`git grep -nE '^\s*sorry\s*$'`), by the section of the file; L1 = Section 5, L2 = Section 6, ..., L10 = Section 1 (apex). Synced cycle 68.

| Layer | Count |
|------:|------:|
| L0 | 0 |
| L1 | 0 |
| L2 | 1 |
| L3 | 4 |
| L4 | 5 |
| L5 | 6 |
| L6 | 9 |
| L7 | 7 |
| L8 | 4 |
| L9 | 4 |
| L10 | 2 |
| **Total** | **42** |
| `infra_9_cube_scheme` | infra_9_cube_scheme | `AEC/Section9/CubeScheme.lean` (done: cube shape, `CubeScheme`, `faces`, `IsMarked`) |
| `infra_10_product_axioms` | infra_10_product_axioms | `AEC/Section10/ProductAxioms.lean` (done: `MinimalData.ProductAxioms`, `pointIndep`, `pointClosure`; audit `AEC/Audit/ProductAxiomsAudit.lean`) |
| `infra_11_pointed_system` | infra_11_pointed_system | `AEC/Section11/PointedSystem.lean` (done: `IsPointed`, pointed arrows, `ReflectsPieces`, `GLCategoricalAt`) |
| `infra_78_tied_free_lift_mixed` | infra_78_tied_free_lift_mixed | `AEC/Section7/MixedTiedLift.lean` (**done**, grokbot_02; restriction in diagram form, +hrecμ) |
| `infra_78_cross_level_galois` | infra_78_cross_level_galois | `AEC/Section7/MixedTiedLift.lean` (**done** cycle 93, via `infra_612_same_galois_left_large`) |
| `infra_78_tuple_amalgam_large_cat` | infra_78_tuple_amalgam_large, `#B₁` categorical and `≥ t(μ)` | `AEC/Section7/MixedTiedLift.lean` (**done** cycle 93) |
| `infra_78_tuple_amalgam_large_categorical` | infra_78_tuple_amalgam_large, any categorical `#B₁` | `AEC/Section7/MixedTiedLift.lean` (**done** cycle 93; residual of the full claim: non-categorical `#B₁`) |
| `infra_78_lemma_7_6_mixed` | infra_78_lemma_7_6_mixed | `AEC/Section7/MixedDescent.lean` (**done**, grokbot_02) |
| `infra_78_mixed_level_isolation` | infra_78_mixed_level_isolation | `AEC/Section7/MixedDescent.lean` (**done**, cycle 67: all hard deps done; conclusion delivered by `infra_78_marginal_general_level`) |
| `infra_78_fixed_list_eventually_free` | Prop 7.8 fixed list eventually free | `AEC/Section7/TiedLocalCharacter.lean` (**done**: past some stage `j`, `p ↾ X_k` is tied free from `X_i` for all `j ≤ i ≤ k`) |
| `infra_78_nonfree_extension_tied` | Prop 7.8 tied nonfree extension | `AEC/Section7/BlockRestriction.lean` (**done**: not relatively isolated ⇒ same-level extension with tied-free marginal and non-tied-free joint; helper `infra_78_tied_dichotomy`) |
| `infra_78_same_level_type_amalgam` | Prop 7.8 amalgamation at κ | `AEC/Section7/MixedLevel.lean` (**done**: same Galois type over level-κ `A` with hosts at κ ⇒ amalgam at level κ identifying the tuples) |
| `infra_78_bookkeeping_closure` | Prop 7.8 bookkeeping `R_i ⊆ S_i` | `AEC/Section7/Bookkeeping.lean` (**done** cycle 41 via `infra_78_bookkeeping_assembly`) |
| `infra_78_mixed_ls_pair` | Prop 7.8 mixed Löwenheim–Skolem for pairs | `AEC/Section7/MixedLevel.lean` (**done**: level-`λ` pair `A ≤ V` over `X ≤ Y` at `κ` containing given `≤ λ` sets) |
| `infra_78_code_copies_bounded` | Prop 7.8 bounded Lemma 6.9 copies | `AEC/Section7/TiedLocalCharacter.lean` (**done**: `seq.τ = ℓ`, `ℓ⁺` copies, `≤ ℓ⁺` coordinates) |
| `infra_78_copies_persist_at_limits` | Prop 7.8 copies persist at cf > λ limits | `AEC/Section6/ProductTied.lean` (**done**: copies from an intervening base push to an approximation sequence over `X_i`; chain form `infra_78_copies_persist_chain`) |
| `infra_78_bookkeeping_assembly` | Prop 7.8 assemble `R_i ⊆ S_i` | `AEC/Section7/Bookkeeping.lean` (**done** cycle 41: requirements 1–2 at non-limit stages and at cf > λ, over a matrix with `CompLaw` + `ContAtLimits`) |
| `infra_78_cardinal_closure` | Prop 7.8 cardinal closure for `λ⁺` steps | `AEC/Section7/MixedDescent.lean` (**done**: `λ < ρ = ρ^λ`, requests of size `≤ ρ` ⇒ closed `R ⊇ R₀` with `#R ≤ ρ`) |
| `infra_78_bookkeeping_sets_construction` | Prop 7.8 build `R_i ⊆ S_i` along a pair-chain | `AEC/Section7/Bookkeeping.lean` (**done** cycle 39 via `infra_78_bookkeeping_sets_instantiate`, over any `Infra78Matrix`) |
| `infra_78_bookkeeping_sets_abstract` | Prop 7.8 bookkeeping sets along a directed system | `AEC/Section7/MixedDescent.lean` (**done**: successor closure / limit union, sizes `≤ ρ`; `ρ⁺` instance `infra_78_bookkeeping_sets_succ`) |
| `infra_78_bookkeeping_sets_instantiate` | Prop 7.8 instantiate on the pair-chain | `AEC/Section7/Bookkeeping.lean` (**done**: carriers `X_i ⊕ Y_i`; pair closure at every stage (comm law only); requirement-1/2 supply at non-limit stages from `infra_78_mixed_ls_pair` / `infra_78_code_copies_bounded`; request bound `infra_78_bkRequests_card`) |
| `infra_78_bookkeeping_req1_high_cof` | Prop 7.8 requirement 1 at cf > λ | `AEC/Section7/Bookkeeping.lean` (**done** cycle 40; explicit hypothesis `Infra78Matrix.CompLaw` = the composition-law obligation of `infra_78_matrix_construction`; combined form `infra_78_bookkeeping_sets_req1`) |
| `infra_78_bookkeeping_req2_high_cof` | Prop 7.8 requirement 2 at cf > λ | `AEC/Section7/Bookkeeping.lean` (**done** cycle 41; hypotheses `Infra78Matrix.CompLaw` + `Infra78Matrix.ContAtLimits`, obligations of `infra_78_matrix_construction`; via `infra_78_stageChain`, `infra_78_tied_local`, `infra_78_seq_host_transfer`, `infra_78_copies_persist_at_limits`) |
| `infra_78_matrix_construction` | Prop 7.8 ρ⁺ matrix with invariant (5) | [`RecursionOutputs.lean`](AEC/Section7/RecursionOutputs.lean) (**done**, cycle 54: all parts done; outputs via `infra_78_recursion_outputs`) |
| `infra_78_bookkeeping_stage_local` | Prop 7.8 stage-local bookkeeping for one pair | `AEC/Section7/Bookkeeping.lean` (**done** cycle 42: `infra_78_pair_bookkeeping_close`) |
| `infra_78_matrix_successor_step` | Prop 7.8 successor step (nonfree extension + amalgam, (5)) | [`SuccessorStep.lean`](AEC/Section7/SuccessorStep.lean) (**done**, cycle 43; host-relation transfer lemmas; non-failing stages use the identity step) |
| `infra_78_matrix_limit_step` | Prop 7.8 limit step (unions, `CompLaw`, `ContAtLimits`, (5) at limits) | [`LimitStep.lean`](AEC/Section7/LimitStep.lean) (**done**, cycle 47; marks with `|b| < cf δ`, all finite marks) |
| `infra_78_chain_union_kappa` | Prop 7.8 limit step: chain unions at level κ (from the AEC chain axioms, no new axioms) | [`LimitStep.lean`](AEC/Section7/LimitStep.lean) (**done**, cycle 44) |
| `infra_78_limit_pair` | Prop 7.8 limit step: union pair, cocone arrows, commuting square, `ContAtLimits` at δ | [`LimitStep.lean`](AEC/Section7/LimitStep.lean) (**done**, cycle 45; uses ρ⁺ < κ; defines `Infra78Matrix.IdLaw`, a tracked output of `infra_78_matrix_construction`) |
| `infra_78_limit_invariant5` | Prop 7.8 limit step: invariant (5) at limits for marks with `|b| < cf δ` (all finite marks) | [`LimitStep.lean`](AEC/Section7/LimitStep.lean) (**done**, cycle 46; via `infra_78_tied_continuity`) |
| `infra_78_def77_bounded_marks` | Def 7.7 for bounded marks (paper hypothesis) | **resolved** (cycle 95): a hypothesis of the "more generally" clauses of `proposition_7_8` / `theorem_7_9`, as in the English; `theorem_7_13` has no such hypothesis (clause (3) uses clause (2)) |
| `infra_78_matrix_recursion` | Prop 7.8 interleaved ρ⁺ recursion of pairs and bookkeeping sets | [`RecursionOutputs.lean`](AEC/Section7/RecursionOutputs.lean) (**done**, cycle 54) |
| `infra_78_recursion_succ_stage` | Prop 7.8 recursion: successor stage in pair form | [`MatrixRecursion.lean`](AEC/Section7/MatrixRecursion.lean) (**done**, cycle 48) |
| `infra_78_recursion_plumbing` | Prop 7.8 recursion: transfinite plumbing over ρ⁺ (coherent partial matrices) | [`RnextClosure.lean`](AEC/Section7/RnextClosure.lean) (**done**, cycle 53: `infra_78_rcMatrix`) |
| `infra_78_coherent_chain_engine` | Prop 7.8 recursion: generic coherent-chain engine (succ/limit operators, non-dependent stage/map data, `WellFounded.fix`, identity + composition laws) | [`ChainEngine.lean`](AEC/Section7/ChainEngine.lean) (**done**, cycle 49) |
| `infra_78_engine_matrix_instantiate` | Prop 7.8 recursion: instantiate the engine for the ρ⁺ matrix (raw carrier maps → `Infra78Matrix`) | [`MatrixEngine.lean`](AEC/Section7/MatrixEngine.lean) (**done**, cycle 53) |
| `infra_78_pair_chain_matrix` | Prop 7.8 recursion: fixed carrier (`rfl`), plain-map/arrow conversion, pair-chain `Infra78Matrix` with `IdLaw`/`CompLaw`/`ContAtLimits` for any successor operator | [`MatrixEngine.lean`](AEC/Section7/MatrixEngine.lean) (**done**, cycle 50) |
| `infra_78_matrix_operators` | Prop 7.8 recursion: concrete successor (recursion_succ_stage + stage-local bookkeeping) and limit operators, mark/base/R as plain stage data | [`MatrixOperators.lean`](AEC/Section7/MatrixOperators.lean) (**done**, cycle 53) |
| `infra_78_matrix_mark_ops` | Prop 7.8 recursion: concrete successor operator `infra_78_succOp` (spec, `hsop`, (5) propagation at successors), limit mark data, mark/base coherence | [`MatrixOperators.lean`](AEC/Section7/MatrixOperators.lean) (**done**, cycle 51) |
| `infra_78_matrix_bookkeeping_ops` | Prop 7.8 recursion: concrete bookkeeping update `Rnext` and candidate-list selection `cand` | [`MatrixOperators.lean`](AEC/Section7/MatrixOperators.lean) (**done**, cycle 53) |
| `infra_78_cand_coverage` | Prop 7.8 recursion: candidates = all lists from `S_i` (paper check: no enumeration needed), list count `≤ ρ`, failing-list/coverage property `infra_78_opMatrix_failing_list` (required input of `infra_78_isolated_stage`) | [`MatrixOperators.lean`](AEC/Section7/MatrixOperators.lean) (**done**, cycle 52) |
| `infra_78_rnext_closure` | Prop 7.8 recursion: concrete `Rnext` via stage-local closure; size, forward closure, continuity, `S_i ≠ ∅`, requirement supply | [`RnextClosure.lean`](AEC/Section7/RnextClosure.lean) (**done**, cycle 53) |
| `infra_78_recursion_outputs` | Prop 7.8 recursion: verification of `CompLaw`, `IdLaw`, `ContAtLimits`, (5), bookkeeping supply, failing lists, interleaving | [`RecursionOutputs.lean`](AEC/Section7/RecursionOutputs.lean) (**done**, cycle 54) |
| `infra_78_isolated_stage` | Prop 7.8 stage with all lists isolated | [`IsolatedStage.lean`](AEC/Section7/IsolatedStage.lean) (**done**, cycle 56: core + padding) |
| `infra_78_isolated_stage_core` | Prop 7.8: a stage `cf(i) > λ` where every `cIdx`-list from `S_i` is isolated (Fodor + `infra_78_matrix_eventually_free` + `infra_78_rc_failing_list`) | [`IsolatedStage.lean`](AEC/Section7/IsolatedStage.lean) (**done**, cycle 55) |
| `infra_78_isolated_stage_padding` | Prop 7.8: shorter lists (`|J| ≤ θ`, incl. empty) at that stage, by padding with a point of `S_i` + projection of relative isolation (`infra_78_isolated_of_pad`) | [`IsolatedStage.lean`](AEC/Section7/IsolatedStage.lean) (**done**, cycle 56) |
| `infra_78_theta_shrink` | Prop 7.8 θ⁺ shrink to `A ≤ U` (every `c ⊆ U`, `|c| ≤ θ`, repetitions allowed; tied `IsTiedFreeMixed`) | [`ThetaShrink.lean`](AEC/Section7/ThetaShrink.lean) (**done**, cycle 59; = `infra_78_theta_shrink_inj` + `infra_78_theta_shrink_repeats`; hypothesis `λ ≤ σ` tracked as `infra_78_theta_shrink_closure_level`) |
| `infra_78_theta_union` | Prop 7.8 θ-shrink: union of a directed family of level-λ pairs into `X_i → Y_i` (legs, `A → X_i`, `U → Y_i`, square, covering) | `AEC/Section7/ThetaShrink.lean` (**done**, cycle 57) |
| `infra_78_theta_chain` | Prop 7.8 θ-shrink: θ⁺ recursion of pairs inside `R_i, S_i` with requirement-2 approximation copies (exactly λ, test size λ) of every top list `c ⊆ U`, `|c| ≤ θ`, inside `A`; `infra_78_theta_chain_rc` at the recursion matrix (requirement 2 at a recursion-closed `σ' ≥ λ`) | [`ThetaShrink.lean`](AEC/Section7/ThetaShrink.lean) (**done**, cycle 57) |
| `infra_78_theta_free_identity` | Prop 7.8 θ-shrink: tied majority identity `IsTiedFreeMixed iA (q.restrict iA) q` from copies inside `A` | [`ThetaShrink.lean`](AEC/Section7/ThetaShrink.lean) (**done**, cycle 58; tied only) |
| `infra_78_theta_shrink_inj` | Prop 7.8 θ-shrink assembled at the recursion matrix: `A ≤ U` and tied free identity for every `c ⊆ U`, `|c| ≤ θ`, with `(b,c)` repetition-free | [`ThetaShrink.lean`](AEC/Section7/ThetaShrink.lean) (**done**, cycle 58) |
| `infra_78_theta_shrink_repeats` | Prop 7.8 θ-shrink for `(b,c)` with repeated entries (list-indexed requirement 2: `infra_78_pairRepCopyReq`, `infra_78_bkListTuple`, `infra_78_bookkeeping_req2_list_high_cof`; injective reindexing only) | [`Bookkeeping.lean`](AEC/Section7/Bookkeeping.lean), [`RnextClosure.lean`](AEC/Section7/RnextClosure.lean), [`ThetaShrink.lean`](AEC/Section7/ThetaShrink.lean) (**done**, cycle 59) |
| `infra_78_theta_shrink_closure_level` | Prop 7.8: a tail of levels `μ` in `infra_73_tailSet P σ` for every infinite `σ < μ`, limits of eligible levels (`infra_78_closedTail`, `infra_78_closedTail_tail`); for every `θ < μ` an eligible `λ`, `ρ = 2^λ` with `θ⁺ ≤ λ = σ`, `ρ^λ = ρ`, `ρ⁺ < μ` — the level hypotheses of `infra_78_theta_shrink`. Faithful: the paper's tail is existential and its closure uniform in the arity | [`ClosureLevel.lean`](AEC/Section7/ClosureLevel.lean) (**done**, cycle 60) |
| `infra_78_isolation_transfer` | Prop 7.8 Lemma 7.6 transfer, `A ≃ X` | [`IsolationTransfer.lean`](AEC/Section7/IsolationTransfer.lean) (**done**, cycle 67; = `infra_78_isolation_over_A` + `infra_78_anchor_iso` + `infra_78_marginal_anchor` + `infra_78_iso_rename`, all done) |
| `infra_78_isolation_over_A` | Prop 7.8: Lemma 7.6 at the shrink — `tp(b,c/A)` (in `U`) isolated over `b`, every `c ⊆ U`, `|c| ≤ θ` (host transfer + `infra_78_tied_descent_mixed`) | [`IsolationTransfer.lean`](AEC/Section7/IsolationTransfer.lean) (**done**, cycle 61) |
| `infra_78_anchor_iso` | Prop 7.8: bounded diagram homogeneity `A ≃ X` carrying the anchors (`diagram_iso`) | [`IsolationTransfer.lean`](AEC/Section7/IsolationTransfer.lean) (**done**, cycle 61) |
| `infra_78_marginal_anchor` | Prop 7.8: `I_p` still determines the marginal; `tp(b/A)` carried to `p` by the anchor isomorphism | [`MarginalAnchor.lean`](AEC/Section7/MarginalAnchor.lean) (**done**, cycle 67; = `anchor_answers` + `anchor_transport` + `marginal_section` + `tiedFreeMixed_trans` + `marginal_identify_level` + `marginal_general_level`, all done) |
| `infra_78_anchor_answers` | Prop 7.8: same approximation answers for two base arrows agreeing on the anchors (tied mixed freeness) | [`MarginalAnchor.lean`](AEC/Section7/MarginalAnchor.lean) (**done**, cycle 63) |
| `infra_78_anchor_transport` | Prop 7.8: `φ : X ≃ A` carrying `I_p`, with the same small-test answers | [`MarginalAnchor.lean`](AEC/Section7/MarginalAnchor.lean) (**done**, cycle 63) |
| `infra_78_marginal_section` | Prop 7.8: the mark in `U` over `X` along `φ ≫ gu` has the type of `q ↾ (φ ≫ jA)` | [`MarginalAnchor.lean`](AEC/Section7/MarginalAnchor.lean) (**done**, cycle 63) |
| `infra_78_tiedFreeMixed_trans` | Prop 7.8: mixed transitivity of tied freeness (seed free lift + invariant (5)) | [`MarginalAnchor.lean`](AEC/Section7/MarginalAnchor.lean) (**done**, cycle 63) |
| `infra_78_tiedFreeMixed_trans_mm` | Thm 7.9 (bounded): mixed–mixed transitivity of tied freeness (`ν ≤ l ≤ μ`) | [`Prop78General.lean`](AEC/Section7/Prop78General.lean) (**done**, cycle 93) |
| `infra_78_tiedFreeMixed_trans_gen2` | Thm 7.9 (bounded): mixed–mixed transitivity, arbitrary marks/bijections | [`Prop78General.lean`](AEC/Section7/Prop78General.lean) (**done**, cycle 94) |
| `infra_78_def77_transfer_lift` | Thm 7.9 (bounded): Def 7.7 transfers to the mixed tied free lift | [`Prop78General.lean`](AEC/Section7/Prop78General.lean) (**done**, cycle 94) |
| `infra_79_lift_isolate_bounded` | Thm 7.9 (bounded): lift and isolate via general Prop 7.8 at λ | [`Prop78General.lean`](AEC/Section7/Prop78General.lean) (**done**, cycle 94) |
| `infra_79_existence_at_bounded` | Thm 7.9 (bounded): existence clause at one level | [`Prop78General.lean`](AEC/Section7/Prop78General.lean) (**done**, cycle 94) |
| `infra_79_existence_general` | Thm 7.9 general existence, any host level | [`Prop78General.lean`](AEC/Section7/Prop78General.lean) (**done**, cycle 95) |
| `infra_79_primeness_mixed_bounded` | Thm 7.9 mixed-level primeness, bounded mark | [`Prop78General.lean`](AEC/Section7/Prop78General.lean) (**done**, cycle 95) |
| `infra_78_marginal_identify_level` | Prop 7.8: `tp(b/A)` carried to `p` for `p` realized at the level of `X` (Theorem 6.6 at that level) | [`MarginalAnchor.lean`](AEC/Section7/MarginalAnchor.lean) (**done**, cycle 63) |
| `infra_78_marginal_general_level` | Prop 7.8: marginal identification for `p` hosted above the level of `X` (uses `infra_612_galois_trans_cross_level_of_base_end` / `infra_78_cross_level_galois`) | [`GeneralLevel.lean`](AEC/Section7/GeneralLevel.lean) (**done**, cycle 67; level copy + `matrix_assembly_level` + `galois_trans_cross_level_right_base`) |
| `infra_78_matrix_assembly_level` | Prop 7.8 assembly (seed, levels `ρ, κ`, matrix, shrink, rename) for `p` realized at the level of `X` | [`AssemblyGlue.lean`](AEC/Section7/AssemblyGlue.lean) (**done**, cycle 66; statement `infra_78_matrix_assembly_level_statement` (unchanged) = `assembly_levels` + `seq_diagram_transfer` + `stage_transport` + `seed_stage` + `assembly_glue`, all done; `proposition_7_8` done cycle 67 via `infra_78_marginal_general_level`) |
| `infra_78_assembly_levels` | Prop 7.8: `ρ = 2^λ`, matrix level `κ > ρ⁺`, closures at `λ`, `θ`, `σ₂(θ)` | [`AssemblyLevel.lean`](AEC/Section7/AssemblyLevel.lean) (**done**, cycle 64) |
| `infra_78_seq_diagram_transfer` | Prop 7.8: `I_p` is an approximation sequence for any tuple with the same small-test diagrams | [`AssemblyLevel.lean`](AEC/Section7/AssemblyLevel.lean) (**done**, cycle 64) |
| `infra_78_presentation_arrow` | Prop 7.8: level-`κ` object `X_0` with an arrow `X → X_0` | [`SeedStage.lean`](AEC/Section7/SeedStage.lean) (**done**, cycle 66) |
| `infra_78_tiedFreeMixed_left_congr` | Prop 7.8: mixed tied freeness depends only on small-test diagrams of the restricted type | [`SeedStage.lean`](AEC/Section7/SeedStage.lean) (**done**, cycle 66) |
| `infra_78_seed_lift` | Prop 7.8: `Y_0`, `p0`, `b0` carrying the mixed tied free lift of `p` (mark form) | [`SeedStage.lean`](AEC/Section7/SeedStage.lean) (**done**, cycle 66) |
| `infra_78_seed_stage` | Prop 7.8: seed `X → X_0`, `Y_0` with the mixed free lift of `p`, `R_0` = closure of `ι(I_p)` + `b` | [`SeedStage.lean`](AEC/Section7/SeedStage.lean) (**done**, cycle 66) |
| `infra_78_tiedFreeMixed_forward` | Prop 7.8: mixed tied freeness + small-test diagrams carried forward along the upper arrow of a commuting square | [`StageTransport.lean`](AEC/Section7/StageTransport.lean) (**done**, cycle 65) |
| `infra_78_stage_transport` | Prop 7.8: seed mark and base map carried to every matrix stage | [`StageTransport.lean`](AEC/Section7/StageTransport.lean) (**done**, cycle 65; `e.g_k` = X-step, `e.b_k` = Y-step ∘ `b0`, seed's mixed tied freeness and small-test diagrams at every stage) |
| `infra_78_assembly_glue` | Prop 7.8 assembly glue (levels, seed, over_A, marginal_identify_level, iso_rename) | [`AssemblyGlue.lean`](AEC/Section7/AssemblyGlue.lean) (**done**, cycle 66; theorem `infra_78_matrix_assembly_level`) |
| `infra_78_iso_rename` | Prop 7.8: base change of relative isolation / Galois type along a structural isomorphism `X ≃ A` (renaming `U`) | [`IsoRename.lean`](AEC/Section7/IsoRename.lean) (**done**, cycle 62: iff for isolation and Galois type; `infra_78_iso_rename_asTuple` gives the 7.8-shaped conclusion with `f := φ ≫ gu`) |
| `infra_78_stationary_combinatorics` | infra_78_stationary_combinatorics | `AEC/Section7/MixedDescent.lean` (**done**: `infra_78_stationary_high_cof`, `infra_78_bounded_in_earlier_stage`, `infra_78_stationary_fixed_list`) |
| `audit_free_from_vacuous` | audit_free_from_vacuous | `AEC/Audit/FreeFromVacuous.lean` (**done**: `Audit.isFreeFrom_of_approximationSequence`, untied `IsFreeFrom` holds whenever the restriction has an approximation sequence) |
| `infra_78_tied_local_character` | infra_78_tied_local_character | `AEC/Section7/TiedLocalCharacter.lean` (**done**: (a) `infra_78_tied_local`, (b) `infra_78_tiedFree_base_mono`, (c) `infra_78_tiedFree_restrict`; no `sorry`) |
| `infra_78_finite_continuity` | infra_78_finite_continuity | `AEC/Section7/FiniteIsolation.lean` (**done**, honest tied restatement: finite-mark Def 7.7 with `IsTiedFree` via `infra_78_tied_local` / `infra_78_tied_continuity`; no `sorry`) |
| `infra_78_tied_restrict` | infra_78_tied_restrict | `AEC/Section7/TiedLocalCharacter.lean` (**done**: `infra_78_tiedFree_restrict`) |
| `infra_78_tied_base_mono` | infra_78_tied_base_mono | `AEC/Section7/TiedLocalCharacter.lean` (**done**: `infra_78_tiedFree_base_mono`) |
| `infra_78_tied_local_bounded` | infra_78_tied_local_bounded | `AEC/Section7/TiedLocalCharacter.lean` (**done**: `infra_78_tied_local_bounded`, `IsTiedFreeUpTo`) |
| `infra_78_tied_testing_reduction` | infra_78_tied_testing_reduction | `AEC/Section7/TiedLocalCharacter.lean` (**done**: `infra_78_tiedFree_of_upTo` — tied-free up to arity `g(σ)+LS(K)` ⇒ full `IsTiedFree`, via the tied free lift + Thm 6.6 testing; no `sorry`) |
| `infra_712_products_transfer` | infra_712_products_transfer | done (cycle 87): Lemma712Products.lean |
| `infra_712_products_L` | infra_712_products_L | done (cycle 87): AEC/Section7/Lemma712Products.lean |
| `infra_712_trans_level` | infra_712_trans_level | done (cycle 88): AEC/Section7/Lemma712Uniqueness.lean |
| `infra_712u_reduce` | infra_712u_reduce | done (cycle 88): AEC/Section7/Lemma712Uniqueness.lean |
| `infra_712u_marks` | infra_712u_marks | done (cycle 89): infra_712u_marks_of_common + infra_712u_common |
| `infra_712u_step` | infra_712u_step | done (cycle 88): AEC/Section7/Lemma712Uniqueness.lean |
| `infra_712u_succ` | infra_712u_succ | done (cycle 88): AEC/Section7/Lemma712Uniqueness.lean |
| `infra_712u_limit` | infra_712u_limit | done (cycle 88): AEC/Section7/Lemma712Uniqueness.lean |
| `infra_712u_chain_succ` | infra_712u_chain_succ | done (cycle 88): AEC/Section7/Lemma712Uniqueness.lean |
| `infra_712u_common` | infra_712u_common | done (cycle 89): AEC/Section7/Lemma712Common.lean (common_short + common_long) |
| `infra_712u_packed` | infra_712u_packed | done (cycle 89): AEC/Section7/Lemma712Common.lean |
| `infra_712u_good` | infra_712u_good | done (cycle 89): AEC/Section7/Lemma712Common.lean |
| `infra_712u_common_short` | infra_712u_common_short | done (cycle 89): AEC/Section7/Lemma712Common.lean |
| `infra_712u_common_long` | infra_712u_common_long | done (cycle 89): AEC/Section7/Lemma712Common.lean (long-list recursion infra_712u_good2) |
| `infra_712u_packed_limit_cofinal` | infra_712u_packed_limit_cofinal | done (cycle 89): AEC/Section7/Lemma712Common.lean |
| `infra_712u_nontrivial_card` | infra_712u_nontrivial_card | done (cycle 89): AEC/Section7/Lemma712Common.lean |
| `infra_712u_trivial_R` | infra_712u_trivial_R | done (cycle 89): AEC/Section7/Lemma712Common.lean |
| `infra_712u_packed_limit_stable` | infra_712u_packed_limit_stable | done (cycle 89): AEC/Section7/Lemma712Common.lean |
| `infra_712u_nontriv_card` | infra_712u_nontriv_card | done (cycle 89): AEC/Section7/Lemma712Common.lean |
| `infra_712u_limit_finish` | infra_712u_limit_finish | done (cycle 89): AEC/Section7/Lemma712Common.lean |
| `infra_712u_base` | infra_712u_base | done (cycle 88): AEC/Section7/Lemma712Uniqueness.lean |

**Stage 0 as data (2026-12-02, executor).** `SampleData83 P Pr c q lam` (`Lemma83SampleData.lean`) exposes everything the `RetSampleLikeQ` existential hid: the homogeneous sample `S` (`Homog S q c`, `lam < #S.α`), the ambient structure `N` with `pairMAdmittedS3`, `base`, `col_eq`, the marked pair `M`, `J ↪o Jp`, `g`, `eX`, `F`, the Cor 6.16 family `R` with bijective `code`, all `RetSampleLike` clauses, the strip `W` with `J_sat`/`W_sat`, and `mu_closed : M.μ ∈ infra_78_closedTail ∩ infra_615_closed`. `infra_83_stage0_sample` (proved from `S3JointDemand`) yields one for every arity and `lam`; derived: `G`, `G_eval`, `stripSat`, `eX_bij`, `lam_le_mu`. The closedness of `M.μ` was not exposed by `RetSampleLikeQ`; it is now threaded through `infra_83_ret_samples`, `pair2_samples`, `pair3_samples`, `pairR_samples` (new conjunct `μ ∈ closedTail ∩ closed` after `κ < μ`) and added to `RetSampleLikeQ`. **Resolver fix:** `scripts/axioms_check.py` resolved board ids as `AEC.<id>`, so ids declared inside a nested namespace (`tpB_coherent_colors_formula2_demand` in `AEC.Hull83`, `SingleModelData.hasTermPresentations`) were skipped; it now tracks `namespace`/`section`/`end` and uses the enclosing namespace. Both are axiom-clean (`propext, Classical.choice, Quot.sound`); 675/675 board declarations resolve.

**Stage-0 gap: a well-ordered index set (2026-12-02, executor).** The paper chooses the sample with "order saturation above λ" and then needs "a horizontal index set containing an order copy of H" (Lemma 8.3, p. 63) — to place the template's index order `D ↪o S.α` and run the positional bounded match. The homogeneous sample from `Joint`/`erdos_color` only guarantees cardinality `lam < #S.α`, so the chain had no `I ↪o S.α`. The padded well-ordered subset was produced upstream (`infra_83_*_samples`) but dropped. Fix (definitions, not workaround): the four sample theorems now conclude `∃ S : Set J, #S = μ ∧ S.WellFoundedOn (· < ·)`; `tpB_coherent_colors_formula2_demand` takes/returns the well-ordered subset; `S3JointDemand` and `infra_83_S3_demand_saturated` return `WellFoundedLT S.α` with `lam < #S.α`; `SampleData83` has a `wf : WellFoundedLT S.α` field and `SampleData83.orderCopy` gives `H ↪o S.α` for every well-order `H` with `#H ≤ lam` (order types: `type H < (#S.α).ord ≤ type S.α`).

**Stage stubs committed; two fidelity gaps found and fixed (2026-12-02, executor).** `infra_83_bounded_list_match` is now proved from six stages (`Lemma83ListStages.lean`; the old stub and `infra_83_lemma_8_3_full_single` moved there). Each stage outputs a data structure with the clauses later stages need and is stated for arbitrary earlier witnesses: (0) `SampleData83` (`infra_83_stage0_sample`, done); (1) `Stage1Data83` piece `Yu, inclu, j, m, d` (`infra_83_stage1_piece`, done, from `infra_83_piece_for_list`); (2) `Stage2Data83` order copy `e : I ↪o S.α` and the compatible hull embeddings for supports of ≤ q indices (`infra_83_stage2_hull_match`, done, from `infra_83_piece_matches_bounded_along` and `SampleData83.orderCopy`); (3) `Stage3Data83` `J0, ψ, e0, gY`, the square, the actual tuple `u*` read by `gY`, and `#I` retractions sending `u*` into the embedded `X_H` (`infra_83_stage3_matched_piece`, **open, the one column-1 goal**); (4) `hcnt` (`infra_83_stage4_hcnt`, proved from stage 3 and `G_eval`); (5) the mark reading (`infra_83_stage5_mark_reading`, proved from stages 1 and 3). The realization conjunct is `infra_83_realization_of_tail` (from one list's piece data, `infra_83_sgt_of_piece_arrow` and `infra_83_realizes_of_match`). **Order:** the plan listed the hull match after `J0, ψ, e0, gY`; the order maps extend the partial map given by the hull match, so the hull match is stage 2 and the matched piece stage 3. **Gap 1 (arity).** `ListPieceData83` quantified over *all* monotone strong covering `Piece` of size ≤ `ls K`; the paper's argument needs "each individual entry has a term representation using at most q horizontal indices" and chooses its lists accordingly ("at each step every entry uses at most a fixed finite number of horizontal indices", Removing the arity restriction). For arbitrary `Piece`, `nestedList83 D Piece n` has no arity bound in `n`. Fix: `PieceSupport83 T I hI Piece` (every element of `Piece J` is `eY` of a value of the finite-support copy of some `s ⊆ I`, `|s| ≤ |J| + 1`) is a hypothesis of `ListPieceData83` and of the three consumer reductions; `infra_83_range_pieces`, `_finPieces_pieces`, `_pieces_transport`, `_template_list_data`, `_eligible_list_data` now prove it for the pieces they build. The sample arity is `arity83 n = 2 * (n + 2)` (width ≤ n+1, +1 for the retraction index, doubled for comparisons). **Gap 2 (hidden data).** `Template83` hid its construction in an existential; it is now `Nonempty (Template83Data …)`, a structure whose fields are the colors, `yPieces83` data, `eX`, `eY` and the clauses, so stage statements can name them. Stage 3 will additionally need the color clauses `θ ∈ c`, `ρ ∈ c` (the base slots are chart points of `J`, `W`, increasing; they are in `infra_83_pairMS2_coherent_colors` but dropped by `infra_83_pairMS3_joint`) and a Type-level `ColimitData83`; both are refinements to make while filling stage 3.


**Stage 3 analysis: the colored language lacks the `W`-chart and the `L`-hull charts (2026-12-02, executor).** Refinement done first: `Template83Data` now has `hθ` and `hρ` (the base slots are increasing chart points; commit `d5f0b28`). A Type-level `ColimitData83` is needed only to *state* position clauses and is deferred to when sub-stub (3b) is filled. Checking stage 3 against the paper (proof of Lemma 8.3, p. 63: "Thus the positions representing u in $J_H + W_H$ use a fixed finite number of indices per position ... Extend the partial matches to embeddings of the entire orders $J_H, W_H$ into the respective sample orders ... The initial partial maps are order embeddings by the recorded comparisons") against the Lean colors found three gaps, none of them in the paper. (i) `Lab83.chartLang` has relations for two sorts only (`J` = X-chart, `Z` = Y-chart); the third bundle slot is the `W`-sequence `skeleton (e j)` of `jzwBundle` with `thetaM 2 = rhoM 2 = ⊤`, so the `W`-order and the `W`-chart predicate are not part of the colored diagram and the partial map on `W_H`-positions has no recorded comparisons. (ii) The template has `ColimitData83` for `X'` and `Y` only; `L_H = F(J_H + W_H)` and `Y_H → L_H` (`ηYL`) have no chart/colimit data, so positions of the elements of `Y_H` in `J_H + W_H` are not available. The `Y`-chart route (`gY = F(e_Z) ∘ ψ_Y`, `e_Z : Z_H → Z_sample`) cannot give the square `gY ∘ inclu = F(emb) ∘ F(e0) ∘ ψ`: the sample iso `ι : F(Z) ≅ Y` is unrelated to `emb`, so the square would require `ι(F(e_Z) w) ∈ X`-copy for all `w ∈ ψ_Y[X_I]`, an elementary constraint rather than an order pattern. (iii) `YSampleLike` (`Z, e₀, g'`) and `RetSampleLike` (`J, Jp, g, F`) are independent existentials of `pairMAdmittedS3`; nothing says the sample's `Y`-chart points lie in `F[M.Y]`, which `gY_range` (via `infra_83_hull_image_closed`) needs. Plan (left to right, `holes-difficulty.json` entry updated): (3a) Type-level `ColimitData83`; (3b) the `X`-part `J0, ψ, e0`, with `e0` equal to the stage-2 match on chart-`X` positions of support ≤ n+2 (comparison of two positions has support ≤ q = arity83 n) and extended by `J`-saturation (`OrderSat83.extend_strictMono_linear`); this part is expressible in the current language; (3c) add the `W`-chart sort; (3d) chart/colimit data for the `L`-pieces; (3e) expose in `SampleData83` the link of the `Y`-chart to `F[M.Y]`; (3f) `e_L : J_H + W_H ↪o Jp` from `StripSat83`, `gY`, the square and `gY_range`; (3g) `u*`, `read`, `mark_u` and the `#I` retractions (support ≤ n+2). (3c)–(3e) change the colors and the sample chain (`chartLang`, `thetaM/rhoM`, `jzwBundle`, `YSampleLike`/`RetSampleLike`, `Template83Data`) and are not started. No Lean stub was added for them: a stub in the present language would have to be either false or weaker than the paper's.

**Sub-plan 3b filled: the `X`-part `e₀ : J_H ↪o J` (2026-12-02, executor).** `infra_83_stage3b_X_part` (`Lemma83Stage3X.lean`) is proved, no new hypothesis. For a support `s` of at most `q = arity83 n` indices and a chart point `p ∈ H_{|s|-1}` the `X`-piece element `x_p = ε⁻¹(skeleton p)` has chart-`X` value in the `Y`-hull (`XChartFactsAt83`), its `L₃`-hull element `yHull83` (the `L₀`-hull element pushed along `subToHull` and the `σ`-coordinates) goes by the stage-2 match `m_s` to a chart-`X` point of the sample, i.e. `skeleton (emb j)` (`SampleData83.chart_X`); `κ_s p := j`. `κ_s` is strictly monotone by `chart_lt`, and compatible along `s ⊆ t` by the stage-2 `compat` and `η`/`xPt` naturality (`yHull83_map` built from `subToHull_hullMap'`). Two supports of at most `n + 2` indices have union of at most `q`, so (`leS_iff`) the maps `κ_s` glue to a strictly monotone partial map on the points `ι_s p`, which `J`-saturation extends (`OrderSat83.extend_strictMono_linear`, `#J_H ≤ #I · ls K < lam`). The values on arbitrary `X`-piece elements follow from `X_lab` and the label description of `E(H)`. `Stage3bData83` holds `e0` and `hmatch`; `ψ` and the strongness of the `F(J_H)` identification are left to (3f)/(3g), where `gY` is built.

**Sub-plan 3c scoped, not started (2026-12-02, executor).** A trial edit (reverted, nothing committed) showed the surface and one design obstruction. Surface: `Lab83.chartLang` (`Fin 2 → Fin 3` sorts, `chartStr` gets a third sort), `thetaM 2` / `rhoM 2` (currently `⊤`, in `Lemma83SampleLike.lean:116` and `Lemma83SampleLikeY.lean:124`), and the three `simp [thetaM]` / `simp [rhoM]` slot-2 cases in the coherent-colors proofs (`Lemma83SampleLike.lean`, `Lemma83SampleLikeY.lean` ×2); with the new sort, `chartStr` sort `2` would be the full `L`-chart (all skeleton points of `E(Jp)` with the order of `Jp`; `W_H` = sort `2` minus sort `0`), so `J`–`W` comparisons are recorded too, as `e_L : J_H + W_H ↪o Jp` needs. Only the first of those proofs failed after the language change (`Lemma83SampleLike.lean:185`), so the churn is moderate. **Obstruction:** `hρ` (and the `ρ`-clause of the colors) asks the third bundle slot `skeleton (e j).1` to be increasing in `j`, but `e : J ≃ strip` is an arbitrary bijection from `Cardinal.eq` (`infra_83_pairMS_coherent_colors`), so `ρ₂` cannot be proved; `ρ₂` for the `W`-sequence needs an order embedding `J ↪o strip`, i.e. `infra_83_pair3_samples` must build the strip so that it contains a copy of `J` (for instance `strip = J ×ₗ Q` with `Q` saturated), or `hρ` must be restricted to the slots `0, 1` (then the `L`-chart coordinates of (3d) cannot be strictly monotone in the `W` slot and `PieceChart.mono` has to be weakened for the `L`-pieces). This choice is open and must be made before (3c) is filled; (3d)–(3g) depend on it.

**3c, step 0: the strip carries an increasing copy of `J` (2026-12-02, executor; decision: option 1).** `StripSat83` (and `SampleData83`, fields `W_seq`, `W_seq_mem`) now also says the strip `W ⊆ J⁺` contains an order copy `w : J ↪o J⁺` of the base order. Paper, proof of Lemma 8.3 (aec.tex, "The samples and their language", `Homogeneous finite hulls`): "We may take J, Z, and a further order W, to be padded dense orders. Padding means that the order has a well-ordered subset of its own cardinality. In addition, W has many disjoint convex substrips, each of the level size." and "In each sample take a long ordinal-indexed sequence bundling an increasing sequence in each order sort and a sequence of distinct retraction indices." and "The increasing distinguished sequences pad the chart orders." So an increasing `W`-sequence is part of the paper's bundle, not an extra assumption; `W` has to contain increasing sequences indexed like those of `J`. No hypothesis is added: `infra_83_large_saturated_samples` now takes `J` to be the padded dense `κ`-saturated order `W₀` of `infra_83_saturated_strip` (level size `μ`, well-ordered subset of size `μ`, all that `J` needed before), and the strip of Prop 6.15 is another copy of `W₀` (`infra_83_samples_saturated_strip` takes the package of the strip and `J ↪o W` as arguments instead of choosing `W` internally). Nothing else about the sample changes (`J`, `W` are both padded dense, `κ`-saturated, of size `μ`, `W` has the countably many disjoint convex level-size substrips). The third bundle slot of the colors (`jzwBundle`) can now be `skeleton (w j)`, increasing, so `ρ₂` is provable.

**3c, step 1: the third sort (2026-12-02, executor).** `chartLang`/`chartStr` (`ChartRel83.lean`) now have three sorts: sort 0 the `J`-chart, sort 1 the `Z`-chart, sort 2 the full `J⁺`-chart (all skeleton points of `E(J⁺)` with the order of `J⁺`); the `W`-chart is sort 2 minus sort 0, as in the paper (`L_H = F(J_H + W_H)`, "bundling an increasing sequence in each order sort"). `thetaM 2` / `rhoM 2` (`pairLangM3`) are the real unary/binary relations of sort 2 (no longer `⊤`), with `thetaM_two`/`rhoM_two`. Every colors theorem (`infra_83_pairMS_coherent_colors`, `pairMS2`, `pairMS3`) now takes the third bundle slot to be `skeleton (w j)` with `w : J ↪o J⁺` from `StripSat83`, so `ρ₂` is proved (`w.strictMono`) and `hρ`, `PieceChart.mono` are unchanged (not weakened). No done node changed status.

**Sub-plan 3e filled: the `Y`-chart link (2026-12-02, executor).** `YSampleLike` (`Z`, `Jp`, `e₀`, `g'`) and `RetSampleLike` (`J`, `Jp`, `g`, `F`) were independent existentials of `pairMAdmittedS3`, so nothing said the sample's `Y`-chart points lie in `F[M.Y]`. New conjunct `YLink83 P Pr g M F` of `RetSampleLike(Q)`: a `Z`, `ι : F(Z) ≅ M.Y` and the three chart clauses (`chartYM x ↔ ∃ z, F (ι (skeleton z)) = g x`, the chart order, the `Y`-labels) with the *same* `J⁺`, `g`, `F`. The colors theorems already built `YSampleLike` with `e₀ = F ∘ ι` on this `J⁺` and `g`, so the clauses are `Iff.rfl` / `Lab83.labT_apply`. `SampleData83` exposes `Z, ιY, chart_Y, chart_ltY, Y_lab`; `infra_83_stage3e_Y_link` (done) gives `chartYM x → g x ∈ range F`, the input of `gY_range`. No hypothesis added; no done node changed.

**(Superseded by the 3d decomposition and fills below) Sub-plan 3d stubbed; 3f/3g not stubbed, and why (2026-12-02, executor).** `infra_83_L_colimit_data` (`Lemma83Stage3L.lean`, honest stub, difficulty T4): colimit data `ColimitData83 P FL (a ↦ (a, 2))` for the full-language `L`-pieces `FL = tpFinPiecesB …` (the paper's `L_H = F(J_H + W_H)`; sort-2 chart points of the hull are `J_H + W_H`). (Correction, see the 3d decomposition below: it is true only after the `L`-coordinate functions `rep_i` and the sort-2 data of the `S2` witnesses, commits `2ffe774`/`b8a5a35`.) **3f/3g need the data of 3d to be stated honestly.** The paper's single recursion fixes the partial map on the positions of `u` (supports `≤ n+2`) *and* of `r_i(u)` (one more index `i`, within the same `arity83 n`) and extends it to `e_L : J_H + W_H ↪o J⁺` (`infra_83_square_extension`, saturation of `J` and `W` via `StripSat83`, `W` the strip so `e_L[W_H] ⊆ W` by `chart_X`-preservation of the stage-2 match); then `gY = (E e_L) ∘ ηYL` on `Y_u`, `gY_range` from `infra_83_stage3e_Y_link` and `infra_83_hull_image_closed`, `X_square` from naturality `X ⊆ Y ⊆ L`, and `u_*` is the tuple read by `gY`. Splitting this into two sequential stubs (3f: `e_L`, `gY`, square; 3g: `u_*`, retractions) is only honest if 3f's output includes `hmatchL`, "`e_L` agrees with the stage-2 match `κ^L_s` on all sort-2 positions of supports `≤ n+2`", because `ret_X` is exactly the statement that the positions of `r_i(u_*)` were in the partial matching. That needs the sort-2 analogue of `Stage2Data83.kap` (`κ^L_s p`, its compatibility and strict monotonicity, as `Stage2Data83.kap*` in `Lemma83Stage3X.lean`) and `Col^L_I` from 3d. Writing those stubs before 3d would have to invent the statement of `κ^L_s` without the chart type of the `L`-pieces, so they are left for after 3d. Estimated remaining: 3d 700–1200 lines (T4), 3f ≈ 500, 3g ≈ 400. Column 1 is now `infra_83_L_colimit_data`.

**Sub-plan 3d decomposed (2026-12-02, executor).** `Lemma83Stage3L.lean`: `LPieces83` (= `tpFinPiecesB`), `lCoord83`/`lCoordH`, `LChartFactsAt83`/`LChartFacts83` (the `L`-analogue of `XChartFactsAt83`: coordinate ↦ skeleton point, chart points, chart order, `L`-labels, all read in the hull's full-language structure). Open stubs: `infra_83_L_hull_eq_chart` (3d.2, set level, ported from the proved stage-0 version; T3), `infra_83_L_coord_pts` (3d.3a, `θ₂`/`ρ₂` for the coordinates; T3), `infra_83_L_chart_at` (3d.3b, the per-piece chart; T4), `infra_83_L_chart_natural` (3d.4; T3). Already proved over them: `infra_83_L_coord` (3d.3, `choose`), `infra_83_L_chart_functor` (3d.5), and `infra_83_L_colimit_data` (3d, assembly through `infra_83_XH_F_pieces` and `colimitDataT83_of_pieces` with the term-count bound). Known data requirement for 3d.3b: `ε` is a `τ`-embedding, so `LLink0` needs a `τ`-compatibility clause for its `g` (same proof as the `Y`/`X` sites, `hred`); it is added in its own refactor commit before 3d.3b is filled.

**Sub-plan 3d filled; 3f/3g analysis (2026-12-02, executor).** (3d) is complete, every node done, one commit and push per fill: `infra_83_L_hull_eq_chart` (3d.2, `f5cd017`), `infra_83_L_coord_pts` (3d.3a, `b764421`), refactor `LLink0` gains the `τ`-clauses of `g` (`912ba97`, needed for `ε` to be a `τ`-embedding), `infra_83_L_chart_at` (3d.3b, `c74ab09`), `infra_83_L_chart_natural` (3d.4, `6aafa16`); `infra_83_L_coord`, `infra_83_L_chart_functor` and `infra_83_L_colimit_data` were proved in the decomposition commit `fcfcfdf`. `ColimitData83 P (LPieces83 …) (a ↦ (a, 2))` is now a theorem (needs the colour facts `hθ`, `hρ` and `hL`); it is not yet a field of `Template83Data`. No hypothesis was added anywhere.

Why (3f)/(3g) were not stubbed: writing their statements honestly needs two data refactors, neither of which is an extra paper assumption but both of which change the sample/template classes, so a stub in the present language would be false or vacuous. (i) *X ⊆ Y ⊆ L at the witness level.* An `S2` witness carries three independent identifications: `g` of `XSampleLike`, `g'`/`e₀` of `YSampleLike`, and the `g` of `LSampleLike`. Nothing says a chart-`X` point is a chart-`L` point, nor that the positions agree, so the template has no natural order embeddings `H^X_k ↪o H^Y_k ↪o H^L_k`, hence no `J_H ↪o Col^L_I` (`ι_X`), no square `gY ∘ inclu = F(emb) ∘ F(e₀) ∘ ψ`. The paper's "naturality `X_H ⊆ Y_H ⊆ L_H`" (`X_H = F(J_H)`, `Y_H` over `X_H` in `L_H = F(J_H + W_H)`) must be recorded in the `S2` class (as `YLink83`/`LLink83` did for `S3` in 3e): one `Jp, g` with `chart_X ⇒ chart_L`, `chart_Y ⇒ chart_L` and the `X`-, `Y`-labels being `L`-labels. (ii) *Joint extension.* `e₀` of `infra_83_stage3b_X_part` was extended by `J`-saturation alone. The paper extends `J_H` and `W_H` together ("embeddings of the entire orders `J_H, W_H` into the respective sample orders", one recursion). In the sample the strip `W` is convex in `Jp` with `J` on both sides (`stripMid`), and `W_H` is convex in `J_H + W_H`, so the cut of `W_H` in `J_H` must be respected by `e₀`; an `e₀` chosen first need not respect it. So `e₀` has to be derived from a joint `e_L : Col^L_I ↪o Jp` (`J_H`-points into `emb[J]` on the correct side of `W`, `W_H`-points into `W`), and `infra_83_stage3b_X_part` is superseded by that joint statement (to be deleted when 3f is filled). Plan: refactor the `S2` class (link clauses), add `ηXL` chart embedding + `Template83Data.hLb`, the sort-2 `κ^L_s` (valN/kap/strictMono/compat/leS-glue copied from `Lemma83Stage3X.lean`), joint saturation extension, then `gY`, square, `gY_range`, and (3g) `ustar`, `read`, `mark_u`, `ret_X`. Estimated 1500–2500 lines. Stopped at the clean commit after the `(3d)` fills.

**3f refactors and stubs (2026-12-02, executor).** Refactor 1 done (`a62b58c`): `XLLink0` in the `S2` class (new conjunct of `YSampleLike`): chart-`X` points are chart-`L` points, the chart-`X` order restricts the chart-`L` order, `X`-labels on chart-`X` tuples are the `L`-labels; proved at both colors sites from the same `emb`, `hlabX`. `Template83Data` now has `hL` and `hLb : Nonempty (LColimit83 …)` (`4d7ef36`, `c9e29da`; `Lemma83Stage3L.lean` is now imported before `Lemma83PieceMatch.lean`, no hypothesis added). New file `Lemma83Stage3F.lean`: `lPt`, `chartL_lPt`, `valNL`, `kapL` (+ `kapL_spec`), and the stubs `infra_83_X_to_L_chart` (3f.1), `infra_83_kapL_strictMono` (3f.2), `infra_83_kapL_compat` (3f.3), `infra_83_kapL_X` (3f.4).

**Refactor 2 is blocked: a paper-unstated assumption would be needed (found while writing the joint-extension statement).** The sample order is `J⁺ = J_{≤c} + W + J_{>c}` (`stripMid`, `CutLeft J c = {x ≤ c}`), so `J_{≤c}` has a maximum `c`. The joint embedding `e_L : Col^L_I ↪o J⁺` with `e_L[J_H] ⊆ emb[J]` and `e_L[W_H] ⊆ W` must place a `J_H`-point `x` with `a < x < w` (`a ∈ J_H`, `w ∈ W_H`, order of `L_H`) strictly between `e_L a` and `e_L w`; if the stage-2 match sent `a` to `c` there is no `J`-point between `c` and `W`, so the extension fails although every recorded comparison is respected. The paper's "extend the partial matches to embeddings of the entire orders `J_H, W_H` into the respective sample orders" tacitly takes the strip at a genuine gap of `J` (no maximum below, no minimum above), or `J + W` as the plain sum. Fixing it needs the strip inserted at a Dedekind gap `(A, B)` of the `κ`-saturated `J` with neither a maximum of `A` nor a minimum of `B` (exists by saturation), i.e. a change of `StripSum`/`stripMid` and of `StripSat83` plus the dependent sample files; I did not do this without the user's decision. The joint extension (3f.5) and everything after it (`gY`, square, `gY_range`, 3g) are therefore not stubbed.

**Refactor 2a: the strip is inserted at a genuine gap of `J` (2026-12-02, executor; user decision).** Paper, Proposition 6.15: "Put $A = G(J)$. *Insert into $J$ a fresh convex strip of size $\mu$ with countably many disjoint convex substrips, each of size $\mu$*, and denote the resulting object by $A^{+}$. Then every same-level extension of $A$ embeds into $A^{+}$ over $A$." Lemma 8.3 uses it for the sample order $J^+$ and then: "Extend the partial matches to embeddings of the entire orders $J_H$, $W_H$ into the respective sample orders." The paper puts the strip into $J$ without saying where; "Insert into $J$ a fresh convex strip" taken literally leaves $J$ on both sides of the strip with the strip adjacent to no element of $J$ (a convex strip next to an element $c$ would be an insertion *at* $c$, and the joint extension of $J_H$ and $W_H$ would then fail, see the entry above). Lean now inserts the strip at a *genuine gap*: `OrderSat83.IsGap A` (`A` a nonempty lower set without maximum, `Aᶜ` nonempty without minimum), `GapSum J A W = A + W + Aᶜ` (`FreshStripGeneral.lean`; replaces `StripSum`/`CutLeft J c`), `stripMid J A W`, `infra_615_gap_transfer` (replaces `infra_615_strip_transfer`; the cut is any nonempty lower set with nonempty complement, `infra_615_gap_exhaust` transports `infra_615_middle_exhaust` along `J ≃o A ⊕ₗ Aᶜ`), `StripSat83 κ emb` and `SampleData83` gain the conjunct `W_gap`: a gap `(A, Aᶜ)` with `emb[A] < W < emb[Aᶜ]`. **The gap is proved to exist from the saturation hypotheses already present, no new hypothesis:** `infra_83_exists_gap` (`OrderSat83.lean`): in a `κ`-order-saturated `J` with `ℵ₀ < κ`, take an increasing `ω`-sequence `a₀ < a₁ < …` (each step is the one-point cut `({aₙ}, ∅)`); `A` is its lower hull (no maximum since the sequence increases); the cut `({aₙ}, ∅)` has size `ℵ₀ < κ` so `Aᶜ ≠ ∅`; for `b ∉ A` the cut `({aₙ}, {b})` is realized by `x` with `aₙ < x < b`, again outside `A`, so `Aᶜ` has no minimum. The only side condition is `ℵ₀ < κ` (for `κ = ℵ₀` a dense order may be Dedekind complete, e.g. `ℝ`, with no gap): `infra_83_large_saturated_samples` therefore builds `J` and `W` `max κ ℵ₁`-saturated and weakens to `κ` (`OrderSaturated.mono`, `StripSat83.mono`, now in `Lemma83StripSat.lean`); the statement of every downstream theorem is unchanged. No paper-unstated hypothesis is added: only the placement of the strip, which the paper leaves open, is made definite, and its existence is derived.

**Refactor 2a′ (correction of 2a, same day): the gap must be a `ν`-gap, not just a gap.** The gap of 2a (`A` without maximum, `Aᶜ` without minimum) is not enough for the joint extension: the partial matches of stage 2 (at most `#I < λ` points) may be cofinal in `A` (e.g. if `A` has cofinality `ω`), and then no point of `J_H` above them can be sent into `A`, although the recorded comparisons are all respected. The recursion of the paper ("each next position specifies an order pattern over at most `λ` earlier positions, and sample order saturation realizes it") needs the strip's neighbours `A` and `Aᶜ` to be themselves `λ`-saturated orders. Lean now has `OrderSat83.IsGap ν A` (a lower set `A` such that every set of fewer than `ν` points of `A` is bounded above in `A` and every set of fewer than `ν` points of `Aᶜ` is bounded below in `Aᶜ`; for `ν > 1` a genuine gap) and `infra_83_exists_gap`: **a `ν⁺`-order-saturated order has a `ν`-gap, for regular `ν`**, proved from saturation alone (strictly increasing `ν.ord.ToType`-sequence by `extend_strictMono`; `A` its lower hull; fewer than `ν` points of `A` are bounded because `cof ν.ord.ToType = ν`; for fewer than `ν` points of `Aᶜ` the cut `(range a, S')` of size `≤ ν < ν⁺` is realized and lies in `Aᶜ`). The sample uses `ν = κ⁺` (regular), `J` and `W` are built `κ⁺⁺`-saturated in `infra_83_large_saturated_samples` (any level `μ` of the tower is a strong limit above `κ⁺⁺`), and `StripSat83 κ` / `SampleData83.W_gap` record `IsGap κ A` with `emb[A] < W < emb[Aᶜ]`; every statement downstream keeps its `κ`. No new hypothesis, no weakening of `hρ`, `PieceChart.mono`. Consequence for the joint extension: `A` and `Aᶜ` are `κ`-saturated orders, so the pieces of `J_H` below and above `W_H` extend into `A` and `Aᶜ` by `OrderSat83.extend_orderEmbedding_linear`, `W_H` into `W`, and the three maps glue.

**Refactor 2b: `W` is a recorded convex region of the `L`-chart (2026-12-02, executor).** Two clauses the joint extension needs and the colors/S2 class did not record, both true in every witness (`StripSat83`: `W` convex, `emb[J] ∪ W = J⁺`, disjoint, `w j ∈ W`): (i) `thetaM 2` is now `chartL x ∧ ¬ chartX x` (the `W`-coordinates of a bundle are `L`-chart points that are not `X`-chart points; paper: `L_H = F(J_H + W_H)` with `W_H` the part outside `J_H`), so every hull of a support `s` contains `W`-points of support `{i}`, `i ∈ s`; (ii) `XLLink0` gains the clause that the non-`X` points of the `L`-chart are a convex region of the `L`-chart order (`chartLtL x y ∧ chartLtL y z ∧ ¬chartX x ∧ ¬chartX z → ¬chartX y`), the g-free form of "Insert into `J` a fresh convex strip". No done node changes (the proofs of `thetaM_two`, `infra_83_L_coord_pts`, and the sample-like constructors were adjusted); no hypothesis added.


**Refactor 2c: joint extension stubs; stage 3 re-assembled (2026-12-02, executor).** Quote (Lemma 8.3): "Extend the partial matches to embeddings of the entire orders $J_H$, $W_H$ into the respective sample orders. In a recursion of at most $\lambda$ steps, each next position specifies an order pattern over at most $\lambda$ earlier positions, and sample order saturation realizes it." The sample side is $J^+ = A + W + A^c$ (strip at a $\kappa$-gap, 2a′), the template side `Template83Data.JL I` (colimit of the $L$-chart orders, $L_H = F(J_H + W_H)$), `JLX` its $X$-chart part ($J_H$), the complement $W_H$. Stubs (all labelled, difficulty entries): 3f.5 `infra_83_JLX_mem` (T2), 3f.6 `infra_83_JLW_convex` (T3), 3f.7 `infra_83_X_to_L_colimit` (T3), 3f.8 `infra_83_JLX_cut` (T1), 3f.9 `infra_83_kapL_le_iff` (T2), 3f.9b `infra_83_JL_card_lt` (T1), 3f.9c `infra_83_JLW_nonempty` (T2), 3f.10 `infra_83_match_cut` (T4), 3f.11 `infra_83_joint_extension_abstract` (T4, pure order theory: `Q = Low + W_H + Up` extended into $A$, $W$, $A^c$), 3f.12 `infra_83_joint_extension` (T3), 3f.13 `infra_83_stage3j_joint` (T3, `Stage3jData83`: `eL`, `ιI`, `e0` with `emb ∘ e0 = eL ∘ ιI`, `hmatch`). Then 3f.14 `infra_83_stage3_psi` (T3), 3f.15 `infra_83_stage3_psiY` (T5: needs a $Y \subseteq L$ chart embedding and its colimit map, and $Y_I \cong F(\mathrm{Col}^Y_I)$), 3f.16 `infra_83_stage3_gY_range` (T4), `infra_83_stage3_G` (T2, the assembly `gY = F(eL) ∘ psiY`, `Stage3GData83`), and 3g `infra_83_stage3_U` (T5: `ustar`, `read`, `mark_u`, `ret_X`). `infra_83_stage3_matched_piece` is now *proved* from `stage3j_joint`, `stage3_G`, `stage3_U` (`Stage3Data83` assembled; its binder order was fixed so that `sd` is over the bound `I`, previously `sd`'s `#I` was an auto-bound variable). `infra_83_stage3b_X_part` (and `Stage3bData83`) deleted: its `e0` came from $J$-saturation alone and need not respect the cut of $W_H$; `Stage3jData83` replaces it. `Stage2Data83.exists_e0`, `kap_le_iff`, `match_val` stay (templates for the fills). No hypothesis added.

**(3f.14)–(3f.15) filled; (3f.16) `infra_83_stage3_gY_range` BLOCKED, and (3g) behind it (2026-12-02, executor).** Filled and pushed, one commit each: `infra_83_X_to_L_eps` (3f.15b: `ε_L(yHull(η x)) = F(ι_k)(ε_X x)`, by label induction through `Lab83.exists_label_value`, the label clause of `XLLink0` and the label clause of the `L` chart facts), `infra_83_YL_hom` (3f.15a: `ηYL = Hull83.subLangChain`, already in the repo), a new field `Stage3jData83.hιε` (`F(JLinj_s)(ε_L(yHull(η x))) = F(ι_I)(F(JHinj_s)(ε_X x))`, derived from `infra_83_X_to_L_eps` and `infra_83_X_to_L_colimit`, no hypothesis), and `infra_83_stage3_psiY` (3f.15: `ψY = m^L_I ∘ lim ηYL ∘ eY⁻¹ ∘ j`; on `X_u` it equals `F(ι_I) ∘ ψ` by `hcanon`, `limMap_canon`, `hincl`, `hj`, `hιε`). Both `X_to_L_eps` and `YL_hom` now sit before `Stage3jData83`.

**Why `infra_83_stage3_gY_range` cannot be filled as stated.** It asks `F(e_L)(ψY x) ∈ range sd.F` for *every* `x ∈ Y_u`. `Y_u` comes from `infra_83_stage1_piece` / `infra_83_piece_for_list`, i.e. Löwenheim–Skolem at exact cardinality `#I` with coherence: it is a strong sub-object of `Y_I` containing `X_I` and the entries of the tested list, and nothing else is recorded (`Stage1Data83` has no generation clause). Its other elements have arbitrary finite supports `s ⊆ I`, with no bound `|s| ≤ n+2`; `PieceSupport83` bounds the supports only of the elements of `Piece J` (the tested entries). The hull match `m_s` and `e_L` agree only on supports `|s| ≤ arity83 n`; at larger supports `e_L` is an arbitrary saturation extension, and `F(e_L)(ψY x)` has `W`-positions that need not lie in `F[M.Y]` (`M.Y` is closed only under the `Y`-language, `Y_closed`). The range of `F` is not forced to contain `F(W)`. Neither can `Y_u` be shrunk to a bounded-support strong piece by `LS`, and `{x | gY x ∈ range F}` is a `τ`-substructure of `Y_u` that is not known to be strong in `Y_u` (the strongness of the factor `Y_u' → M.Y` is what `infra_83_piece_arrow_factor` derives *from* the range clause). The paper does not claim this clause. Its text (Bounded horizontal arity): "The specified positions match those representing an actual tuple `u_* ∈ Y` and its images under the corresponding actual retractions. ... Extend the partial matches to embeddings of the entire orders `J_H, W_H` ... We are not extending a map of the entire expanded term hull. The host-order embedding identifies `u` with `u_*` and embeds `X_H` into `X`." So the paper matches `u` and `X_H` only. The formalization's whole-`Y_u` factoring through `F[M.Y]` (consumed by `infra_83_piece_match_arrows` / `infra_83_one_match_of_piece`) is stronger than the paper and not derivable from the data present. This is the stop condition "needs a paper-unstated assumption", so nothing was added or guessed.

**Options for the owner (a design decision, not made here).** (a) Weaken the consumer chain `infra_83_piece_match_arrows` → `infra_83_one_match_of_piece` → `Stage3Data83.gY_range` to what the paper uses: a strong `gY` on a *sub-piece* `Y_u' ≤ Y_u` that contains `X_I` and the tested entries `d`, with `gY[Y_u'] ⊆ F[M.Y]`, where `Y_u'` is built from the matched supports (this needs a strong-closure lemma for the bounded-support hull inside `Y_I`, not currently stated); (b) route `Y_H ≃ F(Z_H)` through the sample's `Y`-chart order `Z` (`ιY : F(Z) ≅ M.Y`), so that the range clause is automatic; this needs a field `J ↪o Z` compatible with `F_incl` in `SampleData83`, which the paper's sample does provide but the formalization does not record. (3g) `infra_83_stage3_U` needs the same range fact for the entries `d s` (those *do* have bounded support, from `PieceSupport83`, and would follow from a new `Stage3jData83` field recording `e_L(JLinj_s p) = κ^L_s p` for `|s| ≤ n+2`, which `infra_83_joint_extension` already proves as `hpos`), plus the identification of the template mark `mk` with `markY sd.M` through slot 1 of the base bundles; it was not started, and is not decomposed further until (3f.16) is settled.

## Lemma 8.3 stage 3: cospan refactor and 3g (Dec 2 2026)

**Decision (3f.16).** The paper matches only `u_*` and `X_H` ("The host-order embedding identifies u with u_*
and embeds X_H into X"; "closure of the entire small upper object under these retractions is neither claimed
nor needed here"). The whole-`Y_u` factoring through `F[M.Y]` (`gY_range`) was over-strong Lean and is deleted.
Option (b) (`J ↪o Z` compatible with `F_incl`) is NOT provided by the paper's sample (only "Y ≃ F(Z)" and
`Y` into `L = F(J+W)`), so option (a) was taken: `SameGaloisType` is used through a cospan
(`infra_83_sgt_of_piece_cospan`, `one_match_of_piece`, `ListPieceTail83` asks `gY (d s).2 ∈ range F` only for
the tested entries `d`). The h-based chain (`sgt_of_piece_arrow`, `piece_match_arrows`, `piece_arrow_factor`,
`square_of_F`, `mark_clause`, `marked_of_piece_arrows`, `full_single_of_piece_arrows`) was deleted.

**Paper-driven additions (no new hypotheses on the theorem, only sample/template fields the paper states).**
`SampleData83.mark_val` ("Expand a sample by sorts for the orders and charts, chart evaluation maps, the
inclusions, and the mark"), `Template83Data.hmk` (template mark = class of the mark constant),
`Stage3jData83.hposL` (`e_L` agrees with `κ^L_s` on supports ≤ n+2), `Stage3GData83.{ψY, gY_eq, ψY_canon, ψ_canon}`.

**3g decomposition (all proved).** `gY_hull` (gY on bounded support is the hull match), `entry_support` /
`d_support` (supports ≤ n+1: entries lie in `Piece J`, |J| ≤ n), `mark_support`/`mark_hull_val`/`mark_read`
(mk = markY), `hull_range` (Y-hull image in `F[M.Y]`, from the paper's `Y_closed` and chart-Y/X generators),
retained retractions: `ret_code` (codes at X-chart positions of `base (e a) 0`), `ret_hull_eq` (the image is a
Y-piece hull match on σ ∪ {a}, |σ ∪ {a}| ≤ n+2 ⊆ matched supports), `ret_Xsort` (X_inter on the hull set;
chart positions are matched, "their representing positions were included in the partial matching"),
`ret_avoid` (cardinals), `ret_core`, `ret_X`, `stage3_U`.

## Cycle 102: Lemma 8.4 layout assembly and the fid_67 general port

**Lemma 8.4.** `AEC/Section8/Layout84Assembly.lean`: `Layout84Setup` / `Layout84Layout`, `infra_84_single`
assembled sorry-free modulo the leaves L1 `infra_84_strip_extension`, L2 `infra_84_strip_into_C`, L4
`infra_84_layout_free_amalgam`, `infra_84_layout_amalgam` ((8) for T'), L5 `infra_84_layout_chart`,
L6 `infra_84_layout_arrow(_T)`, `infra_84_layout_exists`, `infra_84_joint_tests_single`. The earlier
"common D" nodes were over-strong against the paper ("The joint bounded diagrams of U and A_{H'} inside T are the
diagrams of the natural layout U_H ∪ A_{H'} inside U_{H'}") and were deleted.

**fid_67 port (file-level stubs).** `AEC/Section7/GeneralVocabulary.lean` ports the single-scheme-only vocabulary
(`IsTiedFree`, `IsTiedFreeMixed`, `pushParams`, `IsRestrictIsolatingFragment`, `IsProductTied`,
`IsFiniteProductTied`, `SameLevelChain`, `TiedListWitnessingChain`, `SatisfiesContinuityTied`, ...) to
`WorkingScheme K S` in namespace `AEC.General` (bodies unchanged: `P.scheme ↦ W`, `oneVertexShape ↦ S`).
`AEC/Section7/GeneralPackage.lean` has the 12 statements `general_*` (`IsWorkingPackage W`; 6.15 stated for
`W.template`; vertex equalities `g (b i) = b' i` are `g.mapOcc`), `general_levelClosure`, and the instance
`levelClosure_single` (done, `(levelClosure_single P).tail = infra_78_closedTail P` by `rfl`).
Level closure abstraction (`General.LevelClosure W`): K-level data `P : SingleModelData K` (D, g, E, tester,
used only through those fields) with `W.eligible ⊆ P.eligible` and unboundedly many eligible levels in each
`infra_73_tailSet P σ`. Statements 7.8, 7.9, 7.13 take `Cl : LevelClosure W` because Definition 7.7 quantifies over
`T ⊆ Cl.tail` (cycle-94 ruling). FIDELITY NOTE: existence of such `Cl` for an arbitrary `IsWorkingPackage W`
(`general_levelClosure`) is Convention 5.3; if it does not follow, that is a paper-fidelity decision.

### fid_67 level closure: the paper's Convention 5.3 (cycle 102, revised)
Section 7 preamble (aec.tex ~2802): "We use the refinements of the eligible levels required in Section 6. ...
We retain the eligible-subclass hypothesis of Convention 5.3; every larger auxiliary sufficiently closed level
below is chosen in its unbounded refined subclass." Section 6 preamble (~2555): "For the supply of unbounded
refinements and larger auxiliary levels, we use the eligible-subclass hypothesis of Convention 5.3: the input
class contains a fixed definable unbounded subclass closed under suprema of strictly increasing countable
sequences. This subclass is used only to supply levels; the bounds below depend on fixed scheme data and bounded
arities." Convention 5.3 (~2130): "The input eligible class S must contain a fixed definable unbounded subclass T
closed under suprema of strictly increasing countable sequences. ... arbitrary unboundedness of S does not imply
it." Second paragraph (~2133): "For a fixed definable bound function, choose successive members of T beyond all
its values on the ordinals below the previous member, and take their countable supremum. This gives arbitrarily
large members of T strictly closed under that bound. The intersection with the bound-closure class is still closed
under strictly increasing countable suprema. A threshold only removes an initial segment. For a limit-point
refinement ... use {µ ∈ T: sup(T ∩ µ) = µ > 0}; ... Repeat for the finite refinement list, including the finitely
many bound functions then required."
Lean: `General.LevelClosure W T5` (data P of D, g, E + unboundedness of `General.closureTail P T5` inside T5);
`general_levelClosure` takes `hT5 : EligibleSubclass W.eligible T5` (Section5/EligibleSubclass.lean) and
`[CategoricalUnbounded K]` (Prop 4.2's hypothesis); the tower argument is `infra_78_closedTowerT_sup_mem`
(ClosureLevelT.lean), proved. All 12 `general_*` statements carry `T5`, `hT5`, and 7.8/7.9/7.13 take `Cl : LevelClosure W T5`.

**Standing hypotheses of the general port (paper, settled).** `[CategoricalUnbounded K]`: Remark 2.4 (aec.tex ~878):
"Below we fix one AEC categorical unboundedly often." The tails of the 12 `general_*` statements lie inside the
eligible subclass `T5` (`T ⊆ T5`): Section 7 preamble, "every larger auxiliary sufficiently closed level below is
chosen in its unbounded refined subclass"; Theorem 8.6, "The output class retains the eligible-subclass hypothesis."

## Cycle 103: pre-decomposition of Proposition 6.15 (arbitrary strip)

Paper (aec.tex 2761): "Insert into J a fresh convex strip of size µ with countably many disjoint convex substrips, each of size µ, and denote the resulting object by A⁺. Then every same-level extension of A embeds into A⁺ over A."  The existing `infra_615_gap_transfer` needs the strip to contain the standard fibers `ℕ ×ₗ lvlOrder μ`; the paper's strip is arbitrary.  Stubs (FreshStripGeneral.lean): `infra_615_realize_in_substrip` (one substrip, no well-ordered copy) → `infra_615_gap_transfer_arbitrary` (ω-tower, any cut) → `fid_615_arbitrary_strip` → `general_proposition_6_15` (port of the same argument to `WorkingScheme`).

### Cycle 103 fills: 6.15 for an arbitrary strip

`infra_615_realize_at_cut` is now the special case (`Set.range fiberEmb`) of `infra_615_realize_in_substrip`, whose proof is the old one with the fiber replaced by an arbitrary region `Vs` of size µ (Lemma 6.14 colors replaced by the side condition). `FreshStripAbstract.lean` carries the ω-tower over an abstract ambient order (`StripTower`, `infra_615_tower_exhaust`). `fid_615_arbitrary_strip` is the paper's Proposition 6.15 (arbitrary strip, no padding) proved from it, and `infra_615_gap_transfer_arbitrary` its form at a cut of `J` (any lower set).

Re-pointed: `infra_83_samples_strip` now uses `infra_615_strip_enlargement` (from `fid_615_arbitrary_strip`), and the colors chain (`infra_83_samples_saturated_strip`) uses `infra_615_gap_transfer_arbitrary`, dropping the standard-fiber copy `ι` and the cut-nonemptiness hypotheses. `infra_615_two_sided`, `infra_615_cutWitness`, `infra_615_gap_exhaust`, `infra_615_gap_transfer` and the `stripSwap`/`gapIso` helpers are deleted.

`corollary_6_16` is re-pointed: `infra_615_middle_exhaust` (used by `ApproxRetractionProof.lean`) is now a corollary of `fid_615_arbitrary_strip` (moved to `FreshStripGeneral.lean`); the old `middle_step` tower is deleted. The `MSeg`/`segStep` geometry in `FreshStrip.lean` is now unused by any theorem (kept, dead code to remove later).

## Cycle 103: `general_proposition_6_15` — fidelity finding and decomposition plan (not yet stubbed)

**Finding (paper search, aec.tex 2096-2111 and 2761).** The Lean statement `general_proposition_6_15` quantifies over *arbitrary* linear orders `J`, `Jplus` and arbitrary `B : SystemObject`, with `W.template.present Jplus` only a `SystemObject`.  But Definition 5.2(2) grants objects only for well-orders: "For every well-order I of eligible cardinality µ, F (I) is an object of $ C_{µ}.$ ... Substitution of positions along an order embedding induces an arrow, including when the source and target levels differ."  Proposition 6.15 itself lists the extra hypotheses on the presentation `G`: "it has a fixed set of finite-support labels; every presentation G(J) used below, for an order of size µ, is an object of C at level µ; order embeddings give C-arrows; and the diagrams of its term lists are natural, including in the order enlargements and padded orders used. Assume also that these labels represent every element of G(J)."  So the general statement needs, for `G = F = W.template`, exactly these paper hypotheses (objects at level µ for the orders used, order embeddings give permitted arrows); `IsWorkingPackage W` alone supplies them only for well-orders (`HasTermPresentations`).  The class `HasPresentations W F` (`Section5/PackageClauses.lean`) states the all-orders version.  Decision from the paper: restate with the paper's hypotheses on `G` (not a new hypothesis).

**Plan (single-scheme proof ported vertexwise; each a labelled stub once the hypothesis is stated).** (1) `general_615_realize_in_substrip` (T5): tuple of occurrences of a strong µ-extension lifts into `F(J_t)` using `IsSaturated W` (the saturation clause, in place of `SingleModelData.exists_saturation`) and Lemma 6.14 colours; (2) `general_615_tower_step` (T4); (3) `general_615_tower_exhaust` (T4): ω-union of the vertexwise strong maps, with `comm` (naturality with the specified maps) from the term-list naturality of diagrams, and the arrow from `SatisfiesExhaustion W`; (4) assembly with the closure tail of `general_levelClosure` (T3).  The single-scheme counterparts are `infra_615_realize_in_substrip`, `infra_615_tower_step`, `infra_615_tower_exhaust` (`FreshStripAbstract.lean`).

## Cycle 104: `general_proposition_6_15` restated with the paper's G hypotheses, four-step decomposition

**Paper, Prop 6.15 (aec.tex 2761).** "Let C already satisfy the working package. In addition to its fixed
template F, one may use a presentation G with the following properties: it has a fixed set of
finite-support labels; every presentation G(J) used below, for an order of size µ, is an object of C at
level µ; order embeddings give C-arrows; and the diagrams of its term lists are natural, including in the
order enlargements and padded orders used. Assume also that these labels represent every element of G(J).
Require µ to exceed the cardinality of the label set of G and to be closed under the bounds below ...
Then every same-level extension of A embeds into A⁺ over A. In particular this applies to G = F and to
well-ordered presentations."

**Paper, Def 5.2(2) (aec.tex ~2096).** "For every well-order I of eligible cardinality µ, F(I) is an object
of C_µ. ... Substitution of positions along an order embedding induces an arrow, including when the
source and target levels differ. Every object at a level is isomorphic to a well-ordered presentation."
Def 5.2(3): "On term lists diagrams are natural: they depend only on labels and the order and equality
pattern of all positions used, including in comparisons between eligible levels."

**Restatement.** `general_proposition_6_15` now takes `fs : W.template.FiniteSupport` (fixed labels;
`fs.realize_surjective` is "labels represent every element"), the hypothesis `∀ v, #(fs.Lab v) < μ`, and
`G : General.PresentationData W fs μ hμ` (`AEC/Section7/General615.lean`): (a) `pres`, `e`, `e_edge`:
`G(J)` is an object at level µ for every order `J` of size µ, vertexwise identified with `F(J)` commuting
with the specified maps; (b) `arrow`: order embeddings give permitted arrows; (d) `natural`: `DiagramEq` of
term lists is unchanged when the positions used move along an order embedding of the position set. `B` is
now a `W.Object` and `f : G(J) → B` is permitted. **Reuse:** the shape of `HasTermPresentations.present`
(`pres`, `e`, edge clause, arrow clause) is reused, but `HasPresentations W F` does not match exactly
(`present_equiv` is only vertexwise language equivalence with no edges, and `wellOrder_arrow` is only for
well-orders), so it is not used. **Not discharged for `G = F`:** Def 5.2(2) supplies the object/arrow
clauses only for well-orders (padded orders by Lemma 5.4); applying the general statement to `F` for
Corollary 6.16 needs that instance as a separate step (to do under `general_corollary_6_16`).

**Decomposition.** `general_615_realize_in_substrip` (T5; Lifts of a bounded tuple into a substrip),
`general_615_tower_step` (T4), `general_615_tower_exhaust` (T4; edge commutation by naturality; permitted by
`SatisfiesExhaustion`) and the assembly `general_proposition_6_15` (T3, filled): the assembly uses the
closure tail of `general_levelClosure`, the new `infra_615_stripTower_of_strip` (split out of
`fid_615_arbitrary_strip`) and the exhaust step.

## Cycle 105: decomposition of `general_615_realize_in_substrip` along the paper's proof

**The paper has no proof text for Prop 6.15.** In aec.tex, after the statement (line 2761) comes Corollary 6.16
directly. The argument the paper does write down for the same step is the proof of Lemma 12.6 (aec.tex 4820,
"Realization using an unoccupied strip"), which the single-model Lean proof also follows. The decomposition
below follows that proof sentence by sentence.

**Section 6 preamble (aec.tex 2552).** "Throughout this Section, C is a scheme satisfying the working package
of Definition 5.2. Its fixed presentation is denoted by F, and b is an infinite cardinal bounding the set of
labels and the finite amount of structural data in the scheme. ... A level is an eligible strong limit
cardinal of countable cofinality." So Lemma 6.1, Prop 6.3, Lemmas 6.4, 6.5 and Thm 6.6 are stated for a scheme.
In Lean 6.3-6.6 exist only for `OrderPresentation`/`ClosedLevel` ("The scheme-level form is deferred",
`Section6/Results.lean`); `lemma_6_1` has extra hypotheses; `lemma_6_14` is pure order theory (general).

**Open problem 1: B's elements are not terms of G(Jt).** The paper's answer is placed comparisons.
Lemma 6.5: "Suppose A → N is an arrow between same-level objects and v is a bounded tuple in N. Its diagrams
over bounded subsets of A have a placed comparison over a well-ordered presentation of A. This comparison is
unique as a diagram over all of A." and Lemma 6.4: "one order enlargement realizes all these prescriptions
simultaneously ... For a padded order that need not be well-ordered, it suffices instead to have locally
possible coherent prescriptions on every bounded subset". So `d ∈ B` is first realized by terms `z*` of `G(J*)`
for an enlargement `J*` of `I` (`general_lemma_6_5`, from `general_lemma_6_4` and `general_proposition_6_3`);
only then does Lemma 12.6's argument move `z*` into the substrip (`general_615_shift_to_substrip`).

**Open problem 2: relating W-objects to presentations.** Def 5.2(2): "Its elements are represented by labels
applied to finite increasing lists from I ... Every object at a level is isomorphic to a well-ordered
presentation." and Prop 6.15: "Assume also that these labels represent every element of G(J)" (= `fs.realize_surjective`,
used by `general_615_supports`). Lemma 6.5 relates a tuple of an arbitrary object to `G` through the placed
comparison above, not through an isomorphism of `B` with a presentation.

**Lemma 12.6 proof, mapped to nodes.** "Let T* be the chosen supporting positions of z* in J*"
(`general_615_supports`, done); "Choose a bounded test cardinal χ < µ at least the tuple length and the
testing bound" (`TestingBound`); "By Lemma 6.14, there is a bounded S ⊆ J ∖ V ... moving Q to a list in S,
preserving all order comparisons and equalities relative to R and T*, as well as its side of V" (`lemma_6_14`,
colour = side of `Vs`); "Saturation for bounded K-diagrams in E(S ∪ V) therefore realizes the joint diagram
of z* with this entire list" (`general_615_saturated_in_object`); "Naturality and the diagram chosen in
E(S ∪ V) give D(z,q) = D(z,q') = D(z*,q') = D(z*,q)" (`PresentationData.natural`, in
`general_615_shift_to_substrip`); "its testing bound gives equality on every bounded test"
(`general_proposition_6_3`).

**Fidelity points found.** (1) `IsSaturated W` realizes a diagram in an extension `Z` of `X`; Lemma 12.6's
proof uses saturation of `E(S ∪ V)` itself. Def 5.2(3) says "realized over that list at its level"; it does not
say whether the realization lies in `X` itself. `general_615_saturated_in_object` states the in-object
reading; whether Def 5.2(3) means it is a question for the author. (2) Lemmas 6.4/6.5 need `J` padded; the paper's
Prop 6.15 speaks of "the order enlargements and padded orders used", so `general_proposition_6_15` now has
`Padded J`. (3) "closed under the bounds below" is `general_tail_closed_under` (Convention 5.3, aec.tex 2132).

**Replaced.** The Cycle 104 stub `general_615_realize_in_substrip` (one big T5 step) is now an assembly
(`general_lemma_6_5` + `general_615_shift_to_substrip`, filled). `general_615_tower_step` now cites
`general_theorem_6_6`. `TestingBound`, `hclosed` (levels closed under `g`) and `Padded` are new hypotheses
of the step statements; each is the paper's own ("closed under the bounds", "padded orders used").


## Cycle 106 — the open question on in-object saturation is settled by the paper

Aec.tex, right after Definition 5.2: "The empty list is included in the third condition, and has one diagram.
Consequently all objects at any one eligible level are isomorphic." So `IsSaturated` (realization in an
extension `Z`) gives realization in `X` itself: `diagram_preserved` makes `xs` and `f xs` diagram-equal, and
`diagram_iso` gives a structural isomorphism `θ : X → Z` with `θ xs = f xs`; pull `zs` back along the bijection
`θ`. `general_615_saturated_in_object` is filled with no new hypothesis. The same sentence answers the
earlier "relate W-objects to presentations" problem: every W-object at level `µ` is isomorphic to `G(J)`,
and Def 5.2(2) ("every object isomorphic to a well-ordered presentation") records the presentation form.
Also found in Def 5.2(3): "The number of diagrams at a fixed arity has a set-sized bound independent of the
level" — this clause is NOT in the Lean `WorkingScheme` (no diagram-count field); it is what
`general_proposition_6_3` (uniform testing `g`) needs, so that node cannot be proved until the clause is added
(the paper states it, so adding it is paper-faithful, not a new hypothesis).

### Cycle 106b — decomposition of `general_615_shift_to_substrip` (Lemma 12.6, sentence by sentence)
Paper (aec.tex 4820-4836, quoted in the node docstrings). Lean setting: `z'` in `G(J')`, `Jt` with `slot : I ↪o Jt`
and strip `Vs`. The paper has `J ⊆ J*`; here `J'` and `Jt` only share `I`, so the paper's own device is used
(aec.tex 2870, "amalgamate their support orders over I"): `infra_615_order_amalgam` (done) gives `Js ⊇ Jt, J'`.
Nodes: `general_615_move_tests` (Lemma 6.14 with colour = membership in `ι(Jt)` and side of `Vs`; no convexity of
`Vs` needed because the side is read off the colour), `general_615_realize_over_S` ("Saturation ... in E(S ∪ V)"),
`general_615_shift_to_star` (the display `D(z,q) = D(z,q') = D(z*,q') = D(z*,q)` at one test size) and the final
assembly (`general_615_shift_to_substrip`), which uses `TestingBound` ("its testing bound gives equality on
every bounded test"). Convexity of `V` in the paper is only used to read off sides; the colour does that here.

## Cycle 107 — Def 5.2(3) diagram count; presentation data on the orders 6.15 uses

**Def 5.2(3) added (d8ebf2a).** "The number of diagrams at a fixed arity has a set-sized bound independent of
the level." `WorkingScheme.diagram_count_bound`; proved at `WorkingScheme.emptied`, `SingleModelData.scheme`
(`count_bound`: distinct diagrams are distinct strong-map classes of `E(ρ)` at one large level,
`mk_strongClassQuotient_le` generalised to every arity) and `namedWorkingScheme` (arity `ι ⊕ α` of `W`).

**`PresentationData W fs µ hµ Adm`.** The old data assumed `G(J)` an object at *every* order of size `µ`; then
`G = F` cannot instantiate it (Lemma 5.4: `F(I)` is an object for padded `I`), so `general_corollary_6_16`
(which needs `G = F`) was unprovable. The data now carries the class `Adm` of orders at which `G` is an object;
`pres`, `e`, `e_edge`, `arrow`, `natural` require `Fact (Adm J)`; `adm_mono` closes `Adm` under same-size
enlargement (the enlargements `J*`, amalgams, tower stages, `J⁺ ⊇ J`, `S ∪ V ⊇ V` the proof forms). The old
`Padded` hypotheses of the general chain are gone; `Fact (Adm J)` appears only where `G(J)` is formed.
Quotes:
- aec.tex 2761 (Prop 6.15): "every presentation G(J) used below, for an order of size µ, is an object of C at
  level µ; order embeddings give C-arrows; and the diagrams of its term lists are natural, including in the
  order enlargements and padded orders used."
- aec.tex 4828 (Lemma 12.6 proof): "The subpresentation E(S ∪ V) is a strong submodel of E(J) and has
  cardinality µ ... Saturation for bounded K-diagrams in E(S ∪ V) therefore realizes the joint diagram of z*
  with this entire list, producing z." So `G(S ∪ V)` is an order used: `general_proposition_6_15` takes
  `∀ n S0, #S0 < µ → Adm ↥(S0 ∪ V n)` (the orders used), `general_615_realize_over_S` takes `Fact (Adm ↥SU)`,
  and the shift lemmas take `Adm ↥Vs`; the tower lemmas take the stage instances and `Adm` of the fresh parts.
- aec.tex 2152 (Lemma 5.4): "Consequently F (I) is an object whenever I has eligible cardinality µ and contains
  a well-ordered subset of cardinality µ. We call such an order padded."
- aec.tex 3345 (where 6.15 is applied to F): "We may take J, Z, and a further order W, to be padded dense orders.
  Padding means that the order has a well-ordered subset of its own cardinality. In addition, W has many
  disjoint convex substrips, each of the level size." For `G = F`, `Adm` = padding and the strips are built
  with padded substrips; `isPadded_union_bounded` then gives every `S ∪ V` padded, and `isPadded_of_embedding`
  is `adm_mono` (both done, `GeneralPresentationF.lean`). The remaining fields are the stub
  `general_presentationData_F` (Lemma 5.4).
`infra_615_stripTower_of_strip` now also returns `T.X (n+1) \ T.X n = V n` (it already proved it).

## Cycle 108 — where the paper gets a testing bound for G (Prop 6.15); Def 5.2(3) naturality missing

**Search.** aec.tex has no separate proof of Proposition 6.15 (grep "fresh strip": only 2761). The Lean port
follows Lemma 12.6 (4820-4836), whose setting is a fixed order template, not an arbitrary per-level G:
- 4820: "Lemma 12.6 (Realization using an unoccupied strip). Let E(J) be a pointed K-presentation of
  cardinality µ at a sufficiently closed uniform level. Let V ⊆ J be a convex substrip of cardinality µ. Let
  B ⊆ E(J) be a permitted parameter layout ..."
- 4818: "A permitted parameter layout means either a natural layout covered by Proposition 6.3 or a rationally
  tiled designated-part layout covered by Lemma 12.5. ... A testing bound for a permitted layout will always
  mean the bound supplied by the corresponding one of these two results."
- 4834: "Both tuples have placed comparisons over the original permitted layout, so its testing bound gives
  equality on every bounded test, as asserted."
- 4794 (Lemma 12.5): "Fix the finite-support order template E and its natural stabilized K-diagrams."
- 4814 (proof of 12.5): "Diagrams on any particular set-sized query can be evaluated in a sufficiently large
  eligible padded presentation, as in Proposition 4.8."
- 2606 (Prop 6.3): "For each fixed natural layout there is a monotone cardinal function g(σ) ... The bound is
  independent of the eligible level."
- 2761 (Prop 6.15): G's diagrams are natural "including in the order enlargements and padded orders used" and µ
  is "closed under the bounds below with that cardinal included in their fixed input data". No clause across
  levels for G, and no passage evaluates G's diagrams in an F presentation.
- 3345, the only application: "Proposition 6.15, in its presentation-invariant form, puts Y over X into
  L = F (J + W)." i.e. G = F.

**Finding.** The paper takes G's testing bound from Prop 6.3 / Lemma 12.5 applied to G as a *fixed* natural
template (the "evaluated in a sufficiently large eligible padded presentation" step is for that template
itself, across levels). It does not derive G's bound from F's bound by evaluating G's diagrams in an F
presentation. For a per-level `PresentationData` G (no naturality across levels) the paper supplies no
level-independent bound. Proposed restatement of `general_proposition_6_15`: either for G = F (the only use,
3345 and Cor 6.16), or for G a single cross-level presentation natural across eligible levels as F is by
Def 5.2(3). Statement left unchanged for now.

**Def 5.2(3) naturality is missing from the Lean package.** aec.tex 2387: "On term lists diagrams are natural:
they depend only on labels and the order and equality pattern of all positions used, including in comparisons
between eligible levels." Neither `WorkingScheme`, `HasTermPresentations` nor `IsWorkingPackage` states it
(grep "natural" in Section5/PackageClauses, WorkingScheme, PresentationClause: none). Prop 6.3 for F (Prop 4.8's
"Natural diagrams respect these embeddings", 1844) needs exactly this clause; it must be added (paper's own
clause) and proved at `SingleModelData.scheme` (D.same is invariant under the strong maps E(f), amalgamate the
two orders over the support pattern) and at the named schemes (names are terms on the fixed support I0).

### Cycle 108b — prerequisite for restating Prop 6.3 for F
Def 5.2(3) naturality is now in `HasTermPresentations` (commit e46d94c), but only for well-ordered `I`, `J` (the orders
5.2(2) gives objects for). Prop 6.3 (2606) also says: "The extra tuple supports may lie in a non-well-ordered extension
of the layout", and placed comparisons are defined by Def 4.4 (1798): "Extend the order to size at least the threshold
for the list and compute its diagram there." For a scheme, 4814 says: "Diagrams on any particular set-sized query can be
evaluated in a sufficiently large eligible padded presentation, as in Proposition 4.8." A tuple support can have any
order type of size σ (e.g. η), which embeds in no well-order, so the placed comparisons in 6.3 for F need F(L) for
padded L with naturality across levels (Lemma 5.4, 2152: padded presentations; its naturality sentence). That is
`general_presentationData_F` plus cross-level naturality, so it must come before 6.3-for-F, not after.
Reusable from Section4/PlacedTesting.lean unchanged with lab := Σ v, fs.Lab v: FrozenData, Layout, exists_embedding,
exists_frozenData (order-theoretic). The E/D-specific parts to port: AgreeOn, badVector, exists_frozenBound (Lemma 4.7),
exists_small_disagreement_of_frozen, exists_placedTester.

## Cycle 109 — Prop 6.15 restated for one presentation G natural across levels; 6.3 for any such G
Decision (owner, Dec 2): G is a single presentation across eligible levels, natural in the sense of Def 5.2(3).
- 2761: "In addition to its fixed template F, one may use a presentation G with the following properties: it has a
  fixed set of finite-support labels; every presentation G(J) used below, for an order of size µ, is an object of C at
  level µ; order embeddings give C-arrows; and the diagrams of its term lists are natural, including in the order
  enlargements and padded orders used. ... In particular this applies to G = F and to well-ordered presentations."
- 4818: "A permitted parameter layout means either a natural layout covered by Proposition 6.3 or a rationally tiled
  designated-part layout covered by Lemma 12.5. ... A testing bound for a permitted layout will always mean the bound
  supplied by the corresponding one of these two results."
- 2606: "For each fixed natural layout there is a monotone cardinal function g(σ) with the following property. Two
  placed comparison types of tuples of length at most σ over that layout are equal if and only if they agree on
  parameter queries of size at most g(σ). The bound is independent of the eligible level."
- 2387 (Def 5.2(3)): "On term lists diagrams are natural: they depend only on labels and the order and equality pattern
  of all positions used, including in comparisons between eligible levels."
- Test cardinal paragraph after 6.3: "For a different fixed natural layout, use its testing function in the same formula."
Lean: `General.NaturalPresentation W fs Adm` (pres/e/e_edge at every eligible level, arrows and naturality between
levels μ, ν); `atLevel` restricts to `PresentationData`. `TestingBound` became `TestingBoundAt C g G` (one level's G);
`general_proposition_6_3 : ∀ N, ∃ g, ∀ hμ, TestingBoundAt C g (N.atLevel hμ)`; `general_proposition_6_15` takes
`G : NaturalPresentation` before `∃ T` (T closed under G's g); `general_presentationData_F : ∃ fs,
Nonempty (NaturalPresentation W fs IsPadded)` (Lemma 5.4 across levels).

## Cycle 110 — Def 5.2(1) unions clause made faithful (needed for Lemma 5.4 / general_presentationData_F)
Paper 2383: "For an increasing nonempty chain of objects at level µ, whose union has total cardinality µ, the union is
an object at that level and the inclusions into it are arrows. If all members of the chain map by the inclusions into
one object Z at an eligible level ν ≥ µ, then the inclusion of the union into Z is an arrow."
The old `HasChainUnions.union` had an arrow `le i j` for *every* pair (so the members were mutually isomorphic and the
single-model proof just took a member) and `#index ≤ µ`; it could not be applied to a genuine chain such as the
F(J), J ⊆ I well-ordered, of Lemma 5.4 (2160: "⋃ F (I) = ⋃_{J∈J} F (J)", J of size 2^µ). New clause: index a nonempty
linear order, arrows only for i ≤ j (identity, composition), "union has total cardinality µ" as a set of ≤ µ
occurrences representing all occurrences up to the chain maps, the union covered by the inclusions, and the
upper-bound clause for cocones (i ≤ j). Re-proved: single-model (`exists_directed_union_cover`, Lemma 2.1 direct
limit), named transfer, emptied scheme. `SystemArrow.ext` moved to Section5/SystemArrow.lean.

## Cycle 112 — eligible levels are infinite (Convention 5.1)
aec.tex 2088, Convention 5.1: "An eligible level is an infinite cardinal belonging to the class of cardinals on which
the particular construction under consideration has been established." `WorkingScheme` lacked this; added field
`eligible_infinite : ∀ μ ∈ eligible, ℵ₀ ≤ μ`. Instances: single-model (`aleph0_le`), named (`hinf`), emptied (new
hypothesis; Audit counterexample now uses `{μ | ℵ₀ ≤ μ}`). This removes the finite-µ case split from padded_object.
Board edges (owner item 1): `general_proposition_6_3` is stated for an arbitrary `NaturalPresentation N` (any `Adm`), so
its Lean proof can only use N's own presentations (and `adm_mono` for same-size enlargements such as order amalgams);
Lemma 5.4 is about F and cannot be invoked for a general N. No edge from the general_54 stubs to 6.3 is added; Lemma
5.4 enters only through `general_presentationData_F` (G = F for Cor 6.16).

## Cycle 113 — Prop 6.3 decomposition; abstract placed tester (Dec 2, 2026)

Finding: Lean `TestingBoundAt` (actual tuples d₀ ∈ B₀, d₁ ∈ B₁ over A = G(I)) is the last sentence of the
paper's Lemma 6.5 (aec.tex 2634: "Two such actual tuples have equal comparisons if and only if their diagrams
agree over queries in A of size at most g(|v| + ℵ₀)"), not Prop 6.3 itself. Prop 6.3 (2606) is about placed
comparison types of *term tuples* over a natural layout. Faithful decomposition:
1. placed 6.3 = Prop 4.8 argument for the natural diagram relation of a NaturalPresentation;
2. actual-tuple testing (Lemma 6.5's sentence) = placed 6.3 + Lemma 6.4 (lift d over all ≤ χ lists, χ^σ = χ).
So Lean 6.4 is a genuine prerequisite of the current Lean `general_proposition_6_3` statement; the edge is
added only when the Lean proof uses it.

Done this cycle: `AEC/Section7/GeneralPlacedTesting.lean` — `NatRel` (relation on term lists over linear
orders: reflected/preserved along order embeddings, closed under reindexing) and `NatRel.exists_placedTester`
(frozen data, layouts, Lemma 4.7). `exists_frozenData` (Section4) generalized to arbitrary labels.

Open fidelity questions before the NatRel instance for a NaturalPresentation can be built:
(a) Natural diagrams of term lists over an arbitrary order L (layouts of Prop 4.8 have arbitrary base sizes) are
evaluated in "a sufficiently large eligible padded presentation" (4814; Lemma 5.4 proof 2164: "Append a well-order
of sufficiently large eligible cardinality to make the amalgam padded"). For a general NaturalPresentation this
needs padded orders to be admissible (2761: "including in the order enlargements and padded orders used"):
proposed field `adm_padded : ∀ J [LinearOrder J], IsPadded J → Adm J` (trivial for F, Adm = IsPadded).
(b) Def 6.2 (2592): a natural layout "consists of finitely many well-ordered segments"; the Prop 4.8 argument
needs a well-ordered base (slot lengths are ordinals). Lean `TestingBoundAt` quantifies over every admissible
(padded, not necessarily well-ordered) base I. The paper's 6.15 proof applies the test over A = G(J) with J
padded; the Lean statement must say which base the testing bound is over.

## Cycle 114 — decisions (a) and (b) (Dec 2, 2026)

(a) `NaturalPresentation.adm_padded : ∀ J, IsPadded J → Adm J` added. Paper hypothesis on G: aec.tex 2761
"the diagrams of its term lists are natural, including in the order enlargements and padded orders used";
aec.tex 4814 "Diagrams on any particular set-sized query can be evaluated in a sufficiently large eligible
padded presentation, as in Proposition 4.8." Trivial for F (`Adm = IsPadded`).
(b) Prop 6.3 restricted to well-ordered bases (Def 6.2, 2592: "finitely many well-ordered segments"), in the
placed-term form (2606), from `NatRel.exists_placedTester`. The actual-tuple statement `TestingBoundAt` moves
to Lemma 6.5's last sentence (2634).
Cycle 114 stubs: `NaturalPresentation.{occ, NatDiag, exists_ext, natDiag_transfer, natDiag_along,
natDiag_of_along, natDiag_reindex, natRel}`; `general_proposition_6_3` restated (placed tester over
well-ordered bases, proved from the natRel stubs + `NatRel.exists_placedTester`); `TestingClause` /
`TestingBoundAt` documented as Lemma 6.5's testing sentence; `general_lemma_6_5_testing` assembled from
`general_65_testing_wellOrdered` (placed 6.3 + 6.4) and `general_65_testing_padded` (OPEN: reduction from
padded to well-ordered bases; 6.4's padded clause, 2625, realizes prescriptions but the paper's testing
argument over a non-well-ordered base is not yet located). 6.15 now uses `general_lemma_6_5_testing`.
Consumer edges (6.5 existence, 6.6, shift_to_substrip, tower_exhaust) now come from 6.5 testing.

## Cycle 115 — Lemma 6.4 decomposition; padded testing route (Dec 2, 2026)

general_65_testing_padded, route one (owner decision) works without comparing G with F: aec.tex 2112 "The
empty list is included in the third condition, and has one diagram. Consequently all objects at any one
eligible level are isomorphic." In Lean: `diagram_empty` + `diagram_iso` give a structural isomorphism
G(I0) → G(I) for I0 = μ.ord.ToType (well-ordered, padded, admissible by adm_padded); structural isos are
permitted, composites of permitted arrows are permitted (`WorkingScheme.comp`), so the testing clause over
G(I0) transfers to G(I) (queries pulled back along the bijection).

Lemma 6.4 restated for a NaturalPresentation N (G = N.atLevel hμ); cascade: 6.5 existence, 6.6,
realize_in_substrip, tower_step, tower_exhaust now take N (6.15 passes its G). Decomposition:
- generic `PlacementRel` (NatRel + refl/symm/trans + pattern + block = Lemma 4.6) and the port of
  CompactPlacement.lean's no-event comparison and compact_placement (GeneralCompactPlacement.lean);
- `N.placementRel` from natDiag_{refl,symm,trans,pattern,block}; natDiag_block = Lemma 4.6 for a scheme
  (aec.tex 1818), whose proof counts diagrams (`diagram_count_bound` in place of stability);
- general_64_wellOrdered (2630; local placements by saturation, 3640) and general_64_padded (2630 padded
  clause, used at 4850), assembled by cases on WellFoundedLT I.

## Cycle 116 — natDiag_block (Lemma 4.6 for a scheme) decomposition (Dec 2, 2026)

Correction to Cycle 115: `diagram_count_bound` alone cannot replace Lemma 4.5 in Lemma 4.6. Its bound B depends
on the arity, and the divider parameters are part of the arity (|Node χ| ≤ χ), so the tree size would have to
be chosen after B. The paper's scheme version of Lemma 4.5 is the first sentence of Lemma 6.1 (aec.tex 2578):
"If χ > b + σ and χ^σ = χ, then, at every sufficiently closed level greater than χ, there are at most χ
diagrams of σ-tuples over a fixed parameter tuple of length at most χ. Moreover, natural diagrams are
unchanged by simultaneous disjoint block transpositions". For a natural presentation it follows from
naturality (Def 5.2(3), 2112: "On term lists diagrams are natural: they depend only on labels and the order
and equality pattern of all positions used"). Over a well-order a position's comparisons with a parameter
support S are fixed by the least point of S above it, so there are at most χ^σ = χ patterns. Any object at
the level is isomorphic to a well-ordered presentation (2112: "Consequently all objects at any one eligible
level are isomorphic"). Stubs:
- natDiag_param_count_wo: the pattern count over a well-order, then natDiag_pattern;
- param_count: Lemma 6.1, first sentence, in N(M) at level κ > χ (iso to N(κ.ord.ToType), terms by
  realize_surjective);
- natDiag_of_repeatsAlong: the orbit argument of 1826 (port of sameNaturalDiagram_of_repeatsAlong);
- natDiag_block: assembly with the generic BlockRegions.interchange.repeatsAlong.

## Cycle 117 — general_64_wellOrdered decomposition (Dec 2, 2026)

Lemma 4.6 for N is done (Cycle 116 route), so N.placementRel is sorry-free. 6.4 over a well-ordered I follows
the paper (2625): "Suppose that coherent diagrams for (v, X) are prescribed for every X ⊆ P of size at most
χ, and that each individual prescription has a placement. ... one order enlargement realizes all these
prescriptions simultaneously." In Lean, A is the occurrences of G(I), each named by a term over I
(exists_termRep). The prescription q p is the host tuple (d p, f p) moved to G(I) by a structural iso (all
objects at a level are isomorphic, 2112) and named by terms over I. Coherence is moved the same way and
becomes NatDiag (natDiag_of_diagramEq). Each individual prescription has a placement by saturation in G(I)
(general_64_local, 3640). compact_placement gives one placement P. Its support hull is an admissible J' of
size μ (exists_adm_hull, adm_mono). Evaluating NatDiag in G(J') and G(I) gives the conclusion. Moved
diagEq_sumComm, general_615_saturated_in_object, diagEq_comp_map and PresentationData.pushOcc_term above
6.4 (no statement changes).

## Cycle 118 — 6.5 testing filled; Lemma 6.4 restated as the paper's pair (Dec 3, 2026)

213e4db filled general_65_testing_wellOrdered (2634: "Two such actual tuples have equal comparisons if and
only if their diagrams agree over queries in A of size at most g(|v| + ℵ₀)"): for a bounded query c,
χ = 2^(gσ + σ + b + |c|); general_64_wellOrdered lifts d₀, d₁ to term tuples over every list of size ≤ χ;
agreement at gσ passes to them; N.natRel.PlacedTester (Prop 6.3) gives agreement on c, which passes back.
general_65_testing_padded (4bcc576) moves the bound along a structural iso to a well-ordered presentation
(2761: "In particular this applies to G = F and to well-ordered presentations"; 2112: "Consequently all
objects at any one eligible level are isomorphic"). general_lemma_6_5_testing became done.

Fidelity fix (approved). The old general_64_padded had the well-ordered hypotheses and conclusion, which
claims more than the paper. Paper 2630: "For a padded order that need not be well-ordered, it suffices
instead to have locally possible coherent prescriptions on every bounded subset and closure under the
profile-count growth used in the proof. The conclusion then holds simultaneously at any one specified
bounded test size." Paper 4850: "For each bounded desired test size, closure under the full profile-count
recursion in that lemma supplies a placement in an enlargement of this E-order realizing all prescriptions
through that size. ... Fix one output. For any bounded query choose another output at a test size including
that query; their equality proves that the fixed output also has the prescribed value there."
- general_64_padded restated: prescriptions on every bounded list (#β < μ), coherent; hypothesis
  hclosed : infra_69_pad_recursion_closed σ b κ μ (the σ⁺ profile recursion β ↦ 2^β + σ + b from the test
  size κ stays below μ: "closure under the profile-count growth used in the proof"); conclusion for every
  list of size ≤ κ.
- general_lemma_6_4 := type_of% general_64_wellOrdered ∧ type_of% general_64_padded (the paper's two
  clauses). The combined over-strong statement no longer exists.
- general_lemma_6_5 existence by cases (4850): well-ordered I by general_64_wellOrdered; otherwise the
  padded clause at κ = gσ + σ + b + max(ls K, ℵ₀) ≥ gσ, then the testing bound (hg) gives the full Lifts.
  The existing proof already used the 6.4 output only on lists of size ≤ gσ.
- The closure comes from μ's closure, no new hypothesis on 6.5/6.6/6.15. Paper 2761: "Require µ to exceed
  the cardinality of the label set of G and to be closed under the bounds below with that cardinal included
  in their fixed input data." Convention 5.3's refined subclass is C.tail = closureTail C.P T: every
  μ ∈ C.tail lies in infra_73_tailSet C.P σ ⊆ recursionClosedLevels C.P σ for every infinite σ < μ, i.e.
  ∀ β₀ < μ, infra_69_pad_recursion_closed σ (max (ls K) ℵ₀) β₀ μ (UniformApproximations.lean
  recursionClosedLevels: "Eligible levels on which every smaller test size is profile-recursion closed").
  So the existing LevelClosure already provides it (general_tail_pad_closed).
- New stubs: PlacementRel.padded_compact_placement (port of infra_69_pad_obstruction: down-set codes,
  infra_69_pad_count, infra_69_pad_stage_card; no WellFoundedLT), general_tail_pad_closed.

## Cycle 119 — 6.4 padded filled; 6.6 decomposed; route for 6.6 / tower (Dec 3, 2026)

Filled: general_tail_pad_closed (b63c00e), PlacementRel.padded_compact_placement (ef68c1f, port of
infra_69_pad_obstruction to PlacementRel), general_64_padded (13da2dd, the well-ordered route with the
padded engine). general_lemma_6_4, general_lemma_6_5 and general_615_realize_in_substrip became done.
general_theorem_6_6 split into general_66_amalgamation, general_66_necessity (filled, 9567686:
diagram_preserved along both arrows) and general_66_sufficiency.

The paper gives no separate proof of 6.6 (2643 is the statement; 4448: "the amalgamation used below is the
conclusion of the working package and Theorem 6.6"). The single-model proof (ClosedLevelAmalgam.lean) embeds
B into E(J) at a larger categoricity cardinal and does not transfer: the scheme's saturation clause
(IsSaturated) realizes in an extension at the same level, and exhaustion is at one level.
Proposed route (no statement changes), using 2630 "The same assertion holds with bounded frozen data, after
adding its size to σ" and 4905 (Lemma 12.6) "Any specified bounded old entries of z* are retained as actual
entries of z":
1. general_64_frozen: 6.4 with bounded frozen data (prev in G(X_{n+1})); local placements by in-object
   saturation in G(X_{n+1}) over (push c, prev) ≅ (f c, jl) (hlift).
2. general_615_tower_step from 1 + realize_in_substrip with retention; drop the edge
   general_theorem_6_6 → general_615_tower_step (the Lean would not use 6.6).
3. tower_exhaust → general_proposition_6_15; then general_66_amalgamation (B₀, B₁ both embed into A⁺ over
   A) and general_66_sufficiency (start both towers at one realization z of the common placed comparison:
   d₀, d₁ agree at g, so by the testing bound both lift to z).

## Cycle 120 — frozen 6.4 and tower_step filled; exhaustion clause fidelity question (Dec 3, 2026)

Filled: diagEq_entry_eq, general_64_frozen_local, general_64_frozen (2630 "The same assertion holds with
bounded frozen data"; retention per 4905), general_615_tower_step (frozen 6.4, then
general_615_shift_to_substrip with retention through diagEq_entry_eq). The edge
general_theorem_6_6 → general_615_tower_step is dropped (the Lean no longer uses 6.6 there). The
ancestors of general_proposition_6_15 contain no 6.6 node.

Blocker for general_615_tower_exhaust: Definition 5.2(4) in Lean (SatisfiesExhaustion) concludes
`permitted` only from DiagramEq on EVERY list of size < μ. Paper 2389: "Suppose a map is obtained from
compatible diagram matches on increasing bounded lists which exhaust its domain object. Include in these
lists, for every vertex V, nested enumerations of strong submodels V_n ≤_K V of sizes below the source
level, with union V. The image of each such enumeration must enumerate a strong submodel of the
corresponding target vertex. Under these conditions the map is an arrow." At a level of countable
cofinality a bounded (even countable) list can meet every stage of the countable exhaustion, so the tower
map gives no diagram match for it; the Lean hypothesis is strictly stronger than the paper's. Proposed fix:
restate SatisfiesExhaustion per 2389 (an increasing ℕ-chain of bounded lists exhausting X, containing
enumerations of strong vertex submodels whose images enumerate strong submodels, with compatible diagram
matches) and re-check its producers (Prop 5.6 single-model package; 2214/2228: "The AEC union axioms give
the asserted componentwise exhaustion condition") and consumers.

## Cycle — SatisfiesExhaustion restated to paper ℕ-chain (Dec 4, 2026)

Restated `SatisfiesExhaustion` in `PackageClauses.lean` from “DiagramEq on every list of size < μ”
to the paper form (aec.tex 2389 / `Section5/text.md` §5.1(4)): compatible DiagramEq matches on an
increasing ℕ-chain of bounded lists that exhaust the domain. Producers updated:
`SingleModelPackage.satisfiesExhaustion` (still trivial), `EmptiedScheme`, `NamedPresentation`,
`NamedPackageTransfer` (name preservation via `namedDiagramEq_iff_iso` at a covering stage).

`general_615_tower_exhaust` remains open: the clause fidelity blocker is removed, but the
SystemArrow construction (vertexwise strong towers + stage lifts + glue) is still unproved.

## Cycle notes (2026-12-05, autoloop)

**`general_proposition_7_5` vs English (verified 2026-12-05).** `AEC/Audit/StructuralIso75.lean` showed a package-legal `WorkingScheme` with `IsStructIso :=` bijective ∧ has a fixed point still satisfies Def 5.2(3) `diagram_iso`, but clause 2 fails for a fixed-point-free derangement. **Not an English counterexample:** ordinary unmarked schemes take isomorphism = bijectivity. **Fix applied:** `general_proposition_7_5` now requires `IsOrdinaryScheme W`; audit proves `fixScheme_not_ordinary`. **Board (2026-12-05):** English proof leaves in `GeneralPrimeness.lean` (`general_75_closed_tail`, `general_75_place`, `general_75_embed`, `general_75_iso`, `general_75_product_free`); `general_proposition_7_5` is a sorry-free assembly of the shared-tail leaves and is **blocked/gray** on them.

**`infra_84_layout_chart` obstruction.** The stated segment-chart conclusion is false for every `Layout84Layout`: the two segment images must both contain an injective copy of the base of size `ν > LS(K)`, but disjoint-support term representatives intersect in at most `LS(K)` elements. Reformulation must allow the shared base in both designated parts.

**`general_proposition_7_8` — Path A only.** The English [Proposition 7.8](AEC/Section7/Proposition_7.8.md)
applies to arbitrary working schemes. The verified statement requires `oneVertexShape` and
`W = Cl.P.scheme`, as in the Proposition 7.5 packaging; it does not generalize the matrix argument.
It uses the actual unbounded `Cl.tail` inside `T5`, so the level is chosen before the mark and `θ`.
Both the finite case and the bounded case with [Definition 7.7](AEC/Section7/ContinuityCondition.md)
allow any input host and give a same-level realization with relative isolation for every `|c| ≤ θ`.
The bounded case reuses the given continuity tail and chain maps; it does not assume continuity
on all closed levels or intersect arbitrary cofinal tails.

**`infra_84_layout_arrow` and `infra_84_layout_arrow_T` — bounded `U`-leg only.**
Equation (8) in [§8.2](AEC/Section8/text.md) compares bounded joint lists. For any one
`U`-list of length `< ν`, the prescribed-tuple clause of Corollary 6.7 produces a strong
arrow on **all** of `U_{H′}` fixing **all** of `A_{H′}` and matching that list in the
specified ambient. This is proved on both sides by `infra_84_arrow_over_of_bounded_tests`.
It does not give one arrow matching every `U`-list. Enumerating `U` requires `ν`
entries, and `Layout84Layout` supplies no term-hull generation by the two legs or
coherence of the stage maps away from them. This is a missing implication, not a
counterexample. The paper instead uses local candidate realizations and compact placement.

### Lemma 8.4 witness scope

`infra_84_joint_tests_single` proves placement and testing for one bounded reading.
Fix a layout and one bounded `U`-list. Along each reading arrow, take a level-`ν` hull
containing the host image and the candidate. Lemma 6.5 gives a lifting placement in the
hull, and the hull inclusion transports that lift back to the actual ambient. Both lifts
use the same chart, and the arrows work for every bounded strip test with that `U`-list.
A disagreement on such a test now gives a list of at most `bound84 P σ` parameters in
`U_{H′}` by one-object testing.

This is not yet a witness in `U` and `C`: for instance, a term using positions from both
segments need not evaluate in either image. Bounding its support does not turn its value
into an allowed parameter.

`infra_84_single` now also gives a **designated** witness when either leg of the
questioned test has length at most a preassigned `τ < ν`. Freeze that leg alongside
the candidate and run one-object testing on the other leg (over `C` at level `μ`,
or over the specified copy of `U` at level `ν`). The total witness size is at most
`τ + bound84 P (max σ τ) < ν`. The host bound `bound84 P σ` remains available for
every questioned test on the same layout tail. Taking `τ` from the questioned
list would not give the uniform bound of the paper.

**English scope.** [Lemma 8.4, §8.2](AEC/Section8/text.md#82-a-testing-bound-beside-an-old-small-pair)
requires a uniform bound without an extra rigidity hypothesis. For the single-model
scheme, `lemma84Conclusion_iff_thin_witness` proves that it suffices, and is
necessary, to bound the *smaller* leg of a separating designated test uniformly in
`ν, σ`; the total length must still be `< ν`. The old unrestricted proposition is
preserved verbatim as the Lean Prop `infra_84_thin_witness_unrestricted` (not a
board tip). It is unproved. The full English Lemmas 8.4 and 8.5 remain open/blocked
on their remaining Lean obligations.

There is a second way to make a designated witness small, even when **both
queried lists are long**. Suppose two strong maps `U → T′` agreeing on all of
`A` and on `G ⊆ U` must agree on each queried `U`-entry. Then the very same
`G` separates the candidates with some `C`-list of length at most
`bound84 P (max σ #G)` (`infra_84_witness_of_relative_rigidity`, `#G < ν`).
Indeed, test `(v,G)` over `C` at level `μ`: since `#A = ν < μ`, one ambient
isomorphism can match `(v,G)`, **the whole of `A`**, and the queried `C`-list.
Rigidity forces that map to match the original test, contradicting disagreement.
The whole base is an intermediate test, not part of the returned witness.

**What the done tip certifies.** `infra_84_thin_witness` is now a theorem:
on a single tail, suppose every bounded `U`-list has such a determining list
`G` of size at most `t(ν) < ν`. The list may vary by setup and query, but its
bound is chosen before both. Applying the pointwise argument above gives a
designated witness to every disagreement on that tail. In particular, elements
generated by **original-language functions** from `A ∪ G` have this rigidity.
`infra_84_thin_witness_of_relative_generators` proves the
unchanged conclusion on any tail with a uniform relative generator bound.
`infra_84_thin_witness_of_base_marks` applies on a tail where the marks lie in
`A`: primeness embeds `U → A` over `A`, so `A → U` is onto and `G` can be empty.
This includes **every empty prescription** on all eligible levels
(`infra_84_thin_witness_of_empty_marks`).

**What a counterexample would require.** For a fixed `P, Pr` it would have to
defeat *every* proposed tail. On each tail there would be some fixed `ν, σ`
such that, for every `τ < ν`, some setup and candidate pair disagrees but
agrees on all designated tests of total length `< ν` with either leg `≤ τ`.
For each such setup and each `G ⊆ U` of size `≤ τ`, `infra_84_nonrigid_of_no_witness`
then forces two strong maps `U → T′` that coincide on `A ∪ G` and differ on
a queried entry. This is a necessary condition, not a constructed AEC example.
All-domination isolates **types** over the mark; it does not assert pointwise
uniqueness of the images of their realizations. An EM label is preserved by
the presentation’s order maps, not by arbitrary strong maps fixing its
arguments. To discharge that unrestricted Prop by the paper's route, the
placed tester must return parameters in the two designated images, not merely
terms of the whole host. A different proof need not establish rigidity.

### Sections 6.15–7.13 package scope

`fid_67_general_package` certifies the twelve numbered results exported by
[`GeneralPackage.lean`](AEC/Section7/GeneralPackage.lean) and `general_levelClosure`.
It is a board aggregate of these declarations, not an additional Lean theorem or a
claim that the separately quantified tails have a common refinement.

* **Any working scheme, under the stated hypotheses:** 6.15 uses the natural
  presentation and admissible-strip hypotheses; 6.16 supplies approximate
  retractions; 6.17 proves tied descent across levels. For same-level hosts,
  7.2 isolates through restriction, 7.3 only requires an *untied* free marginal
  in the non-isolated alternative, and 7.6 descends a *pushed* isolating fragment.
* **Path A (`oneVertexShape`, `W = Cl.P.scheme`):** 7.5 gives primeness and
  product freeness with its stated level bounds and same-level targets. The
  matrix argument in 7.8, existence and primeness in 7.9, the tied chain
  inductions in 7.11–7.12, and the bounded-list conclusions in 7.13 are not
  proved for arbitrary schemes. The restriction is on the scheme, not on all
  levels: for example, 7.9 admits larger target ambients.

`General.LevelClosure W T5` gives an unbounded subclass of closed levels, not
an equality `W = Cl.P.scheme`. In particular one cannot apply the Path-A results
to Section 8's derived schemes by choosing this closure. The unrestricted
Sections 6–7 calculus for arbitrary working schemes is therefore still missing;
that is a documentation gap and a proof obligation on Lemmas 8.2–8.5 themselves,
not a separate board tip.

### Theorem 7.9 scope

`general_theorem_7_9` proves [Theorem 7.9](AEC/Section7/Theorem_7.9.md) only for
`oneVertexShape` and `W = Cl.P.scheme`, matching Proposition 7.8. The conclusion is an
all-dominated realization over `X + b`, not merely a tied-free lift. Both finite marks and
bounded marks satisfying general Definition 7.7 use the same tail `Cl.tail ⊆ T5`: its
7.8 recursion bounds already give the 6.15 closure needed for existence. The bounded
case retains the original continuity witness via `SatisfiesContinuityTied.toSingle`.
There is no input host-level restriction. Every all-dominated realization embeds over `X`
and the marked occurrences into any realizing ambient at an eligible `ν ≥ μ`.
The arbitrary-scheme isolation, retraction-pair and primeness arguments remain unported;
the Path A proof is not evidence that the paper's broader claim is false.

### Lemma 7.11 scope

`general_lemma_7_11` proves [Lemma 7.11](AEC/Section7/Lemma_7.11.md) for
`oneVertexShape` and `W = Cl.P.scheme`, as in Proposition 7.8 and Theorem 7.9.
It uses the original `General.TiedListWitnessingChain`: the stages, maps, marks,
coupling and tied freeness are unchanged when read as a Path A chain. The finite
tuple `x` has a host at level `μ`; the product hypothesis compares `x` with **each
finite injective selection** of marks over `A`. The conclusion is tied freeness
of `tp(x/M_δ)` from `A`, not freeness of the list itself.

The witness tail is `Cl.tail ⊆ T5`. At its eligible levels, `ℵ₀`, `P.g ℵ₀` and
`LS(K)` are below `μ`, so the wider test arity `ℵ₀ + (P.g ℵ₀ + LS(K))` is also
below `μ`. Thus `Cl.tail` supplies both recursion bounds for `infra_711_at_level`
without a further tail or a bound on the length of the chain. For arbitrary `W`,
the tied product argument at successors and tied continuity at limits remain unported.

### Lemma 7.12 scope

`general_lemma_7_12` proves [Lemma 7.12](AEC/Section7/Lemma_7.12.md) only for
`oneVertexShape` and `W = Cl.P.scheme`. Both clauses hold on `Cl.tail ⊆ T5`:
each member is a 7.8 closure point, hence 6.15-closed, and eligibility places
the wider 7.11 test bound below it. No intersection of unrelated tails is used.

* **Existence:** a well-ordered, product-independent list of finite tuples
  with `|δ| ≤ μ` has a tied witnessing chain with all-dominated increments.
  The chain carries its original coupling to the given list: the marks and the
  list agree in one extension of its ambient.
* **Uniqueness:** for two witnessed lists, agreement of successive marginal
  types gives one amalgam over `A` identifying their whole lists. Individual
  entries may be bounded rather than finite (the entry equivalences transfer
  the bound to the second list); each list's total length may equal `μ`.
  This does not assert uniqueness of the chains or require `|δ| ≤ μ` here.

The chain construction and the recursion comparing marks in common objects
remain unported for arbitrary working schemes.

### Theorem 7.13 scope

`general_theorem_7_13` proves [Theorem 7.13](AEC/Section7/Theorem_7.13.md)
only for `oneVertexShape` and `W = Cl.P.scheme`. A bounded, well-ordered,
product-independent list of finite tuples has total length **strictly below**
`μ`; no separate bound on the number of entries is imposed.

* Matching marginal types determine the whole type among product-independent
  lists. Along a permitted same-level extension a tied free lift has the
  required tied products on finite selections; its finite coordinate types
  determine it among same-level competitors.
* The supplied `Cl.tail ⊆ T5` works both for the theorem and for its
  Definition 7.7 conclusion. Its levels are 7.12 levels, so the Path A
  continuity proofs apply to the given chain at `ν = μ` and at `ν > μ`.
  This does not assume two arbitrary unbounded tails intersect unboundedly.
* The all-dominated realization and the original list embed in a common
  same-level ambient, agreeing on the base and every marked occurrence.

`LevelClosure` gives levels, not an identification of an arbitrary scheme
with `Cl.P.scheme`. The product, continuity and realization arguments for
arbitrary working schemes remain unproved; they are not part of the completed
scoped package.

### Proposition 10.7 base (Dec 7)

`proposition_10_7` and the forward chain (`infra_10_7_remaining`, `to_product`, `free`,
`free_later`, `free_later_long`, `known_product`, `same_type`) take `B` as an object of the pointed
scheme of Proposition 10.6 (`PointedCopies.IsLargeObject C lam B`: an object at an eligible level
`μ ≥ lam`, with its copy from `C`), per aec.tex 4074 "Let B be a pointed model at a sufficiently
closed level much larger than λ₀". `W` and `C` come from `proposition_10_6` in
`infra_10_7_assemble` only. The converse nodes (`from_product`, `from_pos`, `from_long`) dropped
an unused `hfwd` hypothesis and stay general.

### Section 9 CubeScheme marks (Dec 8)

`CubeScheme` now carries a `markData : DistinguishedData W` field — the scheme's *specified*
marks (aec.tex 3624: "schemes whose arrows are componentwise strong system embeddings,
preserving the specified distinguished data"). `CubeScheme.IsMarked.arrows` was the vacuous
`∃ D, Section8Arrows C.W D` ("some data that happens to work"); it is now
`Section8Arrows C.W C.markData` for that specified field. The `0`-cube sets
`markData := DistinguishedData.none` (no marks). The increment `C_{n+1} = (C_n)^b` must supply
its axis marks `(axis A).mark`, whose preservation is exactly `Increment.arrows` — realized when
`infra_9_3_succ` (still open) builds the successor cube. Not a repair of the English proof: the
paper already specifies the distinguished data; our definition now matches rather than existentially
hiding it. Only constructor of a `CubeScheme` is `zeroCube`; re-proved. Clean build, no status change.

### Proposition 10.7 "sufficiently closed level" (Dec 8) — NOT a repair of the English proof

aec.tex 4074: "Let B be a pointed model at a sufficiently closed level much larger than λ₀."
aec.tex 4090 (end of the converse): "Bounded testing makes their full types equal."
Prop 6.15 (aec.tex 2761): levels "closed under the bounds below with that cardinal included in
their fixed input data".

Reading: "sufficiently closed" = 6.15's closure. The converse's bounded-testing step holds only
at levels closed under the testing bounds (`TestingBoundAt` in General615.lean), so B's level must
lie in an unbounded set `T ⊆ W.eligible` of levels above λ₀ closed under W's testing function — not
merely be any eligible level ≥ a threshold. This is reading the paper's own closure hypothesis,
**not** repairing a gap. The current Lean `PointedCopies.IsLargeObject lam B` (eligible level ≥ lam)
is still too strong and must become the closure-tail form below.

**Verified recipe for the T-class restatement (all cited lemmas exist and are sorry-free unless
noted):**
1. Prop 10.6 must also expose `∃ T5 : Set Cardinal, EligibleSubclass W.eligible T5` (its
   "sufficiently closed levels µ" form an eligible subclass; lands in the open `infra_10_6_scheme`,
   no regression). Thread it through `infra_10_6_remaining`, `infra_10_6_assemble`,
   `proposition_10_6`, and the `proposition_10_6` destructure in `infra_10_7_assemble`.
2. In `infra_10_7_assemble` build the closed tail T:
   - `general_levelClosure W hW T5 hT5 : Nonempty (General.LevelClosure W T5)` → `Cl`.
   - `General.general_presentationData_F W hW : ∃ fs, Nonempty (NaturalPresentation W fs IsPadded)`
     → `fs, N`.
   - `General.general_lemma_6_5_testing hW Cl fs N : ∃ g, ∀ hμ, TestingBoundAt W fs Cl g (N.atLevel hμ)`
     → testing function `g`.
   - `General.general_tail_closed_under hT5 Cl g : ∃ T, Tail W.eligible T ∧ T ⊆ Cl.tail ∧
     ∀ μ ∈ T, ℵ₀ < μ ∧ ∀ σ, ℵ₀ ≤ σ → σ < μ → g σ < μ` → the unbounded closed `T`, `g`.
   (Section 10 can import Section 7: Section 7 does not import Section 10/11.)
3. Redefine `PointedCopies.IsLargeObject` to take `(T : Set Cardinal)` and require
   `∃ μ hμ X, μ ∈ T ∧ C.toPointed X = B`; thread `T`, `g`, `hTsub : ∀ μ ∈ T, μ ∈ W.eligible`,
   `hTg : ∀ μ ∈ T, ℵ₀ < μ ∧ (closed under g)` through the forward chain (remaining, to_product,
   free, free_later, free_later_long, known_product, same_type). `D.lam0 ≤ Model.card B.M` comes
   from `hTsub` + 10.6's `hlev`. `known_product` ignores T/g.
4. `proposition_10_7` existentially provides `W, C, T, g` with these facts.
5. Then pre-decompose `same_type` along aec.tex 4080–4090 (copies chosen in B by saturation;
   Theorem 7.13 chain in a λ₀-section; local character + Prop 6.12 base change; the known product's
   joint diagram; bounded testing closes it), using the carried `g`-closure of T.

### Proposition 10.7 T-class restatement DONE (Dec 8) — NOT a repair of the English proof

Implemented the reading above (approved by Lars). Changes:
- `PointedCopies.IsLargeObject C T lam B` now requires B's level `μ ∈ T` as well as `lam ≤ μ`
  (new lemma `card_mem_T`).
- Prop 10.6 (`infra_10_6_scheme` → `infra_10_6_remaining` → `infra_10_6_assemble` →
  `proposition_10_6`) also exposes `∃ T5, EligibleSubclass W.eligible T5`: its "sufficiently
  closed levels µ" (aec.tex 4066) contain an eligible subclass in the sense of Convention 5.3
  (aec.tex 2130: "The input eligible class S must contain a fixed definable unbounded subclass T
  closed under suprema of strictly increasing countable sequences"). Lands in the open
  `infra_10_6_scheme`; no regression.
- The forward chain (`remaining`, `to_product`, `free`, `free_later`, `free_later_long`,
  `same_type`) takes `hT5` and concludes `∃ lam, D.lam0 < lam ∧ ∃ T, Tail W.eligible T ∧ ∀ B, ...
  C.IsLargeObject T lam B → ...`. The class `T` is chosen existentially at each node (exactly as
  `lam` already was), so `same_type` builds it as the closure tail of
  `general_tail_closed_under` from `general_levelClosure`, `general_presentationData_F` and
  `general_lemma_6_5_testing`; it is not threaded as a parameter. `known_product` takes any `T`
  (it ignores it). `proposition_10_7` provides `W, C, lam, T` with `Tail W.eligible T`.

### STOP (Dec 8): `infra_10_7_same_type` (and `infra_10_6_pB` uniqueness) need λ₀ closed — proposal pending Lars

Before pre-decomposing `same_type` along aec.tex 4080–4090: the converse needs λ₀ itself to be
closed under the comparison and local-character bounds, which the Lean `MinimalData` does not
record (only `hls0 : ls K ≤ D.lam0`; `proposition_10_2` gives only `aleph0 ≤ D.lam0`).
- aec.tex 4078: "Fix a parameter test Z ⊆ B large enough to be used in the uniform comparison of
  the type of x over B, but with |Z| < λ₀. Choose a regular infinite θ < λ₀ with |Z| < θ. We may
  and do choose λ₀ closed enough that the comparisons and local-character bounds used here fit
  below it."
- aec.tex 3990/3992 (Prop 10.2): "There is a sufficiently closed single-model level λ₀ ...
  We may require at the outset strict closure under all the fixed bounds used below for finite
  tuples and their bounded tests."
- aec.tex 4070 (Prop 10.6 uniqueness, i.e. `infra_10_6_pB`): "A distinguishing test for singleton
  types may be chosen with a fixed bound below λ₀."
For an arbitrary `D` with small `lam0` the test set Z cannot sit in a λ₀-section with M₀ and the
θ copies, so `same_type` as stated is stronger than the paper. Proposal (not done): Prop 10.2
exposes "λ₀ is a sufficiently closed single-model level" (e.g. `ClosedLevel K P.E P.D P.g D.lam0`
and `D.lam0 ∈ infra_73_tailSet P σ` for the relevant σ, P = `singleModelData_of_categorical K`),
and 10.6/10.7 take it alongside `hls0`. This reads the paper's own choice of λ₀; it is not a
repair of the English proof. `same_type` and `infra_11_10_zero` stay out of `todo/` until then.

### λ₀ sufficiently closed — DONE (Dec 8, approved by Lars) — interpretation, NOT a repair

`LamClosedLevel K lam0` (ResultsSupport): `ℵ₀ < lam0 ∧ lam0 ∈ General.closureTail
(singleModelData_of_categorical K) Set.univ` — closure point of the fixed single-model bounds
(stable diagram, placed testing bound: `LamClosedLevel.closedLevel`), closed under the profile
recursion at every smaller test size (`infra_73_tailSet`, used by local character), and a limit
of levels (so a regular θ with |Z| < θ < λ₀ exists). `MinimalData.LamClosed D := LamClosedLevel K
D.lam0`. Quotes: aec.tex 3990 "There is a sufficiently closed single-model level λ₀"; 3992 "We
may require at the outset strict closure under all the fixed bounds used below for finite tuples
and their bounded tests"; 4078 "We may and do choose λ₀ closed enough that the comparisons and
local-character bounds used here fit below it"; 4070 "A distinguishing test for singleton types
may be chosen with a fixed bound below λ₀."
- `infra_10_2_base` (still proved) picks such a λ₀ (`exists_lamClosedLevel`, from
  `general_closedTail_under`); `infra_10_2_type` takes it; `proposition_10_2` now gives
  `∃ D, aleph0 ≤ D.lam0 ∧ D.LamClosed`.
- `infra_10_6_pB`, the 10.6 chain and the whole 10.7 chain take `hD0 : D.LamClosed`.

### `infra_10_7_same_type` pre-decomposed along aec.tex 4078–4090 (Dec 8)

`same_type` is now assembled (no own sorry) from seven stubs, vocabulary in
`infra_10_7_st_defs.lean` (`JointAgree`: D^K(u,Z) = D^K(v,Z) at every test size ρ < μ;
`IsProductOverModel`: successive free realizations over a λ₀-model with λ₀-sized witnesses;
`HasProductWithOverM0`: "x has product with Z over M₀" = in a strong extension, x is such a
product over a λ₀-model containing M₀ and Z):
- `st_tail` (4074): T = closure tail of the single-model data inside 10.6's eligible subclass;
  each μ ∈ T a `ClosedLevel` above λ₀.
- `st_testing` (4090 "Bounded testing makes their full types equal"): tests of size g(ℵ₀)+LS(K).
  Caveat for whoever fills it: the extensions N, N₀ have arbitrary size, and the paper assumes
  no amalgamation beyond closed levels (aec.tex 457); the fill must go through Cor 6.7 /
  `infra_78_tuple_amalgam_large_categorical`-style arguments. If it turns out to need AP for
  large models, the statement (and `IsProductOverBase`) must be cut to level-μ hulls.
- `st_copies` (4080, saturation), `st_chain` (4082, Theorem 7.13 chain in a λ₀-section),
  `st_local` (4084, local character + Prop 6.12 base change), `st_known` (4088, the known
  product restricted to M₀ ∪ Z), `st_uniq` (4084 "D^K(x_j, Z) is determined by p₀ and tp(Z/M₀)").
- Glue: θ = (g(ℵ₀)+LS(K))⁺ is regular, > |Z|, and < λ₀ because λ₀ is a limit closure point
  (`MinimalData.LamClosed`; aec.tex 4078 "Choose a regular infinite θ < λ₀ with |Z| < θ").

### Definition 11.8: jointly fresh lists are distinct occurrences (Dec 8) — interpretation, NOT a repair

`JointlyFreshIndexed` now also requires `i ↦ ⟨label i, val i⟩` to be injective. aec.tex 4458:
"A list of coordinates in an extension Y of X, with individual active labels, is jointly fresh
over X if it is a sublist of the complementary pieces for some such extension of the pieces of
X. ... Coordinates are regarded as occurrences in their designated vertex sorts." A sublist of
the complementary pieces has no repeated occurrences. Without it Claim 11.10 (`FreshUniqueness`)
was false: `b⁰ = (a, a)` and a distinct `b¹ = (c, d)` from a complement of size ≥ 2 would both be
fresh, and no pair of injective arrows identifies them. Proved users fixed: `infra_11_12_finite_chain`
(the sequence comes from an embedding ℕ ↪ C_s), two audit witnesses (singleton / empty index).

### Claim 11.10 restated for the zero-axis base change (Dec 8) — interpretation, NOT a repair

Three statement changes, so that the zero-axis case is what aec.tex 4486 says it is ("At zero
axes this is the base-change calculation of Proposition 10.7. Types in the pointed scheme over a
whole pointed base are the underlying K-types: an amalgam or type identification over that base
already fixes the point."):
1. **Types use the paper's arrows.** `SamePointedGeometricType` / `DiagramsDiffer` now amalgamate
   by `PointedSystemMap` (new, PointedSystem.lean): "An arrow X → Y is a commuting family of
   pointed strong embeddings for which a witnessing partition for X extends to a witnessing
   partition for Y" (aec.tex 4338), with `GeometricSystem.IsWitnessingPartition`; aec.tex 4332:
   "The basis partition witnesses the definition; it is not named in the system structure." The
   old form used `GeometricArrow`, which carries the *named* pieces into the *named* pieces of
   the amalgam; that made a type identification demand a free amalgam of two whole bases, which
   the zero-axis argument (an ordinary K-amalgam) does not give. `GeometricArrow` itself is
   unchanged (it is the arrow once pieces are chosen, Theorem 11.9(2) "Choose pieces of X, extend
   them to pieces of Y and Z").
2. **Levels.** "at all sufficiently closed uniform levels µ" (aec.tex 4466): `claim_11_10` and its
   chain now give `∃ T, (∀ κ, ∃ μ ≥ κ, μ ∈ T ∧ μ.IsStrongLimit) ∧ ∀ μ ∈ T, ...` instead of all
   strong limits above a threshold; at zero axes `T` comes from Proposition 10.7. For that,
   10.7's class is now `StrongTail W.eligible T` (Tail + strong limits cofinal): `st_tail` closes
   the closure tail also under `σ ↦ 2^σ` (`general_closedTail_under`), aec.tex 4074 "a
   sufficiently closed level". Threaded through the 10.7 chain with no proof changes.
3. **Standing hypotheses.** The 11.10 chain takes `hD0 : D.LamClosed` and `hls0 : ls K ≤ D.lam0`:
   D is the minimal data of Proposition 10.2 (aec.tex 3990 "There is a sufficiently closed
   single-model level λ₀"), which 10.7 requires.
Pre-decomposed: `infra_11_10_zero` (assembled, no own sorry) = `infra_11_10_zero_ktype` (K-amalgam
of the roots over X_∅ identifying the tuples, from 10.7 at its levels) + `infra_11_10_zero_lift`
(that amalgam is a pointed zero-axis type identification: copy, Δ, basis of the point set, both
maps extend bases).

### `infra_11_10_zero_lift` DONE (Dec 8); `MinimalData.Delta_strong` — interpretation, NOT a repair

`MinimalData` gains `Delta_strong`: strong embeddings retain Δ. aec.tex 4140: "The enumeration of
its distinguished M₀ retains the fixed stabilized diagram ∆ under the strong colimit
embeddings"; 4064 "Fix the stabilized diagram ∆ of this entire enumeration" (a diagram of the
enumeration, so an invariant of its type, preserved by strong embeddings). Without it Δ was an
arbitrary predicate and a K-amalgam of pointed models need not be pointed, contradicting 4486
"an amalgam or type identification over that base already fixes the point". Supplied by
`infra_10_2_delta` (still proved) and the audit witnesses (Δ = True).
`infra_11_10_zero_lift` proved: the amalgam N with copy `h₀ ∘ copy`, and a basis of `P(N)`
extending each image of named pieces (`exists_point_basis`, new PointBasis.lean: Zorn + finite
character + `infra_10_5_indep_subset`; images independent by `infra_10_7_image`), is a pointed
zero-axis system and both maps are `PointedSystemMap`s. The lift takes `hls0` and `λ₀ ≤ ‖Y_t‖`
(from the uniform level μ > λ₀, which `zero_ktype` now also states for its class T).

### `infra_11_10_zero_ktype` — what remains (Dec 8, notes for the next fill)

Paper: aec.tex 4486 "At zero axes this is the base-change calculation of Proposition 10.7 ...
All objects at the level have full P-rank by Corollary 10.10." The fill needs, in order:
1. **Root size = μ.** aec.tex 4316: "All model sizes exceed the threshold of Corollary 10.10.
   ... At an eligible uniform level µ, all vertices have size µ." This is a *consequence* of
   Cor 10.10's rank clause ("|P(M)| = rk(P(M)) = ‖M‖"), not part of Definition 11.1. Lean's
   `corollary_10_10` gives only `#P(M) = ‖M‖` (and carries an extra `DiagramRestricts`
   hypothesis), and `UniformAt` does not bound vertex sizes. Tried adding "every vertex has size
   μ" to `UniformAt`: it breaks the proved `infra_14_3_base` (pieces of size γ, vertex sizes not
   given), so it was reverted. The right fix is Cor 10.10's rank clause plus the Section 11
   standing hypothesis "All model sizes exceed the threshold of Corollary 10.10".
2. **Freshness ⇒ independence over the base.** Zero-axis fresh `b` lies in `H_Y \ f(H_X)`, so
   for every finite independent `F ⊆ P(X_∅)`, `F.map f ++ b` is independent (exchange in the
   pregeometry of Theorem 10.5; `infra_10_5_exch_finite`, `infra_10_5_indep_subset`).
3. **Transport to a 10.7 object.** `PointedCopies.IsLargeObject` asks `B = C.toPointed X`
   literally; use Prop 10.6's clause "every pointed model of size μ is copy-isomorphic to an
   object" and transport along the isomorphism.
4. **Product types are unique.** 10.7 (forward) makes both tuples `IsProductOverBase`; the
   K-amalgam identifying two products over the same base is the same core fact as
   `infra_10_7_st_uniq` / `infra_10_6_pB` uniqueness (successive applications of 10.6's unique
   nonalgebraic extension). Fill those first.

### 10.7 converse: joint diagrams compared below λ₀; 10.2 types identified by strong amalgams (Dec 8) — interpretation, NOT a repair

1. **Comparison size.** `JointAgree` in the 10.7 converse chain (`st_copies`, `st_uniq`,
   `st_testing`, `same_type`) is now taken at every test size ρ < λ₀ instead of every ρ < μ.
   aec.tex 4078 "We may and do choose λ₀ closed enough that the comparisons and local-character
   bounds used here fit below it"; 4090 "the two candidate types over B agree on every test of the
   uniform comparison size"; the uniform comparison size g(ℵ₀)+LS(K) is < λ₀ (`hsz` in
   `same_type`). The ρ < μ form asked `st_uniq` for joint diagrams at sizes far above λ₀, where
   the paper's argument (types over M₀ computed in λ₀-sections, 4098 "Their finite sublists have
   product type over M₀") gives nothing, and it made `st_testing`'s hypothesis stronger than the
   paper's. With ρ < λ₀, t(ρ) < λ₀ (λ₀ is a closed level), so all comparisons go through
   λ₀-sections.
2. **`MinimalData.unique_ext` maps are strong.** aec.tex 2655 (Galois type, from Thm 6.6):
   "tp(v/A; B), defined by identification in an amalgam over A"; amalgams in an AEC are strong
   embeddings. The field (and `infra_10_2_type`, open) only gave plain embeddings, which say
   nothing about diagrams. The audit witnesses have `Strong := True`.

### `infra_10_7_st_uniq` DONE; `infra_10_6_pB` pre-decomposed (Dec 8)

- `st_uniq` (aec.tex 4084) is proved from `st_uniq_section` (4054 sections), amalgamation over a
  λ₀-section `C ⊆ B` at the closed level λ₀ (Thm 4.11(1)), `st_uniq_fresh` (4076) and
  `st_uniq_amalg` (Prop 10.2 uniqueness by induction along the list). All four sorry-free.
- `infra_10_6_pB` (aec.tex 4066–4070) is now assembled from `pB_exist` (open: "Existence of p^B is
  mixed free extension of p₀, and Lemma 10.1 gives nonalgebraicity"), `pB_lift` (open: "Uniqueness
  and transitivity of free extension prove the assertion for pointed arrows"), `pB_restrict`
  (proved: restriction to a λ₀-section A ⊆ B containing M₀ and Z, Prop 10.2 identifies the two
  singletons, so their diagrams on Z agree) and `pB_testing` (open: "The bounded testing theorem
  gives equality over B", tests of size g(ℵ₀)+LS(K) < λ₀). `pB_testing` and
  `infra_10_7_st_testing` are the same core (bounded testing over a pointed base); fill them
  together. `hls0` for `pB_restrict` comes from λ₀ being a closed level (`ls_lt`), so
  `infra_10_6_pB`'s statement is unchanged.

### `infra_14_2_plus` re-proved with basis partitions; provisional on `infra_10_5_omit_union` (Dec 8)

- Picked from `todo/` as the easiest hole whose cited results are all proved (Lemma 11.4).
- Fidelity fix (interpretation, matching the paper's statement): Lemma 14.2 (aec.tex 5278) chooses
  "witnessing global basis partitions (H_s⁻) and (H_s⁺)". The first proof (8d5f71c) met only the
  old Lean statement (card + span), using all pieces of `Y` as a spanning, non-independent top.
  Now `PX.IsBasisPartition HX` / `PY.IsBasisPartition HY` (`AEC/Section14/BasisPartition.lean`:
  pieces disjoint in the top, union finitely independent in the sense of Def 10.3) is a
  hypothesis of `infra_14_2_plus` and a conclusion of `infra_14_2_minus`, `infra_14_2_plus`,
  `infra_14_2_partitions`, `infra_14_2_remaining`, `infra_14_2_assemble` and `lemma_14_2`
  (7423788). `hls0 : ls K ≤ D.lam0` was added with it (λ₀ is a closed level, aec.tex 3992/4078;
  Theorem 10.5 needs it, and Sections 10 and 11 already carry it).
- Proof (paper's route). Theorem 10.5 is packaged as a finitary Mathlib matroid
  (`AEC/Section10/PointMatroid.lean`: `pointMatroid`, with `infra_pm_indep_insert`,
  `infra_pm_augment` (Steinitz exchange `pm_steinitz`), `infra_pm_closure`, `infra_pm_indep_map`,
  `infra_pm_closure_map`). Proper faces: `HY s = h_s[HX s]`, independent and spanning the lower
  pieces at every proper face ("Thus h_s[H_s⁻] is a relative basis at s"). Lemma 11.4's
  assembly is `infra_pm_cube_assemble` (induction on faces, contraction by the lower pieces). Top
  ("Complete them by a relative basis at its top"): a basis `I` of `A ∪ T` containing the lower
  union `A`, where `T` = all pieces of `Y`; `HY top = I \ A`. Card: `≤ |T| = κ_top` (uses hγ);
  `≥` because `A ∪ H⁺_top` is independent (`infra_pm_skew`) and bases of `(M ／ A)` restricted to
  `(A ∪ T) \ A` have one cardinality ("relative rank is invariant").
- `#print axioms infra_14_2_plus`: only sorryAx, inherited solely from `infra_10_5_omit_union`
  (open, via `infra_10_5_pregeom_idem` / `infra_10_5_exch_finite` in Theorem 10.5). So
  `infra_14_2_plus`, `infra_pm_augment` and `infra_pm_closure` are provisional, and done once
  `omit_union` is.
- `hγ : ℵ₀ ≤ γ` (interpretation, from the first proof) is still needed: Section 14 fixes γ "from
  Theorem 13.5 ... In particular γ > λ₀", as `theorem_14_3` has.
- Note: `lemma_11_4`'s Lean statement is weaker than aec.tex 4356 ("For each active s, choose any
  basis B_s of P(X_s) over D_s(X). Then the B_s form a witnessing partition for X");
  `infra_pm_cube_assemble` has that content in matroid form.

### `infra_10_7_st_testing`: level-µ case proved; what remains (Dec 8)

- `infra_10_7_st_testing_level` (proved): if both hosts have the base's size µ, agreement of the
  joint diagrams below λ₀ with every test of size g(ℵ₀)+LS(K) gives an amalgam over B identifying
  the lists. Diagram equality is lifted to every test size below µ by `StableDiagram.same_relevel`
  (Prop 4.2), then Theorem 4.11(2) `ClosedLevel.exists_tuple_amalgam`. So the "below λ₀" reading
  of the comparisons loses nothing.
- Remaining gap in `st_testing` (and `pB_testing`): the hosts `N`, `N₀` have arbitrary size and the
  conclusion asks for strong maps of the whole hosts into one model. The paper has no amalgamation
  above closed levels (aec.tex 457). Cutting to µ-sections gives an amalgam of the sections only.
  The consumer `infra_10_7_free_later_long` needs a strong extension of the given host `N`
  (witness model for `xs_i` over `B ∪ xs_{<i}`). Next step: either restate `same_type`/`st_testing`
  for µ-sized hosts and re-derive `free_later_long` from a µ-section of `N` (the witness model is
  then strong in an extension of the section; check whether `free_later`/`from_long` only need the
  witness inside an extension of some strong submodel of `N` containing `B` and `xs`), or find the
  paper's route (Cor 6.7 "Types of tuples ... obtained in a larger object are actual ν-types").

### Theorem 7.9 for an arbitrary working scheme (`general_theorem_7_9_scheme`, Dec 8)

- Triage of the "too narrow" cited results. `general_theorem_7_9`, `general_proposition_7_5`
  and `general_theorem_7_13` are Path A only (`oneVertexShape`, `W = Cl.P.scheme`), while the
  paper states Section 7 for every working scheme (aec.tex 2802: "Throughout this section, C is a
  working scheme in the sense of Definition 5.2"). `infra_82_finite_realization` (7.9) and
  `infra_11_11_dominated` (7.13) need the general versions. `infra_10_1_moved_realization` does
  not need a general Theorem 6.10: it takes the free lift as a hypothesis (`IsFreeLift`, already
  defined for every scheme) and uses only its evaluation rule.
- New node `general_theorem_7_9_scheme` (AEC/Section7/GeneralTheorem79Scheme.lean): aec.tex 3217
  for every shape and working scheme. Interpretation, not a repair: "at sufficiently closed
  eligible levels" is an eligible subclass `T` of the Convention 5.3 class `T5` (aec.tex 2132:
  "The intersection with the bound-closure class is still closed under strictly increasing
  countable suprema"), so the steps' level classes intersect (`EligibleSubclass.inter`).
- Pre-decomposed along the proof (aec.tex 3008–3026): `infra_79s_lift_isolate` (lift to λ and
  Prop 7.8 with θ = ν), `infra_79s_retraction_pair` (Cor 6.16 and closure (6)),
  `infra_79s_descent` (Lemma 6.17 and downward transfer), `infra_79s_identify` (A' ≃ X),
  `infra_79s_rename` (transport), and `general_proposition_7_5_scheme_embed` (Prop 7.5 (1), the
  embedding clause). The assembly `general_theorem_7_9_scheme_exists` and the theorem are proved
  from these.
- `infra_82_finite_realization` proved from the finite clause of `general_theorem_7_9_scheme`
  (aec.tex 3529 "Existence is Theorem 7.9 applied to the finite prescription"). Interpretation, not
  a repair: `[CategoricalUnbounded K]` added to it and to `infra_82_exists_eligible` /
  `infra_82_exists_general`; it is the paper's standing hypothesis (aec.tex 489: "it suffices to
  fix one AEC K categorical in unboundedly many cardinals") and `lemma_8_2` already carries it.
  Its todo/ extract is deleted; the open work is now the six `infra_79s_*` / 7.5(1) stubs.
- `infra_79s_descent` proved from Lemma 6.17 and a new stub `infra_79s_mixed_76` (mixed-level
  Lemma 7.6 for an arbitrary scheme, aec.tex 3177). To use Lemma 6.17 on an eligible subclass, its
  body is factored out as `general_lemma_6_17_at` (levels in `testingClosed C Order.succ`, which is
  countably sup-closed by `testingClosed_countablySupClosed`); `general_lemma_6_17` is unchanged.

### Large hosts resolved: types over B at B's level; 10.6's scheme characterized (Dec 8) — interpretation, NOT a repair

Paper: Section 10 opens "Throughout this Section, a level is eligible for the single-model working
scheme" (aec.tex 3984); Prop 10.6 (4066) "models with a distinguished strong copy of M₀ ... form a
categorical working scheme. Arrows preserve the indicated copy pointwise. For a pointed model B at
such a level, p₀ has a unique nonalgebraic extension p^B over B"; the scheme calculus convention
(aec.tex 2802) "All objects and extensions in a displayed type are at one eligible level, unless a
change of level is stated ... A type over an object at a smaller eligible level is computed in a
section of that level"; Theorem 6.6 (2643) "At sufficiently closed levels, C has amalgamation";
aec.tex 457 "No amalgamation ... hypothesis is assumed". Neither 4070 ("The bounded testing
theorem gives equality over B") nor 4090 ("Bounded testing makes their full types equal") changes
level, so the two compared types over B live in extensions at B's level, where Theorem 4.11(2) /
6.6 apply. The Lean asked for strong maps of hosts of any size into one model — amalgamation above
closed levels, which the paper never has. Changes:
1. `PointedCopies.IsPointedScheme` (ResultsSupport): W's levels are Theorem 4.11 closed levels; at
   one level the permitted arrows are exactly the strong maps preserving the indicated copy; every
   pointed model of size µ is copy-isomorphic to an object at µ. `infra_10_6_scheme` (open) now
   gives `∃ C, C.IsPointedScheme` (was `Nonempty (PointedCopies D W)`), and the pB family takes it:
   pB's claims are about the 10.6 scheme, not an arbitrary working scheme with copies (for an
   arbitrary W, K-diagram agreement says nothing about W's permitted arrows, so `pB_testing` was
   unprovable).
2. 10.6 existence of p^B is realized at B's level (`q.ν = μ`), uniqueness compares realizations at
   B's level (`q₁.ν = μ → q₂.ν = μ`). Lifting along (mixed) arrows is unchanged — there the paper
   states the change of level ("including the permitted mixed arrows").
3. `infra_10_7_known_product` gives `Model.card N₀ = Model.card B.M`.
4. (next commit) the 10.7 forward chain takes the extension N at B's level.
4. DONE: the 10.7 forward chain (`same_type`, `free_later_long`, `free_later`, `free`, `to_product`,
   `remaining`, `infra_10_7_assemble`, `proposition_10_7`) takes `Model.card N = Model.card B.M`
   (the extension is at B's level, per 2802 above); `same_type` takes the known product's host at
   B's level (`known_product` provides it). `same_type` now calls `infra_10_7_st_testing_level`
   directly, and the large-host stub `infra_10_7_st_testing` is deleted (obsolete). The converse
   nodes (`from_*`) stay for extensions of any size.

### `infra_10_6_pB_testing` DONE (Dec 8)

aec.tex 4070 "The bounded testing theorem gives equality over B": with both realizations at B's
level, `infra_10_7_st_testing_level` (Theorem 4.11(2)) amalgamates the host vertices over B in a
model N' of size µ identifying the two points. N' with the copy carried through is a pointed model
(Δ kept by `Delta_strong`), so by `IsPointedScheme` it is copy-isomorphic to an object X at µ; the
two maps into X preserve the indicated copy, hence are arrows of the pointed scheme ("Arrows
preserve the indicated copy pointwise", 4066). That is `SameGaloisType`.

### Theorem 7.13 for an arbitrary working scheme (Dec 8)
- `general_theorem_7_13` is Path-A only (`oneVertexShape`, `W = Cl.P.scheme`), but
  `infra_11_11_dominated` needs it on the Section 11 scheme. Paper: "Theorem 7.13. Let b = (b_i)_{i < δ}
  be a bounded product-independent list of finite tuples over X at a sufficiently closed eligible
  level." (aec.tex 3270), and Section 7 is for any working scheme (aec.tex 2802).
- New: `general_theorem_7_13_scheme` (AEC/Section7/GeneralTheorem713Scheme.lean), same four clauses
  as the Path-A version, "sufficiently closed" read as an eligible subclass of `T5` (as for 7.9).
  Stubs `infra_713s_unique` (1a), `infra_713s_lift` (1b), `infra_713s_continuity` (2). Clause (3) is
  proved from `general_theorem_7_9_scheme` (aec.tex 3079: "We may now apply the general forms of
  Proposition 7.8 and Theorem 7.9 … Primeness gives the assertion about the actual ambient"), with the
  actual ambient the host of the list.
- OPEN (interpretation needed downstream): `infra_11_11_dominated` asserts `BoundedFreshHull` on the
  arbitrary tail `T` handed over by `infra_11_11_free_lift`, while 7.13 holds only at sufficiently
  closed levels. `infra_11_11_remaining` only needs `∃ T`, so the repair is to let the dominated step
  shrink the tail (intersect with the 7.13 subclass; `FreeLiftFresh`/`FiniteFreshProduct` are
  `∀ μ ∈ T` statements and pass to subtails). Not yet done.

### Corollary 10.10 without the extra `DiagramRestricts` hypothesis (Dec 8) — fidelity fix, NOT a repair

`corollary_10_10` carried `hΔ : DiagramRestricts D`, a hypothesis the paper does not state. Its
proof uses it at aec.tex 4157 "The point diagram restricts correctly to them": Δ is "the stabilized
diagram of this entire enumeration" (4064), and stabilized diagrams have "restriction
compatibility, and preservation under strong maps" (2190, Prop 4.2). So it is a property of the
fixed Δ, like `Delta_strong`: new `MinimalData.Delta_reflect` (Δ reflects along strong maps),
supplied by `infra_10_2_delta` (still proved) and the audit witnesses (Δ = True);
`MinimalData.diagramRestricts` derives `DiagramRestricts D`. `corollary_10_10` and
`infra_10_10_assemble` drop `hΔ`. This unblocks the uses of Cor 10.10 in Sections 11 and 14
(`infra_11_10_zero_ktype`, `infra_14_4_zero`), whose statements have no such hypothesis.

### Corollary 10.10 rank clause added (Dec 8) — statement now matches the paper

aec.tex 4146: "Moreover, for every pointed model M with ‖M‖ > λ, |P (M)| = rk(P (M)) = ‖M‖." The
Lean had only |P(M)| = ‖M‖. New stub `infra_10_10_rank` (4164–4168 "If H is a basis of P (M), the
closure bound gives κ = |P (M)| = |cl_M(H)| ≤ |H| + λ₀. Since κ > λ ≥ λ₀, it follows that |H| = κ"):
every basis (finitely independent `Q` with `P(M) = PointClosureOf (pointIndep) Q`) has size ‖M‖.
`corollary_10_10` / `infra_10_10_assemble` gain the clause (no users outside Section 10 yet; it is
what `infra_11_10_zero_ktype` step 1 and `infra_14_4_zero` need).

### Claim 11.11 restated: tied notions, bounded clause at 7.13's levels (Dec 8) — interpretation, NOT a repair
- Paper: "Theorem 7.13. Let b = (b_i)_{i < δ} be a bounded product-independent list of finite tuples
  over X at a sufficiently closed eligible level." (aec.tex 3270); Claim 11.11 proof (4520): "Realize a
  finite product successively by free lifts along a chain of extensions ... A bounded jointly fresh list
  is consequently product-independent in the sense of Theorem 7.13."
- `infra_11_11_dominated` asserted the bounded clause on the arbitrary tail of the free-lift step. Now it
  returns a subtail `T' ⊆ T` (Theorem 7.13's eligible subclass ∩ the fresh-singleton levels); the
  free-lift and product clauses pass to `T'` (`FreeLiftFresh.mono`, `FiniteFreshProduct.mono`).
  `infra_11_11_free_lift` (open) now also says its tail is an eligible subclass (Theorem 6.10's
  "sufficiently closed" levels), so the intersection is still unbounded.
- `FreeLiftFresh` / `FiniteFreshProduct` used the untied `IsFreeLift` / `IsFiniteProduct`, which are
  degenerate (`AEC/Audit/FreeFromVacuous.lean`). They now use the repo's tied Theorem 6.10 / Prop 6.12
  (`General.IsTiedFree`, `General.IsFiniteProductTied`); the finite clause is stated on the singleton
  types of `freshList` ("Finite jointly fresh tuples have the product of their singleton types", 4506).
  `[CategoricalUnbounded K]` added to claim_11_11 / assemble / remaining / dominated (aec.tex 489,
  needed by Theorem 7.13).
- Decomposition: `infra_11_11_fresh_pi` (the list is `General.ProductIndependentTied`),
  `infra_11_11_fresh_one` (fresh singleton type unique per label, aec.tex 4504 "the unique fresh
  singleton type given by the claim"), `infra_74_alldom_reindex` (Def 7.4 under reindexing).
  `infra_11_11_dominated` is proved from these and `general_theorem_7_13_scheme` (1a) and (3).
- OPEN fidelity question (not changed here): Claim 11.11 is stated for an arbitrary `WorkingScheme`
  with arbitrary `SchemeFace` bijections, while the paper's claim sits inside Theorem 11.9's proof
  for the Section 11 scheme (pointed systems, Claim 11.10). `infra_11_11_fresh_one` (uniqueness of
  the fresh singleton type) may be unprovable at that generality; it is the paper's use of Claim
  11.10 (11.10's nodes belong to the other agent).
- `infra_10_10_rank` DONE: a basis consists of points; P(M) ⊆ cl_M(Q) so ‖M‖ = |P(M)| ≤ |Q| + λ₀
  (`infra_10_5_card`, Theorem 10.5(3)); |Q| ≤ |P(M)|; and ‖M‖ > λ > λ₀ forces |Q| = ‖M‖.

### `infra_79s_lift_isolate` pre-decomposed; general Proposition 7.8 stated (Dec 8)
- aec.tex 3008–3011: "Choose a much larger eligible λ > ν and lift the type to a level-λ base by a
  presentation arrow. Apply Proposition 7.8 at level λ with θ = ν. We obtain a pair A ≤ U of level λ
  such that every tuple of length at most ν in U, jointly with b, has isolation relative to b over A."
- New: `general_proposition_7_8_scheme` (Prop 7.8 for every working scheme, same two clauses as
  `proposition_7_8`, "sufficiently closed" = eligible subclass of T5), `infra_79s_lift` (the lift,
  mixed tied free, keeping Def 7.7: "at every sufficiently closed eligible level to which p is freely
  lifted"), `infra_79s_transport` (7.8's realization has the lifted type, so the same restriction and
  tied freeness over X). `infra_79s_lift_isolate` is proved from these.
- Port scope (for the next rounds): the single-model 7.8 proof (Bookkeeping, Matrix*, ChainEngine,
  RecursionOutputs, IsolatedStage, ThetaShrink, IsolationTransfer, Prop78General, MixedDescent ...)
  is ~15k lines over `P : SingleModelData K`. The P-specific inputs are the block presentation
  `A ≅ E(σ⁺ ×ₗ μ)` (`infra_73_block_restriction`), the single-model approximation sequences
  (`infra_78_sequence_mixed`), mixed tied free lift existence (`infra_78_tied_free_lift_mixed`),
  `infra_73_differing_test` and the Fodor/ρ⁺ matrix. General counterparts exist for Prop 7.3, 6.15,
  6.16, 6.17 and 7.2 (`GeneralPackage.lean`) and for same-level isolation transfer
  (`GeneralIsolation.lean`); the mixed-level and matrix layers do not yet.

### Lemma 10.4 converse / `infra_10_5_omit_union`: `ProductAxioms.tower` and `LS(K) ≤ λ₀` (Dec 8) — interpretation (definition fix), NOT a repair

- **Under-strong definition found.** `MinimalData.ProductAxioms` only constrained products from
  one side (`step`: a point outside a model is free over it). "Duplicate-free lists of
  realizations of `p₀`" satisfies every clause (nodup, perm, sublist, map_strong, step) in any
  AEC. In ℚ-vector spaces (generic type over `M₀`) that makes `[a, b]` independent although
  `{a, b}` forces `a + b`, so `infra_10_5_omit_union` and Lemma 10.4's converse were unprovable.
- **Fix: new clause `ProductAxioms.tower`** is the defining construction of a product, Proposition
  6.12 (aec.tex 2733): "For bounded types p(x), q(y) over A, realize p in an extension B ≥ A and
  then realize q^B in a further extension. The joint type of (x, y) over A, denoted p ⊗ q, is
  independent of all choices". With `q = p₀`, `q^B` is the unique nonalgebraic extension (Prop.
  10.2, "This extension is its free lift"). Copies of one type are identified in an amalgam
  (Definition 10.3, 4014: "an identification of two copies of that type is witnessed in an
  amalgam"). So a product `xs ++ [x]` in a size-`λ₀` section `N` has a strong extension `W` of
  `N` (size `λ₀`) with a model `M₀ ≤_K B ≤_K W` of size `λ₀` holding `xs` but not `x`. The
  audit witness `setsProduct` satisfies it (`AEC/Audit/ProductAxiomsAudit.lean`).
- **`LS(K) ≤ λ₀` (`hls0`) added** to `infra_10_5_omit_union`, `infra_10_4_indep_to_omit`,
  `infra_10_4_remaining`, `infra_10_4_assemble`, `lemma_10_4`, `infra_10_5_forced_retained`,
  `infra_10_5_maximal_extend`, `infra_10_5_pregeom_idem`, `infra_10_5_forces` (Theorem 10.5
  and the matroid layer already carry it). Prop. 10.2: "a sufficiently closed single-model level
  λ₀"; Def. 10.3 (4012): "Two sections lie in a third section of size λ₀, by the
  Löwenheim–Skolem axiom and coherence". Refuting `Forces` needs one section holding `S`, `G`
  and `x` together.
- **Route (paper's, 4022–4024 and 4040).** `infra_10_4_section` puts `S ∪ G ∪ {x}` and `M₀` in one
  section `N`. `infra_10_4_pair_product`: there `S, x` is a product (Def 10.3: "Products are
  permutation invariant, so independence is a property of the underlying finite set").
  `tower` then gives "a coupling witnessing that S does not force x" (4024). Its model contains
  `G` because `S` forces `G` ("It contains F by the preceding observation and omits x", 4040).
  The paper reaches the avoiding model through Theorem 7.9 and Proposition 7.5. Here it is the
  construction of `tp(S/M₀) ⊗ p₀` itself, and 7.9 is used only to make it all-dominated, which
  the proof doesn't need.

### Claim 11.11 restated for the scheme G_L of Theorem 11.9's proof (Dec 8) — interpretation, NOT a repair
- Paper: Theorem 11.9's proof, aec.tex 4482 "Refine the levels using Proposition 11.7. All the
  one-dimensional calculus and dominated-hull results are then available for G_L. The rest of the
  proof is given in four claims."; 4504 "For each active s, let p_{s^X} denote the unique fresh
  singleton type given by the claim"; Prop 11.7 (4426) "with its actual system isomorphisms and its
  arrows from Definition 11.1".
- Claim 11.11 was stated for an arbitrary working scheme and arbitrary `SchemeFace` bijections, where
  uniqueness of fresh singleton types has no source. New `GLSchemeData W D n L` (Claim1111.lean): the
  scheme's own faces (`GLFace`, uniform at the level), permitted arrows ↔ pointed geometric arrows
  with agreeing faces (the `proposition_11_7` fields), and Claim 11.10 (`FreshUniqueness`) at its
  levels — the refined levels on which 11.9's claims are proved in order. `FreeLiftFresh`,
  `FiniteFreshProduct`, `BoundedFreshHull` now read X, Y, hosts through these faces, and the
  geometric arrows are pointed (Def 11.1 arrows).
- `infra_11_11_fresh_one` now holds at every level of G_L (no tail), proved from Claim 11.10 for the
  one-coordinate tuple and the new stub `infra_11_11_type_bridge` (4486: pointed type
  identifications are G_L Galois types). `infra_11_11_dominated` uses only Theorem 7.13's levels.
- Open (for the 11.9 assembly, not touched here): the levels of G_L must lie inside Claim 11.10's
  level set; `claim_11_10`'s output set is unbounded but not stated as an eligible subclass.

### `infra_14_2_subcubes`: basis partitions and `λ₀ < γ` passed in (Dec 8) — interpretation, NOT a repair

- The subcubes are built inside the fixed *witnessing global basis partitions* (aec.tex 5278: "One
  can choose witnessing global basis partitions (H_s⁻) and (H_s⁺) ... Fix such partitions"). The
  proof uses the basis half: "The selected pieces are subsets of the single global independent
  basis and hence are independent together", and "Being subsets of the same global basis proves
  the relative independence requirement for their inclusions". So `infra_14_2_subcubes` now takes
  `hbasX : PX.IsBasisPartition HX`, `hbasY : PY.IsBasisPartition HY`, supplied by
  `infra_14_2_partitions` in `infra_14_2_remaining`.
- The Löwenheim–Skolem stage needs `LS(K) ≤ λ₀ ≤ χ`: "Their sizes are at most χ: the LS bound,
  point, retained smaller vertices, and requested data all fit within that cardinal" (the point
  `M₀` has size `λ₀`). Section 14's standing choice says "In particular γ > λ₀". So
  `hγ0 : D.lam0 < γ` is added to `lemma_14_2`, `infra_14_2_assemble`, `infra_14_2_remaining` and
  `infra_14_2_subcubes`, and `hγ`, `hls0` are passed to `infra_14_2_subcubes`. `theorem_14_3`
  picks `γ` existentially, so it can meet this.
- With this, `infra_14_2_subcubes` is the only sorry under `lemma_14_2`.

### `infra_10_6_pB_exist` pre-decomposed; 10.6's levels are sufficiently closed (Dec 8) — interpretation, NOT a repair

- Paper: aec.tex 4070 "Existence of p^B is mixed free extension of p₀, and Lemma 10.1 gives
  nonalgebraicity"; 4066 "At all sufficiently closed levels µ above the bounds for |m̄₀| = λ₀";
  Section 10 preamble (3984) "a level is eligible for the single-model working scheme and for the
  refinements of the calculus that are explicitly invoked".
- `PointedCopies.IsPointedScheme` clause 1 was `ClosedLevel` (Theorem 4.11 levels). Theorem 6.10's
  mixed free extension (`infra_78_tied_free_lift_mixed`) needs recursion-closed levels, which a closure
  point of {t, g} need not be. Clause 1 is now `LamClosedLevel K μ` — the same "sufficiently closed
  single-model level" (closure tail of the single-model data) used for λ₀. `ClosedLevel` follows
  (`LamClosedLevel.closedLevel`); `infra_10_6_pB_testing` adapted, `infra_10_6_scheme` (open) must now
  supply it. Interpretation of "sufficiently closed", not a repair.
- `infra_10_6_pB_exist` is proved (assembly) from the new stub `infra_10_6_pB_seed`: over a model at a
  sufficiently closed level µ > λ₀ with a strong copy of M₀, a realization of p₀ outside it in an
  extension at level µ. The extension with the carried copy is a pointed model (Δ by `Delta_strong`),
  hence copy-isomorphic to an object (clause 3); the map preserves the copy, hence is a scheme arrow
  (clause 2: "Arrows preserve the indicated copy pointwise").
- `infra_10_6_pB_seed` (stub) is to be proved from `infra_10_6_pB_seed_lift` (stub: the mixed free
  extension of tp(a/A) from a λ₀-section A to the base, realized outside the base — Lemma 10.1, mixed
  case — with the same joint diagrams below λ₀ over A), Proposition 10.2 existence over A, and bounded
  testing at the closed level λ₀ (Theorem 4.11(2)) to identify the lift's restriction to A with tp(a/A),
  so the lift realizes p₀ (Definition 10.3).

### Corollary 14.4 zero-axis step pre-decomposed; `LS(K) ≤ λ₀` threaded (Dec 8) — interpretation, NOT a repair

- `infra_14_4_zero` (aec.tex 5352: "On zero axes the only active piece is a basis of the whole
  point geometry. Its size is the model cardinality by Corollary 10.10") is now proved from two new
  stubs and `corollary_10_10`'s rank clause:
  `infra_14_4_basis` (Theorem 10.5: "In particular bases exist") and `infra_14_4_zero_system`
  (the zero-axis pointed system with the basis as its one piece).
- The basis needs Theorem 10.5's setting `LS(K) ≤ λ₀`. λ₀ is "a sufficiently closed single-model
  level", Proposition 10.2, and `corollary_10_10` already assumes it. So `hls0` is added to
  `infra_14_4_zero`, `infra_14_4_remaining`, `infra_14_4_assemble` and `corollary_14_4`. The open
  hole `infra_14_5_point` now also records `ls K ≤ D.lam0` for its minimal data, which comes from
  Proposition 10.2. `K.Mem M.M` follows from `M.copy_strong`, so no membership hypothesis is needed.

### Lemma 14.2: subcube arrows land in the systems re-pieced by the fixed partitions (Dec 8) — interpretation, NOT a repair

- `GeometricArrow` requires `onVertex s '' U.piece ⊆ X.piece` (`extends_piece`). The old statement
  asked for `intoX : GeometricArrow UX X` with pieces landing in, and for nongrowing `s` equal to,
  the chosen partition `HX`. That forces `HX s ⊆ X.piece s`, which fails whenever the chosen basis
  partition is not `X`'s own named pieces. That is the usual case: the plus-side partition is
  transported from the minus side. The paper never names `X`'s pieces. Def 14.1 says "The bases
  are not named", and Lemma 14.2 says "Their witnessing pieces are subsets I_s± ⊆ H_s±", relative
  to the fixed partitions.
- Fix: in `lemma_14_2`, `infra_14_2_assemble`, `infra_14_2_remaining` and `infra_14_2_subcubes`,
  the arrows `intoX`, `intoY`, `oldX`, `oldY` now land in `X.repiece HX` and `Y.repiece HY`, which
  have the same vertices and inclusions as `X` and `Y` with the fixed partitions as pieces. Arrow
  pointedness is stated vertexwise: `(intoX.onVertex t).comp (PUX.copy t) = PX.copy t`.

### `infra_79s_mixed_76` and `infra_79s_lift` pre-decomposed (Dec 8)
- Lemma 7.6 mixed (aec.tex 2910-2922), any scheme: `infra_79s_m76_fragment` (Prop 7.3 fragment
  below ν, 2914), `infra_79s_m76_free_lift` (2920, from `infra_79s_lift_free`),
  `infra_79s_m76_marginal` (2920), `infra_79s_m76_approx` (2916-2922, approximation list inside A),
  `infra_79s_m76_restrict` (2922). The mixed_76 proof composes them following 2922.
- Theorem 7.9 lift (aec.tex 3010): `infra_79s_lift_base` (presentation arrow to level λ),
  `infra_79s_lift_free` (tied-free lift realized at λ), `infra_79s_tied_congr` (tied freeness over
  the type, read as the restriction), `infra_79s_lift_continuity` (Def 7.7, 2928).

### infra_10_7_st_copies (Prop 10.7 converse, aec.tex 4080) — decomposition

Quote: "To make the successor choice, include in the bounded match the entire enumeration of M₀, Z, and all earlier copies. The original x, being independent over P (B), is independent from those earlier copies. Saturation realizes its joint diagram inside B. Diagram equality is witnessed by an isomorphism, so it preserves every finite independence comparison over M₀. The total parameters at every choice are bounded at the level of B."

- New stub `infra_10_7_st_copies_step`: one successor choice. For a parameter set Par ⊆ B of size < µ = |B| (a single-model level), a list y in B and a strong k : B → N with k = g on Par and k[y] = xs. Proof plan: a strong hull N' ⊆ N of size µ through g[B] ∪ xs; Prop 4.3 (`sameD_of_strong`, `sameD_equiv`) gives an isomorphism B ≅ N' over Par; pull xs back. The isomorphism is recorded as the map k, which is how "it preserves every finite independence comparison over M₀" is used (strong maps over M₀ reflect finite independence of points).
- `infra_10_7_st_copies` then by well-founded recursion on θ.ord.ToType, parameters M₀ ∪ Z ∪ earlier copies (size ≤ λ₀ < µ), independence of a finite family by induction on its largest index (hypothesis "x independent over P(B)" applied to the earlier copies, reflected along k), and permutation invariance of products.
- `infra_79s_transport` (aec.tex 3010) pre-decomposed: `infra_79s_restrict_type` (restriction of a
  type identification over B), `infra_79s_galois_trans` (transitivity over X through level-λ
  hosts), `infra_79s_tied_type` (tied freeness over X is a property of the type over B).

### `infra_14_2_subcubes` pre-decomposed; `hγbasis` threaded (Dec 8) — interpretation, NOT a repair

- Assembled (aec.tex 5302–5326, "We construct the desired subsystems by a countable closure
  process, on both sides and at all the finitely many vertices") from four new stubs:
  - `infra_14_2_su_union` (5312 "Take the unions of the chosen models through the countable
    process ... the AEC chain axioms give strong limit models U_{t,-} ≤_K X_{t,-}"): an increasing
    ω-sequence of strong submodels of one model has a strong union whose image is the union.
  - `infra_14_2_su_ls_closure` (5304–5310 "At each finite stage choose, by the Löwenheim–Skolem
    axiom, strong submodels of the ambient vertices containing all requests so far ... These
    operations make at most χ requests at each stage"): finitely many ambient models, a seed of
    ≤ χ requests and a rule `R` making finitely many requests per element give strong submodels of
    size ≤ χ containing the seed and closed under `R`.
  - `infra_14_2_su_small` (5306 "the LS bound, point, retained smaller vertices, and requested
    data all fit within that cardinal"; (16) at 5274 "Corollary 10.10 shows that the same formula
    gives ‖X_t‖"): a vertex of size < κ has size ≤ χ.
  - `infra_14_2_su_system` (5314–5326 "Put I_{s,-} = H_{s,-} ∩ P(U_{s,-}) ... Therefore P(U_{t,-}) =
    cl(⋃ I_{s,-}) ... Being subsets of the same global basis proves the relative independence
    requirement"): closed submodels on one side form a pointed subsystem with pieces `H_s ∩ U_s`,
    an arrow into `X.repiece HX`, and every old subsystem inside them factors through it.
- The request rule: the inclusions `s ⊆ t`, `h_t` and `h_t⁻¹` on proper faces, and for each point
  a finite support from the basis pieces below its vertex (each coordinate requested at its own
  label). The seed: the requests, the copies of `M₀`, every vertex of size < κ in full, every
  nongrowing piece in full ("Nongrowing pieces and vertices were retained in full"), and at each
  `s ∈ Q` χ fresh coordinates of `H_s±` chosen outside all requests. Since old subsystems lie inside
  the requests, these are fresh for every old subsystem ("There are enough coordinates since
  |H_s±| = κ and the old piece has size at most χ < κ"). Both sides choose their fresh coordinates
  separately; the h-closure keeps the faces matched.
- Interpretation (not a repair): `hγbasis` added to `infra_14_2_subcubes`, `infra_14_2_remaining`,
  `infra_14_2_assemble` and `lemma_14_2`. It is Section 14's standing choice of γ (aec.tex 5266:
  "Choose it strictly above the no-growth threshold λ of Corollary 10.10 ... In every pointed model
  of cardinality at least γ, model cardinality equals the cardinality of a basis of its point
  geometry"), in the form of Corollary 10.10's rank clause. `theorem_14_3` discharges it by
  choosing γ above Cor 10.10's λ. The retained-vertex bound (16) needs it: a vertex of size < κ is
  retained in full, and its size must be ≤ χ.
- `infra_10_7_prime_avoid` (Dec 8, Proposition 10.7 helper, for `infra_10_7_st_chain`; aec.tex 4082
  "One may keep the chain inside N: at each step primeness embeds the required all-dominated increment into N..."; uses Theorem 7.13(3) primeness, aec.tex 3071):
  inside a λ₀-model N, a λ₀-model M' ≤ N containing A ≤ N and finitely many points ys, omitting a
  point y outside cl(P(A) ∪ ys) — exactly the `IsProductOverModel` clause. Hypothesis is
  independence over P(A) ∪ ys, not only P(A): a point in that closure lies in every such M'. Reduced
  to the stub `infra_10_7_prime_hull` (placed all-dominated hull; its points are in cl(P(A) ∪ ys)).
- `infra_14_2_su_union` DONE (Dec 8): the ω-chain of factor embeddings (strong by coherence),
  `K.chain_union` and `K.chain_upper`; the union's image is the union of the images by
  `ChainUnion.covers`.

#### `infra_14_2_su_ls_closure` DONE (Dec 8)
Stages `T₀ = seed`, `T_{k+1} = T_k ∪ ranges of the LS hulls of T_k ∪ R(those ranges)`; each stage
has size ≤ χ (finitely many indices, finite requests per element); per index the hulls increase,
and `infra_14_2_su_union` gives the strong union (aec.tex 5304–5312).
- `infra_713s_continuity` (aec.tex 3077) pre-decomposed: `infra_713s_cont_finite` (finite sublists
  stay tied free at the union of a Def 7.7 chain) and `infra_713s_cont_whole` (finite data
  determine the whole tied-free lift); the Def 7.7 tail is the closure tail `Cl.tail`.

#### `infra_14_2_su_system` DONE (Dec 8)
Vertices `U_t`, inclusions factored through the ambient ones (strong by coherence), copies of `M₀`
factored (Δ by `Delta_reflect`), independence pulled back (`infra_pm_indep_map`), pieces
`i_s⁻¹ H_s`. `P(U_t) = cl(⋃ I_s)` (aec.tex 5318): ⊆ by the requested finite supports and the
pull-back of closure along `i_t` (`su_inClosure_preimage`); ⊇ since points transport
(`point_image` / `point_of_image`). Old subsystems inside the `U_t` factor; their arrows keep the
relative independence ("Being subsets of the same global basis proves the relative independence
requirement for their inclusions").

#### `infra_14_2_su_small` DONE; Lemma 14.2 sorry-free (Dec 8)
(16) at a vertex `t` with `γ ≤ ‖X_t‖`: the lower pieces `⋃_{s ⊆ t} X.le(H_s)` are independent
(transport from the top, `infra_pm_indep_map`, and the basis partition) and span `P(X_t)`, so
`hγbasis` gives `‖X_t‖ = |⋃ H_s|`. If `‖X_t‖ < κ` then every `κ_s < κ` (s ⊆ t), hence `≤ χ`, and
the finite union has size `≤ χ`. With this, `infra_14_2_subcubes`, `infra_14_2_remaining`,
`infra_14_2_assemble` and `lemma_14_2` are sorry-free: `#print axioms lemma_14_2` = propext,
Classical.choice, Quot.sound. Open consumer note: `theorem_14_3` must discharge `hγbasis` by
choosing γ above Corollary 10.10's λ (Cor 10.10's rank clause).

#### Spurious edge `lemma_12_6 → infra_14_2_assemble` dropped (Dec 8)
Lemma 14.2's statement and proof (aec.tex 5278–5330) cite only Lemma 11.4 ("By Lemma 11.4, these
relative bases assemble"; "using the criterion of Lemma 11.4") and Corollary 10.10 through (16);
the Lean proof uses neither Lemma 12.6 nor anything downstream of it
(`#print axioms lemma_14_2`: propext, Classical.choice, Quot.sound).
- `general_proposition_7_8_scheme` (aec.tex 2948-3001) pre-decomposed: `infra_78s_pair` (matrix at
  level κ, stationary isolation stage, shrink to A ≤ U, A ≃ X), then Lemma 7.6 mixed
  (`infra_79s_mixed_76`, 3001 "so Lemma 7.6 gives isolation over A") and `infra_78s_rename_iso`.

### Prop 10.6 lifting clause restated; pointed scheme diagrams tied (Dec 8) — interpretation, NOT a repair

Paper: aec.tex 4066 "This family lifts freely along pointed arrows, including the permitted mixed
arrows"; 4068 "The pointed version of the working package follows by reserving its supporting
positions and including the enumeration in every relevant diagram, as in Proposition 5.7"; 4070
"Uniqueness and transitivity of free extension prove the assertion for pointed arrows"; 2802 "A type
over an object at a smaller eligible level is computed in a section of that level".
1. `IsPointedScheme` clause 2 (arrows are exactly the copy-preserving strong maps) now covers mixed
   arrows too ("Arrows preserve the indicated copy pointwise"; single-model arrows are all strong
   maps, Prop 5.6). New clause 4: for lists bounded at both levels, `W.DiagramEq xs ys` iff
   `D.SameD (m̄₀ ⊕ xs) (m̄₀ ⊕ ys)` (`PointedCopies.pointedList`). Before, W's `DiagramEq` was
   unconstrained, so tied freeness of p^B (stated in `W.DiagramEq`) carried no information.
2. `infra_10_6_pB_lift` (and the lifting clause of `infra_10_6_pB`, `infra_10_6_remaining`,
   `infra_10_6_assemble`, `proposition_10_6`): the lift is `General.IsTiedFreeMixed` (it was the untied
   `IsFreeLift`, whose majority clause is vacuous, `AEC/Audit/FreeFromVacuous.lean`), and "it is its
   free lift" is kept as: the restriction to B, computed in a section at B's level
   (`TupleOver.SectionRestrictOf`), has the Galois type of p^B. Hosts of p^B, p^{B'} are at their
   bases' levels, as in the uniqueness clause. A direct `SameGaloisType q (q'.restrict f)` across
   levels would need amalgamation of a level-µ and a level-ν model over B, which the paper never has
   (aec.tex 457).
3. Proof plan (paper's: uniqueness, not a separate Thm 6.10 construction): the lift is p^{B'} itself
   (`pB_exist`). `infra_10_6_pB_lift_section`: a level-µ section of p^{B'}'s host through f[B] and the
   point is a nonalgebraic extension of p₀ over B, so it is p^B (`pB_testing`).
   `infra_10_6_pB_lift_tied`: a moved query Z ⊆ B', Z₀ ⊆ B has SameD(m̄₀ Z₀) = SameD(m̄₀ Z) (clause 4);
   a level-µ section B'' ⊆ B' through m̄₀, Z is carried onto B by Prop 4.3 homogeneity
   (`sameD_equiv`), p^{B'} restricted there becomes a nonalgebraic extension over B, hence p^B, so
   (point, Z₀) and (point', Z) have the same diagram. The general Thm 6.10 (`infra_79s_lift_free`) is
   not used.
- `infra_79s_retraction_pair` (aec.tex 3013-3020) pre-decomposed: `infra_79s_rp_family` (ν of the
  Cor 6.16 retractions, on an eligible subclass) and `infra_79s_rp_closure` (the closure
  construction of (6)).
- `infra_713s_unique` (aec.tex 3075) pre-decomposed: `infra_713s_witness` and
  `infra_713s_witness_unique` (Lemma 7.12 for any scheme). The second list is ordered along the
  given bijection, as in "any actual list with the specified finite products".
- `infra_713s_lift` (aec.tex 3075) pre-decomposed: `infra_713s_lift_proj` (Prop 6.12 finite
  projections) and `infra_713s_lift_det` (witnessed uniqueness at the receiving base).

### Prop 10.6 uniqueness amalgam: extensions at B's level; split out of `infra_10_6_scheme` (Dec 8) — interpretation, NOT a repair

Paper: aec.tex 4066 "For a pointed model B at such a level, p₀ has a unique nonalgebraic extension
p^B over B"; 4070 "The bounded testing theorem gives equality over B"; 2802 "All objects and
extensions in a displayed type are at one eligible level, unless a change of level is stated";
457 "No amalgamation ... hypothesis is assumed". The last clause of `infra_10_6_scheme` asked for a
strong amalgam over B of two realizations in extensions N1, N2 of *any* size — amalgamation above
closed levels, which the paper never has (the repo has only `ClosedLevel.amalgamation` at one level).
Now N1, N2 have B's size (`Model.card N1 = Model.card B.M`, same for N2) in `infra_10_6_remaining`,
`infra_10_6_assemble`, `proposition_10_6`, and the clause is a separate node
`infra_10_6_unique_amalg` (from `IsPointedScheme` + `infra_10_6_pB_testing`), removed from the
open construction stub `infra_10_6_scheme`. No consumer used the unbounded form. (Lemma 10.8's
statement had a similar unbounded amalgam clause; fixed Dec 8, see "Lemma 10.8 at the paper's levels".)

### `MinimalData.unique_ext` at level λ₀ (Dec 8) — interpretation, NOT a repair
- Paper: Prop 10.2 (aec.tex 3990) "over every M₀ ≤_K A ∈ K of size λ₀, there is exactly one
  nonalgebraic extension of p₀"; Galois types are "defined by identification in an amalgam over A"
  (2655, Theorem 6.6) and Theorem 4.11 amalgamates only at the closed level; 2802 "A type over an
  object at a smaller eligible level is computed in a section of that level"; Def 10.3 (4010)
  "in a strong section N ≤_K M of size λ₀ containing M₀ ∪ {a}, the type tp(a/M₀) is p₀".
- `unique_ext` (and `infra_10_2_type`) identified realizations in hosts N₁, N₂ of *any* size by an
  amalgam of N₁ and N₂ over A. That asks for amalgamation of arbitrary-size models over a λ₀-model,
  which the paper never proves (it amalgamates large hosts nowhere, 457). The field now takes
  `Model.card N₁ = λ₀`, `Model.card N₂ = λ₀`: the type over A is computed at λ₀.
- Users: `infra_10_7_st_uniq_amalg` already worked at λ₀ (passes its sizes). `infra_10_6_pB_restrict`
  (statement unchanged) now cuts both hosts to λ₀-sections containing A and the realization
  (2802), applies `unique_ext` there, and moves the joint diagrams back to the hosts along the
  strong section maps (`JointAgree.of_strong`) — exactly 4070 "Both types restrict to nonalgebraic
  extensions of p₀ over A and are equal there by Proposition 10.2. Their diagrams on Z are
  consequently equal." Audit witnesses take the two extra hypotheses.
- `infra_79s_identify` (aec.tex 3026) pre-decomposed, checked against the one-vertex
  `infra_79_identify` chain (`infra_78_tied_at_mixed`, `infra_78_seq_diagram_transfer`,
  `infra_78_marginal_identify_level` = anchor_iso / anchor_answers / anchor_transport /
  marginal_section / sameGalois_of_diagramEq): general ports `infra_79s_anchor_iso`,
  `infra_79s_anchor_answers`, `infra_79s_anchor_transport`, `infra_79s_id_section`; paper stubs
  `infra_79s_id_seq` (Lemma 6.9, 2701/2916) and `infra_79s_id_testing` (Theorem 6.6, 2643/2916).
  `infra_79s_galois_trans` now asks only the middle host at the larger level (interpretation:
  the identification chain ends at the level-ν section host).

### `infra_11_10_zero_ktype` — decomposition (Dec 8)
INTERPRETATION, not a repair of the English proof. aec.tex 4486: "At zero axes this is the base-change calculation of Proposition 10.7 ... an amalgam or type identification over that base already fixes the point. All objects at the level have full P-rank by Corollary 10.10." The levels T are the strong-limit levels of Prop 10.7's class above its thresholds and Cor 10.10's. The root `X_∅` (size μ by `infra_11_10_zero_card`) is copy-isomorphic to an object of the pointed scheme (IsPointedScheme clause 3), giving a large base `B`; each jointly fresh tuple is a list of points independent over `B` (`infra_11_10_zk_fresh_indep`, moved along the isomorphism by `infra_11_10_zk_transport`), so `infra_10_7_same_type` identifies it with the known product of `infra_10_7_known_product`; the two amalgams are glued over that product at the closed level μ (`infra_11_10_zk_glue`; amalgamation is only used at closed levels, aec.tex 457).

### Claim 11.10's type read in G_L; Prop 11.7's arrows are Definition 11.1's (Dec 8) — interpretation, NOT a repair
- Stumped point: `infra_11_11_type_bridge` had to turn Claim 11.10's `SamePointedGeometricType`
  (a common *arbitrary* pointed system Z, maps `PointedSystemMap`) into a Galois type of the
  working scheme, whose objects are uniform systems and whose arrows were the piece-preserving
  `GeometricArrow`s. Neither obstacle is in the paper.
- (a) aec.tex 4332 "At uniform level µ we require |H_s| = µ for every s ∈ L. The resulting scheme is
  denoted G_L"; Claim 11.10 (4484) "all jointly fresh tuples with those labels have the same type
  over X" is a type of `G_L`, proved "at level µ" (4494 "Build a tree of extensions of X at level
  µ"). `SamePointedGeometricType D μ …` now asks the common system to be uniform at `μ`. At zero
  axes the K-amalgam is cut to size `µ` by Löwenheim–Skolem and coherence (new stub
  `infra_11_10_zero_shrink`), and the vertex sizes come from Corollary 10.10's rank clause (new stub
  `infra_11_10_zero_card`; 4316 "All model sizes exceed the threshold of Corollary 10.10. … At an
  eligible uniform level µ, all vertices have size µ"); the zero-axis levels are cut above that
  threshold. At positive axes `infra_11_10_separating` now starts from "different types in `G_L`",
  as in the paper (4488 "suppose two finite jointly fresh tuples b⁰, b¹ have different types over X").
- (b) aec.tex 4338 "An arrow X → Y is a commuting family of pointed strong embeddings for which a
  witnessing partition for X extends to a witnessing partition for Y"; 4332 "The basis partition
  witnesses the definition; it is not named in the system structure"; Prop 11.7 (4426) "with its
  actual system isomorphisms and its arrows from Definition 11.1". `proposition_11_7` (and
  `infra_11_7_objects`/`_remaining`) and `GLSchemeData` now say: permitted arrows ↔
  `PointedSystemMap`s through the faces (`SchemeFacesAgreeP`); every Definition 11.1 arrow between
  objects is a scheme arrow; every pointed system uniform at an eligible level is literally the face
  of an object (the objects of `G_L` are the systems). The old object clause (some object with an
  unrelated carrier bijection) did not connect a system to the scheme's own face.
- `GeometricArrow` stays as the arrow "once pieces have been chosen" (Theorem 11.9(2)), and is
  still what Def 11.8 freshness and Claim 11.11's hypotheses are stated with.

## infra_10_2_type — decomposition (Prop 10.2, aec.tex 3990–4004) — proof route, NOT a repair

Statement unchanged. Paper: 3996 "Suppose that no nonalgebraic singleton type at this level is minimal in the stated sense. A nonalgebraic type always has a nonalgebraic free extension by Lemma 10.1. Consequently every such type has two distinct nonalgebraic extensions over some model of size λ₀ extending its base."; 4002 "At a successor step, split every current p_η over a model extending A_i. There are at most λ₀ such models. Successive amalgamation over A_i, followed by unions, puts all of them into one next base A_{i+1} of size λ₀."; 4004 "This gives more than λ₀ singleton types over A_ϵ, contrary to the type bound. A minimal p₀ therefore exists. Its unique nonalgebraic extensions are free by existence of free lifts."

Lean route: λ₀ is a closure point, hence a strong limit of countable cofinality, so λ₀^ℵ₀ > λ₀ (the same count as 2^ϵ > λ₀). The binary tree of height ϵ is reorganized as a tree of height ω with λ₀-fold branching: each level (`infra_10_2_level`) splits each node λ₀ times along one continuous chain of length λ₀ (`infra_10_2_chain`, successive amalgamation and unions at limits as in 4002–4004); branches are joined by `infra_10_2_union`; distinct branches stay different (first splitting stage), contradicting the type bound (`infra_10_2_count`, Theorem 4.11(3)). Free extension (`infra_10_2_free_ext`) uses the mixed free extension at a larger closed level (`infra_10_2_seed_at`, = `infra_10_6_pB_seed_lift` for any closed λ₀) and bounded testing (`infra_10_2_testing_at`, = `infra_10_7_st_testing_level` for any closed λ₀); it does not use the Lean `lemma_10_1` (whose `IsFreeLift` is untied). Types over λ₀-models are realized in λ₀-models (`LamType`, `AEC/Section10/MinimalTypeDefs.lean`) as in 2802 "A type over an object at a smaller eligible level is computed in a section of that level". `infra_10_2_transport` carries the minimal type to the given M₀ by categoricity in λ₀ and reads "realizes p₀" as in Definition 10.3 (4010).

### `infra_11_10_zk_fresh_indep` proved (Dec 8) — interpretation, NOT a repair of the English proof
- Paper: aec.tex 4486 "At zero axes this is the base-change calculation of Proposition 10.7. Types in
  the pointed scheme over a whole pointed base are the underlying K-types"; 4332 "The basis partition
  witnesses the definition"; 4026 (Theorem 10.5) "the preceding finite independence is the
  independence relation of a finitary pregeometry"; 4031 strong embeddings over M₀ "preserve and
  reflect finite closure"; 4012 "Products are permutation invariant, so independence is a property
  of the finite set".
- Proof: on zero axes the only face is ∅; `Y`'s root piece is independent in the point matroid of
  `Y_∅` (reflected from the top along `Y.le`); it is `f[H_∅(X)] ⊔ C_∅` with the fresh entries in
  `C_∅`; `P(X_∅) = cl(H_∅(X))` (Def 11.1 span) maps into `cl(f[H_∅(X)])` (`infra_pm_closure_map`),
  so `infra_pm_skew` keeps `f[F] ∪ {b_i}` independent; permutation invariance (`ProductAxioms.perm`)
  gives the listed order. The statement gains Claim 11.10's standing `hls0 : ls K ≤ λ₀` (already a
  hypothesis of `claim_11_10` and `infra_11_10_zero_ktype`; Theorem 10.5's pregeometry needs it).
- `general_proposition_7_5_scheme_embed` (aec.tex 2900) pre-decomposed: `infra_75s_embed_section`
  (mixed downward section of the larger target through which `X → N` factors, 2103/2114),
  `infra_75s_embed_down` (type of `b'` computed in the section), `infra_75s_embed_same` (the
  recursive copy construction at one level). Interpretation: "also into a larger target" (2900)
  is read through the mixed downward clause of Def 5.2(2).

### Duplicate merged: `infra_11_10_zk_root_card` deleted, `infra_11_10_zero_card` kept (Dec 8) — bookkeeping, not a repair
- Both proved "the root of a zero-axis pointed system uniform at µ has size µ" from Corollary 10.10's
  rank clause (aec.tex 4146 "for every pointed model M with ‖M‖ > λ, |P(M)| = rk(P(M)) = ‖M‖";
  4316 "At an eligible uniform level µ, all vertices have size µ"; 4486 "All objects at the level
  have full P-rank by Corollary 10.10"). `infra_11_10_zero_card` is the more general one (every
  vertex, no `LamClosed` hypothesis), so `infra_11_10_zero_ktype` now cites it and the node and file
  `infra_11_10_zk_root_card` are deleted. (The `infra_11_10_zero_ktype` decomposition note above
  that mentions `zk_root_card` now refers to `infra_11_10_zero_card`.)

## Claim 11.13 restated for G_L (Dec 8) — interpretation, not a repair

- `claim_11_13`, `infra_11_13_assemble`, `infra_11_13_remaining` now take `GLSchemeData W D n L` and return an
  `EligibleSubclass W.eligible T` on which both clauses hold (`ComplementsAllDominated`, `ComplementsEmbed`,
  `AEC/Section11/Claim1113.lean`). aec.tex 4482 "Refine the levels using Proposition 11.7 ... The rest of the proof
  is given in four claims"; 4546 "The list b is product-independent by Claim 11.11"; 4548 "A prescribed matching of b
  into another extension gives the same whole type over X, by Claim 11.11. Primeness of the all-dominated object
  therefore gives the desired arrow fixing X and realizing that matching."
- The embedding is a permitted scheme arrow (Definition 11.1 arrow, 4338), not a piece-preserving `GeometricArrow`.
- `EnumeratesComplements` lists each complementary coordinate once (injective on label/value), as "enumerating"
  (4544) and Claim 11.11's "jointly fresh" lists (4458) require. Interpretation.
- `infra_11_11_remaining` / `claim_11_11` now also return `EligibleSubclass W.eligible T` (needed to refine further).
- `infra_11_13_above` (θ-threshold form) deleted as obsolete. New stubs: `infra_11_13_enum_fresh`,
  `infra_11_13_dom_hull_embed` (Claim 11.11 hull + Theorem 7.9 embedding), `infra_11_13_dom_onto` (4546 V = U),
  `infra_11_13_dom_transport` (all-domination along the onto arrow).

### Lemma 10.8 at the paper's levels (Dec 8) — interpretation, NOT a repair of the English proof
- Paper: aec.tex 4094 "If A is a sufficiently closed pointed model and r is a nonalgebraic singleton type
  over A ... (1) ... defines a unique nonalgebraic singleton type r^B over every sufficiently closed model B
  having that named diagram; (2) ... lifts freely along arrows preserving the names, including across
  eligible levels; (3) the prescription occurs at arbitrarily large eligible single-model levels"; 2802 "All
  objects and extensions in a displayed type are at one eligible level, unless a change of level is
  stated"; 457 "No amalgamation ... hypothesis is assumed".
- Defect: clause (1)'s uniqueness amalgamated two realizations over `B` in hosts `N1`, `N2` of *any* size
  (same defect as the old Prop 10.6 clause). The paper amalgamates only at closed levels; over a model
  that is merely large (`lam ≤ ‖B‖`) even same-size amalgamation is not available.
- Fix (`lemma_10_8`, `infra_10_8_assemble`, `infra_10_8_remaining`, `infra_10_8_prescription`):
  "sufficiently closed" is an existential class `T` of levels, unbounded, countably sup-closed (the shape of
  Convention 5.3's eligible subclasses) and above `lam`; `A`, `B`, `B'` have sizes in `T`; clause (1)'s
  existence host and both uniqueness hosts have `B`'s size; clause (3)'s recurring models have sizes in `T`.
  No consumer used the old form (`infra_10_9_assemble` cites `lemma_10_8` only as a board edge).
  `infra_10_8_prescription` stays open: it is the approximation-list construction of 4104–4116 (Thm 6.10's
  majority approximations, query matching, Prop 5.7), not reachable from the present infra.
  `todo/infra_10_8_prescription.lean` is now stale (regenerate with todo-gen).

### Section 7 general-scheme leaf stubs filled (Dec 8)
Ports of the one-vertex proofs using only the Definition 5.2 working-scheme rules (aec.tex 2802: "All objects and extensions in a displayed type are at one eligible level, unless a change of level is stated").
- `infra_78s_rename_iso` DONE (aec.tex 3001 "Renaming U along this isomorphism gives the asserted extension of the original X"): the fragment is pulled back along the inverse arrow of the structural isomorphism (permitted by coherence), exactly as in `infra_79s_rename`. No statement change.
- `infra_79s_lift_base` DONE (aec.tex 3010 "lift the type to a level-λ base by a presentation arrow"): X ≅ F(I) by Def 5.2(2) (`onto`), invert the structural isomorphism (coherence), and compose with the substitution arrow F(I) → F(λ.ord.ToType) along an order embedding I ↪o λ.ord.ToType (type I < λ.ord since #I = ν < λ). No statement change.
- `infra_79s_tied_congr` DONE (aec.tex 3010; tied freeness reads only bounded diagrams of the lower type): general-scheme ports of `infra_78_diagramEq_of_sameGalois`, `infra_78_seq_diagram_transfer`, `infra_612_dEq_transport`, `infra_78_tiedFreeMixed_left_congr` (only `diagram_preserved`/`diagram_reindex`/`diagram_trans`; level comparison by `vertex_card`, or vacuous when the shape has no vertex). No statement change.
- Restated (interpretation, NOT a repair) `infra_79s_galois_trans` (+ `p.ν ≤ l`, `r2.ν ≤ l`), `infra_79s_transport`, `infra_79s_identify`, `infra_79s_lift_isolate` (+ `p.ν ≤ l`); `general_theorem_7_9_scheme_exists` chooses `l ≥ max(μ⁺, p.ν)` (statement unchanged). Paper: aec.tex 3010 "Choose a much larger eligible λ > ν"; 2802 "All objects and extensions in a displayed type are at one eligible level, unless a change of level is stated"; 2643 "At sufficiently closed levels, C has amalgamation". `SameGaloisType` is one amalgam, so it composes only where the two witnesses can be amalgamated: compress both witnesses to level λ (Def 5.2(2) mixed downward) and amalgamate there (Theorem 6.6). An end host above λ would need amalgamation above every closed level, which the paper does not have (457 "No amalgamation ... hypothesis is assumed").
- `infra_79s_galois_trans` DONE: `infra_79s_amalgam_subclass` (Theorem 6.6 amalgamation on the testing-closed eligible subclass, as `infra_82_amalgam_eligible`), mixed-level `infra_79s_factorImage` / `infra_79s_compress` (Def 5.2(2) downward; vacuous for a vertex-free shape), and `infra_79s_trans_at` (compress both witnesses to λ, amalgamate over the middle host). Drops the spurious edge general_proposition_7_8_scheme → infra_79s_galois_trans (the proof does not use Proposition 7.8).
- `infra_79s_m76_restrict` DONE (aec.tex 2922 "restriction identifies q_{A′} with q_A"): restrict the identification of the lifts along A → B (same witness), reindex to u ⊕ c, and compose tp(q_A) = tp(q_B)↾A = tp(q_B′)↾A = tp(q_A′) twice by `infra_79s_trans_at` at the level of B.
- `infra_79s_rp_family` DONE (aec.tex 3013 "Choose ν distinct indices from the family in Corollary 6.16"): the approximate retraction of the testing-closed eligible subclass (`infra_72_testing_tail`, Corollary 6.16) at the level of B, restricted to a set of ν indices; almost-identity passes to the subfamily.
- `infra_79s_tied_type` DONE (aec.tex 3010, "Proposition 7.8 realizes the lifted type itself"): right congruence of mixed tied freeness along tp(t₁/B) = tp(t₂/B) (port of `infra_79_tiedFreeMixed_right_congr`) and left congruence along the restricted identification (`infra_79s_tiedFreeMixed_left_congr`). Drops the spurious edge general_proposition_7_8_scheme → infra_79s_tied_type.
- `infra_75s_embed_section` DONE (aec.tex 2900 Proposition 7.5 "every embedding ... of a section ... extends"; Def 5.2 mixed downward rule): mixed downward on the host occurrences of the section and the target tuple gives a level-ν object, and the image-factoring helper `infra_79s_factorImage` provides the section arrow; interpretation only, no repair.
- `infra_79s_rp_closure` DONE (aec.tex 3015-3020 "Iterate countably many times and take unions. Same-level chain closure and the common upper bound clause into A, U give the pair and (6)"): direct instance of the existing infrastructure `General.exists_retraction_closed_pair` (GeneralRetractionPair.lean, sorry-free, uses only mixed downward and chain unions), with seed sets the range of ι and of bU; eligible subclass taken to be T5 itself. Interpretation only, no repair.
- `infra_79s_id_testing` DONE modulo new stub `infra_79s_mixed_amalgam` (interpretation, no repair). Proof: level-ν sections of both hosts containing the base image and the tuple (Def 5.2(2) downward; aec.tex 2916 "computed by taking a level-ν section containing A and w"), diagram transfer by `diagram_preserved`, same-level Theorem 6.6 sufficiency on the sections (`infra_79s_testing_level`, aec.tex 2643, as `infra_72_differing_test`) with τ0 = g(max σ ℵ₀), then two amalgamations across levels carry the level-ν amalgam back to the level-l hosts. The new leaf `infra_79s_mixed_amalgam` is amalgamation of C with base and extensions at different sufficiently closed levels (aec.tex 2643 "C has amalgamation", 2904 "Type-identifying amalgamation brings W and the actual coupling into a common extension"); it is needed because Lean `SameGaloisType` amalgamates the whole hosts, while Def 5.2 and `general_66_amalgamation` give amalgamation at one level only. The same-level testing helper `infra_79s_testing_level` is sorry-free and usable directly for same-level separating steps.
- `infra_79s_id_seq` DONE (aec.tex 2701 Lemma 6.9; 2916 "computed by taking a level-ν section containing A and w ... Choose a sufficiently long bounded approximation list (w_i)_{i<τ} for this type inside A, where τ < ν"): a level-ν section C of the host containing the image of X and the tuple (Def 5.2(2) downward), the approximate retraction C → X of the testing tail at ν (Corollary 6.16), `General.retractionSequence` at size max τ0 ℵ₀, and transfer of the exception sets from C to the host by `diagram_preserved`. Interpretation only, no repair.

### Prop 10.7's level class is countably sup-closed (Dec 8) — interpretation, NOT a repair
- Paper: aec.tex 4074 "Let B be a pointed model at a sufficiently closed level much larger than λ₀";
  2130 (Convention 5.3) the eligible subclass is "closed under suprema of strictly increasing countable
  sequences", and its threshold/closure refinements stay so.
- `infra_10_7_st_tail` and `infra_10_7_same_type` now also export `CountablySupClosed T`. Proof: new lemma
  `infra_10_7_closureTail_sup` (same file): every condition of `General.closureTail` (membership in the
  countably sup-closed `T5`, strict closure under `D.t`, `g`, `2^·` and the padded recursion below the
  level, the limit-point condition, lower bounds) passes to the supremum; the supremum of an ω-sequence
  has countable cofinality (`cof_iSup_nat_of_strictMono`). Needed so that Claim 11.10's level class is an
  eligible subclass (4466 "at all sufficiently closed uniform levels µ").

### Claim 11.10's levels are an eligible subclass of the strong limits (Dec 8) — interpretation, NOT a repair
- Paper: aec.tex 4466 (Theorem 11.9) "at all sufficiently closed uniform levels µ"; 4482 "Refine the levels
  using Proposition 11.7"; 2130 (Convention 5.3) eligible subclasses are unbounded and "closed under suprema
  of strictly increasing countable sequences"; the proof of 11.10 uses strong limits (tree of extensions,
  4494).
- `claim_11_10`, `infra_11_10_assemble`, `infra_11_10_remaining`, `infra_11_10_zero`, `infra_11_10_zero_ktype`
  now output `EligibleSubclass {μ | μ.IsStrongLimit} T` instead of "unboundedly many strong limits in T";
  the redundant hypothesis `μ.IsStrongLimit →` is dropped (it follows from `T ⊆ S`). Built from Prop 10.7's
  class (now countably sup-closed, previous entry) by the threshold refinement (`EligibleSubclass.tail`),
  with new helpers `infra_11_10_strongLimit_sup` and `infra_11_10_level_eligible` in
  `infra_11_10_zero_ktype.lean`. No other consumer of `claim_11_10`.

## Theorem 11.9 restructured along the paper's induction (Dec 8) — interpretation, not a repair

- `theorem_11_9` / `infra_11_9_assemble` / `infra_11_9_remaining`: levels are `EligibleSubclass Set.univ T`
  (unbounded and countably-sup-closed, Convention 5.3) instead of merely unbounded; aec.tex 4466 "at all
  sufficiently closed uniform levels µ", 4549 "We prove the two assertions in order, by the number of axes", 4553
  "Refine the levels using Proposition 11.7". Intersections of merely unbounded classes can be empty, so the
  induction needs closed classes. Standing hypotheses `D.LamClosed`, `ls K ≤ D.lam0` (4316, as in Claims
  11.10/11.13) added.
- `infra_11_9_remaining` is now proved by induction on `Admissible` from three stubs:
  `infra_11_9_first_zero` (4549 root), `infra_11_9_first_step` (4551, lower shape's two assertions give the first
  assertion for `extendFamily n L Q`), `infra_11_9_second` (4553–4557, first assertion ⇒ second, on a refined
  class: Prop 11.7 on the categoricity levels ∩ Claim 11.10's, then Claims 11.12/11.13 and the back-and-forth).
- Deleted: `infra_11_9_extend` (no induction, arbitrary `L`), `infra_11_9_amalgam` (was stated for an
  arbitrary unbounded `T`, i.e. at every unbounded class — false as stated relative to the paper's "refine").
- `ClassifyExtend` / `ClassifyAmalgam` (`AEC/Section11/Theorem119.lean`) name the two assertions at one level.

## Theorem 11.9 first assertion: isomorphism of G_L, not piece-preserving (Dec 8) — interpretation

- `ClassifyExtend` and `theorem_11_9` (1) output a `PointedSystemMap` (Definition 11.1 arrow, aec.tex 4338)
  with bijective vertex maps, root map `e_∅`, realizing the prescribed nonroot piece bijections. The former
  `GeometricArrow` output also had to carry the chosen root piece into the chosen root piece, which an arbitrary
  prescribed `e_∅` need not do; the paper replaces the target root basis instead: 4551 "If an auxiliary root basis
  has been chosen, replace the target root basis by its image under the prescribed root isomorphism; Lemma 11.4
  permits that replacement without changing any prescribed nonroot piece"; 4332 "The basis partition witnesses
  the definition; it is not named in the system structure".
- `infra_11_9_first_zero` takes the standing `hD`, `ls K ≤ D.lam0` (independence transfer along `e_∅`).

### Claim 11.10 positive axes: fidelity check of `orbit_bound` / `separating` / `tree` (Dec 8) — finding, no change yet
- Paper (4488–4501): "Bounded testing gives a bounded tuple f from X such that D(f, b⁰) ≠ D(f, b¹)";
  "Choose a cardinal χ < µ large enough for the orbit bound at arity |f|, for the finite tuple lengths, and for
  the template labels"; "the 2^ϵ images of f lie in different orbits over the fixed set of at most χ reserved
  coordinates. The parameter-orbit bound of Lemma 6.1, applied to the working scheme, is χ at these arities";
  4482 "Refine the levels using Proposition 11.7. All the one-dimensional calculus and dominated-hull results are
  then available for G_L"; Lemma 6.1 (2578) "at every sufficiently closed level greater than χ, there are at most
  χ diagrams of σ-tuples over a fixed parameter tuple of length at most χ".
- `infra_11_10_orbit_bound` is over-strong as stated: (a) it bounds `SameOrbit` classes (pointed, piece-preserving
  *automorphisms* of `U` fixing the parameters), while the paper counts *diagrams* of the working scheme `G_L`;
  (b) `TreeScale.χ` is any χ with `χ^(|f|+ℵ₀) = χ`, not "large enough for the orbit bound" (`χ > b + σ`); (c) `μ` is
  only a strong limit with `G_L` categorical, not a sufficiently closed level of the scheme `G_L` (Prop 11.7).
- `infra_11_10_separating` is bounded testing (Theorem 6.6, 2643) *in `G_L`*; it too needs `μ` to be a
  sufficiently closed level of the `G_L` scheme.
- Obstacle: the repo's `lemma_6_1` (`WorkingScheme.exists_parameter_orbit_reps`) has the extra hypothesis
  `hedge : ∀ i j, ¬ S.specified i j` (no specified maps) and `AssemblesStructIso W b`; `G_L` has the inclusion maps
  of its systems, and vertexwise Lemma 4.5 automorphisms need not commute with them. A paper-faithful Lemma 6.1
  "for a scheme" (orbits through the scheme's presentation, so the automorphisms commute) is not in the repo.
- Planned restatement (interpretation): the positive-axis part of Claim 11.10 takes Prop 11.7's `G_L` scheme
  (`proposition_11_7` output, i.e. `GLSchemeData` without `fresh`) with `μ ∈ W.eligible`; `SameOrbit` becomes
  `W.DiagramEq` over the reserved parameters (an equivalence, so `infra_11_10_orbit_equiv` is trivial);
  `exists_treeScale_of_strongLimit` takes a lower bound for χ; `orbit_bound` is then general Lemma 6.1 for `W` and
  `separating` is general Theorem 6.6 for `W`.

### `GLCategoricalAt` is categoricity by isomorphisms of G_L (Dec 8) — interpretation, NOT a repair of the English proof
- Paper: aec.tex 447 "The class is categorical in κ if it has a model of cardinality κ and all its models of that
  cardinality are isomorphic"; Theorem 11.9(1), 4471 "an isomorphism e_∅ : X_∅ ≃ Y_∅ and arbitrary bijections between
  the chosen nonroot pieces of X and Y extend to a system isomorphism X ≃ Y. In particular G_L is categorical at these
  levels"; 4426 (Prop 11.7) "with its actual system isomorphisms and its arrows from Definition 11.1"; 4332 "The basis
  partition witnesses the definition; it is not named in the system structure"; 4338 arrows.
- Old: `GLCategoricalAt` asked for a vertex-bijective piece-preserving `GeometricArrow` (named pieces into named
  pieces). That is stronger than categoricity of `G_L`: Theorem 11.9(1) only yields a `PointedSystemMap` and the proof
  replaces the target root basis (4480 "If an auxiliary root basis has been chosen, replace the target root basis by its
  image under the prescribed root isomorphism; Lemma 11.4 permits that replacement").
- New: `∃ f : PointedSystemMap PX PY, ∀ t, Function.Bijective (f.onVertex t)` (`AEC/Section11/PointedSystem.lean`).
- Users: Prop 11.7 (`infra_11_7_objects`/`_remaining`/`proposition_11_7`/`infra_11_7_assemble`), Claim 11.10
  (`infra_11_10_zero`, `_remaining`, `_separating`, `_tree`, `_orbit_bound`), Claim 11.12 (all `infra_11_12_*`) take it as
  a hypothesis and only pass it on; no proof unfolded it, so no call site changed. Note for the 11.10 positive-axis
  work: `hcat` now yields a `PointedSystemMap` iso.

### Claim 11.10's positive axes restated on Proposition 11.7's `G_L` (Dec 8) — interpretation, NOT a repair
Carries out the plan of the fidelity check above (618b9e7).
- Paper: aec.tex 4482 "Refine the levels using Proposition 11.7. All the one-dimensional calculus and
  dominated-hull results are then available for G_L"; 4488 "Bounded testing gives a bounded tuple f from X such
  that D(f, b^0) ≠ D(f, b^1)"; 4490 "Choose a cardinal χ < µ large enough for the orbit bound at arity |f|, for
  the finite tuple lengths, and for the template labels, with χ^{|f|+ℵ₀} = χ"; 4502 "Thus the 2^ϵ images of f
  lie in different orbits over the fixed set of at most χ reserved coordinates. The parameter-orbit bound of
  Lemma 6.1, applied to the working scheme, is χ at these arities"; 4553 "It remains to prove the second
  assertion for a fixed shape L whose first assertion has now been established".
- `GLSchemeBase` (new, `AEC/Section11/GLSchemeBase.lean`): the Proposition 11.7 fields of `GLSchemeData`
  (faces, uniformity, every pointed uniform system an object, arrows = Definition 11.1 arrows). `GLSchemeData`
  now `extends GLSchemeBase` by `fresh`; its users are unchanged. The positive-axis proof uses the base, so it
  does not presuppose Claim 11.10.
- `claim_11_10` (and `infra_11_10_assemble`, `infra_11_10_remaining`) is now a conjunction: zero axes as before
  (levels of Proposition 10.7, `GLCategoricalAt`), and for every working package `W` with a `GLSchemeBase` at
  `n ≠ 0` an eligible subclass `T` of `W.eligible` on which `ClassifyExtend D n L μ` (Theorem 11.9's first
  assertion for the shape, the induction hypothesis of 4553, used by the tree at 4500) gives
  `FreshUniqueness`. No consumer of `claim_11_10` itself exists yet; 11.11/11.13 use `GLSchemeData.fresh`.
- Orbits are `W.DiagramEq` of `f_W ⌢ c` in the common object `U` (`OrbitFamily`, `Claim1110Pos.lean`).
  `SameOrbit` (piece-preserving pointed automorphisms), its arrow algebra (`GeometricArrow.refl/comp/symm`),
  `DiagramsDiffer`, `BaseTuple/ParamTuple/MarkTuple` are removed; `infra_11_10_orbit_equiv` is deleted
  (obsolete: symmetry/transitivity are `W.diagram_symm/diagram_trans`, used in `orbitFamily_overflow`).
- `TreeScale` has a bounded infinite arity `σ = |f| + ℵ₀` (f from bounded testing need not be finite) and
  `exists_treeScale_of_strongLimit` takes a lower bound `lo < μ` for `χ` (4490 "large enough").
- `infra_11_10_orbit_bound`: Lemma 6.1 for `W` at an eligible level, `χ > |labels| + σ` (Lemma 6.1's
  `χ > b + σ`, b = the template labels of the presentation `TermPresentationData`).
- `infra_11_10_separating`: Theorem 6.6 in `W`: on an eligible subclass, a bounded `τ0 < μ` such that different
  `G_L` types of finite tuples over `X` (objects and scheme arrows agreeing with the pointed geometric arrows)
  are told apart by the `D`-diagrams `typeJoint` with some query of size `≤ τ0`. Will cite
  `infra_79s_id_testing` (Section 7 agent's node).
- `infra_11_10_tree`: same objects; outputs an `OrbitFamily` with `2^ε` branches separated by `W`-diagrams.
- New stub `infra_11_10_strong_part`: the strong limits of an eligible subclass are an eligible subclass of it
  (the tree needs `2^χ < µ`, 4490).
- Pointed geometric arrows are Definition 11.1 arrows: `GeometricArrow.toPointedSystemMap` (named pieces are a
  witnessing partition).

### `general_lemma_6_1_scheme` pre-decomposed (Dec 8)
- Lemma 6.1 (aec.tex 2578) for any working scheme, including shapes with specified maps such as `G_L`: at every
  eligible level `μ > χ`, `σ`-tuples have at most `χ` diagrams over `≤ χ` parameters, when `χ > b + σ`,
  `χ^σ = χ` and `b` bounds the labels of the presentation data `Pd : TermPresentationData W` ("the template
  labels", 4490; 3642 "fix a sufficiently large bounded cardinal χ = χ^{|v|+ℵ₀}, larger than the label and
  testing bounds").
- Proof through the presentation (no Lemma 4.5): the object is structurally isomorphic to a well-ordered
  presentation `F(I)` (5.2(2)); a tuple's terms have a profile over the support `P` of the parameter terms
  (labels; for each position the least element of `P` above it and whether it is in `P`; the mutual order of
  the positions) — 3642 "A profile records the labels of v, its ordered supports, and their comparisons with the
  chosen representations of the projected parameters under consideration. There are at most χ profiles over at
  most χ parameters." Equal profiles give an order embedding fixing `P` (`infra_61s_profile_embed`), hence equal
  diagrams by naturality (2105, `infra_61s_same_profile_diag`); `diagram_iso` carries this back to the object.
- Compared with `lemma_6_1` (`WorkingScheme.exists_parameter_orbit_reps`): that version uses vertexwise
  automorphisms from Lemma 4.5 and so needs `hedge` (no specified maps), categoricity at the levels and
  `AssemblesStructIso`; order embeddings of a presentation commute with the specified maps by construction.
- Stubs: `infra_61s_profile_card`, `infra_61s_profile_embed`, `infra_61s_same_profile_diag`; the assembly
  `general_lemma_6_1_scheme` has no own sorry.

### Lemma 11.5 restated with all its clauses (Dec 8) — interpretation, NOT a repair of the English proof
- Paper: aec.tex 4362–4364 "Arrows compose and satisfy coherence. Same-level chains of total size the level have
  unions in G_L, with the common-upperbound clause also for arrows into a larger eligible level. Restriction to any
  subset of axes preserves systems and arrows. If L' = L ∪ {s ∪ {k}: s ∈ Q}, splitting off the last axis identifies a
  system of shape L' with an arrow X → Y in G_L such that the complementary piece at s has size µ for s ∈ Q and is
  empty for s ∉ Q." Proof 4366–4373.
- Old Lean `lemma_11_5`: composition of piece-preserving `GeometricArrow`s only (kept, renamed
  `GeometricArrow.exists_comp`). Theorem 11.9's step (4480 "This produces the desired isomorphism of the two-layer
  systems by Lemma 11.5") needs the last-axis clause, which was missing.
- New `lemma_11_5 … : ∃ θ, ∀ μ ≥ θ, …` (4316 "All model sizes exceed the threshold of Corollary 10.10"), objects of
  `G_L` = pointed systems uniform at µ (4332), arrows = `PointedSystemMap` (4338). Clauses (`AEC/Section11/Lemma115.lean`):
  `Lemma115Comp`, `Lemma115Coherence`, `Lemma115Union` (well-ordered chain of size ≤ µ; union uniform at µ, covered by
  the stages; common upper bound at any ν ≥ µ), `Lemma115Restrict` (axes = image of an order embedding, "with the
  inherited order", Lemma 11.2), `Lemma115Split` / `Lemma115Glue` (the two directions of the identification; layers
  `lowerLayer` X_s = Z_s, `upperLayer` Y_s = Z_{s∪{k}}, pieces "combining H_s with H_{s∪{k}} when s ∈ Q", 4372), and
  `Lemma115Maps` (the identification on maps with chosen pieces, as Theorem 11.9(2) chooses them, 4473).
- Stubs: `infra_11_5_comp`, `_coherence`, `_union`, `_restrict`, `_split`, `_glue`, `_maps`.

### Lemma 10.1 restated with the tied free lift; pre-decomposed (Dec 8) — interpretation, NOT a repair of the English proof
- Paper: aec.tex 3986 "Let p be a nonalgebraic singleton type over an object A of a working scheme. Its free lift over
  an extension B is nonalgebraic. The same assertion holds for a mixed arrow whenever the input arity and the testing
  bounds lie below the smaller level"; proof 3988 "Suppose that the free lift were realized by c ∈ B. Include equality
  with c among its tests. To evaluate that test, the free-extension construction moves c into A, over enough of the
  chosen approximations for p. Its value is then the value of equality with an element of A. Every such equality has
  value false for p, whereas equality with its alleged realization c has value true. This contradicts the evaluation
  rule in Theorem 6.10"; Theorem 6.10 (2710) "it is computed by transporting sufficiently long approximations in A ...
  in a mixed-level use the costs must remain below the level of A".
- Old: hypothesis `IsFreeLift p q f hf e`, the untied notion, vacuous (`AEC/Audit/FreeFromVacuous.lean`): any `q` with
  the right restriction type passes, including a realized one, so the old statement was false.
- New (`lemma_10_1`, `infra_10_1_assemble`, `_remaining`, `_moved_realization`): `A` at level `ν`, `B` at `μ ≥ ν`
  (`ν = μ` is the one-level case), the free lift is `General.IsTiedFreeMixed f p qB e` (queries below `ν`, the
  "testing bounds below the smaller level") with a sufficiently long approximation sequence `seq` for `p`
  (`seq.τ + ℵ₀ < #seq.κIndex`) of query size `≥ 1` (the one test "equality with c").
- Board: the paper's proof cites only Theorem 6.10. Edges `theorem_9_8 → infra_10_1_assemble` and
  `infra_10_product_axioms → infra_10_1_assemble` dropped (neither is cited at 3988; products are Section 10.4 onward);
  `theorem_6_10 → infra_10_1_moved_realization` added.
- Stubs: `infra_10_1_diag_eq_transfer` (equal diagrams of bounded lists agree on equalities of entries),
  `infra_10_1_move` (general-scheme move of a bounded query from `B` into `A`: saturation then homogeneity),
  `infra_10_1_move_query` (one move over the concatenated sequence is a sequence-move); `_moved_realization` is the
  evaluation of the tied lift on the one-point query `c`.

### Claim 11.10 positive axes: Convention 5.3 supply hypothesis added (Dec 8, interpretation, not a repair)
- The positive-axis part of `claim_11_10` / `infra_11_10_assemble` / `infra_11_10_remaining` asserts an eligible
  subclass of `W.eligible` for `G_L`. That is impossible for an arbitrary unbounded `W.eligible` (e.g. only
  successor cardinals), so the restatement of 5270a04 was unprovable as it stood. Added the paper's standing
  hypothesis `∃ T5, EligibleSubclass W.eligible T5`: aec.tex 2130 "The input eligible class S must contain a
  fixed definable unbounded subclass T closed under suprema of strictly increasing countable sequences ...
  arbitrary unboundedness of S does not imply it"; 2555/2802 "We retain the eligible-subclass hypothesis of
  Convention 5.3". Section 8 and Proposition 10.7 take the same hypothesis (`hElig`, `hT5`).
- `infra_11_10_separating` is now assembled (no own sorry): same-level Theorem 6.6 (`infra_79s_testing_level`, in
  `infra_79s_id_testing.lean`, not edited) gives an amalgam at `μ` identifying the fresh tuples when all bounded
  queries agree; the new stub `infra_11_10_sep_bridge` reads that amalgam as a common pointed geometric type in
  `G_L` (`permitted_iff`: permitted arrows are Definition 11.1 arrows; `uniform`).

### Claim 11.12 restated for G_L; `infra_11_12_finite_bound` per aec.tex 4528–4534 (Dec 8) — interpretation, NOT a repair of the English proof
- Paper: aec.tex 4524 "Claim 11.12 (Bounded rank cost and chosen coordinates). Let X → Y be an arrow. A finite tuple d
  of Y is contained in a subextension X → U → Y whose complementary pieces have finite sizes ..."; proof 4528 "For
  finite d, take an all-dominated object over X + d and embed it into Y by Proposition 7.5. Call its image U. Suppose
  one complementary piece of U is infinite. ... Therefore every complementary piece of U is finite"; 4482 "Refine the
  levels using Proposition 11.7. All the one-dimensional calculus and dominated-hull results are then available for
  G_L. The rest of the proof is given in four claims".
- Old: `claim_11_12` and its stubs were stated for all levels `μ ≥ μ0` with only `GLCategoricalAt`, over bare
  `GeometricSystem`s, not for the scheme `G_L`; `infra_11_12_finite_bound` assumed the conclusion of the chain step
  (an infinite piece has a fresh sequence) and concluded finiteness, with no tuple `d` and no all-dominated `U`
  (under-stated: nothing in it can yield the contradiction).
- New (`AEC/Section11/Claim1112.lean`): as Claims 11.11/11.13, `claim_11_12` takes `GLSchemeData W D n L` and returns
  an `EligibleSubclass W.eligible T` on which `FiniteRankCost`, `BoundedRankCost`, `ChosenRankCost` hold. Objects are
  scheme objects at level `μ ∈ T` with their pointed faces; a subextension `X → U → Y` is `GLSubextension`: scheme arrows
  composing to the given one, faces agreeing with geometric arrows, pointed, `U → Y` reflects the chosen pieces,
  `extra` the complementary pieces of `X → U`. `UniformAt` hypotheses dropped (objects of `G_L` at level `μ`).
- `infra_11_12_finite_bound` (`FiniteComplementBound`): `X → U → Y`, a finite tuple `dU` in `U` with `U` all-dominated
  over `X + d` (`AllDominated sg hsg ι dU`) ⇒ every complementary piece of `U` is finite. Proved by contradiction from:
  `infra_11_12_finite_chain` (re-stated as the pure geometric step "Choose a sequence (a_i : i < ω) from that piece.
  It is jointly fresh", still proved), `infra_11_12_fb_product` (4530–4534: Theorem 7.13 chain inside `U`, Prop 6.13
  at cofinality ω, Prop 6.12 base change ⇒ `General.IsProductTied` of `a_k` and `d` over `X`),
  `infra_11_12_fb_dominated` (4534 "Domination of U over X + d now makes tp(a_n/U) free from X": the realized type
  `selfTuple U a_k` is `General.IsTiedFree` over `singleOver X a_k`), `infra_11_12_fb_contra` (4534 "This is
  impossible by Claim 11.11": `FreeLiftFresh` along `X → U`).
- `infra_11_12_finite_hull` (`FiniteHullEmbeds`): the hull of Proposition 7.5 / Theorem 7.9 in `G_L` with `dU` over `d`.
  `infra_11_12_finite` = hull + bound (proved glue). `infra_11_12_bounded` takes the first assertion
  (4536 "include its entries successively by this finite construction"), `infra_11_12_chosen` the second (4538
  "Starting with a bounded-rank subextension containing d"). `infra_11_12_remaining` refines Claim 11.11's levels in
  that order (proved glue).
- Board: paper citations added: `general_proposition_7_5_scheme_embed → infra_11_12_finite_hull`;
  `general_theorem_7_13_scheme`, `proposition_6_13`, `proposition_6_12 → infra_11_12_fb_product`.

### `infra_11_12_fb_dominated` is Proposition 7.5(3) for `G_L` (Dec 8) — finding, no statement change
- aec.tex 4534 "Domination of U over X + d now makes tp(a_n/U) free from X" is exactly Prop 7.5(3), 2888 "In an actual
  coupling, if a bounded tuple x has product with b over X, then tp(x/Y) is free from X" (Y = U all-dominated over
  X + d, b = d, x = a_n). The repo proves 7.5(3) only for single-model schemes (`general_75_product_free`,
  `proposition_7_5_product_free`, `oneVertexShape`, `W = C.P.scheme`). An any-scheme Prop 7.5(3) (proof 2888: symmetry,
  type-identifying amalgamation, Lemma 7.2, testing theorem) is not on the board; it belongs to the Section 7 general
  port. Once it exists, `infra_11_12_fb_dominated` is an instance of it at the levels of `G_L`.

### `infra_11_10_tree` pre-decomposed (Dec 8)
- `infra_11_10_tree` is assembled (no own sorry) from the stub `infra_11_10_tree_leaves`: aec.tex 4502 "Two different
  branches first separate at a level η; preservation of diagrams along their arrows gives different values of
  D(f_W, c_η) after the two leaf isomorphisms. Thus the 2^ϵ images of f lie in different orbits over the fixed set of
  at most χ reserved coordinates." Branches are `ε.out → Bool` (2^ε of them); the reserved parameters are
  `ε.out × Fin k` (at most χ); separation restricts a `D`-diagram to `(c_η, f)` (`diagramEq_precomp`).
- `infra_11_10_tree_leaves` (open) carries 4494-4500: the tree of extensions at level µ, rich leaves, the common U
  with reserved `c_η`, and the leaf isomorphisms W ≃ U; its conclusion is what the leaf isomorphism gives on
  diagrams: for each branch b and level η, `D(c_η, f_b) = D(b^{b η}, f)` (4494 "their diagrams with f have the two
  specified different values"). Interpretation, not a repair. Further split (tree build 4494-4496; common U 4498;
  leaf isomorphism 4500) still to do.


### claim_11_12 second restatement (Dec 8) — REPAIR OF ENGLISH PROOF formalization (statement fidelity)
aec.tex 4524: "Let X → Y be an arrow. A finite tuple d of Y is contained in a subextension X → U → Y whose complementary pieces have finite sizes." The arrows of G_L are those of Definition 11.1 (aec.tex 4338), which do not name partitions (`PointedSystemMap`). The previous statement made `X → Y` and `U → Y` piece-preserving `GeometricArrow`s with `U → Y` reflecting pieces; then the proof's "Call its image U" (4528) would need Y's pieces restricted to the hull to span it, which the paper does not claim (it only claims that, with specified pieces, the subextension *can be chosen* inside them, 4526/4538–4542, proved from the first two assertions). Interpretation now: `f`, `h` are `PointedSystemMap`s agreeing with the scheme arrows (`SchemeFacesAgreeP`); `g : X → U` is a pointed `GeometricArrow` and `extra` its complementary pieces; `U → Y` factors `f`. Clause 3: "specified pieces of Y extend those of X" = a witnessing partition `Q` of `Y` with `f '' pieces(X) ⊆ Q`; conclusion `h '' extra ⊆ Q \ f '' pieces(X)`.
### infra_11_12_finite_hull decomposition (Dec 8)
Glue of `infra_11_12_fh_scheme` (4528 "take an all-dominated object over X + d and embed it into Y by Proposition 7.5") and `infra_11_12_fh_image` (4528 "Call its image U"; interpretation: U is the G_L object (4332 realize) on Z's system with pieces extending those of X).

### Lemma 11.5 glue: plan for `infra_11_5_glue_pointed` (Dec 8) — not yet filled

`infra_11_5_glue_system` (281d021) builds the glued system `Z` (lower layer = image of `X` in `Y`,
identified with `X` by `a s`; upper layer `Y` via `b s`), aec.tex 4372. The remaining stub
`infra_11_5_glue_pointed` should be filled as follows (fill only, no statement change):
- copies: `copy t := (Z.le (castUp n ∅ ⊆ t)).comp ((a ∅).toEmbedding.comp (PX.copy ∅))`.
  `copy_strong`: `PX.copy_strong ∅`, `strong_of_equiv K (a ∅) (X.inK ∅)`, `Z.le_strong`.
  `copy_delta`: `D.Delta_strong` twice from `PX.copy_delta ∅`. `copy_comm`: `Z.le_trans`.
- identities: `copy (castUp s) = (a s).toEmbedding.comp (PX.copy s)` (from the `a`/`le`
  compatibility and `PX.copy_comm`); `copy (withLast s) = (b s).toEmbedding.comp (PY.copy s)` (from
  `hfP`, the layer-map identity `b s (f x) = Z.layerMap (a s x)`, and `Z.le_trans`). The first gives
  the conclusion `a s (PX.copy s c) = PZ.copy (castUp n s) c`.
- every `t` is `castUp n (toOld n t)` or `withLast n (toOld n t)`; `inP_eq`/`indep_eq` transport
  along the isomorphisms with `point_image` (both directions, via `e.symm`) and
  `pointIndep_map_iff` (aec.tex 4031 relative closedness; `hcard : D.lam0 ≤ card` from the copy of
  `M₀` being injective and `D.card_eq`).
- top: `withLast n univ = univ`; `ι := (Z.le _).comp (b univ).toEmbedding : Y_univ ≅ Z_univ`
  (bijective by `Glue115.le_surjective`). Pieces of `Z` in the top are `ι '' (Y.le _ '' (f '' H_s))`
  at `castUp s` and `ι '' (Y.le _ '' C_s)` at `withLast s`. `piece_disjoint` then follows from
  `PY.piece_disjoint`, `f.extends_piece` and `(hC s hs).1`; `piece_indep` from `PY.piece_indep`
  pulled back along `ι` and `pointIndep_map_iff` (with `ι ∘ PY.copy univ = copy univ`).

### Lemma 11.4 restated with all three assertions (Dec 8) — interpretation, NOT a repair
- Paper (aec.tex 4354–4356): "Suppose X is a geometric system. For each active s, choose any basis
  B_s of P(X_s) over D_s(X). Then the B_s form a witnessing partition for X. A componentwise strong
  system embedding is an arrow precisely when it preserves the relative independence in Definition
  11.1. For an arrow, every witnessing partition of its domain extends to one of its codomain."
- The Lean `lemma_11_4` only said that a piece-preserving `GeometricArrow` maps pieces into pieces
  and relative spans into relative spans (kept as `GeometricArrow.image_relativeSpan`).
- New `AEC/Section11/Lemma114.lean`: `GeometricSystem.IndepOver` (F ⊆ P(X_t), disjoint from D_t(X),
  every finite part independent together with every finite independent part of D_t(X): relative
  independence in the pregeometry of Theorem 10.5), `IsRelBasis` (relatively independent and spans
  P(X_t) with D_t(X)), `replacePiece`, `PointedSystemEmb` ("componentwise strong system embedding",
  pointed), `IsArrow` (4338: a witnessing partition extends), `PreservesRelIndep` (4338 "each finite
  tuple from P(X_t) independent over D_t(X) remains independent over D_t(Y)"), and the three clauses
  `Lemma114Replace`, `Lemma114Criterion`, `Lemma114Extend`, for pointed systems whose vertices have
  size ≥ λ₀ (4316 "All model sizes exceed the threshold of Corollary 10.10").
- Stubs, following the proof (4358–4364): `infra_11_4_lower_span` (D_s = cl of lower pieces),
  `infra_11_4_replace_one` (one replacement), `infra_11_4_assemble` (first assertion),
  `infra_11_4_piece_relbasis`, `infra_11_4_extend_relbasis`, `infra_11_4_criterion_fwd`,
  `infra_11_4_extend_of_preserves`. `lemma_11_4` is assembled from them (the converse of the
  criterion and the third assertion both come from `extend_of_preserves`).

### `infra_11_10_tree_leaves` pre-decomposed; rich extension and complementary rank defined (Dec 8)
- New definitions (interpretation, not a repair): `GeometricArrow.complementaryPiece/complementaryRank/RootRich`
  (AEC/Section11/GLComplementaryRank.lean) and `GeometricArrow.IsRichExtension` (AEC/Section11/GLRichExtension.lean).
  aec.tex has no separate definition of "rich"; grep finds only 4496 "At every leaf make a further rich extension by
  Proposition 11.6, so that the root has complementary rank µ over the original X_∅", 4498 "make a rich extension",
  4504 "the rich extensions of Proposition 11.6", and Lemma 5.5's unrelated "rich padded orders". A rich extension is
  Proposition 11.6(3) (4399 "an extension by an arrow gaining µ independent complementary coordinates at every active
  label simultaneously"); complementary pieces are Proposition 11.6(4) (4400 "H_s^Y = H_s^X ∪˙ C_s^Y. The sets C_s^Y
  are its complementary pieces"); "complementary rank µ" at the root is `#C_∅^Y = µ` (pieces are independent, so
  the size is the rank). ∅ is active (Lemma 11.2, 4342 "An admissible family contains ∅").
- `infra_11_10_tree_leaves` is assembled (no own sorry) from three stubs: `infra_11_10_tb_build` (4494-4496),
  `infra_11_10_tb_common` (4498), `infra_11_10_tb_leaf_iso` (4500). The leaf isomorphisms are permitted arrows,
  which preserve diagrams (Definition 5.2(3)).
- Hypothesis `hamal0 : ClassifyAmalgam D 0 {∅} μ` added to the positive part of Claim 11.10 (and the tree nodes):
  4500 "The already proved second assertion for zero axes gives an isomorphism W_∅ ≃ U_∅ over X_∅"; like `hext`
  (4553 "a fixed shape L whose first assertion has now been established") it is an earlier stage of the induction
  on axes of Theorem 11.9 (4549-4557). Interpretation, not a repair.

### `infra_79s_mixed_amalgam` deleted; Theorem 6.6 for a host above the base level via Corollary 6.7 (Dec 8) — interpretation, NOT a repair
- Fidelity check. The leaf asserted amalgamation of a level-a base with extensions at levels b, c ≤ l, e.g. two level-l hosts over a level-ν base. The paper never asserts this: aec.tex 457 "No amalgamation, joint embedding, ... hypothesis is assumed"; 2643 Theorem 6.6 "At sufficiently closed levels, C has amalgamation" is amalgamation inside one level (A → B₀, B₁ arrows of C_µ); 2904 "Type-identifying amalgamation brings W and the actual coupling into a common extension" is at one level by the standing convention 2802 "All objects and extensions in a displayed type are at one eligible level, unless a change of level is stated". The only cross-level statement is Corollary 6.7 (2664): "Let ν < µ be sufficiently closed eligible levels. If A → B are ν-objects and A → N is an arrow into a µ-object, then there is an arrow B → N extending the given arrow on A", and 2802 "A type over an object at a smaller eligible level is computed in a section of that level; Corollary 6.7 makes this independent of the section". So only one host may lie above the base level.
- `infra_79s_id_testing` restated: `r1` hosted at level `l`, `r2` hosted at the base level `ν` (was: both at `l`). Proof: level-ν section of r1's host (2916), same-level Theorem 6.6 (`infra_79s_testing_level`, 2643) on the section and r2, then Corollary 6.7 embeds the level-ν amalgam into r1's host over the section; when ν = l, Theorem 6.6 directly.
- New leaf `infra_67s_realize_larger`: the first assertion of Corollary 6.7 for an arbitrary working scheme (2664), at the levels of an eligible subclass of T5. Paper-stated; the single-model form is `corollary_6_7`.
- `infra_79s_identify` re-proved without comparing two level-λ hosts (aec.tex 3026 "The retained anchors and bounded diagram homogeneity identify its marginal with the original p"): the anchor diagrams (`infra_79s_anchor_transport`) and the section identification (`infra_79s_id_section`, read as diagrams by `infra_79s_diagramEq_of_sameGalois`) give agreement of `tp(bU/ι X)` (level λ) with the level-ν tuple `b'` over `φ` on small queries; restated `infra_79s_id_testing` identifies them; `infra_79s_galois_trans` (middle host at λ) composes with `p`. Statement of `infra_79s_identify` unchanged.
- Board edges (owner item 2): the paper cites Proposition 7.8 once in the 7.9 proof, aec.tex 3010 "Apply Proposition 7.8 at level λ with θ = ν. We obtain a pair A ≤ U of level λ such that every tuple of length at most ν in U, jointly with b, has isolation relative to b over A"; that sentence is the step `infra_79s_lift_isolate`, which keeps the edge general_proposition_7_8_scheme → infra_79s_lift_isolate. The text has no step "transitivity of types" or "tied freeness is a property of the type" and does not cite 7.8 for them; the phrase "Proposition 7.8 realizes the lifted type itself" in the old details of `infra_79s_galois_trans`/`infra_79s_tied_type` was a decomposition gloss, not paper text (grep finds no such sentence). So the removal of 7.8 → galois_trans and 7.8 → tied_type stands, and their details are corrected.

### `general_proposition_7_5_scheme_product_free` (Proposition 7.5 (3), any scheme) stated and pre-decomposed (Dec 8) — interpretation, NOT a repair
- Paper: aec.tex 2888 "In an actual coupling, if a bounded tuple x has product with b over X, then tp(x/Y) is free from X"; proof 2904 "For the third assertion, use symmetry and the definition of product to choose a model W ≥ X containing x over which b is free from X. Type-identifying amalgamation brings W and the actual coupling into a common extension, identifying x and b over X. For every bounded c in Y, Lemma 7.2 says that (b, c)/W is free from X. Hence x and (b, c) have product over X. Symmetry and projection give the free evaluation of x on every bounded test c from Y. The testing theorem identifies tp(x/Y) with the free lift of tp(x/X)."
- Statement: general form of `general_75_product_free` (single-model): eligible subclass T of T5; `Y` all-dominated over `X + b` (Def 7.4), `x` hosted at the level of `Y` ("actual coupling", 2802 one level), `#x.idx < μ` ("bounded"), tied product (`General.IsProductTied`) ⇒ `General.IsTiedFreeMixed f (x ↾ X) x`.
- Stubs (proof of the assembly is filled): `infra_75s_pf_tests` (testing theorem, 2904 last sentence; Theorem 6.6 and the tied free lift of Theorem 6.10), `infra_75s_pf_product` (steps up to "Hence x and (b, c) have product over X", cites Lemma 7.2 = `general_lemma_7_2`, already any-scheme), `infra_75s_pf_project` ("Symmetry and projection give the free evaluation").
- Board: edge general_proposition_7_5_scheme_product_free → infra_11_12_fb_dominated (4534 "Domination of U over X + d now makes tp(a_n/U) free from X" is 7.5(3) for G_L); general_lemma_7_2 → infra_75s_pf_product; general_theorem_6_6 → infra_75s_pf_tests.

### `general_theorem_6_10_scheme` (Theorem 6.10, any scheme, mixed levels) stated and pre-decomposed (Dec 8) — interpretation, NOT a repair
- Paper: aec.tex 2710 "Let A → B be an arrow at a sufficiently closed level and let p = tp(v/A), where |v| ≤ σ. There is a specified actual type p_B over B, called its free lift, extending p. At every desired query size whose approximation and testing costs are bounded at the originating level, it is computed by transporting sufficiently long approximations in A. ... in a mixed-level use the costs must remain below the level of A."
- Free lift = `General.IsTiedFreeMixed` (answers computed by transporting approximation sequences). "Extending p" = agreement of diagrams over queries in A below the level of A, as in the single-model `infra_78_tied_free_lift_mixed` (2802: a type over a smaller-level object is computed at that level). `p` is hosted at the level of A (2802 "All objects and extensions in a displayed type are at one eligible level").
- Stubs `infra_610s_exist` (existence) and `infra_610s_unique` ("a specified actual type": two tied free lifts have one type over B); the assembly is filled. Transitivity is not part of 2710's statement and is not added.
- Board: general_theorem_6_10_scheme → infra_79s_lift_free, infra_79s_lift_continuity (2928 "to which p is freely lifted"), infra_79s_m76_marginal / infra_79s_m76_approx (2920 "Lift q_{A'} freely to B"), infra_75s_pf_tests (2904 "the free lift of tp(x/X)").
- Fidelity finding (not yet changed): `infra_79s_lift_free` asks `SameGaloisType qA (lift ↾ A)` for `qA` hosted at an arbitrary level; with `qA.ν = ν` it follows from `infra_610s_exist` and the restated `infra_79s_id_testing` (Corollary 6.7), but an arbitrary-level host needs Corollary 6.7 at a level that need not be sufficiently closed. Its source is `general_theorem_7_9_scheme`, whose `p` may be hosted at any level; aec.tex 3008 "every finite-tuple type p = tp(b/X) has an all-dominated realization: there is Y ≥ X ... realizing p" with 2802 puts p at the level of X. The faithful fix is `p.ν = μ` in Theorem 7.9's existence clauses and in `infra_79s_lift`/`lift_isolate`/`identify`/`galois_trans` callers, with `infra_82_finite_realization` and its users following.

### Claim 11.10 positive axes: G_L categoricity hypothesis; rich extensions threaded (Dec 8, interpretation, not a repair)
- Positive part now assumes `GLCategoricalAt D n L μ`, the same form as its zero-axis part and Proposition 11.7's
  `hcat`. Ambient assumption of Section 11: aec.tex 4318 "We first prove structural and presentation assertions
  without assuming categoricity of systems. The classification argument then proceeds by the number of axes. Its
  first assertion extends a root isomorphism and prescribed bijections of the other basis pieces; this gives
  categoricity for the current shape. That categoricity supplies the working package used to prove the second
  assertion"; 4471 "In particular G_L is categorical at these levels"; Claim 11.10's own use, 4498 "present any
  system and make a rich extension, transporting it over X using categoricity".
- New def `RichExtensionsAt D n L μ` (GLRichExtension.lean): every pointed system uniform at µ has a rich extension
  at µ. New stub `infra_11_10_tbc_rich` (∃ µ0, at µ ≥ µ0 with G_L categorical, `RichExtensionsAt`), citing
  Proposition 11.6(3) (4399) and the transport of 4498; `infra_11_10_remaining` tails its levels above that µ0
  and passes `hrich` to the tree, the leaves, `tb_build` and `tb_common`.
- `infra_75s_pf_tests` DONE modulo `infra_610s_exist` (aec.tex 2904 "The testing theorem identifies tp(x/Y) with the free lift of tp(x/X)"): take the tied free lift qB of q↾A (Theorem 6.10, 2710), test size τ0 = g(max σ ℵ₀) of the testing tail; agreement on tests ≤ τ0 gives SameGaloisType qB q by same-level Theorem 6.6 (`infra_79s_testing_level`, 2643), and tied freeness moves along the Galois identification (`infra_79s_tiedFreeMixed_right_congr`). Interpretation only, no repair.

### `infra_11_12_bounded` pre-decomposed (Dec 8) — interpretation, NOT a repair
- aec.tex 4536: "For a bounded list of cardinality τ, include its entries successively by this finite
  construction, with the preceding subextension as base, and take unions at limit stages. There are
  finitely many labels. At most τ finite increments therefore add at most κ = max(τ, ℵ₀) < µ
  coordinates in total. All objects continue to have size µ, and their unions have total size µ."
- New `Claim1112Bounded.lean`: a stage is a `G_L` subextension `X → U → Y` (`GLSubext`); a later stage
  (`GLSubext.Le`) is a piece-preserving arrow `U → U'` over `Y` carrying the earlier complementary
  pieces into the later ones ("with the preceding subextension as base").
- Stubs: `infra_11_12_bd_succ` (the finite assertion applied to `U → Y` and the next entry; new
  complementary pieces finite), `infra_11_12_bd_limit` (a well-ordered chain of fewer than µ stages
  has an upper stage whose complementary pieces are the union of the earlier ones; cites Lemma 11.5's
  union clause, edge from `infra_11_5_union`, 4362/4368/4370), `infra_11_12_bd_recursion` (recursion
  along a well-order of the entries, union before each entry, then the entry; finitely many labels
  bound the total by κ). `infra_11_12_bounded` is assembled from them.
- Note for `infra_11_5_union`'s owner: `Lemma115Union` names no pieces of the union; the limit step
  needs the union's pieces to be the union of the stages' pieces (4368 "take their unions at limit
  stages"), so `infra_11_12_bd_limit` keeps that clause itself.

### Theorem 7.9 (any scheme): the type p is at X's level (Dec 8) — interpretation, NOT a repair
- aec.tex 3008 "every finite-tuple type p = tp(b/X) has an all-dominated realization: there is Y ≥ X all-dominated over X + b realizing p", read with 2802 "All objects and extensions in a displayed type are at one eligible level, unless a change of level is stated". The existence clauses of `general_theorem_7_9_scheme` (and `_exists`) now take `p.ν = μ`; the embedding clause is unchanged.
- Threaded: `infra_79s_lift_isolate` (`p.ν ≤ l` → `p.ν = ν`), `infra_79s_lift` (new `p.ν = ν`), `infra_79s_lift_free` (new `qA.ν = ν`, which is what `infra_610s_exist` needs), `infra_79s_identify` (`p.ν ≤ l` → `p.ν = ν`). `infra_79s_galois_trans` keeps its general hypotheses `p.ν ≤ l`, `r2.ν ≤ l` (a composition lemma; it is applied with `p.ν = ν ≤ l`).
- Users: `GeneralTheorem713Scheme` passes `rfl` (`TupleList.whole` is hosted at the list's level). `infra_82_finite_realization` takes `p.ν = μ`; `infra_82_exists_eligible` gets it from a new field `StationaryPrescription.assign_level` (aec.tex 3556 "A stationary finite prescription for C assigns to every object X a type p_X of a finite tuple", read with 2802 as a type computed at X's level; interpretation). The only constructor, `zeroPrescription` (Section 9), inherits it.
- `infra_79s_lift_free` DONE modulo `infra_610s_exist` (aec.tex 3010 "lift the type to a level-λ base by a presentation arrow"; 2920 "Lift q_{A'} freely to B"): the tied free lift qB of qA along f (Theorem 6.10, 2710), realized in its level-l host (Y := host, g := incl); "extending p" (bounded diagrams over A agree) plus `infra_79s_id_testing` (2802 "A type over an object at a smaller eligible level is computed in a section of that level; Corollary 6.7 makes this independent of the section") gives SameGaloisType qA (lift ↾ A). Interpretation only (qA.ν = ν), no repair.

### Proposition 11.6 restated with all its clauses (Dec 8) — interpretation, NOT a repair
- Paper: aec.tex 4388 "Proposition 11.6 (Tiled presentations). ... The order template E gives a
  presentation in G_L as follows. Choose a fixed initial order carrying the whole enumeration of
  M_0. For each active label t, choose a tile T_t, preceded by a buffer B_t, and concatenate these
  finitely many pairs after the initial order, in any fixed order. Every tile and buffer is a dense
  linear order without endpoints of size µ. In vertex s retain the initial order, all buffers, and
  just the tiles with labels t ⊆ s."; clauses 4396–4400 "1. Each active relative piece has rank µ.
  2. Order embeddings of the corresponding tiles and buffers, fixing the initial pointed data,
  induce arrows, including between different eligible levels. 3. A presentation has an extension by
  an arrow gaining µ independent complementary coordinates at every active label simultaneously.
  4. Tiles may be chosen with µ pairwise disjoint convex substrips, each of size µ. ..."; 4402 "No
  categoricity assumption about G_L is used here."
- The former statement only said a pointed uniform system exists. New definitions, each in its own
  file: `TiledOrders` (tiles, buffers, fixed concatenation order σ, retained suborders `I_s`,
  `IsAt µ`), `TiledOrders.Embedding` (order embeddings of tiles and buffers, induced `I_s ↪ I'_s`),
  `PointedOrderTemplate` (Theorem 2.6's `OrderPresentation` with an initial order `J₀` carrying a
  pointed strong copy of `M₀`, 4406 "The initial order was chosen to contain the supports of the
  fixed enumeration of M_0"), `TiledPresentation` (vertex isos `X_s ≅ E(I_s)` commuting with the
  inclusions `E(I_s ⊆ I_t)` and with the pointed copies). Clauses: `Prop116Presents`, `Prop116Rank`,
  `Prop116Arrows`, `Prop116Rich`, `Prop116Strips` (`Proposition116Clauses.lean`).
- Interpretations: "X_s = E(I_s)" up to vertex isomorphisms commuting with inclusions and copies;
  "relative piece" = basis of P(X_s) over D_s(X) (Lemma 11.4, 4356); clause (3) holds for any
  chosen old pieces (4420 "The preceding arrow assertion allows any old pieces to extend") and the
  arrow is induced by an enlargement of the tiles (4420 "enlarge all tiles with µ fresh points");
  clause (4)'s "Further insertions ... preserve the preceding assertions" is automatic because
  (1)–(3) are stated for every tiled datum at µ, and naturalness is built into `TiledPresentation`
  (4422 "the entire system was obtained by designated term subcollections of the single template E").
- `proposition_11_6` moved to `AEC/Section11/Proposition116.lean` (so Claim 11.10 can cite it);
  pre-decomposed into stubs `infra_11_6_template`, `infra_11_6_presents`, `infra_11_6_rank`,
  `infra_11_6_arrows`, `infra_11_6_rich`, `infra_11_6_strips`. Deleted obsolete nodes: the five
  `True` placeholders, `infra_11_6_remaining`, `infra_11_6_pointed`, and the degenerate
  `infra_11_6_realize` (constant system). Citation edges moved to the stubs: Thm 2.6 → template;
  Thm 10.5, Lemma 11.2 → presents; Cor 10.10 → rank (4414); Lemma 11.4 → arrows (4418), rich (4420);
  arrows → rich (4420).

### infra_11_10_tbc_rich proved from Proposition 11.6 and G_L categoricity (Dec 8) — interpretation, NOT a repair
- Paper: aec.tex 4496 "There is a common system U with the same property: present any system and
  make a rich extension, transporting it over X using categoricity."; 4399 Prop 11.6(3) "A
  presentation has an extension by an arrow gaining µ independent complementary coordinates at every
  active label simultaneously."; 4420 "The preceding arrow assertion allows any old pieces to
  extend".
- Proof: tiles and buffers from Prop 11.6(4) give a tiled datum at µ, which presents an object P of
  G_L at µ (`Prop116Presents`); `GLCategoricalAt` gives a vertex-bijective `PointedSystemMap X → P`,
  whose vertex maps are K-isomorphisms, so X (with its own pieces) is itself a `TiledPresentation`
  of the datum; `Prop116Rich` for X gives the rich extension. The former note (re-choosing pieces of
  the image by Lemma 11.4) is not needed because clause (3) is stated for any chosen pieces.
- `infra_610s_exist` (Theorem 6.10, any scheme) pre-decomposed along the single-model `infra_78_tied_free_lift_mixed` (aec.tex 2710 "it is computed by transporting sufficiently long approximations in A"): new stubs `infra_610s_tied_at` (majority placement over B on moves of every covered query, with Lemma 6.9 sequences, 2701) and `infra_610s_move_mixed` (a bounded query from B moves into A over a bounded list, Definition 5.2(3) saturation). The identification of two placements uses the existing any-scheme differing test `infra_72_differing_test` (Theorem 6.6, 2643). Interpretation, not a repair.

### `infra_11_12_chosen` pre-decomposed and assembled (Dec 8) — interpretation, NOT a repair
- aec.tex 4538–4542 ("fix the target partition H_{s^X} ∪˙ C_{s^Y}. Starting with a bounded-rank
  subextension containing d, repeat the following construction countably many times ... In the union
  let C_s consist of the requested coordinates of label s").
- New `Claim1112Chosen.lean`: `targetComplement` (C_{s^Y} = Q_s minus the old coordinates),
  `targetLower`, `GLSubext.SupportedBy` (each gained basis element is in the closure, in `Y`, of the
  old coordinates and the requested ones below its label).
- Stubs: `infra_11_12_ch_support` (4540 finite target supports, at most κ requested),
  `infra_11_12_ch_include` (4540 "include them in the next subextension using the bounded
  construction just proved"), `infra_11_12_ch_union` (4542, the union of the ω rounds by the limit
  step, re-pieced by the requested coordinates). `infra_11_12_chosen` is proved from them by
  recursion on ℕ.
- Interpretation: aec.tex 4536 "κ = max(τ, ℵ₀) < µ" — the levels are refined to µ > ℵ₀ (tail of the
  limit step's levels above ℵ₁), so κ < µ also for finite d.
- `BoundedLimitStep` now takes chains of at most µ stages (Lemma 11.5, 4362 "Same-level chains of
  total size the level"), so the ω-chain of rounds is covered at every level.

### Lemma 11.4 finished (Dec 8) — fills only, no statement change (not an interpretation, not a repair)
- `infra_11_4_extend_relbasis` (4364 "Extend it to a relative basis"): base of the matroid contracted by D_t.
- `infra_11_4_piece_relbasis` (4358 "D_s(X) = cl(⋃_{u⊊s} H_u)"): a piece is a relative basis.
- `infra_11_4_criterion_fwd` (4362 "any finite independence calculation in a vertex over its lower
  span is the same calculation using the corresponding pieces in the larger independent set"):
  contraction by the pieces strictly below t, then `infra_pm_skew`.
- `infra_11_4_extend_of_preserves` (4364): preserve, extend, assemble. `lemma_11_4` has no sorry.
- `infra_610s_move_mixed` DONE, sorry-free (aec.tex 2710 "computed by transporting sufficiently long approximations in A"): Definition 5.2(3) saturation ("A joint diagram of bounded length that extends the diagram of an actual bounded list ... is realized over that list at its own level", `IsSaturated`) realizes (f xs, Z) over xs in an extension of A at level ν; the one-level criterion `diagram_iso` gives a structural isomorphism A ≃ that extension matching xs, and Z is pulled back. Port of `infra_78_move_mixed`. No repair.
- `infra_610s_exist` DONE modulo `infra_610s_tied_at` (aec.tex 2710 "There is a specified actual type p_B over B, called its free lift, extending p. ... it is computed by transporting sufficiently long approximations in A"): a placement answers every covered query, on every move into A, as p (common moves from `infra_610s_move_mixed`, `infra_72_moves_agree_scheme`, majority uniqueness); two placements with testing size g(|v| + ℵ₀) have one type over B by the any-scheme differing test (`infra_72_differing_test`, Theorem 6.6, 2643 "if and only if their diagrams agree on all parameter queries in A of size at most g(|v_i| + ℵ_0)"); so the first placement is tied free, and its restriction to A extends p (trivial move f Z). Board edge general_theorem_6_6 → infra_610s_exist. Interpretation only.

### Claim 11.10 leaf isomorphism: standing threshold hls0 threaded (Dec 8) — interpretation, NOT a repair
- Paper: aec.tex 4500 "The already proved second assertion for zero axes gives an isomorphism
  W_∅ ≃ U_∅ over X_∅ carrying all root marked coordinates correctly." The zero-axis systems are the
  restrictions to no axes (Lemma 11.5, 4364 "Restriction to any subset of axes preserves systems and
  arrows"), which are pointed under the standing threshold (4316 "All model sizes exceed the
  threshold of Corollary 10.10"; `GeometricSystem.IsPointed.restrictAxes` takes `ls K ≤ λ₀`).
- `hls0 : ls K ≤ D.lam0` (already a hypothesis of `claim_11_10` and `infra_11_10_remaining`) is now a
  hypothesis of `infra_11_10_li_root`, `infra_11_10_tb_leaf_iso`, `infra_11_10_tree_leaves`,
  `infra_11_10_tree`.
- New stub `infra_69s_exists_seq` (Lemma 6.9 for a working scheme, aec.tex 2701 "At sufficiently closed levels there are approximation sequences for p = tp(v/A) at size τ, of every prescribed bounded infinite length κ"): long sequences at any bounded size, type hosted at A's level (2802). Feeds `infra_610s_unique` and `infra_610s_tied_at`. Interpretation, not a repair.
- `infra_610s_unique` DONE modulo `infra_69s_exists_seq` (aec.tex 2710 "There is a specified actual type p_B over B"): if two tied free lifts differed, Theorem 6.6's differing test at the level of B (2643, `infra_72_differing_test`) gives a separating query of size at most g(|v| + ℵ₀), bounded at ν; both lifts answer it as p on one move into A (`infra_610s_move_mixed`) of a long approximation sequence (Lemma 6.9, `infra_69s_exists_seq`). No repair.
- `infra_11_12_bd_limit` proved from Lemma 11.5's union clause as decomposed by its owner
  (`infra_11_5_union_system`, the componentwise union with the union of the given pieces, 4376;
  `infra_11_5_union_upper`, the common upper bound, 4378). Edge from the composite `infra_11_5_union`
  replaced by edges from these two nodes. Levels refined to µ ≥ λ₀ (4316 "All model sizes exceed
  the threshold", required by both). The union is an object of `G_L` (4332), its arrows scheme
  arrows (4338); the stage maps preserve independence (Theorem 10.5, point independence along strong
  pointed maps). Not an interpretation, not a repair.
- `general_theorem_7_9_scheme` (embedding clause) and `general_proposition_7_5_scheme_embed`: added `p.ν = μ` — **interpretation**: aec.tex 3008 "every finite-tuple type p = tp(b/X)" with 2802 "All objects and extensions in a displayed type are at one eligible level, unless a change of level is stated". Needed because the proof of 7.5(1) (2900, "Suppose the image of c_n has already been chosen with the correct full type over X") starts from tp(b/X) = tp(b'/X), which is transitivity through p and requires amalgamation at p's level (available only at closed levels, `infra_79s_galois_trans`). `infra_75s_embed_same` now states clause 1 literally (2888 "If an extension N of X contains a tuple b' of the same type over X"), with no intermediate p. Call sites in 11.13 pass `rfl` (asTuple is at level μ by definition).
- `infra_75s_embed_same` decomposed (aec.tex 2900) and assembled by ω-recursion: `infra_75s_es_lists` (stub: the exhausting lists c_n, "include ... exhaustions of every vertex by smaller strong submodels", together with the union-to-arrow criterion "Taking the union gives a map on all of Y fixing X ... the map criterion in the working package show that this map is an arrow") and `infra_75s_es_step` (stub: "Let Z_{n+1} ⊆ X isolate tp(b, c_{n+1}/X) ... Saturation in N extends this bounded match ... Relative isolation makes its full type over X correct"). Stage 0 is "a tuple b' of the same type over X" (2888). No repair; interpretation only in packaging the lists and the union criterion as one statement (the lists are chosen before N, as in the paper).

### `infra_11_12_ch_union` pre-decomposed and assembled (Dec 8) — interpretation, NOT a repair
- aec.tex 4542: "In the union let C_s consist of the requested coordinates of label s. These sets are
  independent, together with the pieces of X, because they are subsets of the target partition. They
  span every union vertex over its old pieces ... Thus the span identities hold in both directions.
  The C_s are precisely complementary pieces of the union, have total size at most κ, and are subsets
  of the prescribed C_{s^Y}."
- Assembly: the ω-chain of rounds (indexed by `ULift ℕ`) has a union stage by the limit step
  (`BoundedLimitStep`, 4536 "take unions"); `C_s` = elements of the union vertex mapped into the
  requested coordinates of label s (every requested coordinate is in the image: it was included at
  the next round); the union is re-pieced by `g(H_X) ∪ C` (`GeometricSystem.repiece`), which is a
  witnessing partition, has pieces of size µ (`|C_s| ≤ ℵ₀·κ = κ < µ`), and is realized in `G_L`
  (4332, helper `infra_11_12_cu_realize`, proved).
- Stubs: `infra_11_12_cu_indep` (4542 "because they are subsets of the target partition"),
  `infra_11_12_cu_reflect` (spans computed in Y read back in the union vertex, 4012 "preserve and
  reflect"), `infra_11_12_cu_span` (4542 "the span identities hold in both directions").
- Interpretation: `ls K ≤ λ₀` and `λ₀ ≤ µ` are hypotheses of `infra_11_12_ch_union` (aec.tex 4316
  "All model sizes exceed the threshold of Corollary 10.10"); `infra_11_12_chosen` now takes the tail
  of the limit step's levels above `max(ℵ₁, λ₀)` (it already assumed `ls K ≤ λ₀`).
- File move only (no proof or statement change): the any-scheme Section 6 ports `general_theorem_6_10_scheme`, `infra_610s_{exist,unique,tied_at,move_mixed}`, `infra_67s_realize_larger`, `infra_69s_exists_seq` moved from AEC/Section7 to AEC/Section6 (Lars t319u: Section 6 results belong in Section 6). Imports updated in AEC.lean and in the importers `infra_75s_pf_tests`, `infra_79s_id_testing`, `infra_79s_lift_free`; board file paths updated. All future Section 6 ports go in AEC/Section6. Not an interpretation, not a repair.
- `infra_69s_exists_seq` (Lemma 6.9 for any scheme) proved (81e97a2). **Interpretation of the proof route only** (relabelled; the earlier label "REPAIR OF ENGLISH PROOF" was wrong: aec.tex omits the proof, but the source eventual.pdf p. 44 has it). The English proof: "By the rich-order and padding constructions of Lemmas 5.5 and 5.4, present A on a padded dense order sufficiently saturated for every support size used below ... Lemma 6.5, or its compact-placement proof in the padded chart, places p correctly at size τ ... In each such anchor slot, choose κ pairwise disjoint convex regions in the old order and, in the ith region, put a copy of the corresponding cluster". The Lean proof instead uses Corollary 6.16 ("Approximate retractions", via `infra_72_testing_tail`) at limit levels of the testing-closed tail (Convention 5.3 "{µ ∈ T: sup(T ∩ µ) = µ > 0}"): the rows are images of v under a bounded subsequence of the retractions (`General.retractionSequence`). No circularity: the Lean Cor 6.16 (`general_corollary_6_16`, Prop 6.15) does not use Lemma 6.9. Board edge general_corollary_6_16 → infra_69s_exists_seq. Board metadata: the moved Section 6 port nodes now carry section 6.
- `infra_69s_exists_seq` statement refined: adds `seq.τ = max lam ℵ₀`. **Interpretation**: aec.tex 2701 "there are approximation sequences for p = tp(v/A) at size τ" -- at the prescribed size, not merely some size ≥ lam; needed by Theorem 6.10's construction (eventual.pdf p. 45 "Use τ = c(σ) and κ = τ⁺. In a well-ordered chart of B prescribe the majority answers on every query of size at most τ"). Proof unchanged (it already produced this size); callers unaffected.

### Claim 11.10: plan for `infra_11_10_tb_build` (Dec 8, parked under the section-by-section order) — plan only, no statement change
- Paper: aec.tex 4494 "Build a tree of extensions of X at level µ. At a node V, the arrow from X
  preserves the diagram of f. Bounded-tuple homogeneity therefore supplies an isomorphism X ≃ V
  fixing f. Transport the two witness extensions along this isomorphism to form the children of V.
  ... At limit nodes take unions along the branch. Extend chosen basis pieces at every step."; 4496
  "At every leaf make a further rich extension by Proposition 11.6".
- Planned stubs (one file each):
  `infra_11_10_tb_iso` (homogeneity: `diagram_preserved` + `diagram_iso` give a structural iso
  V → X fixing f, read as a vertex-bijective `PointedSystemMap`);
  `infra_11_10_tb_image_witness` (a vertex-bijective G_L arrow carries a witnessing partition to one);
  `infra_11_10_tb_swap` (for a pointed piece-preserving g : X → Y and a witnessing partition R of X,
  g(R_s) ∪ C_s^Y is a witnessing partition of Y, disjoint unions — matroid exchange via
  `IsPointed.mat`, `Indep.contract_indep_iff`);
  `infra_11_10_tb_transport` (child of a node: Y re-pieced by g_Y(φ(H^V)) ∪ C^Y, realized by
  `Gb.realize`; marked tuple fresh over V; diagram with f preserved);
  `infra_11_10_tb_node` (assembled from tb_iso + tb_transport);
  `infra_11_10_tb_limit` (unions at limit nodes from `infra_11_5_union_system`, pieces = union of
  images, `pointIndep_map_iff` for `indep_image`);
  `infra_11_10_tb_leaf_rich` (hrich + `Gb.realize`).
- Assembly: each branch separately (the paper compares branches only at the leaves, 4502), as a
  chain on `WithTop` of a well-order of the levels via `infra_78_coherent_chain_engine`; stage and
  map bookkeeping drafted (uncommitted) in `AEC/Section11/Claim1110Tree.lean` in worktree
  `~/.grokbot-scratch/wt1110x` (builds sorry-free).
- Planned statement change (interpretation, not a repair): add `hls0 : ls K ≤ D.lam0` to
  `infra_11_10_tb_build` and update its call in `infra_11_10_tree_leaves` (4316 "All model sizes
  exceed the threshold of Corollary 10.10"; needed by `pointIndep_map_iff` and Lemma 11.5 unions).


### Lemma 8.2 stub `infra_82_mark_push_tied` (Dec 8) — REPAIR OF STUB DECOMPOSITION, not of the English proof
The step is aec.tex Lemma 8.2 proof, "The prescribed type of the mark in the second base is the
free extension of its type in the first base." The stub quantified over arbitrary tuples `b` of
`HA` with no realization hypothesis, which the English step does not cover (it is about marks:
Definition 8.1 "b ∈ Y realizes p_X", and "for every arrow X → X′ ... p_X′ is the free extension of
p_X"). It now also takes the prescription `P`, the realizations of `p_A` by `b` and of `p_B` by
`bN`, and the mark matching `σ` ("taking the mark to the mark"). Its only caller,
`infra_82_orbit_same_level_mark_pos`, already had these from the marked pairs, so nothing above
changes. Lemma 8.2 itself is unchanged.

### `infra_75s_es_step` proved (Dec 8) — not an interpretation, not a repair
- aec.tex 2900: "Suppose the image of c_n has already been chosen with the correct full type over X.
  Let Z_{n+1} ⊆ X isolate tp(b, c_{n+1}/X). The old image and the source list have the same diagram
  over Z_{n+1}. Saturation in N extends this bounded match to (b, c_{n+1}, Z_{n+1}). Relative
  isolation makes its full type over X correct."
- Proof: isolating fragment Z from Definition 7.4 (`AllDominated`); the old match restricted to the
  matched entries (bounded even when the old index is not) gives equal diagrams over Z
  (`infra_79s_diagramEq_of_sameGalois`); `infra_75s_sat_pull` (Definition 5.2(3) saturation pulled
  back into N by the one-level diagram criterion, as in `infra_610s_move_mixed`) extends the match
  to c'; equal entries stay equal (one-level diagram criterion), so the extension agrees with the
  old image; Definition 7.1 isolation gives the full type. Helpers `infra_75s_occ_inj`,
  `infra_75s_dEq_sub` (sublists), `infra_75s_sat_pull`, all proved.
- Board: added the missing edges `infra_75s_es_step`, `infra_75s_es_lists` → `infra_75s_embed_same`
  (its proof cites both).
- File move only (no proof or statement change): `General615.lean` (any-scheme Prop 6.3, Lemmas 6.4/6.5, Theorem 6.6 necessity/sufficiency/amalgamation, Prop 6.15 machinery) moved from AEC/Section7 to AEC/Section6 (Lars t319u). Importer `GeneralPresentationF` and AEC.lean updated; board paths updated. `GeneralPackage.lean` (Section 7) still mixes general Prop 6.15 / Cor 6.16 / Lemma 6.17 with 7.x results; not split (would move statements between modules).

### `infra_75s_es_lists` proved (Dec 8) — not a repair; levels refined (closed levels)
- aec.tex 2900: "Choose increasing bounded lists c_n, n < ω, exhausting Y; include ... exhaustions of
  every vertex by smaller strong submodels. ... Taking the union gives a map on all of Y fixing X:
  whenever an entry of X occurs in a list, its equality with the corresponding parameter is part of
  its full type. The strong-submodel exhaustions and the map criterion in the working package show
  that this map is an arrow."
- Levels: countable cofinality (`EligibleSubclass.countableCofinality`) above `(ls K)⁺`, a tail of
  the given eligible subclass ("sufficiently closed eligible level", 2888); finitely many vertices,
  each of size µ (`W.vertex_card`).
- Lists: the stages of a countable strong tower at each vertex (`exists_strong_tower`); each stage
  matched by a structural isomorphism Y ≃ N (one-level diagram criterion, Definition 5.2(3)); the
  stage maps cohere and glue at each vertex (`exists_strong_of_nat_exhaustion`), commute with the
  edges, and the union is permitted by Definition 5.2(4) (`SatisfiesExhaustion`). Fixing X and
  b ↦ b' follow from the Galois identifications (equality is part of the full type).
- `infra_75s_embed_same` (Prop 7.5(1) at one level) is now sorry-free.

### `infra_78s_pair` pre-decomposed and assembled (Dec 8) — interpretation, NOT a repair
- Paper: Prop 7.8 proof, aec.tex 2938-3001 (quoted in each stub header).
- New definitions (`AEC/Section7/infra_78s_matrix.lean`, no proof obligations): `General.Matrix78`
  (continuous pairs `X_i ≤ Y_i`, `i < ρ⁺`, at level κ; arrows `X → X_i`; the fixed mark `b`;
  bookkeeping sets `R_i ⊆ X_i`, `S_i ⊆ Y_i`, increasing, continuous, `≤ ρ`, `R_i ⊆ S_i`,
  `I_p ⊆ R_i`, `b ⊆ S_i`; invariant (5)), `Req1` / `Req2` (the two closure requirements, 2963-2965,
  verbatim), `Dich` (successor dichotomy, 2973: "if some list d of length at most λ from S_i makes
  tp(b, d/X_i) nonisolated relative to b, apply Proposition 7.3 ... The new base is the extension
  just chosen"), `Isolated` (2985 "a stage i at which all the required lists are isolated").
- Stubs: `infra_78s_anchors` (2938 I_p), `infra_78s_engine` (levels ρ = ρ^λ, ρ⁺ < κ, seed,
  recursion), `infra_78s_stage` (stationary set / Fodor / local character), `infra_78s_shrink`
  (A ≤ U, freeness, Lemma 7.6 isolation), `infra_78s_return` (A ≃ X). `infra_78s_pair` is proved
  from them.
- Interpretation 1: (5) "tp(b/X_i) = tp(b/X_0)^fr_{X_i}" is carried over the original X along
  `X → X_0 → X_i` (as the single-model `infra_78_stage_transport` does), together with
  `mark_type` ("a realization b of the free lift of p", 2944).
- Interpretation 2: in `infra_78s_pair` the class T' from which κ is drawn is now an eligible
  subclass of T5 (was: merely unbounded; an arbitrary unbounded class need not meet the closure
  levels Lemma 6.9 / Prop 7.3 need at κ). Quote, 2802: "every larger auxiliary sufficiently closed
  level below is chosen in its unbounded refined subclass". The only caller,
  `general_proposition_7_8_scheme`, already had that eligible subclass (`infra_79s_mixed_76`).
- Lists in `Req2`, `Dich`, `Isolated` have length ≤ λ (= μ), as in the paper (not ≤ θ as in the
  single-model `infra_78_candS θ`).
- `infra_610s_tied_at` (Theorem 6.10 for any scheme, the majority placement) pre-decomposed along eventual.pdf p. 45 ("Use τ = c(σ) and κ = τ⁺. In a well-ordered chart of B prescribe the majority answers on every query of size at most τ. For each single query these are realized by some v_i ∈ A ⊆ B, since fewer than κ indices are exceptional. Thus they have local placements. Lemma 6.4 gives a placement realizing all of them in an order enlargement of B") and assembled: the size is the power-closed bound τ = 2^(lam + ℵ₀ + b + σ) below ν ("For a larger desired bounded query size τ′, repeat with a power closed bound at least c(σ, τ′)"), with a Lemma 6.9 sequence at exactly that size; stub `infra_610s_ta_place` (Lemma 6.4 = `General.general_64_wellOrdered` at χ = τ) with stubs `infra_610s_ta_move` ("saturation moves it into A over the entire sequence"), `infra_610s_ta_good` ("fewer than κ indices are exceptional"), `infra_610s_ta_answer` ("this definition is independent of the chosen Z0"), `infra_610s_ta_chart` ("In a well-ordered chart of B"). Theorem 6.6 uniqueness is not needed by this node's statement (it is `infra_610s_unique`). Not an interpretation, not a repair.

### Lemma 8.2: Definition 8.1 tied freeness threaded; `infra_82_mark_tied_general` (Dec 8) — interpretation, NOT a repair
- Paper, Definition 8.1 (aec.tex 3303): "The assignment commutes with isomorphisms, and, for every
  arrow X → X′, including an arrow between eligible levels, p_X′ is the free extension of p_X, after
  identifying the base by that arrow." Lemma 8.2 proof (3327): "The prescribed type of the mark in
  the second base is the free extension of its type in the first base"; (3329) "Their joint types
  with the marks lift freely by the mixed-level form of Lemma 7.2."
- The field `StationaryPrescription.along` is the untied `IsFreeLift` (its majority clause does not
  mention the extension), so it cannot give `General.IsTiedFreeMixed`, which `infra_82_mark_push_tied`
  and `infra_82_mixed_mark_pos` conclude. "Free extension" in the paper is Theorem 6.10's (tied)
  free extension (same ruling as Lemma 10.1 and the cycle 97/98 audit of `TiedAlong`).
- Decision: `StationaryPrescription.TiedAlongGeneral` (moved unchanged from ReflectGeneral.lean to
  the new AEC/Section8/TiedAlongGeneral.lean) is a hypothesis of `lemma_8_2` and of the 8.2 chain
  (`infra_82_assemble`, `infra_82_remaining`, `infra_82_orbit_same_level_{general,above,mark,mark_pos}`,
  `infra_82_mixed_preserve_{general,above,lift,lift_rest}`, `infra_82_mixed_mark{,_pos}`,
  `infra_82_mark_push_tied`). It is exactly Definition 8.1's clause (positional extension + tied
  freeness, every permitted arrow, same or mixed level), as the single-model `TiedAlong`.
  `lemma_8_2` has no Lean callers outside Section 8 docstrings.
- Alternative considered: make the tied clause a field of `StationaryPrescription` (definition
  fix). Not done now because the one construction (`zeroPrescription`, Section 9) would need a
  tied-freeness lift through the zero scheme; recorded for the Section 9 pass.
- New node `infra_82_mark_tied_general` (levels ν ≤ μ): realizations of `p_A`, `p_B` by the marks,
  a commuting pair carrying the mark to the mark ⇒ the carried mark is tied free over `A`.
  `mark_push_tied` is the case ν = μ; `mixed_mark_pos` the case `M.μ < N.μ` with θ = 0.

### Prop 7.8 (scheme) types at X's level (Dec 8) — interpretation, NOT a repair
- `general_proposition_7_8_scheme`, `infra_78s_pair`, `infra_78s_anchors` now assume `p.ν = μ`.
  Paper, Section 7 preamble (aec.tex 2802): "All objects and extensions in a displayed type are at
  one eligible level, unless a change of level is stated." Prop 7.8 (2931): "let X be an object
  there, and let p = tp(b/X) be a finite-tuple type". Needed by Lemma 6.9 for any scheme
  (`infra_69s_exists_seq`, which takes `p.ν = ν`) for the anchors I_p. The only caller,
  `infra_79s_lift_isolate`, applies 7.8 to a same-level `asTuple` (`rfl`).

### `infra_82_mixed_preserve_lift_list` assembled; Section 7 stub `infra_72s_tied_of_isolated_mixed` (Dec 8) — REPAIR OF STUB DECOMPOSITION, not of the English proof
- Paper (aec.tex 3329): "Their joint types with the marks lift freely by the mixed-level form of
  Lemma 7.2." Lemma 7.2 (2823-2830): "Suppose A ≤ B, q = tp(u, c/A) is isolated relative to u, and an
  actual coupling over B satisfies tp(u/B) = tp(u/A)_{B^fr}. Then tp(u, c/B) = q_{B^fr}. ... The
  second assertion also holds when A is at a smaller eligible level than B, provided (u, c) and the
  required uniform bounds are below the level of A."
- Any-scheme mixed Lemma 7.2 did not exist (only the same-level `infra_72_tied_of_isolated_scheme`
  and the single-model `infra_72_tied_of_isolated_mixed`). New Section 7 stub
  `infra_72s_tied_of_isolated_mixed`, same shape as the scheme version with `ν ≤ μ`, both levels in
  the refinement, `#q.idx < ν`. **Waits on the Section 7 port.**
- `lift_list` assembly: u = the mark `b`, c = `t`; isolation relative to `b` is `M.dominated`
  (Definition 7.4, "all-domination quantifies over every tuple of length strictly below the level");
  the extension clause is `infra_82_joint_ext`; the marginal is `infra_82_mark_tied_general`; the
  result is reindexed from `N.b ∘ markMap` to `N.b` by `infra_79s_tiedFreeMixed_right_congr`.
- Stub-shape repair: `infra_82_mixed_preserve_{lift_list,lift_rest,lift}` had the threshold shape
  (`∃ θ`, levels in the given `R` above `θ`), which cannot absorb Lemma 7.2's closure refinement
  (2816 "The following hold at sufficiently closed eligible levels"). They now return
  `∃ T, EligibleSubclass R T` (as the same-level `infra_82_orbit_same_level_joint_pos`), and
  `infra_82_mixed_preserve_above` refines `R` by `lift` before `match`, `compute` and `test`.
  Lemma 8.2's statement is unchanged.
- `infra_610s_ta_move` proved: infra_610s_move_mixed on the concatenated sequence, restricted to each row (as in infra_610s_unique). Not an interpretation, not a repair. Board: the Lemma 6.4 edge into infra_610s_ta_place now comes from general_lemma_6_4 (the scheme form used), not the single-model lemma_6_4.
### `infra_713s_cont_finite` pre-decomposed, restated and assembled (Dec 8) — interpretation, NOT a repair
- aec.tex 3077: "For continuity, take the actual coupled chain in Definition 7.7. Each finite sublist of
  the fixed mark is a finite tuple. Its actual free evaluations at the proper stages persist at the union
  by local character and transitivity."
- **Interpretation (statement).** The old statement asked for the conclusion at every chain level
  `µ' ∈ Cl.tail`. `Cl.tail` is the closure tail of the K-level data `Cl.P`; it carries no closure for the
  scheme `W` itself, so Proposition 6.13 for `W` is not available there. Paper: Definition 7.7 (2928)
  holds "at every sufficiently closed eligible level to which p is freely lifted", and for finite tuples
  (2938) "This is a direct application of Proposition 6.13". So the chain level is read as sufficiently
  closed for Proposition 6.13 as well: `infra_713s_cont_finite` now also assumes `µ' ∈ T` (its own output
  class). Definition 7.7's tail is existential (`SatisfiesContinuityTied`: `∃ T ⊆ Cl.tail`), and
  `infra_713s_continuity` now chooses it as `testingClosed Cl (fun _ => 0) ∩ T1` (closure-tail levels above
  `ℵ₀`, countably sup-closed by `testingClosed_countablySupClosed`, intersected with the cont_finite
  class; Convention 5.3, 2130 "The intersection with the bound-closure class is still closed under strictly
  increasing countable suprema"). `infra_713s_cont_whole` is unchanged (its levels contain the new tail).
- **Assembly** (port of `infra_713_finite_continuity_level`): for a finite injective selection `ix`, the
  stage hypotheses project to the selection (`infra_713s_cf_project`); Proposition 6.13 local character
  (`infra_613s_local`) gives a stage `X_i` from which the selection is free over the union (`|ix| < ℵ₀ ≤
  cf δ`); transitivity (`infra_613s_trans`) gives freeness from `X_0`.
- **Stubs:** `infra_613s_local` (2746 "If p = tp(v/A) and either v is finite or |v| < cf(δ), then p is free
  from some A_i"; free = tied freeness as in the single-model `proposition_6_13`; bounded `|v| < µ`),
  `infra_613s_trans` (2938 "transitivity gives freeness from X_0"; no level hypothesis), both in
  AEC/Section6 (Proposition 6.13); `infra_713s_cf_project` (3075 "The finite projections of a free lift are
  the free lifts of the finite projections"), in AEC/Section7 (stated in the proof of Theorem 7.13).

### Prop 7.8 (scheme): "I_p determines p" made explicit; V ≤ Y_i is an arrow (Dec 8) — interpretation, NOT a repair
- `General.Determines78 seq` (infra_78s_matrix.lean): test size below the level, long list, and
  diagrams over queries of size ≤ the test size determine the type over X. Paper 2938: "Fix a
  bounded approximation list I_p in X which determines p at a sufficient testing arity." The earlier
  form (test size ≥ `Cl.P.g θ + ls K`) used the single-model testing bound, which is not the
  scheme's testing bound; the scheme's is Theorem 6.6's `g(|v| + ℵ₀)` (`infra_72_differing_test`).
  `infra_78s_anchors` re-proved for the new form (Lemma 6.9 for any scheme at that test size,
  then Theorem 6.6, as in `infra_610s_unique`); axiom-clean.
- `infra_78s_shrink` / `infra_78s_return`: the top inclusion `fu : U → Y_i` is a permitted arrow.
  Paper 2963 (closure requirement 1): "contained in a pair A ≤ V of level-λ subobjects of
  X_i ≤ Y_i" — subobjects are arrows (`Req1` already returns permitted `fv`).
- `infra_78s_return` also takes `p.ν = μ` (2802, as for the other 7.8 nodes).

### `infra_613s_trans` proved (Dec 8) — port, not a repair
- aec.tex 2938: "local character for the finite tuple gives freeness from some earlier stage, and
  transitivity gives freeness from X_0. This is a direct application of Proposition 6.13."
- Port of `infra_78_tiedFree_trans` to an arbitrary working scheme: the image `g(x)` of an approximation
  sequence for `q ↾ X` is one for `q ↾ A` (first hypothesis at query sizes `≤ |Z|`); moves of bounded
  queries are `infra_610s_ta_move` (saturation) at one level; one index outside both exception sets
  identifies the two answers. No level hypothesis.
- `infra_610s_ta_good` proved: Stub refinement before filling (not an interpretation of the paper): one row good for two queries of size ≤ τ, needed for coherence of the prescriptions under reindexing ('It also proves coherence under restrictions and reindexing of queries'). The two exception sets have size ≤ τ + ℵ₀ < κ. Not a repair.
- `infra_610s_ta_answer` proved: Stub refinement before filling (not an interpretation of the paper): on a move Z0 of Z, two rows answering Z0 as p have the same diagram with Z in B (Equation (3) at both rows). This form avoids restricting a mixed-level move along a non-injective reindexing. Not a repair.
- `infra_610s_ta_chart` proved: The padded well-order RetWell μ of the natural presentation; Definition 5.2(3) homogeneity on the empty list gives the structural isomorphism B ≅ G(RetWell μ). Not an interpretation, not a repair.
- `infra_610s_ta_place` proved: Prescription on each bounded chart list: the image of a good row on a move of the list into A; coherence by a common good row and one-level reindexing (diagEq_comp_map); General.general_64_wellOrdered at χ = τ; qB = the placed tuple in G(J') over B via chart ∘ enlargement arrow; every row good for the move is non-exceptional. Not an interpretation, not a repair.

### `infra_713s_cf_project` proved (Dec 8) — port, not a repair
- aec.tex 3075: "The finite projections of a free lift are the free lifts of the finite projections, by
  Proposition 6.12."; 3077 "Its actual free evaluations at the proper stages".
- Port of `infra_713_tiedFree_reindex` to an arbitrary working scheme at one level: a tied free lift `r` of
  the selection (`infra_610s_exist`, Theorem 6.10); a differing bounded test would separate `r` from the
  selection of `qB` (`infra_72_differing_test`, Theorem 6.6); a long approximation sequence of the whole
  type (`infra_69s_exists_seq`, Lemma 6.9) with a saturation move (`infra_610s_ta_move`) restricts along the
  selection (`infra_713s_seqProject`, `ApproximationSequence.subtuple_uniform`), and both lifts answer the
  test as `p` does; so `r` and the selection have one Galois type and the answers transfer
  (`infra_79s_diagramEq_of_sameGalois`). Levels: testing tail ∩ Lemma 6.9 levels ∩ Theorem 6.10 levels.
  Provisional on the board until `infra_610s_tied_at` (Theorem 6.10 existence) is done.

### Lemma 8.2 reflection, mark marginal, any scheme (Dec 8) — REPAIR OF STUB DECOMPOSITION
- `infra_82_mark_reflect_general` (AEC/Section8/ReflectGeneral.lean) restated: it returned levels "in R
  above θ"; it now returns an eligible subclass `T` of `R` (same shape as `infra_82_mixed_preserve_lift_list`,
  96ab7a5), with `[CategoricalUnbounded K]` (as `lemma_8_2`). Reason: the proof needs uniqueness of free
  lifts (Theorem 6.10, 2710 "There is a specified actual type p_B over B, called its free lift", at "a
  sufficiently closed level"; `infra_610s_unique`) and amalgamation (Theorem 6.6, 2643 "At sufficiently
  closed levels, C has amalgamation"; `infra_79s_amalgam_subclass`), both of which narrow the levels.
  Nothing in Lean called the old form. Not a repair of the English proof.
- Assembly (port of `infra_82_mark_reflect_single`): positional step at `N₂` for `β ∘ f₁` and `f₂`,
  Galois transitivity by `General.isolation_trans` at the amalgamation level `N₂.μ`, restriction along
  `f₂.onX` and pull-back along `f₂.onY` (`infra_82_sgt_pull_mark_general`, no amalgamation needed),
  restriction along `e`, the iso step, and a last `isolation_trans` at `M₁.μ`.
- New stubs: `infra_82_mark_positional_general` (both the carried mark, `infra_82_mark_tied_general`, and
  the target mark through the positional matching, Definition 8.1 3303 "p_{X'} is the free extension of
  p_X", are tied free lifts of `tp(b/M.X)`, so they agree by `infra_610s_unique`);
  `infra_82_mark_type_iso_general` (Definition 8.1 3303 "The assignment commutes with isomorphisms";
  interpretation: takes amalgamation at the level, as `infra_82_mark_type_auto`).

### `infra_613s_local` pre-decomposed and assembled (Dec 8) — port, not a repair
- aec.tex 2746 (Proposition 6.13): "If p = tp(v/A) and either v is finite or |v| < cf(δ), then p is free
  from some A_i."; 2710 (Theorem 6.10): "At every desired query size whose approximation and testing costs
  are bounded at the originating level, it is computed by transporting sufficiently long approximations".
- Assembly as the single-model `infra_78_tied_local`: the testing size `τ₀ < µ` depends only on the level and
  `|v|` (`infra_613s_upto`); local character at that size (`infra_613s_bounded`) gives a stage; the testing
  reduction makes it full tied freeness.
- Stubs: `infra_613s_bounded` (port of `infra_78_tied_local_bounded`), `infra_613s_upto` (port of
  `infra_78_tiedFree_of_upTo`), `infra_613s_trap` (port of `infra_613_trap_in_stage`, feeds `bounded`).
  New vocabulary `General.IsTiedFreeUpTo` (AEC/Section6/TiedFreeUpToScheme.lean, body of the single-model
  `IsTiedFreeUpTo` with `P.scheme ↦ W`).

### `infra_79s_m76_fragment` assembled from Prop 7.3 for a scheme (Dec 8) — interpretation, NOT a repair
- Paper, Lemma 7.6 proof (aec.tex 2914): "By Proposition 7.3, choose a large-base isolating fragment
  W ⊆ B with |W| ≤ h(|u, c| + ℵ_0) < ν." New stub `infra_73s_uniform_fragment`: at sufficiently
  closed levels a relatively isolated q has an isolating fragment of size ≤ h(|q| + ℵ₀), h fixed by
  the scheme (Prop 7.3, 2852: alternative 2 contradicts isolation, so alternative 1 holds). The
  existing `general_proposition_7_3` is the weak dichotomy (untied marginal, extension along the
  tuple's own host) and does not give the uniform fragment; the scheme port of the paper's 7.3
  (single-model `infra_73_uniform_of_block`, block restriction) is what remains.
- `infra_79s_m76_fragment` is proved from it, with ν strictly closed under h (2804 "A source level
  is required to be strictly closed under those bound functions"; `testingClosed`).

### `infra_613s_upto` proved (Dec 8) — port, not a repair; stub statement refined (interpretation)
- aec.tex 2710 (Theorem 6.10): "There is a specified actual type p_B over B, called its free lift, extending
  p. At every desired query size whose approximation and testing costs are bounded at the originating level,
  it is computed by transporting sufficiently long approximations in A."
- Port of `infra_78_tiedFree_of_upTo`: the tied free lift of `q ↾ A` (`infra_610s_exist`) and `q` answer every
  test up to the testing size as `q ↾ A` does (Lemma 6.9 sequence + saturation move), so Theorem 6.6
  (`infra_72_differing_test`) gives one Galois type and the answers transfer.
- Interpretation (stub statement, my own stub from 04a6081): the arity hypothesis is `#q.idx = κ` (was
  `≤ κ`). The testing size is `max (g (max κ ℵ₀)) ℵ₀` for the Theorem 6.6 bound `g` of the testing tail,
  which is not assumed monotone, so it is fixed by the exact arity ("the bounds below depend on fixed
  scheme data and bounded arities", 2557). `infra_613s_local` applies it at `κ = #p.idx`.

### `infra_613s_trap` proved (Dec 8) — port, not a repair
- aec.tex 2746 (Proposition 6.13): "If p = tp(v/A) and either v is finite or |v| < cf(δ), then p is free
  from some A_i."
- Port of `infra_613_trap_in_stage` (with `infra_613_bounded_in_stage`, `infra_613_pull_exceptions`) to
  `General.SameLevelChain`: rows of fewer than cf(δ) points lie in one stage; either all rows (length < cf δ)
  or, by pigeonhole along a cofinal spine (cf δ < length, length regular), a full-size set of rows lie in one
  stage A_i, giving an approximation sequence of `p ↾ A_i`. Exceptions pull back by the scheme's
  preservation axiom (`W.diagram_preserved`).
- `infra_67s_realize_larger` (Corollary 6.7 for any scheme, first assertion) pre-decomposed along eventual.pdf p. 43 and assembled: stub `infra_67s_amalgam_at_mu` (a level-µ amalgam of `B` and `N` over `A`: "Use the countable exhaustion in the preceding proof, with all source lists and testing thresholds below ν. Perform the compact placement in a chart of N ... first place the source object at level µ by a presentation arrow") and stub `infra_67s_realize_back` ("The placed tuple, all of A, and the previously assigned list together have cardinality at most ν, which is bounded at µ. Saturation at µ therefore realizes their whole joint diagram back in the actual N, fixing the existing parameters"; "an isomorphism of µ-objects implementing the matching enumeration"). Interpretation of the proof route (saturation applied once to all of `B` and `A` inside the amalgam), not a repair; the amalgam statement is equivalent to the corollary (take `Z = N`).

### `infra_613s_bounded` proved (Dec 8) — port, not a repair; `infra_613s_local` complete
- aec.tex 2746 (Proposition 6.13): "If p = tp(v/A) and either v is finite or |v| < cf(δ), then p is free
  from some A_i."
- Port of `infra_78_tied_local_bounded`: a Lemma 6.9 sequence (`infra_69s_exists_seq`) of size
  τ ≥ max(τ₀, |p|, cf δ if cf δ < μ), restricted to τ⁺ rows (regular; τ⁺ < μ since tail levels are strong
  limits), so its length is on one side of cf δ; `infra_613s_trap` traps it in a stage A_i, and any
  approximation of p ↾ A_i with a move is compared with it through a common saturation move
  (`infra_613s_common_move`, port of `infra_78_common_move_mixed`) and two outside-of-two choices.
- Levels: testing-tail levels ∩ the Lemma 6.9 class (Convention 5.3 intersection, 2130).
- With `infra_613s_upto` this completes `infra_613s_local` (assembled in 04a6081), and so
  `infra_713s_cont_finite`.
- `infra_67s_realize_back` proved: Saturation (Definition 5.2(3)) realizes the joint diagram of A and B in the amalgam Z over i(A) at level µ (all of A and B: at most ν < µ occurrences), pulled back into N by the homogeneity isomorphism N ≅ Z'; diagram_iso gives a structural isomorphism θ : Z ≅ N matching the enumerations, and g = k ≫ θ. Interpretation of the proof route (one saturation step for all of B), not a repair.

### Lemma 8.2 mixed reflection, types step (Dec 8) — REPAIR OF STUB DECOMPOSITION
- `infra_82_mixed_reflect_types` took an arbitrary base isomorphism `e` and only the orbit hypothesis,
  so its conclusion was the whole reflection claim and `e` was unusable. The English (3333) "To check
  that the small isomorphism transports the types ..." uses the small isomorphism of 3331 ("Small-level
  homogeneity extends this match to an isomorphism of the small bases"), which carries the first small
  approximation list (isolating fragment `Z` of `(b₁, t₁)`) to its realized copy `Wcopy` whose diagram
  matches the transported list in `N₂.X` (3331 "realize a copy of this list over the second small
  approximation list"). These, and the large pair isomorphism `β` by components, are now hypotheses;
  the caller `infra_82_mixed_reflect_above` already builds all of them.
- Shape: returns an eligible subclass of `R` (mixed Lemma 7.2 "at sufficiently closed eligible levels",
  2816; `infra_82_mark_reflect_general`), with `[CategoricalUnbounded K]` and `hTA` (Definition 8.1,
  3303). `infra_82_mixed_reflect_above` and `infra_82_mixed_reflect_general` now take the same and
  return the subclass directly; callers `Lemma82Steps` and `infra_82_remaining` pass `hTA` (in scope).
- Board edges by the paper's citations in 3333: Theorem 6.6 (`general_theorem_6_6`), the mixed Lemma 7.2
  (`infra_72s_tied_of_isolated_mixed`, "Each list computes the free extension of its small type there"),
  the small pair isomorphism test (`infra_82_pointed_general`).

### Proposition 6.12 for every working scheme pre-decomposed (Dec 8) — interpretation, NOT a repair
- aec.tex 2733: "Proposition 6.12 (Products of bounded types). For bounded types p(x), q(y) over A, realize p
  in an extension B ≥ A and then realize q^B in a further extension. The joint type of (x, y) over A, denoted
  p ⊗ q, is independent of all choices. Binary products are symmetric, with the indicated permutation of
  coordinates. Finite products associate, are permutation invariant, and commute with coordinate projections.
  Furthermore (p ⊗ q)^B = p_B ⊗ q^B. These assertions hold across eligible levels when all originating
  arities and uniform testing costs are bounded at the smallest level."
- `general_proposition_6_12_scheme` (AEC/Section6): the seven clauses of the single-model `proposition_6_12`
  (ProductTied.lean) with `P.scheme ↦ W`, assembled from the stubs `infra_612s_exist`, `_indep`, `_symm`,
  `_assoc`, `_perm`, `_proj`, `_base_change` (one per clause, levels intersected as in Convention 5.3).
- Interpretation 1 (realizations): `General.IsProductTied` (existing vocabulary) — "realize q^B" is the tied
  free lift `General.IsTiedFreeMixed` of Theorem 6.10, with the realization of p and the lift of q at any
  eligible levels ("across eligible levels").
- Interpretation 2 (strength of "independent of all choices" across levels): the joint type over A is its
  actual µ-type, compared on level-µ copies, per 2664 (Cor 6.7) "Types of tuples of length less than ν over A
  obtained in a larger object are actual ν-types". This is the full English claim: a Galois type over A is
  determined by its µ-copy; the paper makes no claim of a literal amalgam between two hosts above µ (the
  scheme's `SameGaloisType` is a literal amalgam, transitive only at one level, BoundedProducts.lean
  `SameGaloisType.trans_via`). Same strength as the single-model clause 2; nothing dropped relative to 2733.
- Interpretation 3 (arities): "bounded types", "arities ... bounded at the smallest level" read as `#idx < µ`
  at the level µ of A, as in `general_theorem_6_10_scheme` (2710 "the costs must remain below the level of A").
- Interpretation 4 (associativity, finite clauses): intermediate products are types over A, so they are taken
  at level µ (`pq.ν = µ`, `General.IsFiniteProductTiedLevel`), as in the single-model clauses 4–6.
- Board: edge `general_proposition_6_12_scheme → infra_713s_lift_proj` (3075 "The finite projections of a free
  lift are the free lifts of the finite projections, by Proposition 6.12").
- `infra_612s_exist` proved (Dec 8) — port of `infra_612_tied_exists`, not a repair: p realizes itself,
  q^B is the tied free lift of q along `p.incl` (`infra_610s_exist`, Theorem 6.10, 2710 "There is a specified
  actual type p_B over B, called its free lift, extending p"), joint `p.join y` (2733 "realize p in an
  extension B ≥ A and then realize q^B in a further extension").
- `infra_612s_indep` proved (Dec 8) — port of `infra_612_tied_indep_core` / `_copies`, not a repair.
  2733 "The joint type of (x, y) over A, denoted p ⊗ q, is independent of all choices." For a bounded test
  list Y in A: a long Lemma 6.9 sequence for q, a move Z₀ of (x₁, Y) along x₁; x₁, x₂ both realize p, so Z₀
  is also a move of (x₂, Y); tied freeness gives both (y_k, x_k, Y) the type of q on Z₀; Theorem 6.6
  (`infra_72_differing_test`) closes; realizations and free lifts at any levels, joints on level-µ copies.
  New helper `infra_612s_move` (ProductTiedScheme.lean): moves along any permitted arrow, the level comparison
  ν ≤ µ read off `vertex_card` (the single model's `infra_612_le_nu`); for a shape with no vertices every
  list is empty and the move is trivial (`diagram_preserved` on the empty list). Interpretation of the
  degenerate vertex-free case only; not a repair.
- `infra_67s_amalgam_at_mu` (Corollary 6.7 for any scheme, the level-µ amalgam) pre-decomposed and assembled. Interpretation of the proof route, not a repair. eventual.pdf p.43 says "Perform the compact placement in a chart of N", and p.30 says how a small part of a large object is handled in such a chart: "In a chart for the large object, choose finite supports for the requested occurrences. Their union has size at most ν; enlarge it to a suborder of size ν and use the presentation arrow. If an already given small object is also to be included, put supports for all its occurrences into the request and use coherence." Route (the scheme form of the single-model proof `exists_strong_embedding_into_larger`): stub `infra_67s_chart_suborder` (chart `N ≅ G(µ)`, a suborder `S ⊆ µ` of size `ν` holding the supports of the image of `A`, and `A → G(S)` by coherence); stub `infra_67s_strip_embed` (Proposition 6.15 at the source level `ν`, aec.tex 2761 "every same-level extension of A embeds into A+ over A ... In particular this applies to ... well-ordered presentations", for the strip `ℕ ×ₗ ν` appended after `S`), used twice to amalgamate `B` and `G(S)` over `A` at level `ν` and once more to keep `G(S)` on its presentation arrow; the order amalgam `L` of `µ` and `S ⊕ₗ (ℕ ×ₗ ν)` over `S` (size `µ`); presentation arrows into `G(L)`, Definition 5.2(2) "Substitution of positions along an order embedding induces an arrow, including when the source and target levels differ". `Z = G(L)`. The levels are the testing tail of `infra_72_testing_tail` (an eligible subclass of the Convention 5.3 class `T5`); only `ν` is used from it. No compact placement or cross-level exhaustion is needed: the only cross-level steps are presentation arrows.
- `infra_67s_chart_suborder` proved, following eventual.pdf p.30 word for word: "In a chart for the large object" (all level-µ objects are isomorphic, so `N ≅ G(µ)` for the well-order `µ`), "choose finite supports for the requested occurrences" (term representatives of the image of `A`), "Their union has size at most ν; enlarge it to a suborder of size ν and use the presentation arrow" (`S = tupleSupport ∪ S₁`, the cross-level arrow `G(S) → G(µ)`), "put supports for all its occurrences into the request and use coherence" (`General.factorImage`). Interpretation of the proof route of Corollary 6.7, not a repair.
- `infra_67s_strip_embed` proved: Proposition 6.15 at the source level `ν` (aec.tex 2761 "Insert into J a fresh convex strip of size µ with countably many disjoint convex substrips, each of size µ ... every same-level extension of A embeds into A+ over A ... In particular this applies to ... well-ordered presentations"), with the strip `ℕ ×ₗ ν` appended after `J` and the substrips its fibres `{n} × ν`; `infra_615_stripTower_of_strip` and `general_615_tower_exhaust` as in `infra_72_testing_tail`. With it `infra_67s_amalgam_at_mu` and Corollary 6.7 for any scheme (`infra_67s_realize_larger`) are sorry-free. Interpretation of the proof route of Corollary 6.7, not a repair.
- `infra_612s_symm` proved (Dec 8) — port of `infra_612_tied_symm_core` / `_copies`, not a repair.
  2733 "Binary products are symmetric, with the indicated permutation of coordinates." The English array
  argument D(a_i, b_j, Z): Lemma 6.9 sequences a for p and b for q with |a| ≤ τ_b < |b|, both shortened to the
  regular length τ⁺ < µ (`infra_612s_exists_seq_small`; tail levels are strong limits); realizing x then y
  agrees with the array entries off ≤ e columns and in each column off ≤ e rows, the reverse order off ≤ e rows
  and in each row off ≤ e columns; a common good entry and Theorem 6.6 close. Joints on level-µ copies.
- `infra_612s_base_change` proved (Dec 8) — port of `infra_612_tied_base_change_level_joints` / `_copies`,
  not a repair. 2733 "Furthermore (p ⊗ q)^B = p_B ⊗ q^B. These assertions hold across eligible levels when all
  originating arities and uniform testing costs are bounded at the smallest level." Sequences a, b, K in A
  (a, b pushed to B along the free lifts, `infra_612s_pushSeq`); a test list Y in B (size bounded by the
  testing function at the smaller level µ) is moved into A over all three (`infra_610s_move_mixed`); both
  sides are an entry of the array D(a_i, b_j, ·) (`infra_612s_product_entry`), Theorem 6.6 at µ' closes.
  Copies at µ' of free lifts / products are free lifts / products (`infra_612s_tiedFreeMixed_copy`,
  `infra_612s_isProductTied_copy`, the latter from Theorem 6.10 at µ' and `infra_612s_indep`).
  The single model's `infra_73_scheme_comp` (restriction of diagrams along any map) is replaced by the
  scheme's restriction along injective maps (`WorkingScheme.diagramEq_precomp`); both uses are injective.
- `infra_612s_assoc` proved (Dec 8) — port of `infra_612_tied_assoc_level_joints` / `_copies`, not a repair.
  2733 "Finite products associate ... These assertions hold across eligible levels when all originating arities
  and uniform testing costs are bounded at the smallest level." Three-dimensional array D(a_i, b_j, c_k) over A:
  `(p ⊗ q) ⊗ r` is read k, then j, then i, and `p ⊗ (q ⊗ r)` is read i, then k, then j
  (`infra_612s_product_entry`); the sequences are longer than a, so a common good triple exists
  (`infra_612s_exists_outside_union`); Theorem 6.6 closes. Intermediate products at the level of A
  (interpretation already recorded for `IsFiniteProductTiedLevel`).
- `infra_612s_perm` proved (Dec 8) — port of `infra_612_tied_finite_perm_level` / `infra_612_finiteLevel_copy`,
  not a repair. 2733 "Finite products associate, are permutation invariant, and commute with coordinate
  projections." n-dimensional array: increasing Lemma 6.9 sequences for the factors (`infra_612s_increasing_seqs`;
  lengths separated by a finite supremum of chosen lengths below µ instead of successor cardinals, a proof
  detail only), generic entries of a finite product (`infra_612s_finite_generic`, one factor at a time with
  `infra_612s_product_entry`), an index tuple good for both orders (`infra_612s_comb`), Theorem 6.6 closes.
  The common bound σ is the maximum of the finitely many arities and ℵ₀ (all `< µ`, 2733 "bounded at the
  smallest level"). Level-µ copies of finite products are finite products (`infra_612s_finiteLevel_copy`).
- `infra_612s_proj` proved (Dec 8) — port of `infra_612_tied_finite_proj_level`, not a repair. 2733 "Finite
  products ... commute with coordinate projections." Generic entries of `j` restricted to the chosen factors
  agree with generic entries of the subproduct `j'` (`infra_612s_finite_generic` twice, `infra_612s_comb`);
  Theorem 6.6 closes. With this `general_proposition_6_12_scheme` (Proposition 6.12 for any working scheme,
  all seven clauses of 2733, same strength as the single-model `proposition_6_12`) is sorry-free.

### Lemma 7.2 mixed-level form for every working scheme pre-decomposed and assembled (Dec 8) — interpretation, NOT a repair

`infra_72s_tied_of_isolated_mixed` (aec.tex 2830 "The second assertion also holds when A is at a smaller
eligible level than B, provided (u, c) and the required uniform bounds are below the level of A"). The
statement is unchanged. Proof route, from 2850: "In the mixed-level case, perform these comparisons at the
uniform test bound below the source level. Mixed realization supplies the required sections, and the same
argument applies to those diagrams." Interpretation: "the required sections" are read as a level-ν section
`B₀` of `B` containing `f(A)` and the query, and a level-ν section `C` of the host of `qB` containing `B₀`
and the tuple, both by `infra_79s_tuple_section` (downward Löwenheim–Skolem clause of the working package);
this is the scheme form of the single-model route (`infra_72_level_hull`, `infra_78_same_level_realization`,
`infra_72_tied_of_isolated_mixed`). "the same argument applies" is the proved same-level
`infra_72_tied_of_isolated_scheme` at ν over `A → B₀`; its eligible subclass is used unchanged. Stubs: 
`infra_72s_mixed_ext` (the extension hypothesis in the sections), `infra_72s_mixed_marg` (the marginal
hypothesis tp(u/B) = tp(u/A)_{B^fr} in the sections), `infra_72s_mixed_move` (a query of `B` read in `B₀`),
`infra_72s_mixed_answer` (answer carried back along `C → host(qB)`). No hypothesis added.
- `infra_72s_mixed_ext` proved (Dec 8), not a repair: the witnesses of `hExt` with the second arrow
  precomposed by `C → host(qB)`; the square `B₀ → C → host(qB) = B₀ → B → host(qB)` and `f = f₀ ≫ j`.
- `infra_72s_mixed_marg` proved (Dec 8), not a repair: a move along `f₀` pushed along `j` is a mixed move
  along `f` (diagram preservation along `j`); `hMarg` answers it; diagram preservation along
  `C → host(qB)` identifies the section answer.
- `infra_72s_mixed_move` proved (Dec 8), not a repair: diagram preservation along `B₀ → B`, as in the
  single-model step `hmv0`.
- `infra_72s_mixed_answer` proved (Dec 8), not a repair: diagram preservation along `C → host(qB)`. With
  this `infra_72s_tied_of_isolated_mixed` (Lemma 7.2 mixed-level form, any working scheme) is sorry-free.
- `infra_713s_lift_proj` pre-decomposed and assembled (Dec 8) — label: interpretation (not a REPAIR OF ENGLISH
  PROOF, not a REPAIR OF STUB DECOMPOSITION). 3075 "The finite projections of a free lift are the free lifts of the
  finite projections, by Proposition 6.12. They are therefore the required products of the lifted marginal types."
  Port of the single-model `infra_713_lift_pi_permitted` / `infra_713_pi_core`: the projections of `q` are tied free
  lifts (`infra_713s_cf_project`, proved); the product given by product independence is read on a level-µ copy
  (new stub `infra_713s_finite_to_level`, port of `infra_712_finiteProduct_toLevel`; copies by mixed downward
  closure, Def 5.2(2), with the Galois identifications pulled back along the copy's host arrow inside one amalgam,
  so no cross-level transitivity); base change of level finite products (new stub `infra_713s_finite_base_change`,
  Prop 6.12 2733 "(p ⊗ q)^B = p_B ⊗ q^B", port of `infra_713_finite_base_change`) makes the projection of `q` the
  product. Assembly helpers proved here: `infra_713s_pi_core`, `infra_713s_tiedFree_base_sameGalois`,
  `infra_713s_level_copy`, `infra_713s_sameGalois_pull`, `infra_713s_productTied_pull_left/_joint`.
- `infra_713s_finite_to_level` proved (Dec 8) — label: interpretation (not a REPAIR OF ENGLISH PROOF, not a REPAIR
  OF STUB DECOMPOSITION). Port of `infra_712_finiteProduct_toLevel`: induction on the number of factors; each
  partial product is replaced by a level-µ copy (`infra_713s_level_copy`, mixed downward closure 5.2(2)), and the
  product relations pull back along the copy's host arrow (`infra_713s_productTied_pull_left/_joint`). Serves 3075
  "by Proposition 6.12": Proposition 6.12's finite clauses are stated for level products (2664 "Types of tuples of
  length less than ν over A obtained in a larger object are actual ν-types").
- `infra_713s_finite_base_change` proved (Dec 8) — label: interpretation (not a REPAIR OF ENGLISH PROOF, not a
  REPAIR OF STUB DECOMPOSITION). Port of `infra_713_finite_base_change` / `infra_713_productTied_base_change`.
  2733 "Furthermore (p ⊗ q)^B = p_B ⊗ q^B": the binary step (`infra_713s_product_base_change`) realizes the
  product of the lifted factors as `p_B` joined with a Theorem 6.10 lift of `q_B` over the host of `p_B`
  (`infra_610s_exist`), and `infra_612s_base_change` identifies it with the lift of `p ⊗ q`; induction on the
  number of factors with Theorem 6.10 lifts of the partial products.
- `infra_713s_lift_det` proved (Dec 8) — label: interpretation (not a REPAIR OF ENGLISH PROOF, not a REPAIR OF STUB
  DECOMPOSITION). 3075 "Applying witnessed uniqueness at the receiving base proves the first assertion." Port of
  `infra_713_lift_det_permitted`: the coordinates of `q`, `q'` form lists over `B` indexed like `L`; the first is
  product-independent by `infra_713s_lift_proj`, the second by `infra_713s_pi_core` (its finite projections have
  the types of those of `q`, hence are tied free lifts, `infra_79s_tiedFreeMixed_right_congr`); Theorem 7.13(1a)
  at `B` (`infra_713s_unique`, "witnessed uniqueness") gives the whole type. The proof has no sorry of its own; it
  waits on `infra_713s_witness` / `infra_713s_witness_unique` through `infra_713s_unique` (board edge added).
  Stale todo/infra_713s_lift.lean removed (both pieces of `infra_713s_lift` are filled).

### Proposition 7.3 for every working scheme restated to the paper (Dec 8) — interpretation, NOT a repair

aec.tex 2852 "Proposition 7.3. There is a bound function h, depending only on the fixed working scheme, with
the following property. Put σ = |u, c| + ℵ_0. At sufficiently closed eligible levels, precisely one of the
following alternatives holds for q = tp(u, c/A): 1. q is isolated relative to u by a fragment of size at most
h(σ); 2. there are an extension A ≤ B at the same level and an extension q_B of q such that q_B ≠ q_{B^fr},
q_B ↾ u = tp(u/A)_{B^fr}." The old `general_proposition_7_3` (GeneralPackage.lean) proved only a weak
dichotomy (second alternative with an untied `IsFreeLift` marginal and the extension to the tuple's own
host, `h = id` at levels depending on σ), which is weaker than the paper and does not give the uniform
fragment. It is deleted and `general_proposition_7_3` is restated in `AEC/Section7/general_proposition_7_3.lean`:
`Xor` of (1) an isolating fragment of size `≤ h(|q| + ℵ₀)` and (2) a same-level extension `qB` (host at the
level of `A`, aec.tex 2802 "All objects and extensions in a displayed type are at one eligible level")
with `SameGaloisType q (qB ↾ f)`, tied-free `u`-marginal and not tied free. `h` and the eligible subclass
of the Convention 5.3 class `T5` do not depend on σ (2866 "These choices are uniform in σ"). Reading
"q_{B^fr}" as the tied free lift is the Section 7 interpretation already recorded. No Lean declaration used the
old statement (board edges only). Stubs: `infra_73s_exclusive` (2880 "Lemma 7.2 excludes the second
alternative when q is isolated, even if an initially given isolating fragment was larger") and
`infra_73s_alt2_exists` (the block restriction, 2868-2878; single-model `infra_73_block_restriction`,
`infra_73_alt2_tied`). `infra_73s_uniform_fragment` (2864 "In particular, every relatively isolated type has
an isolating fragment bounded by h(σ)") is assembled from the two.
- `infra_73s_exclusive` proved (Dec 8), not a repair: the same-level `infra_72_tied_of_isolated_scheme`
  (Lemma 7.2(2)) applied to the second alternative contradicts its failure of tied freeness.
- `infra_713s_cont_whole` pre-decomposed and assembled (Dec 8). aec.tex 3077 "These finite data are precisely the
  finite data of the free lift of the original whole marginal. By the first assertion they determine its whole type
  at the union."; 3075 "Applying witnessed uniqueness at the receiving base proves the first assertion, including its
  mixed-level interpretation." Proof: the restriction p₀ of the mark to C₀ is a tied free lift of L from µ to µ', so
  (new stub `infra_713s_lift_proj_mixed`, from new stubs `infra_713s_cf_project_mixed` and
  `infra_713s_finite_base_change_mixed`, mixed-level forms of the proved one-level pieces — label: interpretation)
  the list L₀ of its coordinates over C₀ is PI at µ'; a tied free lift q of p₀ along C₀ → ⋃ (Thm 6.10) has finite
  projections equal to those of the mark (cf_project + uniqueness of tied free lifts), so by the first assertion
  (`infra_713s_lift_det` at µ') q and the mark have the same type, and the mark is the tied free lift.
  REPAIR OF STUB DECOMPOSITION: the stub quantified over every µ' of the closure tail, but the first assertion and
  Thm 6.10 hold on eligible subclasses, so `µ' ∈ T` is added (as already in `infra_713s_cont_finite`); Definition 7.7
  only asks for a tail ("every larger auxiliary sufficiently closed level below is chosen in its unbounded refined
  subclass", 2802), and `infra_713s_continuity` now takes its tail inside T1 ∩ T2.
- `infra_713s_cf_project_mixed` proved (Dec 8) — label: interpretation. 3075 "The finite projections of a free lift
  are the free lifts of the finite projections ... including its mixed-level interpretation." Same proof as the
  one-level `infra_713s_cf_project`: Theorem 6.10 lift of the selection (`infra_610s_exist`, ν ≤ µ); a differing
  bounded test at the receiving level µ (`infra_72_differing_test`) has size `g(max #ι ℵ₀) < ν` (ν testing-closed),
  so a long approximation sequence of the whole type at ν and a cross-level move (`infra_610s_ta_move`, ν ≤ µ)
  give the contradiction.

### Proposition 7.5(3) product step for every working scheme pre-decomposed and assembled (Dec 8) — interpretation, NOT a repair

`infra_75s_pf_product` (aec.tex 2904 "use symmetry and the definition of product to choose a model W ≥ X
containing x over which b is free from X. Type-identifying amalgamation brings W and the actual coupling
into a common extension, identifying x and b over X. For every bounded c in Y, Lemma 7.2 says that (b, c)/W
is free from X. Hence x and (b, c) have product over X."). Statement unchanged. Port of the single-model
`infra_75_product_extend`: the tied free lift `y_b` of the marks into the host of `x` is Theorem 6.10
(`general_theorem_6_10_scheme`), the identification of `x ⊗ b` with `(x, y_b)` is Proposition 6.12
independence (`infra_612s_indep`, proved), the common extension is `infra_75s_type_amalgam` (stub; the Galois
witness compressed to the level of `X` by the mixed downward clause, as in `exists_level_copy`), the pushed
marginal is tied free (`infra_75s_target_push`, `infra_75s_base_congr`, stubs), and Lemma 7.2 is the
same-level `infra_72_tied_of_isolated_scheme`, with relative isolation of `tp(b, c/X)` from all-domination
(Definition 7.4). Interpretation of the proof route (the "model W" is the host of `x` with `y_b`), as in the
single-model proof. No hypothesis added.
- `infra_713s_finite_base_change_mixed` proved (Dec 8) — label: interpretation. 2733 "(p ⊗ q)^B = p_B ⊗ q^B"; 3075
  "... including its mixed-level interpretation." Binary case (helper `infra_713s_product_base_change_mixed`) from
  Proposition 6.12 `infra_612s_base_change`, which is already stated across levels ν ≤ µ; finite case by induction,
  the partial product lifted by Theorem 6.10 across levels.
- `infra_713s_finite_base_change_mixed` proved (Dec 8) — label: interpretation. 2733 "(p ⊗ q)^B = p_B ⊗ q^B"; 3075
  "... including its mixed-level interpretation." Binary case (helper `infra_713s_product_base_change_mixed`) from
  Proposition 6.12 `infra_612s_base_change`, which is already stated across levels ν ≤ µ; finite case by induction,
  the partial product lifted by Theorem 6.10 across levels.
- `infra_713s_finite_base_change_mixed` proved (Dec 8) — label: interpretation. 2733 "(p ⊗ q)^B = p_B ⊗ q^B"; 3075
  "... including its mixed-level interpretation." Binary case (helper `infra_713s_product_base_change_mixed`) from
  Proposition 6.12 `infra_612s_base_change`, which is already stated across levels ν ≤ µ; finite case by induction,
  the partial product lifted by Theorem 6.10 across levels.
- `infra_713s_finite_base_change_mixed` proved (Dec 8) — label: interpretation. 2733 "(p ⊗ q)^B = p_B ⊗ q^B"; 3075
  "... including its mixed-level interpretation." Binary case (helper `infra_713s_product_base_change_mixed`) from
  Proposition 6.12 `infra_612s_base_change`, which is already stated across levels ν ≤ µ; finite case by induction,
  the partial product lifted by Theorem 6.10 across levels.
- `infra_713s_lift_proj_mixed` proved (Dec 8) — label: interpretation. 3075 "The finite projections of a free lift
  are the free lifts of the finite projections, by Proposition 6.12. They are therefore the required products of the
  lifted marginal types. ... including its mixed-level interpretation." Mixed form of `infra_713s_lift_proj`: the
  projections are tied free lifts (`infra_713s_cf_project_mixed`); helper `infra_713s_pi_core_mixed` reads the PI
  product on a level copy at the base level µ (`infra_713s_finite_to_level`) and base-changes it to µ'
  (`infra_713s_finite_base_change_mixed`); helper `infra_713s_tiedFree_base_sameGalois_mixed`.
  `infra_713s_cont_whole` now waits only on `infra_713s_lift_det` → `infra_713s_unique` (Lemma 7.12 witnesses).
- `infra_713s_witness` (Lemma 7.12(1), any scheme): board edges added following the citation, no code change.
  aec.tex 3054 "At stage i, finite domination makes the actual b_i free over M_i from A ... Theorem 7.9 supplies an
  all-dominated realization over M_i + b_i. Primeness embeds it into a compatible actual ambient over this tuple" —
  edges `general_theorem_7_9_scheme` → witness and `lemma_7_11` (finite domination) → witness. The any-scheme
  Theorem 7.9 (`infra_79s_*`) is open, so the witness is blocked on it.

### Proposition 7.5(3) free evaluation for every working scheme filled (Dec 8) — interpretation, NOT a repair

`infra_75s_pf_project` (aec.tex 2904 "Symmetry and projection give the free evaluation of x on every bounded
test c from Y."). Statement unchanged. Port of the single-model `infra_75_eval_one`: symmetry of the
level-joint product (Proposition 6.12, `infra_612s_symm`) of `x ↾ X` with the marks `(b, c)`, against the
product built from a tied free lift `y` of `x ↾ X` into the host of `x` (Theorem 6.10), makes `x` the free
side; "projection" is read as restriction of the aligned diagram to the coordinates of `c` (reindexing), as in
the single-model proof; `y` and the given tied free lift `qB` then answer the test alike on one sequence-move
(`infra_69s_exists_seq`, `infra_610s_ta_move`). Interpretation of "projection". No hypothesis added.

### Lemma 7.6 mixed, marginal step for every working scheme pre-decomposed and assembled (Dec 8) — interpretation, NOT a repair

`infra_79s_m76_marginal` (aec.tex 2920 "Lift q_{A'} freely to B. The marginal on u then agrees with the
marginal of q_B."). Statement unchanged. The paper gives no separate argument for this sentence; the proof is
the single-model one (`infra_78_tied_descent_mixed`, marginal block), read off the same paragraph: if the
`u`-marginals differed, Theorem 6.6 at `l` (`infra_72_differing_test`) gives a separating query `Y` from `B`
of size below `ν` (the uniform test bound, aec.tex 2850); "the majority evaluation of tp(w/A) against the
candidate tuple" (aec.tex 2920) is the new stub `infra_79s_m76_majority` (scheme form of
`infra_78_tied_majority_mixed`; `tp(Y/A)` is the tuple `Y` over `B` hosted at `B`, restricted along `f`, and
its approximation sequence inside `A` is `infra_79s_id_seq`, "computed by taking a level-ν section containing
A and w", aec.tex 2916); "Choose one index outside the two exception sets" is `infra_76_two_good`; the equal
marginals downstairs then give equal answers. Interpretation of the route. No hypothesis added.

### Lemma 7.6 mixed, approximation step for every working scheme (Dec 8) — REPAIR OF STUB DECOMPOSITION

`infra_79s_m76_approx` (aec.tex 2916-2922). The stub chose the fragment `Z ⊆ A` before any bound on the
length of the tuples `q_A` (only `#qA.idx < ν`). The paper chooses the approximation list for the given
`(u, c)`: aec.tex 2916 "Enlarge its testing bound to include the arities of w and (u, c) and choose τ larger
than the two exception bounds that will occur below." The statement now reads `∀ σ < ν, ∃ Z, … #qA.idx ≤ σ
→ …`; the only user, `infra_79s_mixed_76`, has `q_A` in hand and takes `σ = |q_A|` (its own statement is
unchanged). No hypothesis added to any paper statement. Proof: `Z` is the concatenation of an approximation
sequence of `tp(w/A)` inside `A` (`infra_79s_id_seq`, "a level-ν section containing A and w") at query size
`(σ + |w| + ℵ₀)⁺`; sequences of `q_A`, `q_A'` cut to that length (`infra_69s_exists_seq` and the new stub
`infra_79s_seq_shrink`) make both majority exception sets (`infra_79s_m76_majority`) smaller than the
`w`-sequence; "Choose one index outside the two exception sets. The candidates agree on w_i, because w_i lies
in Z, so their free lifts agree on w" (aec.tex 2920) is `infra_76_two_good` and the agreement over `Z`.

### Proposition 7.8 for every working scheme: `infra_78s_stage` pre-decomposed (Dec 8)

`infra_78s_stage` (aec.tex 2977-2985 "Fix a stage i at which all the required lists are isolated") is now
assembled, sorry-free, from six stubs: `infra_78s_st_fodor` (2977-2981 "Fodor's pressing-down argument
[Fod56] makes j(i) constant on a stationary subset ... Partitioning the stationary subset into these ρ
possibilities retains a stationary piece"), `infra_78s_st_free` (2983 "In the final union ... Local character
makes its type free from some X_j. Its restrictions at every later successor are then free from their
preceding base"), its pieces `infra_78s_st_union` (the final union), `infra_78s_tied_restrict` and
`infra_78s_tied_base_mono` (ports of `infra_78_tiedFree_restrict` / `infra_78_tiedFree_base_mono`), and
`infra_78s_tied_reindex`.
- REPAIR OF STUB DECOMPOSITION: `General.Matrix78.Dich` (infra_78s_matrix.lean) asked for a nonfree
  extension at the successor for *every* nonisolated list simultaneously. aec.tex 2973: "if some list d of
  length at most λ from S_i makes tp(b, d/X_i) nonisolated relative to b, apply Proposition 7.3. It gives a
  same-level extension of X_i in which this joint type has a nonfree extension". Restated: if some list is
  nonisolated, the successor has a nonfree extension for one chosen nonisolated list. Only `infra_78s_engine`
  (stub) produces it and only `infra_78s_stage` consumes it.
- interpretation (not a repair): "at most ρ^λ = ρ possible lists" (2981) counts lists up to reindexing by
  their length (a cardinal ≤ λ); `infra_78s_tied_reindex` makes the nonfree property invariant under it.
- `infra_713s_witness_unique` (Lemma 7.12(2) for any scheme) pre-decomposed and assembled. Interpretation of the proof route, not a repair; statement unchanged. aec.tex 3046 "Two lists supplied with witnessing chains have a unique whole amalgamation type over A, determined by the successive marginal types over A"; 3058 "The final common ambient identifies every mark." Assembly (port of `lemma_7_12_of_marks` / `infra_712u_marks_of_common`): the common object of stub `infra_713s_wu_common` identifies the two chains' marks; each chain's ambient `top` identifies its marks with its list; the three identifications compose at the level µ by Theorem 6.6 amalgamation (`infra_79s_amalgam_subclass`, `infra_79s_trans_at`; aec.tex 2643 "At sufficiently closed levels, C has amalgamation"). Stubs along 3056–3058: `infra_713s_wu_common` (3056 "Build common objects N_i and coherent arrows from M_i^0, M_i^1 into N_i, agreeing on A and identifying all marks already processed"), `infra_713s_wu_succ` (3058 "At a successor, take the free lift over N_i of the next common marginal type over A ... Amalgamate ... Then amalgamate M_{i+1}^1 in the same way"; port of `infra_712u_succ`), `infra_713s_wu_limit` (3058 "At limits, coherent unions give the required arrows"; port of `infra_712u_packed_limit`, with the chain-union bound of aec.tex 2101 "whose union has total cardinality µ" taken as the stub hypothesis `#(Set.Iio k) ≤ µ`; longer chains are handled inside `infra_713s_wu_common` as in `infra_712u_common_long`). Theorem 7.9 is not used.
- `infra_78s_tied_restrict` proved (Dec 8): general-scheme port of `infra_78_tiedFree_restrict` (aec.tex 2983 "Its
  restrictions at every later successor are then free from their preceding base"). Statement unchanged. Not a repair.
### Theorem 7.9, continuity of the lifted mark for every working scheme pre-decomposed and assembled (Dec 8) — interpretation, NOT a repair

`infra_79s_lift_continuity` (aec.tex 2928 "A bounded marginal type p satisfies the continuity condition used
here if the following holds at every sufficiently closed eligible level to which p is freely lifted."; "The type
at X_0 is required to be the appropriate free lift of p"). Statement unchanged. Port of the single-model
`infra_78_def77_transfer_lift`: on the tail of `p`, a chain mark whose stage-0 restriction is the free lift of
the lifted type along `B → X₀` is the free lift of `p` along `X → B → X₀` by transitivity (aec.tex 2938
"transitivity gives freeness from X_0"), new stub `infra_79s_tied_trans` (scheme form of
`infra_78_tiedFreeMixed_trans_gen2`). No hypothesis added.
- `infra_713s_wu_succ` proved (Lemma 7.12(2) for any scheme, successor of the common objects): port of `infra_712u_succ`. aec.tex 3058 "take the free lift over N_i of the next common marginal type over A, with realization c" (Theorem 6.10 existence, `infra_610s_exist`); "Its restriction to either image of M_i^r is the prescribed type of b, by transitivity" (restriction of tied freeness, new helper `infra_713s_wu_tiedFree_restrict`, port of `infra_712u_tiedFree_restrict`, then Theorem 6.10 uniqueness `infra_610s_unique`; for the second chain the base tuple is changed within its Galois type by `infra_713s_tiedFree_base_sameGalois`); "Amalgamate the next stage ... identifying b_i^0 with c. Then amalgamate M_{i+1}^1 in the same way" (`infra_75s_type_amalgam` twice); "Retain the old common object throughout" (Theorem 6.6 amalgamation of the two over the host of c, `infra_79s_amalgam_subclass`). Not a repair.
- `infra_78s_tied_base_mono` proved (Dec 8): general-scheme port of `infra_78_tiedFree_base_mono` (aec.tex 2983 "Its restrictions at every later successor are then free from their preceding base"): the image of a Lemma 6.9 sequence for `q ↾ X` is an approximation sequence for `q ↾ A`; a common move compares both majorities. Lemma 6.9 at the level is the hypothesis `Hseq` (supplied by `infra_69s_exists_seq` at κ). Not a repair.
- `infra_78s_tied_reindex` proved (Dec 8): aec.tex 2981 ("at most ρ^λ = ρ possible lists"): left congruence (equal joints) and right congruence along the identity Galois identification (`infra_79s_tiedFreeMixed_left_congr` / `_right_congr`). Not a repair.
- `infra_78s_st_union` proved (Dec 8): aec.tex 2973-2983 ("At limits use the working scheme's unions ... All these unions have size κ, since ρ^+ < κ. ... In the final union"): Lemma 5.4 unions (`General.general_54_directed_union`) of both ρ⁺-chains (cover bound ρ⁺·κ = κ), and `X_∞ → Y_∞` from the union property of `X_∞`. Not a repair.
- `infra_78s_st_fodor` proved (Dec 8): aec.tex 2977-2981 ("Because S_i is continuous and |d_i| ≤ λ < cf(i), there is j(i) < i with d_i ⊆ S_{j(i)}. Fodor's pressing-down argument [Fod56] makes j(i) constant on a stationary subset. ... There are at most ρ^λ = ρ possible lists in the resulting fixed S_j. Partitioning the stationary subset into these ρ possibilities retains a stationary piece"): continuity of S_i with the cofinality bound, `infra_78_stationary_high_cof` and `infra_78_stationary_fixed_list`; the count is 2^λ·ρ^λ = ρ. Interpretation (stub restated before filling): the fixed list is indexed by a subset of λ (lists counted up to reindexing; the index type stays in universe u). `infra_78s_stage` adjusted to it.
- `infra_78s_st_free` proved (Dec 8): aec.tex 2983 ("In the final union, the tuple (b, d) has length at most λ < ρ^+. Local character makes its type free from some X_j. Its restrictions at every later successor are then free from their preceding base"): the final union as a `SameLevelChain`, Proposition 6.13 (`infra_613s_local`), base monotonicity, restriction, and the reading of the type over `X_k` in `Y_k` (`infra_78s_tied_host_pull`). Not a repair.

### Proposition 7.3 for every working scheme: `infra_73s_alt2_exists` pre-decomposed (Dec 8)

Route. No any-scheme form of the block presentation existed (the single-model `BlockRestriction.lean` /
`AltTwoTied.lean` run on `SingleModelData` order presentations `P.E`, `Placement.Lifts` and `P.D`). The
General API has everything the paper's construction needs: the well-ordered presentations of Definition
5.2(2) with naturality across moved positions (`TermPresentationData` / `General.NaturalPresentation`:
`pres`, `natural`, `arrow`), Lemma 6.4 (`General.general_64_wellOrdered`), bounded diagram homogeneity
(`W.diagram_iso`), the testing theorem (`infra_72_differing_test`), approximation lists (`infra_69s_exists_seq`)
and Theorem 6.10 (`infra_610s_exist`, `infra_610s_unique`). So the single-model files are ported onto it,
copying their structure; the order combinatorics of `BlockRestriction.lean` (`Infra73MeetsBlock`,
`infra_73_clean_block`, `infra_73_mv`, `infra_73_reservoir`) are order-generic and are reused as they are.

`infra_73s_alt2_exists` (aec.tex 2866-2878) is assembled, sorry-free, from:
- `infra_73s_block_restrict` (2866-2876: "Present A = F (I) on a well-order ... Let Z_0 be the set of all term
  values on J_0 ... Set A_* = F (J_0 ∪ J) ≤ A ... The restrictions of q^0 and q^1 to A_* are equal ... an
  isomorphism f: A_* ≃ A may be chosen to fix those bounded lists"); A_* ≤ A followed by f is one arrow
  g: A → A fixing the approximation list pointwise, as in the single-model `Infra73BlockRestriction`.
- `infra_73s_alt2_of_block` (2878: "Transport the inclusion A_* ≤ A along f ... This is the second
  alternative"), port of `infra_73_alt2_tied`, with its pieces `infra_73s_restrict_fixed` and
  `infra_73s_tied_of_fixed` (2876: "Their majority evaluations show that q^0 and p over A are free from A_*
  ... The transport assertion for free types then gives f q^0 ↾ A_* = q"), ports of `infra_73_restrict_fixed`
  and `infra_73_tied_of_fixed`.
- The competitor q^1 (2870: "Choose q^1 ≠ q^0 = q with the same marginal p and the same diagram on Z_0") is
  the failure of `IsIsolatingFragment` on Z_0, inline.
- interpretation (not a repair): "Choose an infinite χ large enough for the testing theorem at arity σ, for
  the approximation lists for q and its marginal p, and for the finitely many joint comparisons made below.
  These choices are uniform in σ" (2866) is a bound function `c` produced by `infra_73s_alt2_of_block` (the
  testing / Theorem 6.10 bound) and consumed by `infra_73s_block_restrict`, which for every such `c` gives one
  `h` and one eligible subclass serving every σ below the level, with an approximation list of length at
  least `c(σ)`.
- `infra_713s_wu_limit` proved (Lemma 7.12(2) for any scheme, limit of the common objects): aec.tex 3058 "At limits, coherent unions give the required arrows." The common objects `N_i` (`i < k`) have a chain union (Definition 5.2, aec.tex 2101 "For an increasing nonempty chain of objects at level µ, whose union has total cardinality µ, the union is an object at that level and the inclusions into it are arrows. If all members of the chain map by the inclusions into one object Z ... then the inclusion of the union into Z is an arrow"); both chain stages `M_k`, `M'_k` are continuous (Definition 7.10 "A witnessing chain is a continuous chain"), so the chain union of the earlier stages maps onto them, its inverse is an arrow by coherence (aec.tex 2101 "They are coherent"), and the universal arrow gives the factor (helpers `infra_713s_wu_factor_continuous`, port of `infra_712u_factor_continuous`; `infra_713s_wu_inverse_arrow`, a copy of the Section 8 helper `infra_82_inverse_arrow_general`; `infra_713s_wu_step_refl`). Not a repair.
- REPAIR OF STUB DECOMPOSITION: `infra_713s_wu_common` (Lemma 7.12(2) for any scheme, the common objects) is assembled from two stubs by the length of the chain, as in `infra_712u_common_of_parts`: `infra_713s_wu_short` (`|δ| ≤ µ`, aec.tex 3036 "In uses at level µ, the chain has total size µ, in particular |δ| ≤ µ"; the recursion of 3056–3058 with `infra_713s_wu_succ` and `infra_713s_wu_limit`) and `infra_713s_wu_long` (`|δ| > µ`; interpretation: the Lean `TupleList` allows empty entries, so a list of total size `< µ` can have more than `µ` entries, and then all but at most `µ` successor steps of each chain are onto and the common object is kept there, as in `infra_712u_common_long`). Statement of `infra_713s_wu_common` unchanged. Edges succ/limit → common moved to succ/limit → short/long. Line reference corrected: the 7.12(2) statement quote "Two lists supplied with witnessing chains have a unique whole amalgamation type over A" is aec.tex 3051 (not 3046).
- `infra_73s_restrict_fixed` proved (Dec 8): port of `infra_73_restrict_fixed`. If q and q ↾ g differed, the
  testing theorem (`infra_72_differing_test`) gives a query Y of size ≤ c(σ) ≤ τ separating them; since g
  fixes the list and preserves diagrams, q's answer on g(Y) is the majority value of the list on Y, hence equals
  q's answer on Y (`infra_72_majority_unique`). aec.tex 2876 "Their majority evaluations show that q^0 and p over
  A are free from A_*". Not a repair.
- `infra_73s_tied_of_fixed` proved (Dec 8): port of `infra_73_tied_of_fixed`, shorter than the single-model
  proof. Take the free lift q^T of Theorem 6.10 along g (`infra_610s_exist`). If q^T and q differed, the testing
  theorem gives a separating query Y of size ≤ c(σ) ≤ τ; because g fixes the list pointwise, Y is its own move
  along g, so tied freeness of q^T answers Y as q does, a contradiction. Hence q^T = q and q is tied free along g
  (`infra_79s_tiedFreeMixed_right_congr`). aec.tex 2876 "Their majority evaluations show that q^0 and p over A
  are free from A_*". Not a repair.

### Proposition 7.8 for every working scheme: `infra_78s_shrink` and `infra_78s_engine` pre-decomposed (Dec 8)

- `infra_78s_shrink` (aec.tex 2987-2999) is now assembled, sorry-free, from two stubs: `infra_78s_sh_build`
  (2987-2995 "Build a θ^+-chain of level-λ pairs A_α ≤ U_α inside X_i ≤ Y_i ... Their union A ≤ U is still
  level λ"; outputs the union, the anchors, b with `fu ∘ b = M.b i`, `range fu ⊆ S_i`, and for every small
  subtuple and every τ < λ a family of copies inside A computing the large-base type on tests of size ≤ τ
  with ≤ |Z| + ℵ₀ exceptions — the content of "Requirement 1 supplies μ copies of every small subtuple in a
  later A_α, with bounded exceptions") and `infra_78s_sh_majority` (2995-2997 "The majority characterization
  of free extension now says that tp(b, c/X_i) = tp(b, c/A)^fr_{X_i}"). The same-type clause is the
  restriction of the type along A ≤ U inside X_i ≤ Y_i; the isolation clause is the choice of i (2999 "The
  large type is isolated by the choice of i"); the Lemma 7.6 transfer to A is downstream
  (`general_proposition_7_8_scheme`). Statement unchanged. Not a repair.
- `infra_78s_engine` (aec.tex 2938-2975) is now assembled, sorry-free, from three stubs:
  `infra_78s_en_levels` (2940-2942 "Choose a much larger eligible level κ and a cardinal ρ such that
  λ < ρ = ρ^λ, ρ^+ < κ ... first choose a sufficiently large power 2^ξ with ξ ≥ λ for ρ, and then choose an
  eligible κ above ρ^+"), `infra_78s_en_seed` (2942 "Extend X by a presentation arrow to a level-κ object
  X_0, and choose Y_0 ≥ X_0 containing a realization b of the free lift of p") and `infra_78s_en_build`
  (2948-2975, the ρ⁺ recursion). κ is taken in T' ∩ (the seed's class) ∩ (the recursion's class), an
  eligible subclass by `EligibleSubclass.inter` (2802 "every larger auxiliary sufficiently closed level
  below is chosen in its unbounded refined subclass"). Interpretation: the engine now takes `p.ν = λ`
  (p at X's level), already a hypothesis of `infra_78s_pair` (which now passes it) and of
  `general_proposition_7_8_scheme` (2802 "All objects and extensions in a displayed type are at one
  eligible level"); used for the free lift in the seed. Not a repair.
- REPAIR OF STUB DECOMPOSITION (bookkeeping): all `infra_78s_*` files are now root-imported in AEC.lean
  (earlier 78s commits relied on transitive imports through `infra_78s_pair`).
- `infra_78s_sh_majority` proved (Dec 8): aec.tex 2995-2997 ("move a large-base query into A over the selected copies and over canonical approximations for the small type. Choose an index outside the exception sets for the query and its moved copy. The actual answer therefore equals the small free evaluation. The testing theorem identifies the whole type"): Lemma 6.10's mixed move (`infra_610s_move_mixed`, via the helper `infra_78s_common_move_two` for two raw families at once), an index outside the two exception sets (`infra_78_exists_outside_two`), and transitivity (`infra_613s_trans`). Not a repair.
- `infra_78s_en_levels` proved (Dec 8): aec.tex 2942 ("first choose a sufficiently large power 2^ξ with ξ ≥ λ for ρ, and then choose an eligible κ above ρ^+"): ρ = 2^λ (Cantor, (2^λ)^λ = 2^(λ·λ) = 2^λ) and κ ≥ ρ⁺⁺ in the unbounded class. Not a repair.
- `infra_73s_alt2_of_block` proved (Dec 8): port of `infra_73_alt2_tied` with B := A, f := g, q_B := q^1.
  Restriction: `infra_73s_restrict_fixed` and Galois transitivity (`infra_79s_galois_trans`) with the
  hypothesis that the two restrictions agree (2878 "Its restriction is q because the two restrictions to A_*
  agree"). Marginal: `infra_73s_tied_of_fixed` for p = q ↾ u on the u-copies of the list (new
  `infra_73s_marginalSeq`, from Lemma 6.9 (S3) `subtuple_uniform`), moved to q^1 ↾ u by
  `infra_79s_tiedFreeMixed_right_congr` (2878 "Its marginal is the free lift of p"). Joint: Theorem 6.10
  uniqueness (`infra_610s_unique`) against `infra_73s_tied_of_fixed` for q (2878 "Its joint type is not free,
  since the unique free lift before transport was q^0, distinct from q^1"). Not a repair.
- REPAIR OF STUB DECOMPOSITION: `infra_73s_tied_of_fixed` now also exports that its bound `c` is monotone (it is
  the monotone testing bound, aec.tex 2606 "there is a monotone cardinal function g(σ)"), needed to apply it to
  the marginal p, whose arity is at most that of q. Only `infra_73s_alt2_of_block` uses it.
- `infra_73s_block_restrict` pre-decomposed and assembled (Dec 8) from `infra_73s_br_core` (2866-2874: the block
  copy i : A_* → A with a preimage of the approximation list, and equal restrictions of q^0, q^1 to A_*) and
  `infra_73s_br_fix` (2876 "an isomorphism f: A_* ≃ A may be chosen to fix those bounded lists, by bounded
  diagram homogeneity"); g = φ ≫ i, and the equal restrictions move along φ (`infra_79s_restrict_type`). Not a
  repair. `infra_73s_br_core` is the remaining combinatorial core (Lemma 6.4 placements over A ≅ F(Bk ×ₗ M),
  the clean block, the moved-query answer through `TermPresentationData.natural`, the testing theorem over A_*).
- `infra_73s_br_fix` proved (Dec 8): arrows preserve bounded diagrams (Definition 5.2(3)), so the list in A_*
  and its image in A have one diagram; `W.diagram_iso` gives a structural isomorphism A → A_* returning the
  image to the list. aec.tex 2876 "by bounded diagram homogeneity". Not a repair.
- REPAIR OF STUB DECOMPOSITION: `infra_713s_wu_short` (`|δ| ≤ µ`) and `infra_713s_wu_long` (`|δ| > µ`) are both restrictions of one recursion `infra_713s_wu_recursion` (any length of chain; port of `infra_712u_good2`, which subsumes `infra_712u_good`), aec.tex 3056-3060 "Build common objects N_i and coherent arrows from M_i^0, M_i^1 into N_i, agreeing on A and identifying all marks already processed. At a successor, take the free lift over N_i of the next common marginal type over A, with realization c. ... Retain the old common object throughout. At limits, coherent unions give the required arrows. The final common ambient identifies every mark." Stubs: `infra_713s_wu_good` (the recursion is valid at every stage, by well-founded induction along `WithTop δ` with the `ChainEngine` objects) from the packed steps in `infra_713s_wu_packed`: `infra_713s_wu_base_R`, `infra_713s_wu_succ_R` (successor, from `infra_713s_wu_succ`), `infra_713s_wu_trivial_R` (interpretation of "Retain the old common object throughout": at an index with empty entry and onto steps on both chains the state is kept), `infra_713s_wu_stable_R` with `infra_713s_wu_stable_side` (a limit where the state is eventually constant keeps it), `infra_713s_wu_cof_R` with `infra_713s_wu_limit_finish` (other limits: the coherent union over the cofinal nontrivial stages), and the counts `infra_713s_wu_nonsurj_card`, `infra_713s_wu_nontriv_card` (a list of total size `< µ` has at most `µ` nontrivial indices). Interpretation: level-`µ` objects of an arbitrary scheme have their own carriers, so a packed arrow is a function on the disjoint union of all level-`µ` occurrences (`infra_713s_wuU`) agreeing on its source's occurrences with a permitted arrow; laws are stated on source occurrences only. Only `#(Σ i, L.indexAt i) < µ` is used, not finiteness of entries (aec.tex 3051 "This assertion also permits bounded, rather than finite, individual tuples"). Edges succ/limit → short/long moved to the nodes that cite them.
- REPAIR OF STUB DECOMPOSITION: `infra_713s_wu_limit` restated: the hypothesis `#(Set.Iio k) ≤ µ` is replaced by the existence of a cofinal set of at most `µ` earlier indices (the earlier form is the special case of the whole of `Set.Iio k`), so the coherent union also serves chains longer than the level; the "total cardinality µ" clause of the chain-union axiom (aec.tex 2101 "For an increasing nonempty chain of objects at level µ, whose union has total cardinality µ, the union is an object at that level") is met since the union is generated by the cofinal members. Proof updated; still sorry-free.

### Proposition 7.8 for every working scheme: `infra_78s_en_seed` pre-decomposed and assembled (Dec 8)

- `infra_78s_en_seed` (aec.tex 2942 "Extend X by a presentation arrow to a level-κ object X_0, and choose
  Y_0 ≥ X_0 containing a realization b of the free lift of p") is now assembled, sorry-free, from
  `infra_78s_es_present` (the presentation arrow X → X_0: chart X ≅ G(λ), then the arrow of the
  initial-segment embedding λ ↪ κ, Definition 5.2(2) "including when the source and target levels differ"),
  Theorem 6.10 existence across levels (`infra_610s_exist`, 2710 "There is a specified actual type p_B over B,
  called its free lift, extending p") and `infra_78s_es_galois` (a tuple over X hosted at κ with the bounded
  diagrams of p has the type p: level-λ copy, the testing theorem at λ, then the Corollary 6.7 placement
  `infra_67s_amalgam_at_mu` to bring the witness up to κ). The level class is the intersection of the two
  subclasses. Interpretation (not a repair): "a realization b of the free lift of p" is read as the tied free
  lift (`General.IsTiedFreeMixed`) realized in Y_0 ≥ X_0, with tp(b/X) = p ("extending p"). Statement
  unchanged.
- `infra_78s_es_present` proved (Dec 8): aec.tex 2942 "Extend X by a presentation arrow to a level-κ object X_0"; chart X ≅ G(λ) (empty diagram, Lemma 5.4) followed by the presentation arrow of the initial-segment embedding of the level orders λ ↪ κ (Definition 5.2(2) "including when the source and target levels differ"). Not a repair.
- `infra_78s_es_galois` proved (Dec 8): aec.tex 2942 "containing a realization b of the free lift of p" with 2710 "free lift, extending p". A level-λ copy of the κ-hosted tuple (Definition 5.2(2) mixed downward closure, `infra_713s_level_copy`) has the bounded diagrams of p, hence the type p by the testing theorem at λ (`infra_72_differing_test`, aec.tex 2643); the witness is compressed to level λ (`infra_79s_compress`) and amalgamated with the large host over the copy at κ (Corollary 6.7 placement, `infra_67s_amalgam_at_mu`). Interpretation (not a repair): "realization of the free lift of p" includes tp(b/X) = p for b hosted at κ.
- `infra_73s_br_core` pre-decomposed and assembled (Dec 8, aec.tex 2866-2874) over three stubs:
  `infra_73s_br_seq` (2866/2868: a sublist of (τ+ℵ₀)⁺ rows of an approximation list is one, so "Its size has
  a bound depending only on σ"), `infra_73s_br_place` (2870 "By Lemma 6.4, give both types placements over
  the displayed presentation of A": `General.general_64_wellOrdered` over A ≅ F(Bk ×ₗ M)) and
  `infra_73s_br_moved` (2872 "No position of either candidate separates the interior of J, so the move
  preserves the natural diagram with either candidate": port of `infra_73_moved_answer` with
  `natDiag_pattern`). Inline: the chart A ≅ F((σ⁺).ord ×ₗ µ) by `W.diagram_iso` on the empty list, J_0 =
  list supports ∪ a χ⁺ reservoir in every block, Z_0 = term values on J_0, the clean block
  (`infra_73_clean_block`), A_* = F(J_0 ∪ J) with A_* → A by `N.arrow` and the chart, and the testing
  theorem over A_* (`infra_72_differing_test`) with the reservoir move (`infra_73_mv`). Bounds, all
  functions of σ = |q| + ℵ₀: τ = max(c(σ), σ, ℵ₀); χ = 2^max(g(σ), σ, b) (aec.tex 2630 "χ > b + σ, χ^σ = χ";
  2866 "χ large enough for the testing theorem at arity σ"); h = max(|labels|, ℵ₀, (τ+ℵ₀)⁺, χ⁺) (2880
  "Choose h(σ) to bound the size of Z_0 for these uniform choices"); levels: the testing tail ∩ the
  approximation-list class ∩ the levels closed under these (`testingClosed`). interpretation (already noted
  for this node): uniformity in σ as one `h` and one eligible subclass for each bound `c`. Not a repair.
  Design note: the parent plan's six stubs (present/frag/place/clean/moved/testing) were merged into three;
  the presentation, fragment, clean block and testing steps are short enough to run inline.
- `infra_73s_br_seq` proved (Dec 8): a subset of (τ+ℵ₀)⁺ indices (`le_mk_iff_exists_set`) keeps
  `concat_bounded` and `few_exceptions` (the exceptional indices of a query inject into those of the full
  list). aec.tex 2868 "Its size has a bound depending only on σ". Not a repair.
- `infra_73s_br_place` proved (Dec 8): `General.general_64_wellOrdered` with the constant host `q.host`,
  arrow `ψ ; q.incl`, prescription `q.val` (coherence is reflexivity of the reindexed list), and term
  representatives of the placed tuple (`exists_termRep`). aec.tex 2870 "By Lemma 6.4, give both types
  placements over the displayed presentation of A". Not a repair.
- `infra_73s_br_moved` proved (Dec 8): both placed joints are lists of terms over J' (`pushOcc_term`); the
  moved list has the same order pattern against the placement positions (`infra_73_not_meets`, since none
  meets block b) and among itself (`mv` strictly monotone), so `natDiag_pattern` gives equal diagrams in
  F(J'), and the placement transfers both answers to q. aec.tex 2872 "the move preserves the natural
  diagram with either candidate". Not a repair.

### Proposition 7.8 for every working scheme: `infra_78s_sh_build` pre-decomposed and assembled (Dec 8)

- `infra_78s_sh_build` (aec.tex 2987-2995) is now assembled, sorry-free, from three stubs:
  `infra_78s_sb_chain` (2987-2991 "Construct increasing pairs A_α ≤ U_α (α < θ^+) of level-λ subobjects inside
  R_i, S_i ... take a tuple enumerating U_α. By the second closure requirement it has λ approximation copies in
  R_i ... using the first closure requirement", together with 2994 "Regularity of θ^+ puts (b, c) inside some
  U_α. The next base contains λ copies of its type over X_i, with the exception estimates above"),
  `infra_78s_sb_union` (2991-2993 "At proper limits take unions; the upper bound clause into X_i, Y_i keeps
  them strong there ... the common upper bound clause gives A ≤ U"; Definition 5.2(1)) and `infra_78s_sb_select`
  (2995 "select a bounded subsequence longer than that arity's exception bound").
- Interpretation (not a repair): the levels λ of `sh_build` are taken in `T5 ∩ Lim T5` (Convention 5.3,
  `EligibleSubclass.lim`: λ = sup(T ∩ λ)), so λ is a limit cardinal and a subsequence of size (τ + θ + ℵ₀)⁺
  has fewer than λ coordinates. Statement unchanged (the output class is still an eligible subclass of T5).
- Interpretation (not a repair) in the `sb_chain` stub: a list with repeated entries is an injective sub-list
  of the enumeration of U_α × Θ (|Θ| = λ), as with the single-model repetition lists (`infra_78_bkRep`).

### Section 10: `infra_713_prime_hull` and `general_theorem_7_13_prime_avoid` renamed and moved to Section 10 (Dec 8, Lars: "You rename infra 713 prime hull to a section 10 number maybe?")

- `infra_713_prime_hull` → **`infra_10_7_prime_hull`**, now `AEC/Section10/infra_10_7_prime_hull.lean`
  (todo/ `infra_10_7_prime_hull.lean`).
- `general_theorem_7_13_prime_avoid` → **`infra_10_7_prime_avoid`**, now `AEC/Section10/infra_10_7_prime_avoid.lean`.
  It is stated over Section 10's `MinimalData` (λ₀-models, `InPointSet`, `pointIndep`) and only serves the
  Prop 10.7 chain (`IsProductOverModel` clause of `infra_10_7_st_chain`); it has no Section 7 dependents.
- Sources: aec.tex 3071 (Theorem 7.13(3)) "There is an all-dominated object over X + b, and it embeds
  over these data into an actual ambient containing the given list." and 4082 (Prop 10.7) "One may keep
  the chain inside N: at each step primeness embeds the required all-dominated increment into N over its
  already placed base and the specified next list."
- Rename only: statements and proofs unchanged. Board nodes keep their status (hull open, avoid blocked on
  hull) and the edge hull --> avoid; both nodes' `section` is now 10. Root imports in `AEC.lean` updated.

#### Planned REPAIR OF STUB DECOMPOSITION for `infra_10_7_prime_hull` / `infra_10_7_prime_avoid` (deferred until Section 10 starts)

- The closure clause of `infra_10_7_prime_hull` ("every point of its image lies in the closure of P(A) and
  ys") is not in aec.tex or eventual.pdf; it was introduced by the stub commit 8579763b.
- Planned restatement, following 4082 (the copies "x_i is free over A_i from M_0") and Lemma 7.11 (3040:
  "Proposition 7.5, applied to the all-dominated increment M_{i+1}, makes x/M_{i+1} free from M_i"):
  assume that ys ++ [y] has the Galois product type over A (y free over A from M_0 after ys), and conclude
  that y is outside the image of the embedded all-dominated hull (primeness embeds the hull into N over
  A + ys by Prop 7.5(1); Prop 7.5(3) makes y free over the image; Lemma 10.1 puts it outside), instead of
  the unsourced closure clause.
- Blockers for that proof: a bridge from the abstract `MinimalData` predicates (`realizes`,
  `productCopies`) to the Galois types of the single-model data at λ₀, and placing λ₀ in the tail of
  `theorem_7_9` / `proposition_7_5`. Both are Section 10 work.
- `infra_78s_sb_union` proved (Dec 8): aec.tex 2991-2993 "At proper limits take unions; the upper bound clause into X_i, Y_i keeps them strong there ... Both unions are level-λ objects, and the common upper bound clause gives A ≤ U". The chain arrows are the factorizations through the increasing images (coherence, `infra_79s_factorImage`); Definition 5.2(1) (aec.tex 2383) gives the unions of the A_α and of the U_α with arrows into X_i, Y_i, and A ≤ U is the union arrow of A into U for the cocone A_α ≤ U_α → U. Not a repair.
- `infra_78s_sb_chain` pre-decomposed and assembled (Dec 8), sorry-free, by well-founded recursion on θ⁺: at
  every stage α one step `infra_78s_sb_step` (aec.tex 2988-2990 "take a tuple enumerating U_α. By the second
  closure requirement it has λ approximation copies in R_i. Include every coordinate of these copies in
  A_{α+1}, and include A_α, U_α in the next pair, using the first closure requirement") is applied to
  I_p ∪ (the earlier base images) and b ∪ (the earlier top images); bounded lists are placed by
  `infra_78s_sb_regular` (2994 "Regularity of θ^+ puts (b, c) inside some U_α"). Interpretation (not a
  repair): the chain records increasing images instead of taking scheme unions at limits; the unions are taken
  once, in `infra_78s_sb_union` ("At proper limits take unions" is used only for the final union, which is
  all that the copies clause needs).
- `infra_78s_sb_regular` proved (Dec 8): aec.tex 2996 "Let c have length at most θ in U. Regularity of \(θ^{+}\) puts (b, c) inside some $ U_{α}.$" θ⁺ is regular (`Cardinal.isRegular_succ`), so the supremum plus one of at most θ stages below θ⁺ is a stage below θ⁺ (`Ordinal.iSup_add_one_lt_of_lt_cof`). Not a repair.
- `infra_78s_sb_step` proved (Dec 8): aec.tex 2988-2990 "At successor stage α + 1, take a tuple enumerating U_α. By the second closure requirement it has λ approximation copies in R_i. Include every coordinate of these copies in A_{α+1}, and include A_α, U_α in the next pair, using the first closure requirement. The requests have cardinality λ." Closure requirement 2 on the enumeration of `B0 × Θ` (`Θ = μ.out`, so `|B0 × Θ| ≤ λ`), cut to λ copies; closure requirement 1 on `A0 ∪` (their coordinates, `≤ λ·λ = λ` of them) and `B0`. A bounded list `d` from `B0` is the reindexing along the injection `a ↦ (d a, g a)`; its copies are the restricted copies and every bad index for them is bad for the full list (`WorkingScheme.diagramEq_precomp`, as in `ApproximationSequence.subtuple_uniform`). Interpretation recorded at the stub; not a repair.
- `infra_78s_en_build` pre-decomposed and assembled (Dec 8), sorry-free: `infra_78s_eb_matrix` (the ρ⁺
  recursion, aec.tex 2948-2975) produces the matrix with the successor bookkeeping clauses `BkSucc1`
  (2969 "Mixed Löwenheim--Skolem supplies the requested level-λ pairs") and `BkSucc2` (2969 "Lemma 6.9
  supplies copies of each top list in the current base, at the test sizes below λ and with the displayed
  exception estimate") and the successor dichotomy; `infra_78s_eb_req1` and `infra_78s_eb_req2` derive the
  two closure requirements at stages of cofinality > λ (2969 "At a limit i of cofinality greater than λ,
  every requested list was contained at an earlier stage. Local character ... This proves both requirements
  at the indicated limits"). Interpretation (not a repair): "process all at-most-λ lists in the current
  parameter sets" is recorded as the requests from R_i, S_i being served in R_{i+1}, S_{i+1}; the closure
  "for λ^+ steps" inside a successor is not needed by the cofinality argument, so it is not demanded.
- `infra_78s_eb_req1` proved (Dec 8): aec.tex 2969 "At a limit i of cofinality greater than λ, every requested list was contained at an earlier stage. ... The same cofinality argument places every small-hull request in an earlier closure." By continuity of R_i, S_i the at-most-λ requested sets come from R_{j}, S_{j}; fewer than cf(i) stages are bounded below i (`infra_78s_eb_req1_bound`, `Ordinal.iSup_lt_of_lt_cof`); the successor pair (`BkSucc1`) at the cover of j is moved along the chain to i. A stage of cofinality > λ is a limit (cf 0 = 0, cf of a successor = 1; for λ = 0 the requested sets are empty). Not a repair.
- Board (Dec 8): removed edges `infra_78s_eb_matrix → infra_78s_eb_req1/eb_req2`; those proofs use only the `BkSucc1`/`BkSucc2` definitions, not the `eb_matrix` theorem (edges follow citations).
- `infra_78s_eb_req2` pre-decomposed and assembled (Dec 8), sorry-free: aec.tex 2969 "At a limit i of cofinality
  greater than λ, every requested list was contained at an earlier stage. Local character applied to that list
  ... says that its actual type over X_i is free from some earlier stage. Approximations placed in a later
  intervening successor base still compute it over X_i by the free-extension theorem. Their copies lie in R_i."
  Stubs `infra_78s_er_local` (local character at stage i, base monotone up to i) and `infra_78s_er_transfer`
  (copies over A still compute the type over B with the same exception estimate when the type over B is free
  from A). Continuity and `infra_78s_eb_req1_bound` put the list in S_{j0}; the copies at the cover of j1
  (`BkSucc2`) are moved to X_i. For λ = 0 the list is empty. REPAIR OF STUB DECOMPOSITION:
  `[CategoricalUnbounded K]` added to `infra_78s_eb_req2` (a standing assumption of `infra_78s_en_build`,
  needed by Proposition 6.13).
- `infra_78s_er_transfer` proved (Dec 8): aec.tex 2969 "Approximations placed in a later intervening successor base still compute it over X_i by the free-extension theorem." If |κI| ≤ |Z| + ℵ₀ the bound is trivial; otherwise the copies form an approximation sequence over A at test size |Z| (their exception estimate read in Y_B along g, `W.diagram_preserved`), Z has a sequence-move Z₀ in A (`infra_613s_common_move`), tied freeness answers Z as the type answers Z₀, and every copy good at Z₀ is good at Z. Not a repair.
- `infra_78s_er_local` proved (Dec 8): aec.tex 2969 "Local character applied to that list, whose length is at most λ < cf(i), says that its actual type over X_i is free from some earlier stage." The bases below i form a `SameLevelChain` with union X_i (`contX`); Proposition 6.13 (`infra_613s_local`) gives j_o; `infra_78s_tied_base_mono` moves freeness up to every k < i. REPAIR OF STUB DECOMPOSITION: the conclusion is stated for k < i (stub: k ≤ i); `infra_78s_eb_req2` takes k the cover of j1 < i, which is < i since i is a limit (adjusted there in the same commit).
- `infra_78s_eb_matrix` pre-decomposed and assembled (Dec 8), sorry-free: the stage data `General.Stage78`
  (one column of `General.Matrix78`: X_i ≤ Y_i, X → X_i, b, R_i, S_i, invariant (5)), steps `General.StageArr78`,
  chains `General.StageChain78` and unions `General.IsUnion78` (general-scheme port of the single-model
  `Infra78Stage` / `infra_78_StageArr` / `infra_78_LimSpec`, MatrixEngine.lean). Stubs: `infra_78s_eb_seed`
  (aec.tex 2944 "Extend X by a presentation arrow to a level-κ object X_0, and choose Y_0 ≥ X_0 containing a
  realization b of the free lift of p"), `infra_78s_eb_succ` (2969-2973 "At successor stages, process all
  at-most-λ lists ... apply Proposition 7.3 ... At other stages use compatible extensions and the bookkeeping
  closures"; stage forms `BkS1_78`, `BkS2_78`, `DichS78` of `BkSucc1`, `BkSucc2`, `Dich`), `infra_78s_eb_limit`
  (2973-2975 "At limits use the working scheme's unions; Definition 7.7 preserves the marginal invariant") and
  `infra_78s_eb_engine` (the transfinite recursion). Interpretation, not a repair.
- `infra_78s_eb_seed` proved (Dec 8): aec.tex 2944-2956 "Extend X by a presentation arrow to a level-κ object X_0, and choose Y_0 ≥ X_0 containing a realization b of the free lift of p. ... with I_p ⊆ R_i and b ⊆ S_i." R_0 is the image of the approximation list (|κIndex × p.idx| < λ < ρ), S_0 = j_0[R_0] ∪ b. Not a repair.
- Interpretation (design decision, Dec 8) on sharing code between the single-model engine (MatrixEngine /
  MatrixRecursion / Bookkeeping / SuccessorStep / LimitStep) and the general one (`infra_78s_eb_*`): the
  single-model scheme *is* an instance of the General API (`P.scheme : WorkingScheme K oneVertexShape`), but the
  single-model engine is phrased on plain carrier maps (`Infra78Stage`, `infra_78_StageArr`,
  `infra_78_LimSpec`, using that every level-κ object lives on `κ.ord.ToType`, `infra_78_carrier_fixed`),
  not on `SystemArrow`s; its consumers (15 files, e.g. `Infra78Matrix`, the bookkeeping sets on carriers)
  are stated in that form. Re-deriving them as thin corollaries of the general engine needs a SystemArrow ↔
  plain-map bridge for every statement, which costs more than the port, and closes no hole (they are already
  proved). So the single-model files are kept unchanged; the general engine is written once in the General API
  (only the parts `infra_78s_eb_matrix` needs), and model-independent ordinal lemmas are reused from
  Bookkeeping.lean (`infra_78_stg`, `infra_78_stg_lt`, `infra_78_stg_mono`, `infra_78_stg_surj`,
  `infra_78_stg_ord_limit`) rather than re-proved. A later specialization of the general engine to
  `P.scheme` could retire the single-model engine; not done.
- `infra_78s_eb_engine` proved (Dec 8): aec.tex 2948-2956 "We construct continuous pairs X_i ≤ Y_i (i ≤ ρ^+)
  at level κ, with a single fixed b in all the upper objects. ... we also keep increasing continuous sets R_i ⊆ X_i,
  S_i ⊆ Y_i". The ρ⁺ recursion is the generic coherent-chain engine `infra_78_coherent_chain_engine`
  (ChainEngine.lean, reused unchanged): successor stages are a chosen instance of the successor operator, limit
  stages a chosen union (2973 "At limits use the working scheme's unions"); identity and composition laws come
  from the engine, continuity from the union clauses. Interpretation (not a repair): the engine wants
  non-dependent step data, so steps are packed as `General.Mor78` (formal identity / step with endpoints / junk
  for mismatched composites) and read back by `General.Mor78.eval`; `General.StageArr78.refl/comp` added. No
  statement changed.
- `infra_78s_eb_limit` pre-decomposed and assembled (Dec 8), sorry-free: `infra_78s_el_cocone` (the union
  pair, aec.tex 2973-2975 "At limits use the working scheme's unions ... All these unions have size κ, since
  ρ^+ < κ"), `infra_78s_el_galois` (the mark keeps the type of p, 2948 "a single fixed b in all the upper
  objects") and `infra_78s_el_inv5` (2973 "Definition 7.7 preserves the marginal invariant"). The union stage
  takes R_∞ = ⋃_a R_a, S_∞ = ⋃_a S_a (size ≤ |k|·ρ = ρ), the arrow X → X_∞ and the mark b through one fixed
  earlier stage (independent of the stage by compatibility). Interpretation, not a repair.
- `infra_78s_el_cocone` proved (Dec 8): aec.tex 2973-2975 "At limits use the working scheme's unions ... All
  these unions have size κ, since ρ^+ < κ." `general_54_directed_union` on the chains X_a, Y_a (a < k; |k|·κ = κ),
  the union arrow X_∞ → Y_∞ by its universal property. The identity law of the chain is derived (the self-steps
  are idempotent injective arrows), not assumed. Not a repair.
- `infra_78s_el_galois` proved (Dec 8): aec.tex 2948 "with a single fixed b in all the upper objects". The
  stage's mark type gives the diagrams of p over queries of size < λ (`infra_612s_dEq_of_sameGalois`), the leg
  Y_a → Y_∞ preserves them, and the cross-level realization `infra_78s_es_galois` gives the Galois type of p in
  the union pair. Not a repair.
- `infra_78s_el_inv5` pre-decomposed and assembled (Dec 8), sorry-free, by the two cases of the standing
  hypothesis on the mark (aec.tex 2940 "let p = tp(b/X) be a finite-tuple type"; 2942 "More generally the
  assertion holds for a bounded mark b satisfying Definition 7.7"): `infra_78s_el_inv5_fin` (finite mark: local
  character in the union and transitivity) and `infra_78s_el_inv5_tied` (bounded mark, Definition 7.7).
  Interpretation, not a repair. Open fidelity point recorded for `infra_78s_el_inv5_tied`: Definition 7.7
  (`SatisfiesContinuityTied`) holds only on a tail `T_p ⊆ Cl.tail` chosen with p (2928 "at every sufficiently
  closed eligible level to which p is freely lifted"), while the stub's level κ ranges over a subclass T fixed
  before p; the matrix level must be chosen in `T_p` (2942 "Choose a much larger eligible level κ"), which the
  current statements of the 7.8 engine stack (eb_limit / eb_matrix / en_build / engine, κ ∈ T) do not express.
- `infra_78s_el_inv5_fin` proved (Dec 8): aec.tex 2973 "Definition 7.7 preserves the marginal invariant", for a
  finite mark by local character and transitivity (cf. 3077 "Its actual free evaluations at the proper stages
  persist at the union by local character and transitivity"). The stages below the limit form a
  `SameLevelChain` over X_∞ (ordinal indexing by the Bookkeeping lemmas `infra_78_stg`/`_lt`/`_mono`/`_surj`/
  `_ord_limit`, reused unchanged); Proposition 6.13 (`infra_613s_local`) makes the mark free over X_∞ from some
  stage; that stage's invariant (5) is read in Y_∞ (`infra_79s_tiedFreeMixed_right_congr`) and composed
  (`infra_79s_tied_trans`). Not a repair.
- `infra_78s_eb_succ` pre-decomposed and assembled (Dec 8), sorry-free: `infra_78s_sc_dich` (aec.tex 2969-2973,
  the successor extension: Proposition 7.3 and type-identifying amalgamation when some list is nonisolated
  relative to b, compatible extensions otherwise; gives the dichotomy) and `infra_78s_sc_close` (2969 "process
  all at-most-λ lists ... at most ρ^λ = ρ of them ... Their total number of coordinates is at most ρ": enlarge
  the bookkeeping sets to serve the level-λ pair and Lemma 6.9 copy requests; the pair and the arrows are
  unchanged, so the dichotomy is kept). The clause definitions `BkS1_78`, `BkS2_78`, `DichS78` moved unchanged
  from `infra_78s_eb_succ` to `infra_78s_eb_engine` so the pieces can state them. Interpretation, not a repair.
- **REPAIR OF STUB DECOMPOSITION (Dec 8): κ is chosen after p inside p's Definition 7.7 class**
  (resolves the open point on `infra_78s_el_inv5_tied` above). aec.tex 2946 "Fix a bounded approximation
  list I_p in X ... Choose a much larger eligible level κ": κ is chosen after p. 2928 "A bounded marginal
  type p satisfies the continuity condition used here if the following holds at every sufficiently closed
  eligible level to which p is freely lifted." The general Definition 7.7 (`General.SatisfiesContinuityTied`)
  now reads "every sufficiently closed level" as the levels of a refined eligible subclass of `T5`
  (Convention 5.3, 2130 "an unbounded class of refined levels"; the convention used for every other
  "sufficiently closed" in Sections 6-7): its witness class is `∃ T, Tail ∧ EligibleSubclass T5 T ∧ T ⊆
  Cl.tail`. This is the general-scheme form of the single-model ruling (a) (`infra_78_def77_tail_meet`:
  `T ⊆ infra_78_closedTail P`, same quote). It is not a strengthening beyond the paper: both producers
  already chose a refined class (`infra_713s_continuity`: `testingClosed Cl 0 ∩ T1 ∩ T2`;
  `general_theorem_7_13_scheme_package`: now `testingClosed ⟨P, _⟩ 0` in place of `closureTail`, the same
  class `infra_713s_continuity` uses), and `infra_79s_lift_continuity` passes the class through. The
  clause at one level is the new `@[reducible] General.ContinuityTiedAt p hμ'` (unchanged text).
  Threading: `infra_78s_engine` now picks κ in `T' ∩ Ts ∩ Tb ∩ T_p` (two refined classes meet in a refined
  class, Convention 5.3), and the stage stubs `en_build`, `eb_matrix`, `eb_limit`, `eb_succ`, `el_inv5`,
  `el_inv5_tied`, `sc_dich`, `sc_close` take `General.ContinuityTiedAt p hκ` (Definition 7.7 at the chosen κ)
  in place of `SatisfiesContinuityTied Cl p`. `infra_78s_pair` and Proposition 7.8 are unchanged.
- `infra_78s_el_inv5_tied` proved (Dec 8): aec.tex 2973 "Definition 7.7 preserves the marginal invariant", applied at the
  chosen κ (now in p's Definition 7.7 class, see the repair above) to the X-chain below the limit. Its stage-wise
  hypothesis (each stage's mark tied free from X_0) comes from invariant (5) by cancellation: the Theorem 6.10 free lift
  r of the stage-0 mark (`infra_610s_exist`) is free from X by transitivity (`infra_79s_tied_trans`), so it has the
  stage mark's type (`infra_610s_unique`), and right congruence moves the freeness. Not a repair.
- `infra_78s_sc_dich` proved (Dec 8): general-scheme port of the single-model `infra_78_matrix_successor_step`
  (aec.tex 2969-2973). With a failing list d (relative isolation fails), Proposition 7.3
  (`general_proposition_7_3`, second alternative) gives `f : X_i → B` and `qB` with a nonfree extension of
  tp(b, d/X_i) and a free b-marginal; type-identifying amalgamation (`infra_75s_type_amalgam`) gives
  `Y_{i+1}`; the mark type is kept (`infra_78s_el_galois`), (5) by transitivity (`infra_79s_tied_trans`) and
  right congruence, and the nonfreeness transfers to the new pair by left/right congruence. With no failing
  list the stage is kept (identity step; the dichotomy holds vacuously). Not a repair.
- `infra_78s_sc_close` pre-decomposed and assembled (Dec 8), sorry-free: `infra_78s_scc_pair` (2969 "Mixed
  Löwenheim--Skolem supplies the requested level-λ pairs": a level-λ pair inside the level-κ pair covering two
  sets of size ≤ λ) and `infra_78s_scc_copy` (2969 "Lemma 6.9 supplies copies of each top list in the current
  base ... with the displayed exception estimate": λ copies of one list). Assembly (2969 "There are at most
  ρ^λ = ρ of them ... Their total number of coordinates is at most ρ"): the pair requests are indexed by
  pairs of subsets of size ≤ λ of R_i, S_i (≤ ρ^λ = ρ); the list requests by one representative per
  (subset U of λ, values U → S_i) (≤ 2^λ·ρ^λ = ρ), any list d : J → S_i being a reindexing of its
  representative (`diagram_reindex`). The new stage keeps the pair and enlarges R, S only, so the dichotomy
  is kept. Interpretation (representatives for the list types J), not a repair.
- `infra_78s_scc_pair` proved (Dec 8): Definition 5.2(2) mixed downward closure gives A ≤ X covering A_0, then V ≤ Y
  covering B_0 and the image of A; the arrow A → V comes from factorization through the image
  (`infra_79s_factorImage`); occurrence counts by `General.cardOcc`. Not a repair.
- `infra_78s_scc_copy` proved (Dec 8): Lemma 6.9 (`infra_69s_exists_seq`) at κ with test size λ gives τ = λ and more
  than λ indices; λ of them are kept, and the exception estimate passes to the subfamily. Not a repair.
- **REPAIR OF STUB DECOMPOSITION (Dec 8): the 7.13 witness/uniqueness stubs take the level closure `Cl`.**
  aec.tex 3062 (Lemma 7.12 proof) "Theorem 7.9 supplies an all-dominated realization over M_i + b_i. Primeness
  embeds it into a compatible actual ambient over this tuple". The general Theorem 7.9
  (`general_theorem_7_9_scheme`) is stated relative to a level closure `Cl` (its Definition 7.7 clause), so
  `infra_713s_witness`, `infra_713s_unique`, `infra_713s_lift_det` and `infra_713s_lift` now take
  `(Cl : General.LevelClosure W T5)`, as `infra_713s_continuity`, `infra_713s_cont_whole` and
  `general_theorem_7_13_scheme` already do. No statement is otherwise changed.
- `infra_713s_witness` pre-decomposed and assembled (Dec 8), sorry-free, following the single-model split
  (`infra_712_existence_at_of_parts`): `infra_713s_wt_prechain` (aec.tex 3062, the chain in a common ambient with
  the list; itself to come from `infra_713s_wt_succ`, Theorem 7.9 existence plus its primeness clause, and
  `infra_713s_wt_limit`, coherent unions) and `infra_713s_wt_free` (3062 "finite domination makes the actual
  b_i free over M_i from A"; Lemma 7.11 for the scheme with the products from product independence; to be split
  further). New definitions `General.TiedListPreChain` (the witnessing chain without its `free` field),
  `AllDominatedIncrement`, `FreeAt`, `toChain` in `infra_713s_wt_defs`, copied from the single-model
  `TiedListPreChain`. Interpretation, not a repair.
- `infra_713s_wt_succ` proved (Dec 8): port of `infra_712_succ`; Theorem 7.9 existence for the finite mark read in
  the ambient, then its same-level primeness clause with the identity type (`general_theorem_7_9_scheme`). Not a repair.
- `infra_713s_wt_limit` proved (Dec 8): port of `infra_712_limit`; `general_54_directed_union` (identity law from
  injectivity of the idempotent self-steps; size μ·μ = μ), the arrow into the ambient by its universal property. Not a repair.

- `infra_713s_wt_limit` restated (Dec 8 evening) — REPAIR OF STUB DECOMPOSITION: the hypothesis `#ι ≤ μ` is
  dropped. The union's size bound now comes from the maps `g i` into the common ambient `N` (each vertex of the
  union is covered by one chosen preimage per point of `N`, so the covering set has size ≤ `#N = μ`); aec.tex 3062
  "maintain a common ambient containing the original list and the already constructed witnessing chain". Reason:
  the pre-chain stub only assumes `#(Σ i, L.indexAt i) < μ` (Theorem 7.13 "bounded ... list"), and empty entries
  `L.indexAt i` make `|δ| ≤ μ` (line 3049) not derivable from it; the strengthened step avoids adding a hypothesis.

- `infra_713s_wt_prechain` proved (Dec 8 evening): port of `Lemma712Recursion.lean` (aec.tex 3062 "maintain a common
  ambient containing the original list and the already constructed witnessing chain ... At limits take the coherent
  unions"). Code sharing: the transfinite recursion reuses the model-independent `infra_78_coherent_chain_engine`
  unchanged (stages `General.WtRec.Over L.host`, maps `Unit`, arrow relation `Le` = "factors over the host").
  Design decision (not a bridge): the single-model `Infra712Rec.StrongSub` represents stages as *subsets* of the
  host and cannot be reused for a multi-vertex scheme; `Over` replaces the subset by a permitted arrow into the host,
  and the factorizations are unique because vertex maps are embeddings, which gives the identity/composition laws.
  The single-model file is left as is (rewriting it as a corollary would need a StrongSub↔Over bridge for every
  statement and removes no sorry). interpretation: the pre-chain's `top` is the host `L.host` with `listToTop = id`
  (the "common ambient"), as in the single-model proof. No size hypothesis is used (see the `wt_limit` repair).

- `infra_713s_wt_free` pre-decomposed (Dec 8 evening) and assembled by well-founded induction from `infra_713s_wf_step`
  (single-model `infra_712_free_marks_of_step`). Stubs, each mirroring a single-model piece: `infra_713s_wf_first`
  (`claim_first`), `infra_713s_wf_limit` (`claim_limit`, via `infra_613s_local` + `infra_613s_trans`), `infra_713s_wf_sc_prod`
  (`infra_711_succ_product`), `infra_713s_wf_succ` (`infra_711_successor_of_product`, via
  `general_proposition_7_5_scheme_product_free` + `infra_613s_trans`), `infra_713s_wf_claim` (`claim_all`/`infra_711_at_level`),
  `infra_713s_wf_products` (`infra_712_products`), `infra_713s_wf_step` (`infra_712_free_step_of_products`); vocabulary
  (`selectionOver`, `jointWith`, `prodBelow`, `freeAt`, `Claim`, `markTuple`) in `infra_713s_wf_defs`, copied onto
  `General.TiedListPreChain`.
  interpretation: Lemma 7.11 (aec.tex 3058, "Suppose (M_i)_{i ≤ δ} is an all-dominated-increment chain ... Induct on the
  stage") is stated on the *pre-chain* at stage `k`, and the freeness of the marks below `k` (a field of a witnessing
  chain, line 3053) enters the successor step as the hypothesis `C.FreeAt i0`. This replaces the single-model truncation
  `TupleList.below`/`truncate`/`free_pull` (≈170 lines) that turned the pre-chain below `i` into a full witnessing chain;
  the paper's claim at stage `k` only uses the stages `≤ k`, so nothing is lost. `wf_products` needs no freeness: the
  products are over `A` (3062 "its products with finite selections of previous marks are still the original ones,
  since arrows preserve types").

- `infra_713s_wf_first` proved (Dec 8 evening): `infra_713s_tiedFree_of_bijective` is the single-model
  `infra_711_tiedFree_of_bijective` ported verbatim to any scheme (its proof never used the one-vertex shape). Code
  sharing: the single-model lemma could become a one-line corollary (`S = oneVertexShape`); left in place to avoid an
  import reshuffle of proved files. Not a repair.

- `infra_713s_wf_sc_prod` pre-decomposed and assembled (Dec 8 evening), as `infra_711_succ_product_of_parts`:
  `infra_713s_wf_sc_pair` (finite product rules for `(x, bᵢ)`, counterpart of `infra_711_succ_pair`) and
  `infra_713s_wf_sc_bc` (free base change, counterpart of `infra_711_succ_base_change`); `infra_713s_pairUp` as
  `infra_711_pairUp`. `infra_713s_wf_products` split into `infra_713s_wp_list` (counterpart of `infra_712_products_L`)
  and `infra_713s_wp_transfer` (counterpart of `infra_712_productTied_transfer`); its own glue (counterpart of
  `infra_712_products_of_L`, ≈40 lines, no truncation needed) is still a sorry. Code sharing: `General.consJoint` is
  stated for any scheme; the single-model `TupleList.consJoint` is its `oneVertexShape` instance (not rewired, to keep
  proved files untouched). Not a repair.

- **infra_713s_wp_transfer (Dec 8, proved). interpretation.** The single-model proof (`infra_712_productTied_transfer`) composes Galois identifications across levels (`infra_612_galois_trans_cross_level_of_base_end`, recursion-closed levels), which has no general-scheme counterpart (amalgamation `infra_79s_amalgam_subclass` is same-level). Instead the product witness is first moved to the level of `A` (`infra_713s_productTied_level`: level copies of the realization and of the lift, Definition 5.2(2); identifications pulled back in one amalgam via `infra_713s_sameGalois_pull`; tied freeness restricted along the copy arrow by the new mixed-level `infra_713s_tiedFreeMixed_restrict` and carried to the lift's copy by `diagram_preserved`). Then only same-level transitivity `infra_79s_galois_trans` is used. Justification: Section 7 preamble (aec.tex 2802) "All objects and extensions in a displayed type are at one eligible level". No new hypotheses.

- **infra_713s_wp_list (Dec 8, proved).** Verbatim port of `infra_712_products_L` / `infra_712_products_L_snoc`: level copies `infra_713s_level_copy` / `infra_713s_finite_to_level`, Proposition 6.12 `infra_612s_exist` / `infra_612s_symm` / `infra_612s_perm` (applied with the level joints themselves as copies), transfer `infra_713s_wp_transfer`. The single-model cross-level `infra_712_gtrans` becomes `infra_713s_gtrans` on same-level `infra_79s_galois_trans`: every middle and end is at the level of `A`. Not a repair.

- **infra_713s_wf_sc_pair (Dec 8, proved).** Verbatim port of `infra_711_succ_pair`. Freeness of `b_{i₀}` is the pre-chain hypothesis `C.FreeAt i0` (Definition 7.10, as in `wf_succ`); `infra_711_tiedFree_base_equiv` is `infra_79s_tiedFreeMixed_left_congr`; level-joint 6.12 via `infra_612s_symm` / `infra_612s_assoc` (joints taken as their own copies); `infra_711_product_exists_level` ported as `infra_713s_product_exists_level` (Theorem 6.10 `infra_610s_exist`); cross-level transitivity and `infra_711_product_joint_transfer` replaced by same-level `infra_79s_galois_trans` (`infra_713s_trans_base`) and `infra_713s_wp_transfer` (all joints at the level of `A`); size bounds `≤ ℵ₀` replaced by finiteness `< μ`. Model-independent equivalences `infra_711_consEquiv`, `infra_711_equiv_aux(2)` reused unchanged (import of `Lemma711Successor`). Not a repair.

- **infra_713s_wf_sc_bc (Dec 8, proved).** Verbatim port of `infra_711_succ_base_change`: freeness of `b_{i₀}` is the pre-chain hypothesis `C.FreeAt i0`; the tied free lift is Theorem 6.10 `infra_610s_exist`; Proposition 6.12 "(p ⊗ q)^B = p_B ⊗ q^B" (aec.tex 2733) is `infra_612s_base_change` with the joints as their own copies; `infra_711_tiedFree_base_equiv` is `infra_79s_tiedFreeMixed_left_congr`; `infra_711_isProductTied_incl_congr` ported as `infra_713s_isProductTied_incl_congr`. Not a repair.

- **`infra_82_mixed_preserve_compute_type` pre-decomposed and assembled (Dec 8 night). REPAIR OF STUB DECOMPOSITION, not of the
  English proof.** English (3329): "Matched small approximation lists can be matched in the two large bases by underlying
  homogeneity. Those lists compute the transported types". Route = the single-model `infra_82_comparison_preservation_single`:
  the image joint `tp(f₁ t₁, b₁/N₁.X)` is isolated relative to the mark by the pushed fragment `f₁ Z` (Lemma 7.2, 2827-2830
  "Moreover this type is isolated relative to u, using the same isolating fragment as q. The second assertion also holds when A
  is at a smaller eligible level than B"); the competitor `(f₂ t₂, b₂)` read over `N₁.X` along `e` has the same mark marginal
  and the same diagram over `f₁ Z`, so it has the same type. New stubs: Section 7 `infra_72s_mixed_isolated` (any-scheme
  mixed "Moreover" clause; single-model form is the second conjunct of `infra_72_mixed_level`), Section 8
  `infra_82_mixed_compute_marg` (port of `infra_82_mark_transport_cross_single`, Definition 8.1 at 3303) and
  `infra_82_mixed_compute_diag` (port of `infra_82_orbit_diagram_cross_single`). Stub repairs: `compute_type` and
  `infra_82_mixed_preserve_compute` return an eligible subclass of `R` instead of a threshold `θ` (Lemma 7.2's closure
  refinement, 2816 "at sufficiently closed eligible levels"), and take `[CategoricalUnbounded K]` and
  `hTA : P.TiedAlongGeneral` (Definition 8.1, as `lemma_8_2` already does); `infra_82_mixed_preserve_above` now refines
  `R` by `lift` then `compute` before `test`.

- **`infra_72s_mixed_isolated` assembled (Dec 8 night), not a repair.** Lemma 7.2 "Moreover" (2827-2830) for any scheme,
  mixed levels: (d) the competitor's marginal is tied free (`infra_79s_tiedFreeMixed_right_congr`), (e) the competitor and
  `qB` are both tied free lifts of `q` (`infra_72s_tied_of_isolated_mixed`) and Theorem 6.10 uniqueness
  (`infra_610s_unique`) identifies them. Steps (a)-(c) (the competitor read over `A` is `q`, 2812 "tp(u'/A) = p and
  D(u', c', Z) = D(u, c, Z) ⇒ q' = q") are the new stub `infra_72s_mi_over_A`; plan in its docstring: cross-level
  transitivity `infra_79s_galois_trans`, a level-ν copy `infra_713s_level_copy`, and the testing theorem across levels
  `infra_79s_id_testing` instead of the single-model realization route.

- **Lemma 8.2 reflection and same-level image test re-decomposed (Dec 8 night). REPAIR OF STUB DECOMPOSITION, not of
  the English proof.** English (3331): "Inside the second small base, realize a copy of this list over the second small
  approximation list and the required base entries"; (3333) "Match that test upstairs over both approximation lists. Each
  list computes the free extension of its small type there, and the large pair isomorphism identifies the answers.
  Transport back to the small bases. The answers agree on all tests up to the bound, and Theorem 6.6 identifies the whole
  types. Apply the small pair isomorphism test." The old stubs realized the copy `Wcopy` of `β f₁ Z₁` alone, so nothing
  tied it to `(b₂, t₂)` and `infra_82_mixed_reflect_types` was unprovable. Changes: (1) `infra_82_mixed_reflect_realize`
  now realizes `Wcopy` jointly with the second approximation list `Z₂` (diagram of `(Z₂, Wcopy)` in `M₂.X` = diagram of
  `(f₂ Z₂, β f₁ Z₁)` in `N₂.X`); `infra_82_mixed_reflect_above` takes `Z₂` from all-domination of the second pair.
  (2) New stub `infra_82_reflect_large_swap` ("each list computes": `f₂ Z₂` isolates the image joint `f₂(b₂, t₂)` over
  `N₂.X`, Lemma 7.2 "Moreover" mixed, so two lists with one diagram over `f₂ Z₂` have one diagram with the image joint).
  (3) New stub `infra_82_reflect_small_type` (the small-level type match `tp(t₁, b₁/M₁.X)` ↦ `tp(t₂, b₂/M₂.X)` along `e`).
  (4) `infra_82_mixed_reflect_types` is now: small type match, base entries, small pair isomorphism test.
  (5) `infra_82_orbit_same_level_image_test` returns an eligible subclass and takes the mark marginal `hFree` (3327 "The
  prescribed type of the mark in the second base is the free extension of its type in the first base"), which
  `infra_82_orbit_same_level_above` already derives; `image_vertex`, `image_pos`, `image` change from a threshold to an
  eligible subclass accordingly (Lemma 7.2's closure refinement, 2816 "at sufficiently closed eligible levels").
  (6) `hord : IsOrdinaryScheme W` and `hElig : EligibleSubclass W.eligible W.eligible`, needed by the pair test
  `infra_82_mixed_preserve_test` / `infra_82_pointed_eligible`, are threaded through `reflect_types`, `reflect_above`,
  `reflect_general`, `image_test` … `orbit_same_level_general`. They are standing assumptions of Section 8, already
  hypotheses of `lemma_8_2`, `Lemma82Steps` and `infra_82_remaining`: aec.tex 3301 "Throughout this Section, C is a working
  scheme whose arrows are precisely the componentwise strong embeddings preserving its specified maps and distinguished
  data. In particular, there is no additional condition on intersections or on bases" (no extra isomorphism condition:
  `IsOrdinaryScheme`, Definition 5.2) and "An unbounded output class is asserted under the eligible-subclass hypothesis
  of Convention 5.3" (`hElig`). Stale `todo/infra_82_mixed_preserve_compute_type.lean` removed (that hole was closed
  in 7dd17489/a656083c).

- **infra_82_mixed_reflect_realize (Dec 8 night, proved), not a repair.** 3331 'the diagram of the second list is unchanged under its mixed embedding, and mixed saturation in the underlying scheme realizes the joint diagram': `f₂` preserves the diagram of `Z₂`, `IsSaturated` realizes `(f₂ Z₂, β f₁ Z₁)` over `Z₂` in an extension, and same-level homogeneity pulls it back into `M₂.X` (the argument of `general_615_saturated_in_object`).

- **infra_82_reflect_large_swap (Dec 8 night, proved), not a repair.** `f Z₂` isolates the image joint `(b∘f, f t)` over `N.X` (`infra_72s_mixed_isolated` with `infra_82_joint_ext` and the mark marginal `infra_82_mark_tied_general`); homogeneity of `N.X` gives an automorphism fixing `f Z₂` and moving `L` to `L'`; it preserves the mark type (`infra_82_mark_type_iso_general`, Definition 8.1 3303 'commutes with isomorphisms') and the diagram over `f Z₂`, so isolation identifies the joint types and `infra_79s_diagramEq_of_sameGalois` gives the diagrams.

- **infra_82_reflect_small_type (Dec 8 night, proved), not a repair.** The test is the isolating list `Z₁` itself (3333 'Match that test upstairs over both approximation lists'): the diagram of `(b₁, t₁, Z₁)` goes to `(f₂ b₂σ, f₂ t₂, β f₁ Z₁)` along `β ∘ f₁`, that of `(b₂σ, t₂, Wcopy = e Z₁)` to `(f₂ b₂σ, f₂ t₂, f₂ Wcopy)` along `f₂`; `infra_82_reflect_large_swap` (with the joint copy) identifies the two upstairs diagrams ('the large pair isomorphism identifies the answers'); the mark marginal is `infra_82_mark_reflect_general`; isolation by `Z₁` (Theorem 6.6 / Definition 7.4) gives the whole type. The uniform testing bound (`infra_79s_id_testing`) is not needed: the isolating list already bounds the test.

- **infra_82_mixed_reflect_types (Dec 8 night, proved), not a repair.** `infra_82_reflect_small_type`, then the base entries from the type match (as at the end of `infra_82_mixed_preserve_compute`), then `infra_82_mixed_preserve_test` at the small level. todo file removed. **interpretation** (for `infra_82_reflect_small_type`): 3333 tests 'a parameter tuple of the size required by the uniform testing bound'; the Lean proof tests the isolating list `Z₁` itself, whose isolation (Definition 7.4 all-domination, Lemma 7.2) already identifies the whole type, so Theorem 6.6's role is played by `IsIsolatingFragment` rather than `infra_79s_id_testing`.

- **infra_82_orbit_same_level_image_test (Dec 8 night, proved), not a repair.** `f Z` isolates the image joint (`infra_72s_mixed_isolated` with `htied`'s premise `infra_82_joint_ext` and the mark marginal `hFree`); `eα` preserves the mark type (`infra_82_mark_type_iso_general`) and the diagram over `f Z` (`hD`), so the joint types agree (3327 'The approximation calculation and the testing bound show that it transports the whole joint type'); base entries follow, and `infra_82_mixed_preserve_test` at the level of `N` gives the pair isomorphism ('The first part of the Lemma gives an isomorphism of the pairs taking the old tuple to its image'). todo file removed.

## Lemma 8.3 re-split (Dec 8 night) — REPAIR OF STUB DECOMPOSITION

aec.tex 3339: "There is a fixed set-sized finitary term template F^b such that, on a further class of sufficiently closed eligible levels, its values on well-orders are objects of C^b. Order embeddings give the componentwise arrows of Definition 8.1, also between such levels. Every marked pair at a level is isomorphic to a value of this template of that size."

- The old `infra_83_values_general` took an arbitrary template `F` and asked only for marked pairs of size `#I` (true from Lemma 8.2's existence, says nothing about `F`), while `infra_83_from_values` took an arbitrary `val` and had to prove all of Lemma 8.3 (unprovable as split). Now:
  - `Lemma83Values` (new, `Lemma83GeneralBundle.lean`): clause (1) of `Lemma83Conclusion` plus "the order arrow F^b(f) carries the mark to the mark" (Definition 8.1, 3309: "The inclusions and the mark are part of the structure. An arrow is a commuting pair of componentwise strong embeddings taking the mark to the mark"; 3351 "Expand a sample by sorts for the orders and charts, chart evaluation maps, the inclusions, and the mark").
  - `infra_83_values_general` (sorry): constructs `F^b`, a tail `T ⊆ R` inside a given eligible subclass `R`, and values satisfying `Lemma83Values` (first sentence).
  - `infra_83_order_arrows` (new, sorry): `Lemma83Values` ⇒ clause (2) (second sentence).
  - `infra_83_value_iso` (new, sorry): an eligible subclass of `R` on which same-level marked pairs are isomorphic, from Lemma 8.2 (3317 "An isomorphism e: X ≃ X' extends to an isomorphism (X, Y, b) ≃ (X', Y', b')") and same-level homogeneity of objects (Definition 5.2).
  - `infra_83_from_values` (now proved): clause (3) takes the value at `M.μ.ord.ToType`.
  - `infra_83_remaining` (proved): `value_iso` with `R := W.eligible`, then `evaluate_on_H` inside it, then `from_values`.
- Threaded `[CategoricalUnbounded K]`, `hTA`, `hord`, `hElig` through `infra_83_remaining`, `infra_83_assemble`, `lemma_8_3`: the standing hypotheses of Lemma 8.2 (aec.tex 3301, 3303), which the proof of 8.3 uses (3351 "Proposition 6.15 ... puts Y over X into L").

### infra_83_value_iso proved (Dec 8 night)
Proved from infra_82_mixed_reflect_homo with empty lists (W.diagram_empty; Definition 5.2 "Consequently all objects at any one eligible level are isomorphic") and infra_82_iso_extend_eligible (Lemma 8.2, aec.tex 3317 "An isomorphism e: X ≃ X' extends to an isomorphism (X, Y, b) ≃ (X', Y', b')"). The class is the extension class cut at the reflect_homo threshold (eligibleTail). No new hypotheses.

### infra_83_order_arrows proved; Lemma83Values third clause (Dec 8 night)
REPAIR OF STUB DECOMPOSITION (not of the paper): `Lemma83Values` gains a third clause: the transported `F^b(f)` are `W.permitted` arrows on X and on Y. Under the Section 8 convention (aec.tex 3301 "C is a working scheme whose arrows are precisely the componentwise strong embeddings preserving its specified maps and distinguished data") a marked arrow needs distinguished-data preservation, which the old bundle did not mention; in the proof it comes from building F^b over the template of C (3341 "Let F be the template of C"). `infra_83_order_arrows` is then proved: commutation from `F^b(f)` commuting with the inclusion edge of the doubled shape, the mark clause from `Lemma83Values` (Def 8.1, 3309 "An arrow is a commuting pair of componentwise strong embeddings taking the mark to the mark"). Board nodes added for infra_83_value_iso and infra_83_order_arrows with citation edges.

### Lemma 8.3 general stages (Dec 8 night)
REPAIR OF STUB DECOMPOSITION (not of the paper): `infra_83_values_general` is now proved from six stage stubs, one per heading of the English proof (aec.tex 3341-3393), each a property of the general bundle `Template83G` in `AEC/Section8/Lemma83GeneralStages.lean` (the any-scheme `Template83Data`: `oneVertexShape`/`SingleModelData` replaced by `W` and its shape `S`):
- `infra_83_samples_language_general`: `Nonempty (SampleLang83G W P R)`: a fixed language with arbitrarily large admissible expansions of samples `Sample83G` ("choose a pair X = F(J) ≤ Y, Y ≃ F(Z) ... L = F(J + W)", "Expand a sample by sorts ...").
- `infra_83_homogeneous_hulls_general`: `Nonempty (Hulls83G SL)`: coherent colours with arbitrarily large homogeneous samples (reuses `Hull83`).
- `infra_83_evaluate_on_H_general`: `Nonempty (Template83G W P R SL Hc)`: values on `H`, `X_H = F(J_H)`, `Y_H ≃ F(Z_H)`, `L_H = F(J_H + W_H)`, `Y_H` carrying the expanded structure whose `H`-sequence has the homogeneous colours (it was a wrapper of `values_general`).
- `infra_83_vertex_ls_general` (new): `D.VertexLS`: inclusions and transported `F^b(f)` are arrows of C.
- `infra_83_bounded_arity_isolation_general`: `D.BoundedArity`: the mark realizes `p_{X_H}`; lists with a common finite horizontal arity per entry are isolated relative to `b` (3385).
- `infra_83_remove_arity_general`: `D.AllDom`: "Thus Y_H is all-dominated."
The four trivially true `_general` support stubs of `Lemma83StepsSupport` are restated as these stages (moved to their own files); `infra_83_preclosure_general` is unchanged. `infra_83_remaining` now cites `infra_83_values_general` directly.
interpretation: chart orders are bundled as `NOrd83` (nonempty linear orders); "many disjoint convex substrips" is a `Wo`-indexed pairwise disjoint family of convex sets of size μ; the order-saturation demand (3343, 3360) is not yet a field and should be added with the samples stage when it is filled.
DESIGN NOTE for the filler: `Template83G` does not yet tie the expanded language `SL.L` to the K-structure of the vertices (the single-model engine does this with `LS83.lsInl` and the admissibility predicates `pairMAdmittedS2/S3`). Stages 4-6 quantify over every `D`; when filling `infra_83_vertex_ls_general`, add to `SampleLang83G`/`Template83G` the per-vertex reduct and the witness-model fields (REPAIR OF STUB DECOMPOSITION) so that the stage follows from the bundle, as `Template83Data.hY`/`hL` do for one vertex.

### infra_83_homogeneous_hulls_general proved (Dec 8 night)
Proved by the model-independent colour extraction Hull83.tpB_coherent_colors applied to SampleLang83G.large (aec.tex 3360 "The finite-arity extraction used in Theorem 2.6 chooses compatible colors at all finite arities while retaining arbitrarily large homogeneous samples"). Shared code, no new engine.

### Lemma 8.3 stage-4 repair (Dec 8 night)
REPAIR OF STUB DECOMPOSITION (not of the paper), so that the stages follow from the bundle (stage 4 was not provable for an arbitrary `Template83G`):
- `SampleLang83G.red : S.Vertex → (K.τ →ᴸ L)` (per-vertex reduct; `expands` now says the sample's vertex K-structures are reducts of the expansion), quoting 3346 "Expand a sample by sorts ..." and 3352 "Finally include finitary LS witness functions for the underlying K-vertices".
- `SampleLang83G.sat` with `large` meeting `κ ≤ sat M` and `expands` giving `OrderSaturated (sat M)` on J, Z, W (3343 "Choose the presentations sufficiently rich for any prescribed set-sized order-saturation bound"); `Hulls83G.hc` now in the joint demand form `Hull83.TpSampleD` (3360 "Treat the requested homogeneous size and the requested order saturation as one cardinal demand"); `homogeneous_hulls` re-proved by `Hull83.tpB_coherent_colors_demand`.
- `Template83G` takes the distinguished data `DD` and gains `hredF`/`hredR` (reduct), `witIncl`/`witL`/`witOrd` (`StrongCover83`, the directed cover by strong witness models, 3352-3354 "these enumerated small submodels form a directed cover of each vertex intersection ... strong by the directed-union axioms"; 3368 "They also prove this for maps induced by order embeddings of H"), and `ddIncl`/`ddL`/`ddOrdX`/`ddOrdY` (3301 "preserving its specified maps and distinguished data"; Definition 5.2(2) "Fixed distinguished data are included in this request").

### infra_83_vertex_ls_general proved (Dec 8 night)
Stage 4 from the repaired bundle: inclusions and Y_H → L_H are arrows of C by Section8Arrows (componentwise strong system arrows + ddIncl/ddL); the transported F^b(f) are built once by the shared helper transport83 (both components; strongness via strong_equiv83, K.transport_strong, K.strong_trans; specified maps via hpres) and carry the distinguished data by ddOrdX/ddOrdY. aec.tex 3368 "Since arrows of C are componentwise, these are underlying arrows." Stage order note: filled before stages 1 and 3, which are the large constructions.

### Lemma 8.3 general stages, step-1 repair (Dec 8 night)
REPAIR OF STUB DECOMPOSITION (not of the paper), so that stages 5-6 follow from the bundle:
- `SampleLang83G.retFn`/`retSlot` and `expands` gives a Corollary 6.16 family (`ApproximateRetraction` of the sample) evaluated by `retFn` at injectively named indices: 3348 "Include a sort of retraction indices and an evaluation function for a family r_i: Y → X from Corollary 6.16. Distinct indices are retained as distinct indices, even if two of their maps happen to be equal."
- `SampleLang83G.markRel` (expands: it names the sample mark) and `Template83G.hmarkRel`/`markSupp` (the mark is named by closed terms): 3346 "Expand a sample by sorts for the orders and charts, chart evaluation maps, the inclusions, and the mark."
- `Template83G.ret`/`hretEval` (r_i on Y_H is the evaluation of retFn at the i-th distinguished retraction index) and `retSupp`: 3376 "The positions representing r_i(u) in J_H, for the λ distinguished retraction indices, require only the additional index i."
- `InSupp83` (support in a finite suborder), `suppJ/suppW/suppZ` and `repX/repY/repL` (representation equalities for horizontal supports): 3364 "The evaluation and representation functions give both directions of generation", 3366 "Representation equalities concern fixed finite tuples of terms and therefore hold in actual homogeneous samples", 3374 "Coordinate functions and representations preserve finite support. Thus the positions representing u in J_H + W_H use a fixed finite number of indices per position."
- `Template83G.finitary`: every element of Y_H has finite horizontal support: 3387 "Every term has finite arity"; 3374.
interpretation: the r_i on Y_H are recorded as vertexwise functions Y_H → X_H (only images of tested tuples are used, 3383 "closure of the entire small upper object under these retractions is neither claimed nor needed here"), not as arrows. No proved result broke.

### Lemma 8.3 stage 1 split (Dec 8 night)
REPAIR OF STUB DECOMPOSITION (not of the paper): `infra_83_samples_language_general` is proved from two stubs, the two halves of the heading "The samples and their language":
- `infra_83_samples_high_general`: for every κ ≥ ℵ₀ and θ there is μ ∈ R above θ and κ with a `Sample83G` whose J, Z, W are κ-order-saturated and a Corollary 6.16 family for its X ≤ Y (aec.tex 3341-3344 "At arbitrarily high closed input levels choose a pair X = F(J) ≤ Y, Y ≃ F(Z) ... Choose the presentations sufficiently rich for any prescribed set-sized order-saturation bound"; 3348 "a family r_i: Y → X from Corollary 6.16").
- `infra_83_sample_expansion_general`: from those samples, the fixed expansion `SampleLang83G` (3346-3358 "This is one fixed set-sized finitary expansion").

### infra_83_samples_high_general proved (Dec 8 night)
Assembly of existing pieces (aec.tex 3341-3348). Levels: the testing tail of `infra_72_testing_tail` (its `retract` gives the Corollary 6.16 family, 3348 "a family r_i: Y → X from Corollary 6.16"), refined by Theorem 7.9 (`infra_82_exists_eligible`: "choose a pair X = F(J) ≤ Y ... with Y all-dominated over X + b", taken over X = F(J)); strong limit from `testingClosed_mem_eligible`. J, Z: `OrderSat83.exists_saturated_padded` (3343 "Choose the presentations sufficiently rich for any prescribed set-sized order-saturation bound"; 3345 "padded dense orders"). "Y ≃ F(Z)": all objects at one level are isomorphic (`W.diagram_iso` on the empty list, as in `infra_67s_chart_suborder`). "Proposition 6.15, in its presentation-invariant form, puts Y over X into L = F(J + W)": new `infra_67s_strip_embed_padded`.
REPAIR OF STUB DECOMPOSITION (not of the paper; shared code): `infra_67s_strip_embed_padded` generalises `infra_67s_strip_embed` from a well-ordered `J` with strip `ℕ ×ₗ ν` to a padded `J` with any strip order whose countably many substrips are padded (aec.tex 2761 "Insert into J a fresh convex strip of size µ with countably many disjoint convex substrips, each of size µ"); the old lemma is now its instance (no duplicated tower glue).
interpretation: `infra_83_strip_family_order` builds W = (μ ×ₗ μ + 1) ×ₗ J₀ (J₀ small κ-saturated); "W has many disjoint convex substrips, each of the level size" (3345) is read as μ many (the fibres over the first coordinate), each also padded so that they serve as Prop 6.15's substrips.

### Lemma 8.3 general stages, step-1b repair: SampleLang83G per-vertex expansion data (Dec 8 night)
REPAIR OF STUB DECOMPOSITION (not of the paper), so that stage 3 can rebuild Y_H from the language: `SampleLang83G` gains, all per vertex (the any-scheme form of `LS83.pairLangM3` = LS witnesses + retractions + mark + `Lab83.labLang` + `Lab83.chartLang`):
- `fs` (the finite-support labels of F), chart sorts `isChart s` and orders `chartLt s` for s = 0 (J, chart of X), 1 (Z, chart of Y), 2 (J + W, chart of L), with injective chart maps `cJ, cZ, cL` (`cL ∘ inl = cJ`) in `expands`: 3346 "Expand a sample by sorts for the orders and charts".
- `evalFn s v l` (s = 0, 1): label l of vertex v evaluated on chart positions gives the corresponding element of X (through the inclusion) or Y: 3346 "chart evaluation maps".
- `repTag s v l`, `coord s k`: every element of X, Y and the image of Y in L has a representing label with positions in its chart; coordinates default to the element outside the arity: 3347 "For each element of a chart choose a representing label and its finite list of positions. Representation tags record the label arity; coordinate functions have default values outside their arity."
- `isX`: 3346 "the inclusions".
- `witW v : LS83.lsW K →ᴸ L` with, in `expands`, an LS-closed witness expansion `ws v` of each vertex of Y whose witness functions are those of the language: 3352 "Finally include finitary LS witness functions for the underlying K-vertices ... Perform this in all the finitely many vertex occurrences, including the required inclusion data"; 3354 "Thus the intersection is strong by the directed-union axioms" (`LS83.LSClosed`).
interpretation: the order-saturation demand `sat M` is the cardinality of a dedicated sort `satSort` (`sat_def`): 3343 "Choose the presentations sufficiently rich for any prescribed set-sized order-saturation bound"; 3360 "Treat the requested homogeneous size and the requested order saturation as one cardinal demand".
No proved result broke (the consumers use `large`, `sat`, `red` only).

### infra_83_sample_expansion_general proved (Dec 8 night)
REPAIR OF STUB DECOMPOSITION (not of the paper): the body of `SampleLang83G.expands` is now the predicate `SampleLangData83G.Expands` on the language data `SampleLangData83G` (the old fields minus `Adm`/`large`/`expands`); `SampleLang83G extends SampleLangData83G` with `expands : Adm M → Expands M`. No consumer changed (field names are unchanged).
interpretation: the language is concrete (`SampleExp83.Fn`/`Rel`: per-vertex K.τ symbols, `ret` (arity 2), `eval s v l`, `coord s k`, per-vertex `lsW K` witness symbols; relations per-vertex K.τ, mark, isChart, repTag, isX, sat, chartLt); `Adm M` is exactly `Expands M` (an expanded sample); `sat M` is the size of the saturation sort (`sat_def` by rfl). At a demand κ the sample of `infra_83_samples_high_general` is taken at κ' = max κ ℵ₀ and expanded on the carrier "occurrences of Y + Z + (J + W) + retraction indices + κ'.out" (`SampleExp83.Ctx.str`); interpretations by classical cases with defaults; representing labels chosen by `fs.realize_surjective` (3347 "For each element of a chart choose a representing label and its finite list of positions"); vertex LS witnesses from `LS83.witStr`/`lsClosed_lsStrCh` (3352 "Finally include finitary LS witness functions for the underlying K-vertices"). The distinguished sequence is indexed by `Z` (r = 2): slot 0 the chart `Z`, slot 1 = `retSlot` distinct retraction indices through #Z = μ = #index (3361 "a long ordinal-indexed sequence bundling an increasing sequence in each order sort and a sequence of distinct retraction indices"). 3359 "This is one fixed set-sized finitary expansion."

### Lemma 8.3 stage-5 split (Dec 8 night)
REPAIR OF STUB DECOMPOSITION (not of the paper): `infra_83_bounded_arity_isolation_general` is proved from three pieces, following "Bounded horizontal arity" (aec.tex 3372-3385):
- `infra_83_ba_mark_general`: the mark realizes p_{X_H} (3379 "The mixed stationary prescription first shows that the mark in Y_H realizes p_{X_H}").
- `infra_83_ba_match_general`: a bounded list u = (b, c) with per-entry horizontal arity ≤ q is matched with an actual sample tuple u_* at a level of R: toA : X_H → X, ν retractions almost fixing X, retraction images of u_* in toA[X_H], tp(u/X_H) = tp(u_*/X) ↾ toA, and tp(u_*/X) isolated relative to b_* (3374-3383 "Take an actual sample homogeneous at these arities ... Extend the partial matches to embeddings of the entire orders J_H, W_H ... The host-order embedding identifies u with u_* and embeds X_H into X ... The images of u_* under the λ selected actual retractions belong to the embedded X_H"; 3385 "The actual sample pair is all-dominated").
- `infra_83_isolation_matched_general`: at the levels of an eligible subclass, `MatchedIsolation83` (Lemma 6.11 majority gives (7), Lemma 7.6 gives isolation: 3383 "That Lemma gives (7)", 3385 "Apply Lemma 7.6 to (7); its fragment bound is below λ by closure"); the any-scheme port of `infra_83_isolation_of_matched_tuple`.
`infra_83_values_general` now runs the stages over R ∩ T5, T5 the closed levels of `infra_83_isolation_matched_general` (3363 "Let H be a well-order of a sufficiently closed input size λ"), and the stage-5 theorem takes `hmatch : MatchedIsolation83 W R` (a proved property of those levels, not a new assumption).

### infra_83_isolation_matched_general proved (Dec 8 night)
New shared lemma `general_tied_from_retractions_tuple83` (Lemma 6.17 for a short tuple, any scheme; the proof of `general_lemma_6_17_at` with U' := U and toU := id, the lower type being tp(u_*/X) ↾ toA): aec.tex 3383 "For each Z ⊆ X with |Z| ≤ χ, all but at most |Z| + ℵ₀ of these retractions fix Z pointwise ... That Lemma gives (7). Only images of the tested tuple have been placed in X_H". Then `infra_79s_tiedFreeMixed_left_congr` along hExt and `infra_79s_mixed_76` (3385 "Apply Lemma 7.6 to (7); its fragment bound is below λ by closure"); the levels are testingClosed C succ ∩ (the Lemma 7.6 levels), as in `infra_79s_descent`.
REPAIR OF STUB DECOMPOSITION (not of the paper): the stub now takes the level class R (`∃ T, EligibleSubclass R T ∧ MatchedIsolation83 W T`), so `infra_83_values_general` needs no extra standing hypothesis. Shared code: `retMoveRows` (Section7/GeneralPackage) is no longer private, so the tuple port reuses it.

### Lemma 8.3 stage-3 split (Dec 9)
REPAIR OF STUB DECOMPOSITION (not of the paper):
- New `EvalCol83G SL Hc` (in `Lemma83GeneralStages`), which `Template83G` now `extends`: the tail `T` of levels (⊆ R), an `SL.L`-structure `EH I` for each well-order `I` at a level of `T`, the distinguished sequence `seq` (injective in each slot) and `evaluates` (all increasing finite bundles have the homogeneous colours). aec.tex 3362-3363 "Let H be a well-order of a sufficiently closed input size λ, and evaluate the extracted term data on H."
- The expanded structure of the evaluation now lives on its own carrier `EH` with an injective `Template83G.occH` from the occurrences of `Y_H` (previously `lstr` lived on the occurrences of `Y_H`, which cannot host the chart, retraction-index and saturation sorts): 3346 "Expand a sample by sorts for the orders and charts, chart evaluation maps, the inclusions, and the mark"; 3348 "a sort of retraction indices". This mirrors the `occ` of an expanded sample (`SampleLangData83G.Expands`). `hredF`, `hredR`, `hretEval`, `hmarkRel` are read through `occH`; no proved result used the old fields.
- interpretation: "a sufficiently closed input size λ" (3363) includes ℵ₀ ≤ λ and |L| ≤ λ (`EvalCol83G.hTL`), so that the evaluation on `H` can sit at the level #H.
- `infra_83_evaluate_on_H_general` is proved from `infra_83_eval_colours_general` (`Nonempty (EvalCol83G SL Hc)`; 3360 "The finite-arity extraction used in Theorem 2.6 chooses compatible colors at all finite arities while retaining arbitrarily large homogeneous samples") and `infra_83_eval_template_general` (from any evaluation, on a possibly smaller tail of levels, the template whose `EvalCol83G` part is that evaluation; 3364-3370). The template piece is not split further yet: the field groups hpres/hmark, reducts and witness covers, distinguished data, and retractions/supports are only true for the canonical construction of F^b, eX, eY from the charts of `EH`, so splitting them now as separate stubs over an arbitrary previous stage would state false lemmas; they become lemmas once that construction is written as definitions.
- New `infra_83_sample_transfer_general` (stage-5 input, a consequence of `evaluates` + `Hulls83G.hc`, not a new field): for finitely many positions s of H and any demand κ, an admissible sample of size and saturation ≥ κ in which every increasing |s|-tuple has the type of the bundle of s, with the term hull of that bundle embedded preserving the expanded language. 3366 "Representation equalities concern fixed finite tuples of terms and therefore hold in actual homogeneous samples"; 3374-3377 "Take an actual sample homogeneous at these arities ... Choose the sample with order saturation above λ". Any-scheme analogue of the inputs of `infra_83_sample_toA`/`infra_83_one_match_of_piece`.

### infra_83_sample_transfer_general proved (Dec 9)
From `Hulls83G.hc` at arity |s| (an admissible sample of size and saturation ≥ κ, homogeneous through |s|) and `EvalCol83G.evaluates`: the bundle of s and every increasing |s|-tuple of the sample have the same colour `Hc.c |s|`, hence the same type; the hull embedding is the shared `Hull83.hullEmb ∘ Hull83.hullMapEmb` (no new engine). aec.tex 3366 "Representation equalities concern fixed finite tuples of terms and therefore hold in actual homogeneous samples"; 3374 "Take an actual sample homogeneous at these arities".

### infra_83_eval_colours_general proved (Dec 9)
T = {μ ∈ R | ℵ₀ ≤ μ ∧ |L| ≤ μ} (unbounded since R is an eligible subclass). For each order I, `evalOn83G_nonempty`: the ultraproduct over an ultrafilter on the finite subsets of I extending the cones {U ⊇ s} of actual homogeneous admissible samples (`Hc.hc` at arity max |U| 2), each U mapped strictly increasingly into the sample index order (`Hull83.exists_strictMonoOn_finset`, `Hull83.bundleOf_comp_strictMonoOn`); Łoś (Mathlib `Ultraproduct.realize_formula_cast`) gives each increasing bundle the colour `Hc.c`, and injectivity per slot from the injective sample sequences. Samples are nonempty via the chart map of `SL.expands`.
interpretation: aec.tex 3360-3363 "The finite-arity extraction ... chooses compatible colors at all finite arities while retaining arbitrarily large homogeneous samples ... evaluate the extracted term data on H" is realized by compactness in the form of an ultraproduct (the colours are full first-order types, so a bare term model / direct limit of finite hulls would only get the quantifier-free part).

### infra_615s_level_iso (Dec 9) — shared Section 6 lemma
interpretation (not a repair): for a natural presentation `G` and an order `J` of eligible size μ, `F(J)` is vertexwise K-isomorphic to any object at level μ through a structural isomorphism (`W.diagram_iso` on the empty list; aec.tex 3345 "Proposition 6.15, in its presentation-invariant form", Definition 5.2(2) "Every object at a level is isomorphic to a well-ordered presentation"). Written once from the route of `infra_83_samples_high_general` ("Y ≃ F(Z)") and `infra_67s_chart_suborder`; `infra_83_samples_high_general` now uses it instead of its inline copy. Input for the Lemma 8.3 evaluation stage (X_H = F(J_H), Y_H ≃ F(Z_H), 3364).

### Lemma 8.3 chart slots (Dec 9) — REPAIR OF STUB DECOMPOSITION (not of the paper)
The evaluation stage needs the chart orders J_H, Z_H, W_H to be nonempty and padded by the distinguished sequence (3366 "The increasing distinguished sequences pad the chart orders"), which the bundle did not record. Following 3361 "In each sample take a long ordinal-indexed sequence bundling an increasing sequence in each order sort and a sequence of distinct retraction indices":
- `SampleLangData83G.jSlot/zSlot/wSlot` and the slot formulas `slotθ` (a `jSlot` entry is a chart-J position, `zSlot` chart-Z, `wSlot` a chart-(J+W) position outside J) and `slotρ` (increasing in the chart order), with `realize_slotθ/ρ`.
- `SampleLang83G.large`: ordinal-indexed (`WellFoundedLT α`), slots satisfy `slotθ`, increasing pairs satisfy `slotρ`.
- `Hulls83G.hcW` (well-ordered homogeneous samples; 3374 "a horizontal index set containing an order copy of H"), `hJ` (witness bundles, `Hull83.witB`), `hθ`, `hρ` (the colours record the slots); `infra_83_homogeneous_hulls_general` re-proved by the shared `Hull83.tpB_coherent_colors_formula2_demand` (no new engine).
- `infra_83_sample_expansion_general` re-proved: r = 4 (slot 0 Z, 1 retraction indices, 2 J, 3 W), indexed by the initial ordinal of μ, embedded increasingly in Z, J, W by their padding (`SampleExp83.padEmb`; 3343 "Padding means that the order has a well-ordered subset of its own cardinality").

### infra_83_eval_template_general decomposed and proved from leaves (Dec 9) — REPAIR OF STUB DECOMPOSITION (not of the paper)
aec.tex 3362-3366: "Let H be a well-order of a sufficiently closed input size λ, and evaluate the extracted term data on H. Write the resulting chart orders as J_H, W_H, Z_H, and the underlying objects as X_H, Y_H, L_H. The evaluation and representation functions give both directions of generation: X_H = F(J_H), Y_H ≃ F(Z_H), L_H = F(J_H + W_H)."
- Definitions (`Lemma83GeneralCharts`, `Lemma83GeneralChartsObj`): `G t k` = chart sort of kind t (J, Z, W) in the term hull of the witness bundle `Hull83.witB Hc.hJ k`, ordered by `chartLt` (pulled back from the admissible witness structure), transitions the shared `Hull83.hullMap` (coherence `Hc.hcoh`, as `tpFinPiecesB`); `Ch t I` = shared `OCol83.Col` over the nonempty finite subsets of I, order maps `OCol83.colMap`; `F^b` = doubled-shape template with `F^b(I)(inl v) = F(J_I)(v)`, `F^b(I)(inr v) = F(Z_I)(v)`, edge the transport ι (any-scheme `pairTemplate83`); `X_I = N.pres J_I`, `Y_I = N.pres Z_I`, `L_I = N.pres (J_I + W_I)` for the natural presentation N of `infra_72_testing_tail` (so `eX = genX`, `eY = genY`), `incl`, `toLH` from the transports. `hpres`, `genXL` are proved.
- Leaves: `infra_83_chart_order_general` (3346), `infra_83_colMap_functor` (functoriality of the shared colimit), `infra_83_charts_size_general` (3366 padding by the slots), `infra_83_XY_transport_general` (3364-3368; any-scheme `infra_83_XY_incl_transport`), and field groups `infra_83_eval_occ_general` (occH, reducts), `_mark_` (b, hmark, hmarkRel, markSupp), `_ret_` (ret, hretEval, retSupp), `_wit_` (witness covers), `_dd_` (distinguished data), `_supp_` (finitary, supports, repX/Y/L), `_chartlink_`.
- New `Template83G` fields `cJH`, `cWH`, `chartLink` (needed by `infra_83_ba_match_general`): chart positions of J_H, W_H sit in EH as chart elements in the chart order, each the value of a term at the bundle of its support; quoting 3374 "Coordinate functions and representations preserve finite support. Thus the positions representing u in J_H + W_H use a fixed finite number of indices per position" and 3377-3383 "The specified positions match those representing an actual tuple u_* ∈ Y ... Extend the partial matches to embeddings of the entire orders J_H, W_H into the respective sample orders ... The initial partial maps are order embeddings by the recorded comparisons."
interpretation: `Y_I` is taken as `N.pres Z_I` itself (3364 "Y_H ≃ F(Z_H)"; any object at the level is isomorphic to it, `infra_615s_level_iso`); the transports are stated on every nonempty order, since a template is defined on all of them (Definition 5.2).

### infra_83_chart_order_general proved (Dec 9)
From `SL.expands`: the chart sorts are the ranges of the injective chart maps cJ, cZ, cL with `chartLt` matching the orders of J, Z, J + W (3346 "Expand a sample by sorts for the orders and charts"); the relation is pulled back along the chart map (`sto_of_chart`). No new hypotheses.

### infra_83_colMap_functor proved (Dec 9)
On generators `ι_s x` (`OCol83.iota_surj`, `colMap_iota`): the image index sets agree (`Finset.map` of the identity; `imageIndex_trans`) and order embeddings between finite ordinals of equal size are equal (`StrictMono.eq_id`), so `iota_cast83` identifies both sides; composition by `hcomp`. Model-independent, about the shared `OCol83`.

### infra_83_charts_size_general proved (Dec 9)
English 3366: "The increasing distinguished sequences pad the chart orders." Upper bound: `OCol83.card_col_le` with hulls of size at most `|L| + ℵ₀` (term count, `Language.Term.card_le`), times `|Finset I| = |I|`. Lower bound and padding: `OCol83.exists_coord_embedding` on the slot entries (`slotEl`, increasing by `Hc.hρ` via `witB_realize2`), then `General.isPadded_of_embedding` from the well-order `I`; the sum `J_I + W_I` via `inl`. No new decisions.

### infra_83_XY_transport_general split (Dec 9) — REPAIR OF STUB DECOMPOSITION (not of the paper)
aec.tex 3364-3370: "The evaluation and representation functions give both directions of generation: X_H = F(J_H), Y_H ≃ F(Z_H), L_H = F(J_H + W_H). Representation equalities concern fixed finite tuples of terms and therefore hold in actual homogeneous samples. ... The vertex LS witnesses prove X_H → Y_H → L_H componentwise strong over X_H → L_H. They also prove this for maps induced by order embeddings of H, including mixed sizes."
- Definitions (`Lemma83GeneralXY`): `RelJZ` (a point of F(J_I) and one of F(Z_I) whose chart evaluations, `evalFn 0` on J-positions and `evalFn 1` on Z-positions over one finite support u, agree in the witness structure) and `RelZL` (a point of F(Z_I) and one of F(J_I + W_I) whose label and positions are the chart-2 representation tag and coordinates of its chart evaluation; positions in `G 0 k ⊕ₗ G 2 k`, mapped by `lexSumEmb83`); `IsXYι`/`IsXYlam`: the maps send related points to related points.
- Pieces: (a) `infra_83_XY_embed_general` (the maps exist), (b) `_strong_`, (c) `_natural_` (edges and order maps), (d) `_lam_` (λ∘ι = F(inl)). `infra_83_XY_transport_general` is proved from them.
- REPAIR OF STUB DECOMPOSITION in `SampleLangData83G.Expands`: the `J + W` representation tag of a point is unique, being the chosen label (3347 "For each element of a chart choose a representing label and its finite list of positions"); `infra_83_sample_expansion_general` proves it from `repData` (one chosen label per occurrence). For J and Z no uniqueness is needed: their representations are checked by the chart evaluations.

### infra_83_XY_embed_general proved (Dec 9)
English 3364-3366: "The evaluation and representation functions give both directions of generation ... Representation equalities concern fixed finite tuples of terms and therefore hold in actual homogeneous samples."
- Finite level (`level_emb`): in the expanded witness sample of level k (`SL.expands` on `Hull83.witB`), the hull chart orders embed in the sample orders (`e0, e1, e2`, by `isChart`/`chartLt`); `X → Y` read through the charts factors as `θ_k : F(G 0 k) → F(G 1 k)` (`OCol83.emb_factor`), and `Y → L` as `F(G 1 k) → F(G 0 k + G 2 k)`; the hull relations `RJZk`/`RZLk` are their graphs (chart evaluations; for L the unique tag of `Expands`).
- Coherence (`RJZk_map`, `RZLk_map`): the relations are carried by the hull maps (L-embeddings `hm`).
- Gluing (new model-independent `TemplateColim83`: `template_cover`, `template_common`, `template_glue`): compatible finite-level embeddings glue to a τ-embedding on F of the chart colimit, by finite support. No new decisions.

### infra_83_XY_strong_general proved (Dec 9)
English 3368-3370: "The vertex LS witnesses prove X_H → Y_H → L_H componentwise strong ... Each witness model is an isomorphic copy of its sample model, and the full component map is a directed union of these strong maps."
Finite levels: `θ_k` is strong by coherence (`K.coherence`), since `ψ ∘ θ_k = φ` with `φ = incl ∘ eJ ∘ F(e0)` and `ψ = eZ ∘ F(e1)` strong (system arrows, `transport_strong`); likewise `λ_k` over `toL`. Gluing: new model-independent `OCol83.template_glue_strong` (`LS83.strong_of_directed_cover` over the directed system of finite supports). `xy_glued` (in the embed file) packages the glued maps; any maps satisfying `IsXYι`/`IsXYlam` equal them (every point has a related image). No new decisions.

### infra_83_XY_natural_general proved (Dec 9)
English 3368-3369: "They also prove this for maps induced by order embeddings of H, including mixed sizes ... Since arrows of C are componentwise, these are underlying arrows."
- Edges: the finite-level factorizations commute with the specified maps (`level_emb` now returns them for all vertices at once, with edge compatibility from the system arrows `incl`, `toL`, `F(e_t)` and the identifications); hence `RJZk_edge`/`RZLk_edge`, and the glued maps commute with edges.
- Order maps: `F(chMap f) ∘ F(ι_u) = F(ι_{f(u)}) ∘ F(hG (indexCast f u))` (`colMap_iota`), with `RJZk_map`.
- REPAIR OF STUB DECOMPOSITION in `Sample83G`: new fields `eJ_edge`, `eZ_edge`, `eL_edge`: the identifications X ≃ F(J), Y ≃ F(Z), L ≃ F(J + W) are isomorphisms of systems (3341 "choose a pair X = F(J) ≤ Y, Y ≃ F(Z)"; 3343 "L = F(J + W)"). `infra_83_samples_high_general` proves them from `NaturalPresentation.e_edge` and the system arrows of Lemma 8.2 / `infra_615s_level_iso`.

### infra_83_XY_lam_general proved (Dec 9); infra_83_XY_transport_general now sorry-free
English 3364-3368: "L_H = F(J_H + W_H) ... X_H → Y_H → L_H componentwise strong over X_H → L_H." At each finite level `λ_k ∘ ι_k = F(inl)` (`level_emb2`): in the witness sample `toL ∘ incl ∘ eJ = eL ∘ F(inl)` (`Sample83G.overX`) and `e02 ∘ inl = inl ∘ e0`; the glued maps follow from `relJZ_to`/`relZL_of`. No new decisions.

### infra_83_eval_occ_general proved (Dec 9)
English 3346 "Expand a sample by sorts for the orders and charts, chart evaluation maps, the inclusions, and the mark"; 3363-3365 "evaluate the extracted term data on H ... Y_H ≃ F(Z_H). Representation equalities concern fixed finite tuples of terms and therefore hold in actual homogeneous samples."
- Finite level (`level_occ`): in the expanded witness sample of level k (`SL.expands` on `Hull83.witB`), a point of F(G 1 k) goes to the hull element `evalFn 1 v l (positions)` of any representative; its value is `occ ⟨v, eZ (F(e1) ρ)⟩`, so the map is well defined, injective on occurrences, and commutes with `funMap`/`RelMap` through `SL.red`. Carried by the hull maps (`ocL_map`).
- In `EH`: the hull of size |s| embeds by `Es s = hullEmb (bundleOf seq s) ∘ hullMapEmb id` (types agree by `A.evaluates` and `witB.tp`), compatible along supports (`Es_compat`, `infra_83_bundleOf_placeSucc`). New model-independent `OCol83.template_desc` (TemplateColim83): compatible maps of sets on the finite levels descend to F of the chart colimit; this gives `occo`.
- REPAIR OF STUB DECOMPOSITION (not of the paper): `infra_83_eval_occ_general` is stated for the constructed map `occo` instead of an existential, and `infra_83_eval_mark_general`/`infra_83_eval_ret_general` take `occo` instead of an arbitrary `occH` parameter (their clauses `hmarkRel`, `hretEval` are false for an arbitrary map).
- `infra_83_orderEmbOfFin_placeSucc`, `infra_83_bundleOf_placeSucc` moved unchanged from `Lemma83Isolation` to the new model-independent `BundlePlace83` (the any-scheme file cannot import the single-model assembly). No new hypotheses.

### realEq moved to the bounded-arity stage (Dec 9) — REPAIR OF STUB DECOMPOSITION (not of the paper)
English 3372: "The mixed stationary prescription first shows that the mark in Y_H realizes p_{X_H}." This is the first place the proof of Lemma 8.3 relates the mark of `Y_H` to `p_{X_H}`; the evaluation (3362-3370) only builds the mark as expansion data. So `Template83G` no longer has the field `realEq`; `Template83G.BoundedArity` asserts `∃ realEq, SameGaloisType (mark) p_{X_H} realEq id`, produced by `infra_83_ba_mark_general`; `infra_83_eval_mark_general` no longer produces it; `Template83G.val` chooses it. No proved result used the old field.

### Designated mark entries and vertex sorts (Dec 9)
English 3346 "Expand a sample by sorts for the orders and charts, chart evaluation maps, the inclusions, and the mark"; 3352-3354 "Perform this in all the finitely many vertex occurrences ... Designated entries keep the necessary sorts nonempty"; 497 "adjoining a finite mark".
- interpretation: the finitely many mark entries are designated by constants `markC j` (`j : Fin P.n`, through `Sm.M.realEq` and `P.arity`), and every occurrence carries its vertex sort `vtx v`.
- REPAIR OF STUB DECOMPOSITION (not of the paper): new fields `markC`, `vtx` of `SampleLangData83G` and two new final clauses of `SampleLangData83G.Expands`. Without them the term hulls of the evaluation on H need not contain the mark (only the relation `markRel` named it), nor fix the vertex of a mark entry, and `infra_83_eval_mark_general` / `infra_83_ba_mark_general` would be unprovable. `infra_83_sample_expansion_general` re-proved (new symbols `Fn.markC`, `Rel.vtx` of the concrete language). No hypotheses added.

### infra_83_eval_mark_general proved (Dec 9)
English 3346 "... the inclusions, and the mark"; 3354 "Designated entries keep the necessary sorts nonempty"; 3365 "Representation equalities concern fixed finite tuples of terms and therefore hold in actual homogeneous samples"; 3309 "taking the mark to the mark".
- `level_mark`: in the expanded witness sample of level k the constant `markC j` names a mark occurrence; its Z-representation coordinates are hull chart positions, so the hull class of the constant is `ocL` of a point of F(G 1 k). The class is carried by the hull maps (`kap_hullMap`) and goes to the constant of `EH` (`Es_kap`).
- `bo I j`: the unique occurrence of Y_I with `occo = markC j` (injectivity of `occo`); `bIdx = ULift (Fin P.n)`, σ = id for the order maps (`chMap_chι`, from `OCol83.colMap_iota`); `markSupp` from `level_mark` on the finite order `s` itself.
- REPAIR OF STUB DECOMPOSITION (not of the paper): `Template83G.hmarkRel` ("markRel holds in EH exactly at the mark") replaced by `hmarkC` ("the mark entries are the values of the designated constants markC", 3354). `EH` is any structure whose distinguished bundles have the homogeneous colours, so it may contain elements outside every term hull, on which nothing controls `markRel`; no proved result used the old field. No hypotheses added.

### Retraction-index sort and term-defined transports (Dec 9) — REPAIR OF STUB DECOMPOSITION (not of the paper)
English 3348 "Include a sort of retraction indices and an evaluation function for a family r_i: Y → X from Corollary 6.16"; 3361 "a long ordinal-indexed sequence bundling an increasing sequence in each order sort and a sequence of distinct retraction indices"; 3376 "The positions representing r_i(u) in J_H, for the λ distinguished retraction indices, require only the additional index i".
- New field `SampleLangData83G.isRet` (the retraction-index sort); `slotθ` records that a `retSlot` entry is a retraction index; `Expands` records `isRet x ↔ x ∈ range ix`. Without it the `retSlot` entries of the homogeneous bundles (hence of the evaluation on H) need not be retraction indices, so `retFn` on them is uncontrolled and `infra_83_eval_ret_general` would be unprovable. `infra_83_sample_expansion_general` re-proved (new symbol `Rel.isRet`, slot 1 entries are the `ix` values). No hypotheses added.
- `infra_83_XY_transport_general` now states `∃ XY, IsXYι Hc XY.ι ∧ IsXYlam Hc XY.lam` (3364 "The evaluation and representation functions give both directions of generation"), and `Charts83G.XY` chooses such transports (`XY_spec`). An arbitrary `XYTrans83G` need not be the term-defined inclusion, so the retraction, support and chart-link leaves (about `inclo`, `toLo`) would be unprovable. Proof unchanged (`infra_83_XY_embed_general` already gave both relations). No hypotheses added.

### infra_83_eval_ret_general proved (Dec 9)
English 3348 "Include a sort of retraction indices and an evaluation function for a family r_i: Y → X from Corollary 6.16"; 3365 "Representation equalities concern fixed finite tuples of terms and therefore hold in actual homogeneous samples"; 3376 "The positions representing r_i(u) in J_H, for the λ distinguished retraction indices, require only the additional index i".
- `level_rep` (shared): a hull element naming an occurrence of X at vertex v is both the X-chart evaluation of hull J-positions and the Y-chart evaluation of hull Z-positions (the representation coordinates of the expanded witness sample are hull terms).
- `retH_rel`: `retFn v (var (a, retSlot), ocL ρ)` names an occurrence of X at v (the `retSlot` entry is a retraction index by `isRet`/`slotθ`).
- `ret_at`: for i ∈ U, the J-representation gives ρ0 over U and `IsXYι` (`XY_spec`) identifies `ι(F(ι_U) ρ0)` with the Z-representation, so `occo(incl x) = retFn(seq i retSlot, occo y)`; `Es_rv` reads the slot variable on the distinguished sequence.
- `ret I hI i v y` is the unique such x (injectivity of `occo` and of the inclusion), so the support clause follows from `ret_at` over `insert i u`, u ⊆ s (`supp_cover`, `supp_of_cover`: finite supports inside s ⇔ values on the suborder s; shared helpers for the support leaves).
- Shared code: `chMap_chι` (in `infra_83_eval_mark_general`) generalised from chart kind 1 to any kind; no copy. No hypotheses added.

### infra_83_eval_wit_general proved (Dec 9)
English 3368 "The vertex LS witnesses prove X_H → Y_H → L_H componentwise strong over X_H → L_H. They also prove this for maps induced by order embeddings of H, including mixed sizes. Each witness model is an isomorphic copy of its sample model, and the full component map is a directed union of these strong maps".
- The directed union: the finite levels F(G_k) over the finite supports of I (`OCol83.levelSys`, now shared with `OCol83.template_glue_strong`) cover each evaluated value (`OCol83.template_level_cover`, model-independent); on each level the inclusion, `Y_H → L_H` and `F^b(f)` are composites of strong maps (the transports are strong, `infra_83_XY_strong_general`; `F` of an order map is strong). No hypotheses added.

### infra_83_eval_dd_general split; infra_83_eval_dd_maps_general proved (Dec 9)
English 3301 "Throughout this Section, C is a working scheme whose arrows are precisely the componentwise strong embeddings preserving its specified maps and distinguished data"; Definition 5.2(2) "Substitution of positions along an order embedding induces an arrow ... Fixed distinguished data are included in this request".
- REPAIR OF STUB DECOMPOSITION (not of the paper): `infra_83_eval_dd_general` now takes the standing assumption `harr : Section8Arrows W DD` (3301; already a hypothesis of `infra_83_eval_template_general`, which now passes it). Without it `DD` is an arbitrary family unrelated to the arrows, and the clauses are false in general (e.g. `DD.idx X_I` empty, `DD.idx Y_I` nonempty).
- REPAIR OF STUB DECOMPOSITION (not of the paper): split into `infra_83_eval_dd_maps_general` (the order maps `F^b(f)` on X and on Y) and `infra_83_eval_dd_incl_general` (the inclusion `X_H → Y_H` and `Y_H → L_H`); the parent is proved from the two.
- `infra_83_eval_dd_maps_general` proved: `F^b(f)` on X (resp. Y) is the presentation arrow `N.arrow` of the chart-order embedding `chMap 0 f` (resp. `chMap 1 f`), which is permitted, so `harr` gives the data bijection.
- Open: `infra_83_eval_dd_incl_general`. Design note: the inclusion is not an order arrow and `DistinguishedData` is an abstract family per object, so the data must reach `X_H`, `Y_H` through the samples (where `X → Y → L` are arrows of C, hence preserve data). That needs the data named in the sample language (3346 expansion; Definition 5.2(2) "Fixed distinguished data"), e.g. constants for the data entries with their labels, carried to `EH` like the mark constants `markC`. To be decided at that leaf (likely a further REPAIR OF STUB DECOMPOSITION of `SampleLangData83G`, or of `DistinguishedData` if the data are fixed across objects).

### Supports as terms over the bundle (Dec 9) — REPAIR OF STUB DECOMPOSITION (not of the paper)
English 3374 "Coordinate functions and representations preserve finite support. Thus the positions representing u in J_H + W_H use a fixed finite number of indices per position"; 3376 "The positions representing r_i(u) in J_H ... require only the additional index i".
- `Template83G`: the per-position support functions `suppJ`, `suppW`, `suppZ` and the clause `repY` are removed; `repX`/`repL` now say: an element supported in s is generated by chart positions each of which is (in `EH`) the value of a term in the distinguished sequence on s; `chartLink` keeps only the chart-sort and chart-order clauses. The old form ("positions of an element supported in s have supports inside s") needs canonical minimal supports (an intersection-of-supports lemma), which the paper never claims; the old `infra_83_eval_chartlink_general` took an arbitrary support function and was false as stated. `repY` (Z-positions) is dropped: 3374 concerns positions in J_H + W_H.
- New definitions file `Lemma83GeneralChartEls`: `cH t I z` = the value in `EH` (`Es`) of a hull chart element representing z over a finite support; `cH_spec` (independent of the support, from `Es_compat`). `cJH := cH 0`, `cWH := cH 2`. `infra_83_eval_supp_general` and `infra_83_eval_chartlink_general` are restated for `cH`. No proved result used the removed fields; no hypotheses added.

### infra_83_eval_chartlink_general proved (Dec 9)
English 3346 "sorts for the orders and charts"; 3364 "the chart positions are chart elements of E_H". The chart element `cH t z` is the value in `EH` of a hull chart element over a finite support (`cH_spec`); the chart sort and the chart order transfer along the L-embeddings `Es` (into `EH`) and `hullEmb` (into the witness sample), and two points of the colimit are compared at the union of their supports. No new hypotheses.

### infra_83_eval_supp_general proved (Dec 9)
English 3374 "Coordinate functions and representations preserve finite support. Thus the positions representing u in J_H + W_H use a fixed finite number of indices per position"; 3365 "Representation equalities concern fixed finite tuples of terms and therefore hold in actual homogeneous samples".
- Finitary: every element of `Y_I` comes from a finite level (`template_cover`), hence is supported in that level (`supp_of_cover`).
- `repX`/`repL`: an element supported in s comes from a level U ⊆ s (`supp_cover`); for `L` its image under λ is the level transport (`level_emb`, `relZL_of`, `XY_spec`). Its positions (plus one padding position, so the support set is nonempty) are chart elements over U, and `cH_term` writes each as a hull term relabelled into the distinguished sequence on s. Shared helper `insupp_of_pos` (positions in Q ⇒ supported in Q). No new hypotheses.

### Fixed distinguished data in the presentations (Dec 9) — REPAIR OF STUB DECOMPOSITION (definition fidelity to Def 5.2(2); not of the paper)
English, Definition 5.2(2) (aec.tex 2103): "Its elements are represented by labels applied to finite increasing lists from I ... Fixed distinguished data are included in this request"; aec.tex 4072: "All distinguished data here already belong to the parameter model ... adding them as constants".
- Reading (owner decision): the distinguished data of a presentation F(I) are realizations of fixed labels on the empty list, with an index type independent of I, each named by its own label (constants: injective labels). `DistinguishedData` is not part of `WorkingScheme`, so this is the structure `DDFixed DD N` (`AEC/Section8/DDFixed.lean`) and the standing assumption `DDFixedPres W DD` (some padded natural presentation with fixed data).
- Without it `infra_83_eval_dd_incl_general` is false in general (`DD.dat` on `N.pres` objects is otherwise arbitrary).
- `infra_72_testing_tail_of fs N Q hQ` builds the testing tail on a given presentation; `infra_72_testing_tail` is now its corollary (all ~40 callers unchanged). Sections 5–7: nothing else re-proved.
- `hfix : DDFixedPres W DD` added next to `harr` in `infra_83_eval_template_general`, `infra_83_evaluate_on_H_general`, `infra_83_values_general`, `infra_83_remaining`, `infra_83_assemble`, `lemma_8_3` (no Lean caller of `lemma_8_3` exists; Lemmas 8.4–8.6 and Section 9 cite it only in English).
- Section 9 (owner-approved minimal edit): field `CubeScheme.IsMarked.ddFixed : DDFixedPres C.W C.markData` next to `arrows`; discharged for the 0-cube in `infra_9_3_zero` (`ddFixedPres_none`: no data). The increment case (axis marks of `C_{n+1} = (C_n)^b`) is constructed inside the existing `sorry` of `infra_9_3_succ` and is recorded there (Section 9 to be worked later; eval_mark shows the marks of F^b(I) are supported in every nonempty s, i.e. fixed under all F(f)). No Section 9 theorem statement changed.

### The samples carry the fixed distinguished data (Dec 9) — REPAIR OF STUB DECOMPOSITION (not of the paper)
English, Definition 5.2(2) (aec.tex 2103): "Fixed distinguished data are included in this request"; aec.tex 4072: "All distinguished data here already belong to the parameter model ... adding them as constants"; 3341 "choose a pair X = F(J) ≤ Y, Y ≃ F(Z)"; 3301 "arrows are precisely the componentwise strong embeddings preserving its specified maps and distinguished data".
- `DDFixed` (structure) replaced by `DDFixedAt DD N ft` over `ft : FixedTerms fs` (fixed 0-ary labels; `FixedTerms.term`, `eq_term`); `DDFixedPres := ∃ fs N ft, DDFixedAt DD N ft`. Shared lemma `ddfix_agree`: two permitted arrows from presentations into one object agree on the fixed data (preservation + injective labels).
- `SampleLangData83G.ft`, `SampleLangData83G.DDEval` (in an admissible structure `evalFn 0` and `evalFn 1` agree on each fixed term: the data of X and of Y), `SampleLang83G.pres` (the samples' presentation) and `SampleLang83G.dd_eval`. `Adm := Expands ∧ DDEval` in `infra_83_sample_expansion_general` (`ddEval_str`). The decision-2 sample constants were not needed (an equation between the two chart evaluations suffices) and were never added.
- `infra_83_samples_high_general` takes `DDFixedPres`, builds its samples on that presentation (`infra_72_testing_tail_of`), and proves incl(eJ(t_j)) = eZ(t_j) by `ddfix_agree` (`incl ∘ e` permitted, `φZ` a structural isomorphism). `infra_83_samples_language_general` returns `DDFixedAt DD SL.pres SL.ft`; `infra_83_evaluate_on_H_general` and `infra_83_eval_template_general` take it (replacing `hfix`) and evaluate on `N = SL.pres`.

### infra_83_eval_dd_incl_general proved (Dec 9)
English 3301 "C is a working scheme whose arrows are precisely the componentwise strong embeddings preserving its specified maps and distinguished data"; Definition 5.2(2) (aec.tex 2103) "Fixed distinguished data are included in this request"; aec.tex 4072 "adding them as constants"; 3365 "Representation equalities concern fixed finite tuples of terms and therefore hold in actual homogeneous samples".
- The data of `X_I = N.pres J_I`, `Y_I = N.pres Z_I`, `L_I = N.pres (J_I + W_I)` (N = `SL.pres`) are the fixed terms (`DDFixedAt DD SL.pres SL.ft`). `ι_fixed`: ι sends each fixed term to itself, since the pair (fixed term over J, fixed term over Z) is `RelJZ`-related: in each witness sample the two chart evaluations agree (`SampleLang83G.dd_eval`). `lam_fixed`: from `ι_fixed` and λ ∘ ι = F(J ↪ J + W) (`lam_ι`). `preserves_of_fixed` (shared): an arrow between presentations with fixed data sending each fixed term to itself preserves the data (index bijection through `ft.ι`).
- Statement now on `SL.pres` with hypothesis `DDFixedAt DD SL.pres SL.ft` (the conclusion of `infra_83_samples_language_general`); `infra_83_eval_dd_general` likewise.

### infra_83_remove_arity_general split (Dec 9) — REPAIR OF STUB DECOMPOSITION (not of the paper)
aec.tex 3387-3393: "Let V be all-dominated over X_H + b', with b' of the prescribed type. We construct an arrow Y_H → V over X_H, taking b to b'. Choose nested bounded lists exhausting Y_H in countably many steps. They may be chosen so that at each step every entry uses at most a fixed finite number of horizontal indices ... Include also full enumerations of small vertex witness models for finite index sets in the corresponding bounded part of H. ... The constructive primeness argument of Proposition 7.5 realizes the new list over the previous assignment and X_H. ... The included vertex witness models give strongness of the union map. Every bounded tuple of its image in V has isolated joint type with the mark. Consequently every bounded tuple of Y_H, with no arity restriction, has this property. Thus Y_H is all-dominated."
- Pieces (one per sentence group): `infra_83_ra_target_general` (V, g, b' from Lemma 8.2's existence and the mark clause of `BoundedArity`), `infra_83_ra_exhaust_general` (lists `c n`, sizes `< #I`, `HorizSupport (q n)`, `StageCover83`), `infra_83_ra_step_general` (generic: nested matches `d n` from isolation of each `(b, c n)`; the recursion of `infra_75s_embed_same`, whose step `infra_75s_es_step` uses all-domination only for the new list), `infra_83_ra_union_general` (generic: the union is a permitted arrow over X sending b to b'; any-list form of the union step of `infra_75s_es_lists`), `infra_83_ra_pullback_general` (generic: AllDominated pulls back along an arrow over X taking b to b'). `infra_83_remove_arity_general` is proved from them (mark bounded by `hmarkC`).
- Shared definitions in `RemoveArity83.lean`: `GaloisTransAt83`, `RemoveArityLevels83` (countable cofinality: 3388 "in countably many steps"; Lemma 8.2's existence: 3387; Galois transitivity at the level), its `mono`, and `RemoveArityLevels83.exists` (proved from `infra_82_exists_eligible`, `infra_79s_galois_trans`, `EligibleSubclass.countableCofinality`); `StageCover83` (3390/3392 witness models inside the stages).
- `infra_83_values_general` now also cuts the levels to `RemoveArityLevels83` (3363 "Let H be a well-order of a sufficiently closed input size λ") and passes `hRA` to `infra_83_remove_arity_general`.
- `EvalCol83G.hTL`: `|L| < λ` instead of `|L| ≤ λ` (interpretation of "sufficiently closed", 3363; needed by 3388-3389 "nested bounded lists ... increase a cardinal bound cofinally to λ", since the values of F^b on finite suborders have size ≤ |L| + ℵ₀). `infra_83_eval_colours_general` re-proved with the strict bound.

### infra_83_ra_step_general proved (Dec 9)
English 3391: "At each step the whole new list, the preceding list, and b satisfy the isolation conclusion already proved. The constructive primeness argument of Proposition 7.5 realizes the new list over the previous assignment and X_H." Shared code, no copy: the body of `infra_75s_es_step` is now `infra_75s_es_step_iso`, whose hypothesis is relative isolation of the new list only (it used all-domination exactly once, for that list); `infra_75s_es_step` is a wrapper. The recursion of `infra_75s_embed_same` is now `infra_75s_es_recursion` (nested lists, each isolated), used by `infra_75s_embed_same` (isolation from all-domination) and by `infra_83_ra_step_general` (isolation from `BoundedArity`). REPAIR OF STUB DECOMPOSITION (Section 7 refactor; statements of the Section 7 results unchanged).

### infra_83_ra_pullback_general proved (Dec 9)
English 3392-3393: "Every bounded tuple of its image in V has isolated joint type with the mark. Consequently every bounded tuple of Y_H, with no arity restriction, has this property. Thus Y_H is all-dominated." For bounded c in Y, h gives SameGaloisType tp(b,c/X) ~ tp(b', h c/X) (witness V, arrows h and id; h∘f = g). The isolating fragment Z of tp(b', h c/X) (from hAll) isolates tp(b, c/X): the diagram of (b, c, Z) moves to that of (b', h c, Z) by `diagram_preserved` (Definition 5.2(3)), and the marginals and full types are compared by `GaloisTransAt83`.
REPAIR OF STUB DECOMPOSITION (not of the paper): new hypothesis `hb : #bIdx < μ` (diagram preservation is for bounded lists, Definition 5.2(3)); `infra_83_remove_arity_general` supplies it (the mark is finite, `hmarkC`).

### infra_83_ra_union_general proved (Dec 9)
English 3387, 3392: "We construct an arrow Y_H → V over X_H, taking b to b'. ... The included vertex witness models give strongness of the union map." Each stage match is a structural isomorphism φ_n (diagram criterion, as in `infra_75s_es_lists`, whose lemmas `infra_75s_dEq_sub`, `infra_75s_occ_snd`, `infra_75s_occ_inj` are reused); the φ_n agree on common entries (nesting of `c`, `d`), so the union is an embedding at each vertex (finitely many elements lie in one stage); it is strong by `LS83.strong_of_directed_cover` applied to the witness cover of `StageCover83` (each witness model lies in one stage, where the union is φ_n); permitted by the exhaustion criterion (Definition 5.2(4)); fixes X and sends b to b' as in `infra_75s_es_lists`.

### infra_83_ra_target_general proved (Dec 9)
English 3387: "Let V be all-dominated over X_H + b', with b' of the prescribed type."
- REPAIR OF STUB DECOMPOSITION (not of the paper): the second clause of `RemoveArityLevels83` is now the finite-realization property (every finite type at the level over any base has an all-dominated realization; `infra_82_finite_realization`, the finite clause of Theorem 7.9 that Lemma 8.2's existence uses) instead of "a marked pair over a bijective copy of the base", which would have needed a base-change lemma for all-domination. `RemoveArityLevels83.exists` uses `infra_82_finite_realization`.
- interpretation: "b' of the prescribed type" is `tp(b'/X_H) = tp(b/X_H)` with `b` the finite mark of `Y_H` (`hmarkC`); by the mark clause of `BoundedArity` (3372 "the mark in Y_H realizes p_{X_H}") this is the prescribed type, and only the equality with `tp(b/X_H)` is used by the recursion (3391).

### Template83G.smallF; leaf infra_83_eval_small_general (Dec 9) — REPAIR OF STUB DECOMPOSITION (not of the paper)
`infra_83_ra_exhaust_general` was not provable from the fields of an arbitrary `Template83G`: nothing bounded the values of `F^b` on finite suborders, and 3388 "Choose nested bounded lists exhausting Y_H in countably many steps ... increase a cardinal bound cofinally to λ" needs stages (unions of such values over bounded sets of finite supports) of size below λ.
- New field `Template83G.smallF`: for a nonempty finite `s ⊆ I`, each `Y`-vertex of `F^b(s)` has size `< #I`.
- New leaf `infra_83_eval_small_general` (sorry) proves it for the constructed `FbT`; `infra_83_eval_template_general` supplies the field from it.
- interpretation: `EvalCol83G.hTL` now also says `|Lab v| < λ` for the labels of the template of C (`SL.fs`): 3339 "a fixed set-sized finitary term template", 3363 "a sufficiently closed input size λ". `infra_83_eval_colours_general` re-proved (levels above `succ (|L| ⊔ ⨆ v |Lab v|)`).

### Board: remove_arity edges follow citations (Dec 9)
- Edges `infra_79s_galois_trans → infra_83_ra_pullback_general` and `infra_82_finite_realization → infra_83_ra_target_general` dropped: those leaves use only the `RemoveArityLevels83` hypothesis. New node `RemoveArityLevels83.exists` (RemoveArity83.lean, proved), which cites both; edge `RemoveArityLevels83.exists → infra_83_values_general` (its only caller).
- `infra_75s_es_lists → infra_83_ra_union_general` kept: ra_union cites `infra_75s_occ_snd`, stated in that node's file. Added `infra_75s_es_step → infra_83_ra_union_general`: ra_union cites `infra_75s_dEq_sub`, `infra_75s_occ_inj` (es_step file).

### infra_83_eval_small_general proved (Dec 9)
English 3339 "a fixed set-sized finitary term template F^b"; 3388 "Choose nested bounded lists exhausting Y_H in countably many steps"; 3363 "a sufficiently closed input size λ". The Y-vertex of F^b(s) at v is F(Z_s)_v, a surjective image (`fs.realize_surjective`) of the support terms: a label of `Lab v` and a finite increasing list from `Z_s`; `Z_s` has size ≤ |L| + ℵ₀ (`OCol83.card_col_le`, `charts83_G_card_le`: finitely many finite supports of s). So the vertex has size ≤ |Lab v| + |L| + ℵ₀ < #I.
- interpretation: `EvalCol83G.hTL` first clause is now `ℵ₀ < λ` (was `ℵ₀ ≤ λ`): "sufficiently closed input size λ" (3363). At λ = ℵ₀ the claim fails (a term model value is infinite while 3388 needs stages below λ). `infra_83_eval_colours_general` chooses levels above succ(ℵ₀ ⊔ |L| ⊔ sup |Lab|); callers use `.le`.

### infra_83_ra_exhaust_general proved (Dec 9)
English 3388-3390: "Choose nested bounded lists exhausting Y_H in countably many steps. They may be chosen so that at each step every entry uses at most a fixed finite number of horizontal indices: increase a cardinal bound cofinally to λ and the finite index-arity bound at the same time. Every term has finite arity. Include also full enumerations of small vertex witness models for finite index sets in the corresponding bounded part of H."
- `#I` (countable cofinality, `hcof`) is an increasing union of sets `I_n` of size `< #I` (`exists_countable_set_exhaustion`). Piece `J` (finite `J ⊆ I`) = the elements of `Y_H` in the image of `F^b(J)`; stage `n` = the union of the pieces over `J ⊆ I_n`, `|J| ≤ n` (`nestedList83`, `infra_83_nested_lists`), so `q n = n`. Exhaustion: `Template83G.finitary` (3387 "Every term has finite arity"). Witness cover (`StageCover83`): the directed system `F^b(s)` over nonempty finite `s ⊆ I` with maps `F^b(s ⊆ t)`, strong by the template, into `Y_H` through `eY ∘ F^b(s ↪ I)` (`strong_equiv83`); each `F^b(s)` lies in the piece of `s`, hence in one stage.
- REPAIR OF STUB DECOMPOSITION (not of the paper): `Template83G.smallF` now gives one bound `κ < #I` for all nonempty finite `s` (was a bound per `s`). `#I` has countable cofinality, hence is singular, so `< #I` many pieces each of size `< #I` need a common bound; `infra_83_eval_small_general` gives `κ = sup_v |Lab v| ⊔ |L| ⊔ ℵ₀` (finitely many vertices).
- Shared code: `nestedList83` and `infra_83_nested_lists` moved unchanged from `Lemma83PieceMatch.lean` to the new `NestedLists83.lean` (imported by `Lemma83PieceMatch`): importing `Lemma83PieceMatch` here would be an import cycle. Board node `infra_83_nested_lists` now points at the new file.
- Board: edges `infra_83_nested_lists → infra_83_ra_exhaust_general`, `infra_83_vertex_ls_general → infra_83_ra_exhaust_general` (`strong_equiv83`), `infra_83_charts_size_general → infra_83_eval_small_general` (`charts83_G_card_le`, missed in c91c9700).

### infra_83_ba_match_general split (Dec 9) — REPAIR OF STUB DECOMPOSITION (not of the paper)
aec.tex 3374-3383: "Take an actual sample homogeneous at these arities, with a horizontal index set containing an order copy of H. The specified positions match those representing an actual tuple u_* ∈ Y and its images under the corresponding actual retractions. Choose the sample with order saturation above λ. Extend the partial matches to embeddings of the entire orders J_H, W_H into the respective sample orders. ... The initial partial maps are order embeddings by the recorded comparisons. ... The host-order embedding identifies u with u_* and embeds X_H into X. ... The images of u_* under the λ selected actual retractions belong to the embedded X_H, because their representing positions were included in the partial matching." 3385: "The actual sample pair is all-dominated."
- Shared data `BAMatch83.lean`: `ExpWit83` (the unpacked witnesses of an expanded sample, `ExpWit83.ofExpands` proved by destructuring), `BMSample83` (admissible sample, saturation ≥ κ, order copy `φ : H ↪ index`, formulas over ≤ N indices transfer), `EvalCol83G.tH`/`BMSample83.tv` (terms over the bundle of `s` read in `EH` / the sample), `BMChartMatch83` (the recorded comparisons).
- Pieces: `infra_83_bm_sample_general`, `infra_83_bm_ret_general`, `infra_83_bm_charts_general`, `infra_83_bm_toA_general`, `infra_83_bm_elem_general`, `infra_83_bm_img_general`, `infra_83_bm_mark_general`. `infra_83_ba_match_general` is proved from them: arity `N = 2(q + 2)` (an entry uses `q` indices, the mark entries one, a retraction image one more, and "Comparing two such positions requires at most twice a fixed finite arity", 3376); saturation demand above `|J_H|, |W_H|, |H|` (3379 "Choose the sample with order saturation above λ"); `ι := H` with `r_i := r_(jdx i)` (`#ι = λ`, almost-identity from `ApproximateRetraction.almost_id`, `jdx` injective); `hExt` through the common target `L` (`G ∘ (Y_H → L_H)` and `Y → L`, the definition of `SameGaloisType`); `hIso` from `MarkedPair.dominated` of the sample reindexed along the mark matching (`infra_82_isolated_reindex_mark_general`).
- interpretation: the brief's separate "galois" and "iso" pieces are proved inline in the assembly (no further sorry): they are the definition of `SameGaloisType` with the arrows of `infra_83_bm_toA_general`, and the sample's all-domination.
- REPAIR OF STUB DECOMPOSITION (not of the paper): `Template83G` gains `occTerm`, `vtxH`, `repLH` (an occurrence of `Y_H` supported in `s` is a term over the bundle of `s` in `EH`; it has its vertex sort; its `J + W` representation tag and coordinates are the label and chart positions of its image in `L_H`), quoting 3364 "The evaluation and representation functions give both directions of generation", 3366 "Representation equalities concern fixed finite tuples of terms and therefore hold in actual homogeneous samples", 3347 "For each element of a chart choose a representing label and its finite list of positions", 3352 "Perform this in all the finitely many vertex occurrences". Without them nothing ties an entry of `Y_H` to an element of the sample (3378 "The specified positions match those representing an actual tuple u_* ∈ Y"). Supplied for the canonical construction by the new leaf `infra_83_eval_rep_general` (cited in `infra_83_eval_template_general`).
- DESIGN NOTE for the filler of `infra_83_bm_toA_general`: distinguished-data preservation of `toA` and `G` should come from the fixed data (`DDFixedAt`, `SampleLang83G.dd_eval`, `preserves_of_fixed`; Definition 5.2(2), aec.tex 2103); if the hypothesis is needed, thread it as a labelled repair (it is already a hypothesis of `infra_83_evaluate_on_H_general`).

### infra_83_bm_ret_general proved (Dec 9)
The slot formula slotθ at the retraction slot is in the colour of every 1-bundle (Hulls83G.hθ), so it holds at seq i retSlot in EH (EvalCol83G.evaluates) and, by the transfer of BMSample83 over {i}, at base (φ i) retSlot in the sample; there isRet holds, so it is ix of a retraction index (ExpWit83.isRet; 3348 "Include a sort of retraction indices"). Injective since ix, the slot sequence and φ are. No new hypotheses.

### infra_83_bm_mark_general proved (Dec 9)
σ := hmarkC's e followed by the inverse of the sample's realEq.trans (P.arity ..). A mark entry of Y_H is the constant markC (e k) (Template83G.hmarkC), a closed term; its matched element is that constant in the sample, which is occ of the sample mark entry (ExpWit83.markC, 3346 "Expand a sample by sorts for ... the mark", 3354 "Designated entries"); occ is injective. No new hypotheses.

### infra_83_eval_rep_general proved (Dec 9)
English 3364 "The evaluation and representation functions give both directions of generation"; 3366 "Representation equalities concern fixed finite tuples of terms and therefore hold in actual homogeneous samples"; 3347 "For each element of a chart choose a representing label and its finite list of positions"; 3352 "Perform this in all the finitely many vertex occurrences".
- occTerm: an occurrence supported in s comes from a level U ⊆ s (supp_cover); occo there is Es U of the level occurrence (occo_spec), a term over the bundle of s (new shared Es_term in infra_83_eval_supp_general; cH_term now uses it).
- vtxH: the level occurrence ocL v ρ is, in the expanded witness sample, an occurrence of Y at v (ExpWit vtx clause; new helper ocL_vtx), and Es / the hull embedding preserve relations.
- repLH: the level transport θ1 (level_emb, RZLk) gives the label l'' and positions q with the repTag/coord equalities in the witness sample; λ is determined by RelZL (XY_spec, relZL_of), and the positions read in EH are cH of the colimit positions (cH_spec). No new hypotheses.

### infra_83_bm_sample_general proved (Dec 9)
English 3377-3379: "Take an actual sample homogeneous at these arities, with a horizontal index set containing an order copy of H. ... Choose the sample with order saturation above λ."
- `Hulls83G.hcW` at arity `N` and demand `max κ (succ #H)`: an admissible sample, well-ordered index of that size, homogeneous through `N`, with `#α ≤ SL.sat` (the chart saturation).
- interpretation: 3377 "a horizontal index set containing an order copy of H" is an order embedding `H ↪o index`. A well-order embeds into any well-order of strictly larger cardinality (`infra_83_bm_ordinal_embed`: order types compare because their cardinals do). The sample index is taken larger than `#H`. 3379 "order saturation above λ" is `SL.sat`, already in `hcW`, not a saturation hypothesis on the index.
- Transfer: the bundle of `s ⊆ H`, `|s| ≤ N`, and the bundle of its image have the same colour (`EvalCol83G.evaluates`, `Homog`), hence the same complete type; formulas in the variables `s × slots` are that type relabelled along the increasing enumeration (`Hull83.orderEmbOfFin_map`). `Hulls83G.hcoh` is not used: homogeneity at arity `|s|` already gives the colour. No new hypotheses.

### infra_83_bm_charts_general split (Dec 9) — REPAIR OF STUB DECOMPOSITION (not of the paper)
aec.tex 3376-3381: "Comparing two such positions requires at most twice a fixed finite arity. ... Choose the sample with order saturation above λ. Extend the partial matches to embeddings of the entire orders J_H, W_H into the respective sample orders. In a recursion of at most λ steps, each next position specifies an order pattern over at most λ earlier positions, and sample order saturation realizes it. The initial partial maps are order embeddings by the recorded comparisons. We are not extending a map of the entire expanded term hull."
- `ChartTest83`: the J test is `isChart 0`; the W test is `isChart 2` outside `isChart 0` (the `wSlot` formula, aec.tex 3361). One domain statement and one monotonicity statement serve both chart orders.
- `infra_83_bm_chart_dom_general` (sorry): the domain is the chart positions whose value in `EH` is a term over some `s` with `2|s| ≤ N`, and there is a function to sample chart positions sending each such position to the sample position named by the same term. Well defined by `BMSample83.transfer` of the equality and injectivity of the chart map (`E.cJ_inj`, or `cL` on the `W` summand).
- `infra_83_bm_chart_mono_general` (sorry): that function is strictly monotone (`chartLt` transfers; `ExpWit83.lt0` / `lt2`), hence an order embedding of the domain.
- `infra_83_bm_charts_general` is proved from those two and `OrderSat83.extend_orderEmbedding_linear` (`E.satJ` / `E.satW`, `B.hsat`, `hJ`, `hW`). The W chart map is `cL` on the `W` summand; `infra_83_bm_w_range` (proved helper, not a board node) is the range test. No new hypotheses. Edges: both stubs → `infra_83_bm_charts_general`.

### Handoff (Dec 9, after ba08147f)
- Commit: `ba08147f` Lemma 8.3 `infra_83_bm_sample_general`. Axioms: `propext`, `Classical.choice`, `Quot.sound`. `sorry` tokens in `AEC/`: 44. Board check 0 problems.
- Next leaf: `infra_83_bm_charts_general` (column 1). English 3378-3381: the partial chart matches, then `OrderSat83.extend_orderEmbedding_linear`.
- Plan: a position `z` of `J_H` (resp. `W_H`) in the domain is one with `cJH z = tH s t` for some `s`, `t` with `2|s| ≤ N` (3376 "Comparing two such positions requires at most twice a fixed finite arity"). The sample value `B.tv s t` satisfies `isChart` by transfer of the chart-sort formula, so it is `E.cJ` of a unique sample position (`E.cJ_inj`); two representations agree because their equality is a formula over the union of the supports, and that union has size ≤ N, which `BMSample83.transfer` moves. The chart order likewise transfers (`chartLt`, `ExpWit83.lt0` / `lt2`), so the partial map is an order embedding. Extend by `extend_orderEmbedding_linear` using `E.satJ` / `E.satW` (`OrderSaturated (SL.sat B.M)`) and `κ ≤ SL.sat` (`B.hsat`) with `#J_H < κ`, `#W_H < κ`. The extension agrees on the partial map, which is `BMChartMatch83`. Same argument for `W_H` with `cWH` and `E.cL (inr ·)`. No new hypotheses expected.

### infra_83_bm_chart_dom_general proved (Dec 9)
English 3376-3381: the partial chart map sends a position named by a term to that term in the sample. The domain is those chart positions; `cS` of the image is `B.tv`. The chart test (`isChart 0`, or `isChart 2` outside `isChart 0`) transfers, so the sample value lies in the range of the chart map, and injectivity picks the position. Two representations name one element of `EH`, so their equality transfers over a common support.
- interpretation: `BMSample83.transfer` is stated for a nonempty support. A term over the empty index set is closed; it is read on a singleton (`Nonempty I`), which needs `1 ≤ N`. aec.tex 3376 ("Comparing two such positions requires at most twice a fixed finite arity") and the assembly `N = 2(q + 2)`. Hypothesis `hN : 1 ≤ N` added to `infra_83_bm_chart_dom_general`, `infra_83_bm_chart_mono_general`, and `infra_83_bm_charts_general`; `infra_83_ba_match_general` supplies it. The union of two supports of size at most `N/2` has size at most `N` (`2|s| ≤ N`).

### infra_83_bm_chart_mono_general proved (Dec 9)
English 3376-3381: "Comparing two such positions requires at most twice a fixed finite arity. ... The initial partial maps are order embeddings by the recorded comparisons." `chartLt` on the two terms holds in `EH` by `chartLink`, transfers over the union of the supports (or a singleton, when both terms are closed), and `ExpWit83.lt0` / `lt2` read it as the sample order. `OrderEmbedding.ofStrictMono`. The relabel lemmas are the ones from the domain file; this proof does not cite `infra_83_bm_chart_dom_general`, so there is no board edge between them. With both pieces proved, `infra_83_bm_charts_general` is the extension by `OrderSat83.extend_orderEmbedding_linear`. No further hypotheses.

### Handoff (Dec 9, after caefa0a9)
- Commits: `d4adb0a9` split `infra_83_bm_charts_general` into the two stubs; `030759c7` proved `infra_83_bm_chart_dom_general`; `caefa0a9` proved `infra_83_bm_chart_mono_general`. Axioms of all three, and of `infra_83_bm_charts_general`, are `propext`, `Classical.choice`, `Quot.sound`. `sorry` tokens in `AEC/`: 43. Board check 0 problems. `infra_83_bm_charts_general` is done.
- `infra_83_bm_chart_dom_general`: a chart position whose value in `EH` is a term over `s` with `2|s| ≤ N` is sent to the unique sample chart position with that term as value. The chart test transfers; two representations agree over the union of the supports.
- `infra_83_bm_chart_mono_general`: that function is strictly monotone, by transfer of `chartLt`, hence `Dom ↪o` the sample chart.
- interpretation already recorded: `1 ≤ N`, because `BMSample83.transfer` needs a nonempty support and a closed term is read on a singleton.
- Next leaf: `infra_83_bm_toA_general`. It asks for permitted arrows `toA : X_H → X` and `G : L_H → L` such that `toA` is `E.Sm.eJ` after `W.template.onOrder φJ` on `D.genX`, `G` is `E.Sm.eL` after `onOrder (Charts83G.lexSumEmb83 φJ φW)` on `D.genL`, and `G` commutes with `X_H → L_H` and `X → L` (aec.tex 3382 "The host-order embedding identifies u with u_* and embeds X_H into X"; the docstring's 3368). Build them as in `transport83` from the order embeddings of the charts. Distinguished-data preservation of `toA` and `G` should come from `DDFixedAt`, `SampleLang83G.dd_eval`, `preserves_of_fixed` (Definition 5.2(2), aec.tex 2103). The theorem does not yet take `DDFixedAt`; `infra_83_evaluate_on_H_general` does (`hSL`). If the proof needs it, thread `hSL` as a labelled repair and discharge it in `infra_83_ba_match_general` from the template's existing fixed-data hypothesis.

### infra_83_bm_toA_general split (Dec 9) — REPAIR OF STUB DECOMPOSITION (not of the paper)
aec.tex 3382: "The host-order embedding identifies u with u_* and embeds X_H into X." aec.tex 3368-3370: "Since arrows of C are componentwise, these are underlying arrows." aec.tex 2103 (Definition 5.2(2)): "Substitution of positions along an order embedding induces an arrow, including when the source and target levels differ. ... Fixed distinguished data are included in this request." aec.tex 3301: arrows of C are "precisely the componentwise strong embeddings preserving its specified maps and distinguished data." `Section8Arrows` is that equivalence, so `W.permitted` is componentwise strong plus `DD.Preserves` and nothing further (specified maps are the `SystemArrow` commutation).
- `infra_83_bm_tr_arrow_general` (sorry): one statement for both host orders. A chart embedding `φ` induces a system arrow of the presentations, read through `eX`/`eY`, with `f (eX x) = eY (F(φ) x)`. Built with `transport83`.
- `infra_83_bm_tr_strong_general` (sorry): that arrow is componentwise strong.
- `infra_83_bm_tr_dd_general` (sorry): it preserves the distinguished data.
- `infra_83_bm_tr_comm_general` (sorry): `G ∘ toLH ∘ incl = toL ∘ incl ∘ toA` on vertices.
- `infra_83_bm_toA_general` is proved from the four. Edges: each stub → `infra_83_bm_toA_general`.
- REPAIR OF STUB DECOMPOSITION: `hSL : DDFixedAt DD SL.pres SL.ft` (aec.tex 2103; the hypothesis of `infra_83_evaluate_on_H_general`) is added to the data stub, to `infra_83_bm_toA_general`, to `infra_83_ba_match_general`, and to `infra_83_bounded_arity_isolation_general`. `infra_83_values_general` already has it from `infra_83_samples_language_general` and passes it on. No other hypothesis.

### infra_83_bm_tr_arrow_general proved (Dec 9)
English 3382: "The host-order embedding identifies u with u_* and embeds X_H into X." English 2103: "Substitution of positions along an order embedding induces an arrow, including when the source and target levels differ." `W.template.onOrder φ` is that arrow of the presentations. `conjugate83` reads it through `eX` and `eY`; `transport83` is the same reading on one side of a doubled arrow (`restrictSide83`).
- REPAIR OF STUB DECOMPOSITION (not of the paper): the identifications are isomorphisms of systems, so they commute with the specified maps. aec.tex 3364: "X_H = F(J_H), Y_H ≃ F(Z_H), L_H = F(J_H + W_H)." aec.tex 3341: "choose a pair X = F(J)". aec.tex 3343: "L = F(J + W)". The arrow theorem takes `hX` and `hY`. `Template83G` gains `genX_edge` and `genL_edge`, filled in `infra_83_eval_template_general` by `Charts83G.eXo_edge` and `eLo_edge`. The sample side is the existing `Sample83G.eJ_edge` and `eL_edge`. `infra_83_bm_toA_general` passes those four; no new hypothesis on `ba_match`.

### infra_83_bm_tr_strong_general proved (Dec 9)
English 3368-3370: "Since arrows of C are componentwise, these are underlying arrows." A system arrow is componentwise strong (`SystemArrow.onVertex_strong`). interpretation: the vertex LS witnesses are the strongness of `X_H → Y_H → L_H` and of maps induced by order embeddings of `H`. The host-order arrow is induced by an order embedding of the chart, and its strongness is the system-arrow field, so `hLS` is not consulted. It stays in the statement because the assembly passes it.

### infra_83_bm_tr_comm_general proved (Dec 9)
English 3382: "The host-order embedding identifies u with u_* and embeds X_H into X." On generators, `genXL` and `Sample83G.overX` are the two inclusions. `genX` is bijective, so the square on generators is the square on every element. Naturality is `onOrder_comp` together with `lexSumEmb83_left`: the left inclusion of `J_H` followed by `lexSumEmb83 φJ φW` is `φJ` followed by the left inclusion of `J`. Helper only; not a board node.

### Handoff (Dec 9, after b4a5442b)
- Commits: `92e9abe8` split `infra_83_bm_toA_general` into the four stubs and threaded `hSL`; `5f57e9de` proved `infra_83_bm_tr_arrow_general`; `1cfc6f40` proved `infra_83_bm_tr_strong_general`; `b4a5442b` proved `infra_83_bm_tr_comm_general`. Axioms of the three proved stubs are `propext`, `Classical.choice`, `Quot.sound`. Board sorry count 43. Board check 0 problems. `infra_83_bm_toA_general` stays blocked on `infra_83_bm_tr_dd_general`.
- `infra_83_bm_tr_arrow_general`: a chart embedding `φ` induces a system arrow of the presentations, read through edge-commuting identifications `eX`, `eY`, with `f (eX x) = eY (F(φ) x)`. `conjugate83` is that reading; `transport83` is `conjugate83` on one side of a doubled arrow.
- `infra_83_bm_tr_strong_general`: a system arrow is componentwise strong (`SystemArrow.onVertex_strong`).
- `infra_83_bm_tr_comm_general`: `G ∘ toLH ∘ incl = toL ∘ incl ∘ toA` on vertices.
- REPAIR OF STUB DECOMPOSITION already recorded: `hSL` (aec.tex 2103 "Fixed distinguished data are included in this request"); `hX`/`hY` and `Template83G.genX_edge`/`genL_edge` (aec.tex 3364 "X_H = F(J_H), Y_H ≃ F(Z_H), L_H = F(J_H + W_H)"; aec.tex 3341 "choose a pair X = F(J)"; aec.tex 3343 "L = F(J + W)").
- interpretation already recorded: `hLS` is not used by the strongness lemma.
- `infra_83_bm_tr_dd_general` is still `sorry`. The statement is too strong to prove: `DDFixedAt` describes only the data of `SL.pres.pres`, and `preserves_of_fixed` needs both objects to be those presentations and the arrow to fix `N.e (ft.term j)`. A 0-ary term is fixed by substitution (`FiniteSupport.realize_map`, `FixedTerms.eq_term`: the position list is empty). The call site cannot yet say that the data of `D.X`, `D.LH`, `E.Sm.M.X`, and `E.Sm.L` are those terms through `genX`, `genL`, `eJ`, and `eL`. In the canonical template, `X = Xo = N.pres` and `genX = eXo = N.e` (and the same for `L`). In `infra_83_samples_high_general`, `L = N.pres` and `eL = N.e`, but `eJ v = equivOfBijective (e.onVertex v) ∘ N.e` for a permitted isomorphism `e : N.pres J → M.X` that is not stored on `Sample83G`. `Sample83G` has no `DistinguishedData` parameter.
- Plan for the data stub, still REPAIR OF STUB DECOMPOSITION (aec.tex 2103, 3364, 3341, 3343): change `infra_83_bm_tr_dd_general` so it takes `hfixX` and `hfixY`, each an equivalence `DD.idx ≃ SL.ft.ι` for one label family from `hSL`, with `DD.dat i = ⟨ft.vtx, e (realize (ft.term))⟩`. Prove `DD.Preserves` as in `preserves_of_fixed`, using `realize_map` on the empty list. Discharge the template side by fields `ddGenX` and `ddGenL` of `Template83G`, filled in `infra_83_eval_template_general` from `hSL`. Discharge the sample side where the sample is built: for `L`, from `hSL` directly; for `X`, transport the `hSL` clause along the permitted iso `e` (`Section8Arrows`) and rewrite by `eJ = e ∘ N.e`. Store those two clauses on the witness `ba_match` already unpacks (`ExpWit83`), not by adding `DD` as a parameter of `Sample83G`. Pass them into `toA`. Do not add a hypothesis that construction cannot fill.

### infra_83_bm_tr_dd_general restated (Dec 9) — REPAIR OF STUB DECOMPOSITION (not of the paper)
aec.tex 2103: "Fixed distinguished data are included in this request." aec.tex 3341: "choose a pair X = F(J)". aec.tex 3343: "L = F(J + W)". aec.tex 3364: "X_H = F(J_H), Y_H ≃ F(Z_H), L_H = F(J_H + W_H)."
- `DDHostClause`: `σ : DD.idx ≃ ft.ι` with `DD.lab i = label (σ i)` and `DD.dat i = ⟨ft.vtx, e (realize (ft.term))⟩`. Fix (after dc0bdd0c): `DDHostClause` took `∃ N hfix`, so the clauses on `X` and `Y` could read labels through different functions and `DistinguishedData.Preserves` (`lab Y (σ i) = lab X i`) was unprovable. The label function is now a parameter; uses pass `hSL.choose`; `ExpWit83` stores one `lab` field, set to `hSL.choose` by `ofExpands`.

### infra_83_bm_tr_dd_general proved (Dec 9)
English (Definition 5.2(2), aec.tex 2103): "Fixed distinguished data are included in this request." A fixed datum is a 0-ary label, so substitution along an order embedding fixes it (`FiniteSupport.realize_map` on the empty position list; `FixedTerms.eq_term`). The index bijection is `σY.symm ∘ σX`. Both clauses read labels through `hSL.choose`, so `lab Y (σ i) = lab X i`. The data equation is `hf` together with that substitution. Axioms `propext`, `Classical.choice`, `Quot.sound`. `infra_83_bm_toA_general` is sorry-free: its four pieces are proved.

### infra_83_eval_ddgen_general proved (Dec 9)
English (aec.tex 3364): "X_H = F(J_H), ... L_H = F(J_H + W_H)." In the canonical template `Xo` is `SL.pres` at the chart order `Ch 0` and `eXo` is `N.e` (and `Lo`, `eLo` at `Ch 0 ⊕ₗ Ch 2`). `DDHostClause` is then `hSL.choose_spec` at that order. Axioms the standard three.

### infra_83_bm_sample_dd_general still sorry (Dec 9)
The statement quantifies over an arbitrary `Sample83G`. `hSL` names the data of `SL.pres` only. A bare sample does not record `L = SL.pres (J ⊕ₗ W)` with `eL = N.e`, nor a permitted isomorphism `e : SL.pres J → M.X` with `eJ = e ∘ N.e` (`Section8Arrows`). Those identifications are present in `infra_83_samples_high_general`, not on `Sample83G`. The clause cannot be filled until the statement asks for them. Sorry left in place; no statement change in this fill.

### Handoff (Dec 9, after 35f978d7)
- `f122fa7e`: `DDHostClause` takes a label parameter; uses pass `hSL.choose`; `ExpWit83.lab` is set to `hSL.choose` by `ofExpands`. Sorry count unchanged at 45.
- `26d40e3b`: `infra_83_bm_tr_dd_general` proved (standard axioms). `infra_83_bm_toA_general` is sorry-free and done. Sorry count 44.
- `35f978d7`: `infra_83_eval_ddgen_general` proved from `hSL.choose_spec` on the chart orders. `infra_83_eval_template_general` and `infra_83_evaluate_on_H_general` are done. Sorry count 43. Board check 0 problems.
- Labelled repair, unchanged: aec.tex 2103 "Fixed distinguished data are included in this request"; aec.tex 3341 "choose a pair X = F(J)"; aec.tex 3343 "L = F(J + W)"; aec.tex 3364 "X_H = F(J_H), Y_H ≃ F(Z_H), L_H = F(J_H + W_H)".
- Superseded next leaf: `infra_83_bm_sample_dd_general` was deleted; the clause moved to `SampleLang83G.expandsDD` / `infra_83_sample_dd_host_general`.
- `infra_83_bm_tr_dd_general` is proved (`26d40e3b`); it takes `hfixX` and `hfixY` through `hSL.choose`.
- `Template83G.ddGenX` / `ddGenL` hold the template clauses. `infra_83_eval_ddgen_general` is proved (`35f978d7`) and supplies them in `infra_83_eval_template_general`. In the canonical template `X = Xo = N.pres` and `genX = eXo = N.e` (and the same for `L`).
- `ExpWit83` has `ddX` and `ddL` (not a `DD` parameter of `Sample83G`) and one `lab` field. `ofExpands` takes `hSL` and `Adm`, and reads the clauses from `expandsDD`.
- `infra_83_bm_toA_general` passes `D.ddGenX` with `E.ddX`, and `D.ddGenL` with `E.ddL`. `infra_83_ba_match_general` passes `hSL` into `ofExpands`. No new hypothesis is left undischarged.
- Next leaf after the data stub: `infra_83_bm_elem_general` (aec.tex 3378 "The specified positions match those representing an actual tuple u_* ∈ Y"; 3382 "The host-order embedding identifies u with u_*"). Proposed split, one statement each, edges into `infra_83_bm_elem_general`: (1) an entry supported in `s` with `2|s| ≤ N` is a term over the bundle of `s` (`occTerm`, `vtxH`), and the same term in the sample is an occurrence of `Y` (`ExpWit83.vtx`, `B.tv`); (2) the `J_H + W_H` representation of the entry (`repLH`) is sent by `lexSumEmb83 φJ φW` to the representation of that occurrence (`ExpWit83.repL`, `BMChartMatch83`; aec.tex 3374 "the positions representing u in J_H + W_H"); (3) `G` carries `toLH y` to `toL` of that occurrence, from `hGdef` and `realize_map` along the chart embedding.

### Samples carry the fixed data from their construction (Dec 9) — REPAIR OF STUB DECOMPOSITION (not of the paper)
aec.tex 2103: "Fixed distinguished data are included in this request." aec.tex 3341-3343: "At arbitrarily high closed input levels choose a pair X = F(J) ≤ Y, Y ≃ F(Z), with Y all-dominated over X + b. ... L = F(J + W)."
- In `infra_83_samples_high_general`, `L = TT.N.pres (stripAppend J Wo)` and `eL = TT.N.e`. `M.X` is not the presentation: `hex` returns a permitted bijective arrow `e : TT.N.pres J → M.X` (`infra_82_exists_eligible`), and `eJ = equivOfBijective (e.onVertex) ∘ TT.N.e`. `Section8Arrows` makes that arrow preserve the data. `infra_83_sample_expansion_general` sets `SL.pres := N`, the same presentation (`SampleLang83G.mk ... N ...`).
- `SampleLangData83G.ExpandsBy` is the body of `Expands` after `∃ Sm`; `Expands` is `∃ μ ∈ R, ∃ Sm, ExpandsBy`.
- `SampleLang83G.expandsDD` is the fixed-data clause for the sample that witnesses an admissible structure. `infra_83_sample_dd_host_general` (sorry) supplies it. Deleted `infra_83_bm_sample_dd_general`: it quantified over an arbitrary `Sample83G`, and an automorphism of `X` moving a distinguished entry is a counterexample.

### Samples are presented by N (Dec 9) — REPAIR OF STUB DECOMPOSITION (not of the paper)
aec.tex 3341: "choose a pair X = F(J) ≤ Y, Y ≃ F(Z)". aec.tex 3343: "L = F(J + W)". aec.tex 2103: "Fixed distinguished data are included in this request."
- `Sample83G.PresBy N`: `eJ` is an arrow of `W` applied to `N.e` on `J`, and `eL` is an arrow of `W` applied to `N.e` on `J ⊕ₗ W`. No distinguished data.
- `infra_83_samples_high_general` proves `Sm.PresBy TT.N`: `e` is the permitted bijection `N.pres J → M.X`, and `eL` is `N.e` so the `L` arrow is the identity (`W.isStructIso_refl`). The hypothesis `hS` of `infra_83_sample_expansion_general` carries the same conjunct.
- `Adm` is now `(∃ Sm, ExpandsBy ∧ PresBy N) ∧ DDEval`. `expands` forgets `PresBy`. `expandsDD` takes `Section8Arrows W DD`. `ofExpands` and `ba_match` pass `harr`. `infra_83_sample_dd_host_general` takes that arrow hypothesis and a `PresBy` witness. Body still `sorry`.

### infra_83_sample_dd_host_general fill attempted (Dec 9)
The setup is the one in `infra_83_eval_ddgen_general`: `hSL.choose_spec` at `J` (and at `J ⊕ₗ W`) plus `Section8Arrows` giving `DD.Preserves e`. Labels match. The data goal reduces to an index identity `(σY.symm.trans σX) (σY j) = σX j`. After `Equiv.trans_apply` the two sides are `σX (σY.symm (σY (σY.symm i)))` and `σX (σY.symm i)`, and `Equiv.symm_apply_apply` does not make them definitionally equal, so `rfl` fails. Sorry restored.

### Handoff (Dec 9, after 0b6dac1d)
- `0b6dac1d`: `Sample83G.PresBy` (DD-free). Proved for the samples from `infra_83_samples_high_general` (`e` permitted on `J`, identity on `L = N.pres (J ⊕ₗ W)`). `Adm` carries `PresBy`. `expandsDD` and `infra_83_sample_dd_host_general` take `Section8Arrows`. Sorry count 43. Board check 0 problems.
- Fill of `infra_83_sample_dd_host_general` stopped on the index identity above. Sorry restored.
- Quotes: aec.tex 2103 "Fixed distinguished data are included in this request."; aec.tex 3341 "choose a pair X = F(J) ≤ Y, Y ≃ F(Z)"; aec.tex 3343 "L = F(J + W)".
- Next leaf: close that index step (or avoid `σ.trans` by stating the clause on `σY j`), then `infra_83_bm_elem_general`.

### infra_83_sample_dd_host_general still sorry (Dec 9)
`expandsDD` asks the clause for every `M` with `Adm M`. For the constructed language, `Adm` is `Expands ∧ DDEval`, and `Expands` is some `Sample83G`, not necessarily the one built in `infra_83_samples_high_general`. That construction does have the shape the fill needs: `L = TT.N.pres (stripAppend J Wo)`, `eL = TT.N.e`, and `eJ v = equivOfBijective (e.onVertex v) ∘ TT.N.e` where `e : TT.N.pres J → M.X` is permitted and bijective (`infra_82_exists_eligible`), so `Section8Arrows` gives `DD.Preserves e`. `hSL.choose_spec` is then the clause for `L`, and the `X` clause is that data pushed along `e`. An arbitrary proof of `Expands` does not carry `e`. Sorry left in place.

### Handoff (Dec 9, after 44b0e4f7)
- `44b0e4f7`: `ExpandsBy` factors `Expands`; `SampleLang83G.expandsDD` holds the fixed-data clauses; `infra_83_sample_dd_host_general` is the sorry that fills the field; `infra_83_bm_sample_dd_general` is deleted. Sorry count 43. Board check 0 problems. `infra_83_sample_expansion_general` is blocked on the new stub.
- Earlier fills still stand: `26d40e3b` proved `infra_83_bm_tr_dd_general` and closed `infra_83_bm_toA_general`; `35f978d7` proved `infra_83_eval_ddgen_general`.
- Quotes: aec.tex 2103 "Fixed distinguished data are included in this request."; aec.tex 3341 "choose a pair X = F(J) ≤ Y, Y ≃ F(Z)"; aec.tex 3343 "L = F(J + W)".
- Next leaf: extend the sample construction's returned data with the permitted arrow `e` (or the two `DDHostClause`s proved there) and consume that in `infra_83_sample_dd_host_general`. Then `infra_83_bm_elem_general` (aec.tex 3378 "The specified positions match those representing an actual tuple u_* ∈ Y"), proposed three-way split already recorded above.

### Dead-code cleanup (2026-12-09)
Baseline warm `lake build` after touching `AEC/Section8/DDFixed.lean`: **4.7 s** real (`/tmp/aec_build_before.txt`). Reachability: `scratch/reach.lean` + `scratch/reach_roots_gen.py` → `scratch/reach.out` (19 `FILE_DEAD` whole files; Section1–3 paper-definition false positives kept per CLEANUP-PROMPT).

- `AEC/Section8/infra_82_mark_type_auto.lean`: removed `infra_82_mark_type_auto` (general `SystemShape`; superseded by `infra_82_mark_type_auto_single` in `PairOrbitSingle.lean`). Unreachable from all board nodes and paper results (`scratch/reach.lean`).
- `AEC/Section7/infra_72_marginal_sequence.lean`: removed short marginal approximation-sequence API (superseded by `infra_72_marginal_sequence_long` used in `infra_72_tied_step_at_level`). Unreachable from all board nodes and paper results (`scratch/reach.lean`).
- `AEC/Section8/HullExtract83Section2.lean`: removed Section-2 color-tower reuse check (`infra_83_color_tower_section2`); board node and edges dropped. Unreachable from all board nodes and paper results (`scratch/reach.lean`).
- `AEC/Section8/Lemma83PairDemand.lean`: removed R4 saturation-demand layer (`infra_83_saturation_demand`); mark-aware version lives in `Lemma83PairDemandM.lean`. Board node dropped. Unreachable from all board nodes and paper results (`scratch/reach.lean`).
- `AEC/Section8/LabRepHull83.lean`: removed sample hull = chart theorems (`infra_83_sample_X_hull_eq_FJ`, `infra_83_sample_Y_hull_eq_FZ`); unused import dropped from `Lemma83SampleLike.lean`. Board nodes dropped. Unreachable from all board nodes and paper results (`scratch/reach.lean`).

**Import trim (`lake shake`, PART 3):** not applied yet. Dry-run on `AEC` wants explicit transitive imports (including many Mathlib tactic modules) on most files; applying only the 27 “remove-only” lines from `scratch/reach.out` broke `CutBalance` / `infra_61s_profile_card` (reverted). Next step: `lake shake --fix` with `--keep-implied --keep-public` in small module subtrees, or hand-trim imports per file with a full rebuild after each batch.

**Build time:** warm `lake build` after cleanup **~4.5 s** real (`/tmp/aec_build_after.txt`) vs baseline **~4.7 s** (`/tmp/aec_build_before.txt`). Five whole files removed from `AEC.lean`; four obsolete board nodes dropped (`done` 1643 → 1639). Remaining `FILE_DEAD` entries in `scratch/reach.out` are mostly Section1–3 paper definitions (kept) plus larger Section4–6 modules left for a later pass with paper-docstring verification.

- **Lemma83PieceMatch.lean pruned:** removed **55** declaration blocks unreachable from the bounded-list stage pipeline (`Lemma83Stages12` → `Lemma83ListStages`) after same-file dependency closure (`scratch/piecematch_downstream_live.lean`; global board reach would have kept almost the whole file). Dropped **53** obsolete done board nodes. **Kept:** `Template83Data`, `Template83`, `PieceSupport83`, `subM83`, `subSystem83`, `infra_83_piece_for_list`, `infra_83_piece_matches_bounded_along`, `infra_83_one_match_of_piece`, `infra_83_toA_arrow`, `infra_83_sample_toA`, `infra_83_sgt_of_piece_cospan`, `infra_83_gY_strong_of_FZ`, `infra_83_eligible_list_data`, `infra_83_pair_template_clauses_small`, `ListPieceTail83`, `ListPieceData83`, `infra_83_full_single_of_template_list_piece_data`, plus internal helpers (list/template assembly, dominated-at chain for `embed_of_lists`, arrow-of-cover lemmas). `infra_83_toA_arrow` kept for the `infra_83_bm_toA_general` handoff. Build time `lake build AEC.Section8.Lemma83PieceMatch` after `touch`: **~4.8 s** → **~5.4 s** warm (4034 → 1795 lines).

### infra_83_sample_dd_host_general proved (Dec 9)
English (aec.tex 3341): "choose a pair X = F(J) ≤ Y, Y ≃ F(Z)". English (aec.tex 3343): "L = F(J + W)". English (aec.tex 2103): "Fixed distinguished data are included in this request." `PresBy` gives the permitted arrows; `hSL.choose_spec` and `DD.Preserves` give the two clauses. The index step is `Equiv.apply_symm_apply` on the inner round-trip (`σY (σY.symm i) = i`), closed by `simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply]`. Axioms `propext`, `Classical.choice`, `Quot.sound`.
`infra_83_sample_expansion_general` is sorry-free: axioms `propext`, `Classical.choice`, `Quot.sound`. With it, `infra_83_samples_language_general`, `infra_83_eval_template_general`, `infra_83_evaluate_on_H_general`, `infra_83_eval_dd_general`, and `infra_83_eval_dd_incl_general` are done. Sorry count 42.

### infra_83_bm_elem_general pre-split (Dec 9)
aec.tex 3378: "The specified positions match those representing an actual tuple u_* ∈ Y." aec.tex 3374: "the positions representing u in J_H + W_H." aec.tex 3382: "The host-order embedding identifies u with u_*."
- `infra_83_bm_elem_term_general` (sorry): an entry supported in `s` with `2|s| ≤ N` is a term over the bundle of `s` (`occTerm`, `tH`), and the same term in the sample is an occurrence of `Y` (`ExpWit83.vtx`, `B.tv`).
- `infra_83_bm_elem_rep_general` (sorry): the `J_H + W_H` representation of the entry (`repLH`) is sent by `lexSumEmb83 φJ φW` to the representation of that occurrence (`ExpWit83.repL`, `BMChartMatch83`).
- `infra_83_bm_elem_arrow_general` (sorry): `G` carries `toLH y` to `toL` of that occurrence (`hGdef`, `realize_map`).
- `infra_83_bm_elem_general` is proved from the three. Its statement is unchanged. Edges: each stub → `infra_83_bm_elem_general`.

### infra_83_bm_elem_arrow_general proved (Dec 9)
English (aec.tex 3382): "The host-order embedding identifies u with u_*." `hGdef` reads `G` as substitution along `lexSumEmb83 φJ φW`. `realize_map` commutes that substitution with realization, and the two equations from `infra_83_bm_elem_rep_general` identify `toLH y` with `genL (realize u)` and `toL ys` with `eL (realize (image u))`. The round-trips are `Equiv.apply_symm_apply`. Axioms `propext`, `Classical.choice`, `Quot.sound`.

### infra_83_bm_elem_term_general pre-split (Dec 9)
aec.tex 3378: "The specified positions match those representing an actual tuple u_* ∈ Y." aec.tex 3377: "Take an actual sample homogeneous at these arities, with a horizontal index set containing an order copy of H."
- `infra_83_bm_elem_term_exists_general` (sorry): from `InSupp83` and `2|s| ≤ N`, the entry is a term over the bundle of `s` (`occTerm`, read by `tH`).
- `infra_83_bm_elem_term_transfer_general` (sorry): one fact for both the vertex sort and equality of terms. Any formula over the bundle of `s` holds in the evaluation iff it holds in the sample (`BMSample83.transfer`). `vtxH` plus `ExpWit83.vtx` is the vertex formula; `t = t'` is the equality formula.
- `infra_83_bm_elem_term_general` is proved from the two. Its statement is unchanged. Edges: each stub → `infra_83_bm_elem_term_general`.

### infra_83_bm_elem_term_transfer_general proved (Dec 9)
English (aec.tex 3377-3378): "Take an actual sample homogeneous at these arities... The specified positions match those representing an actual tuple u_* ∈ Y." `2|s| ≤ N` gives `|s| ≤ N`, and `BMSample83.transfer` is the equivalence for every formula over the bundle. Axioms `propext`, `Classical.choice`, `Quot.sound`.

### infra_83_bm_elem_rep_general pre-split (Dec 9)
aec.tex 3374: "the positions representing u in J_H + W_H." aec.tex 3378: "The specified positions match those representing an actual tuple u_* ∈ Y." aec.tex 3382: "The host-order embedding identifies u with u_*."
- `infra_83_bm_elem_rep_host_general` (sorry): `repLH` for the entry. The tag, the coordinates, and `realize u = genL⁻¹ (toLH y)`.
- `infra_83_bm_elem_rep_image_general` (sorry): that term, sent by `lexSumEmb83 φJ φW`, realizes to `eL⁻¹ (toL ys)`. The hypotheses are the `repLH` data, `BMChartMatch83`, and `ht`/`hys`.
- `infra_83_bm_elem_rep_general` is proved from the two. Its statement is unchanged. Edges: each stub → `infra_83_bm_elem_rep_general`. The image conjunct is the long half, so the fill is the split rather than one proof.

### infra_83_bm_elem_rep_host_general proved (Dec 9)
English (aec.tex 3374): "the positions representing u in J_H + W_H." This is the field `Template83G.repLH`. Axioms `propext`, `Classical.choice`, `Quot.sound`.

### infra_83_bm_elem_rep_image_general pre-split (Dec 9)
aec.tex 3374: "the positions representing u in J_H + W_H." aec.tex 3378: "The specified positions match those representing an actual tuple u_* ∈ Y." aec.tex 3382: "The host-order embedding identifies u with u_*."
- `infra_83_bm_elem_rep_label_general` (sorry): the representation tag of the entry transfers along `t` to `E.occ ⟨y.1, ys⟩`, so `u.label = t'.label` by the uniqueness clause of `ExpWit83.repL`.
- `infra_83_bm_elem_rep_coord_general` (sorry): stated after `u.label = t'.label`, with `Fin.cast` along `hlab.symm`, so `SupportTerm.ext_of_label_eq` applies. Each coordinate, as `coord 2 k` applied to `t`, is a chart position; `BMChartMatch83` and `cL_inj` send it to `lexSumEmb83 φJ φW`.
- `infra_83_bm_elem_rep_image_general` is proved from the two: the pushed term equals `t'`, and `t'.realize` is `eL⁻¹ (toL ys)`. Statement unchanged. Edges into `infra_83_bm_elem_rep_image_general`.

### infra_83_bm_elem_rep_label_general proved (Dec 9)
English (aec.tex 3374, 3378): the representation tag of `occH y` is `u.label`. `ht` reads that as the term `t`, `infra_83_bm_elem_term_transfer_general` carries the tag formula to `B.tv s t`, and `hys` turns that into `E.occ ⟨y.1, ys⟩`. Uniqueness in `ExpWit83.repL` gives `u.label = t'.label`. Axioms `propext`, `Classical.choice`, `Quot.sound`.

### infra_83_bm_elem_rep_coord_general proved (Dec 9)
English (aec.tex 3374, 3378, 3382): each coordinate is `coord 2 k` applied to `t`. In the evaluation that is the chart position `u.pos k` (`hco`). `BMChartMatch83` sends an `inl` position through `cJ` and `cL_inl`, and an `inr` position directly, to `B.tv` of that coordinate term. Realization of `coord` and `hys` turn `B.tv` into `E.cL (t'.pos k)`, and `E.cL_inj` gives the position. Stated with `Fin.cast` along `hlab.symm`. Axioms `propext`, `Classical.choice`, `Quot.sound`. With the label lemma, `infra_83_bm_elem_rep_image_general`, `infra_83_bm_elem_rep_general`, and `infra_83_bm_elem_general` are sorry-free (axioms `propext`, `Classical.choice`, `Quot.sound`).

### infra_83_bm_img_general pre-split (Dec 9)
aec.tex 3383: "The images of u_* under the λ selected actual retractions belong to the embedded X_H, because their representing positions were included in the partial matching." aec.tex 3376: "The positions representing r_i(u) in J_H ... require only the additional index i."
No existing lemma turns `InSupp83` on `Sum.inl` into `InSupp83` on `Sum.inr` along `incl` (grep of `InSupp83` in `AEC/Section8`).
- `infra_83_insupp_incl_general` (sorry): support of `x` on the `X_H` presentation gives support of `(incl).onVertex x` on the `Y_H` presentation, same finite suborder.
- `infra_83_bm_img_sample_general` (sorry): the `Y_H` occurrence of `r_i(y)` is `retFn` at index `i` applied to a term for `y`, and in the sample that term is `r_(jdx i)(y_*)`.
- `infra_83_bm_img_general` is proved from the two, `retSupp`, `infra_83_bm_elem_general`, `hcomm`, and injectivity of `toL.onVertex` and `M.incl.onVertex` (`Language.Embedding`). Statement unchanged. No third stub. Edges into `infra_83_bm_img_general`.

### infra_83_insupp_incl_general proved (Dec 9)
English (aec.tex 3376, 3383): the inclusion `X_H → Y_H` is the specified edge of the presentation (`hpres`), and `onOrder` commutes with that edge. A supported element of `F(J)` therefore stays supported, on the same finite suborder, after the inclusion into `F(Z)`. The round-trip is `Language.Equiv.apply_symm_apply`. Axioms `propext`, `Classical.choice`, `Quot.sound`.

### infra_83_bm_img_sample_general proved (Dec 9)
English (aec.tex 3376, 3383): `hretEval` says the `Y_H` occurrence of `r_i(y)` is `retFn` at the inserted index `i` applied to a term for `y`. Relabeling that term from `s` to `insert i s` does not change its value. In the sample, the new variable is `E.ix (jdx i)` by `hjdx`, the lifted term is `E.occ ⟨y.1, ys⟩` by `hys`, and `ExpWit83.retEval` is the actual retraction. Axioms `propext`, `Classical.choice`, `Quot.sound`. `infra_83_bm_img_general` is sorry-free (same three axioms). `infra_83_ba_match_general` was blocked only on this image lemma, so it is done.

### Handoff (Dec 9, after 01ee1b72)
- `76c4aa12`: pre-split `infra_83_bm_img_general`. No existing `InSupp83` lemma carries support along `incl`, so `infra_83_insupp_incl_general` is that fact and `infra_83_bm_img_sample_general` is the `retFn` / `retEval` identity. The parent is proved from them, `retSupp`, `infra_83_bm_elem_general`, `hcomm`, and `Language.Embedding` injectivity of `toL` and `M.incl`. Statement unchanged. No third stub.
- `3e331a4e`: inclusion-support proved from `hpres` and `onOrder.comm`. Round-trip `Language.Equiv.apply_symm_apply`. Axioms the standard three.
- `01ee1b72`: sample retraction proved. Axioms the standard three. `infra_83_bm_img_general` and `infra_83_ba_match_general` are sorry-free and done.
- Sorry count 40. Done 1604. Board check 0 problems.
- Quotes: aec.tex 3383 "The images of u_* under the λ selected actual retractions belong to the embedded X_H, because their representing positions were included in the partial matching"; aec.tex 3376 "The positions representing r_i(u) in J_H ... require only the additional index i."
- Next leaf: `infra_83_ba_mark_general` (now column 1; aec.tex 3379 "The mixed stationary prescription first shows that the mark in Y_H realizes p_{X_H}"). It produces `realEq : bIdx ≃ assign.idx` and `SameGaloisType` of the mark tuple with `P.assign`.

### Handoff (Dec 9, after 642ab767)
- `c0069dba`: pre-split `infra_83_bm_elem_rep_image_general` into `infra_83_bm_elem_rep_label_general` and `infra_83_bm_elem_rep_coord_general`. The coordinate equality is stated after `u.label = t'.label`, with `Fin.cast` along `hlab.symm`, so `SupportTerm.ext_of_label_eq` applies. Statement of the image lemma unchanged. Edges into it.
- `b0ba3679`: label proved. The tag of `occH y` transfers along `t` by `infra_83_bm_elem_term_transfer_general`; `hys` and the uniqueness clause of `ExpWit83.repL` give `u.label = t'.label`. Axioms the standard three.
- `642ab767`: coordinates proved. `coord 2 k` applied to `t` is the chart position; `BMChartMatch83` (`cL_inl` on the left summand) and `E.cL_inj` send it along `lexSumEmb83 φJ φW`. Axioms the standard three. `infra_83_bm_elem_rep_image_general`, `infra_83_bm_elem_rep_general`, and `infra_83_bm_elem_general` are sorry-free and done.
- Sorry count 41. Done 1600. Board check 0 problems.
- Quotes: aec.tex 3374 "the positions representing u in J_H + W_H"; aec.tex 3378 "The specified positions match those representing an actual tuple u_* ∈ Y"; aec.tex 3382 "The host-order embedding identifies u with u_*."
- Next leaf: `infra_83_bm_img_general` (column 1; aec.tex 3383 "The images of u_* under the λ selected actual retractions belong to the embedded X_H, because their representing positions were included in the partial matching"). Plan: (1) `retSupp` puts `r_i(y)` in `insert i s`, and `2(|s|+1) ≤ N` bounds that support; (2) `hretEval` and `ExpWit83.retEval`, with `hjdx`, say the sample retraction of `ys` is the transferred `retFn` term; (3) `infra_83_bm_elem_general` on that entry plus `hcomm` puts the retraction in the image of `toA`. `infra_83_ba_mark_general` is column 2.

### Handoff (Dec 9, after a1abdb6a)
- `bcbdfd4c`: pre-split `infra_83_bm_elem_term_general` into `infra_83_bm_elem_term_exists_general` and one transfer lemma `infra_83_bm_elem_term_transfer_general` (the vertex sort and equality of terms are the same fact: any formula over the bundle of `s` transfers). Statement unchanged. Edges into `infra_83_bm_elem_term_general`.
- `bc70eb64`: transfer proved from `BMSample83.transfer` (`2|s| ≤ N` gives `|s| ≤ N`). Axioms the standard three.
- `abcce4ad`: existence proved from `Template83G.occTerm` (`tH` is that term in the evaluation). Axioms the standard three. `infra_83_bm_elem_term_general` is sorry-free and done.
- `84aef27f`: pre-split `infra_83_bm_elem_rep_general`. The second conjunct is the long half. `infra_83_bm_elem_rep_host_general` is `repLH`; `infra_83_bm_elem_rep_image_general` pushes that term along `lexSumEmb83 φJ φW`. Statement unchanged. Edges into `infra_83_bm_elem_rep_general`.
- `a1abdb6a`: host conjunct proved by `exact D.repLH`. Axioms the standard three.
- Sorry count 42. Done 1595. Board check 0 problems. `infra_83_bm_elem_rep_general` and `infra_83_bm_elem_general` stay provisional on `infra_83_bm_elem_rep_image_general`.
- Quotes: aec.tex 3374 "the positions representing u in J_H + W_H"; aec.tex 3378 "The specified positions match those representing an actual tuple u_* ∈ Y"; aec.tex 3382 "The host-order embedding identifies u with u_*."
- Next leaf: `infra_83_bm_elem_rep_image_general`. Plan: transfer `repTag` and `coord` along `ht`/`hys` by `infra_83_bm_elem_term_transfer_general`; the coordinates are chart positions, sent by `BMChartMatch83`; `ExpWit83.repL` has a unique label and those coordinates, so the image term is that representation and `realize` matches `eL⁻¹ (toL ys)`.

### infra_83_bm_elem_term_exists_general proved (Dec 9)
English (aec.tex 3378): "The specified positions match those representing an actual tuple u_* ∈ Y." `Template83G.occTerm` supplies the term over the bundle of `s`, and `EvalCol83G.tH` is that term read in the evaluation. Axioms `propext`, `Classical.choice`, `Quot.sound`. `infra_83_bm_elem_term_general` is then sorry-free.

### Handoff (Dec 9, after 9656484a)
- `1e38f95a`: `infra_83_sample_dd_host_general` proved. The index step is `Equiv.apply_symm_apply` (with `Equiv.symm_apply_apply` on the transported index), closed by `simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply]`. Axioms `propext`, `Classical.choice`, `Quot.sound`. `infra_83_sample_expansion_general` is sorry-free, same three axioms. `infra_83_samples_language_general`, `infra_83_eval_template_general`, `infra_83_evaluate_on_H_general`, `infra_83_eval_dd_general`, and `infra_83_eval_dd_incl_general` are done.
- `a1964b1d`: pre-split of `infra_83_bm_elem_general`. The statement is unchanged. Three sorry stubs, edges into `infra_83_bm_elem_general`: `infra_83_bm_elem_term_general` (aec.tex 3378 "The specified positions match those representing an actual tuple u_* ∈ Y"), `infra_83_bm_elem_rep_general` (aec.tex 3374 "the positions representing u in J_H + W_H"), `infra_83_bm_elem_arrow_general` (aec.tex 3382 "The host-order embedding identifies u with u_*"). No REPAIR OF STUB DECOMPOSITION: the parent statement did not change.
- `9656484a`: `infra_83_bm_elem_arrow_general` proved from `hGdef` and `realize_map`, using the representation equations. Axioms the standard three.
- Sorry count 43. Board check 0 problems. Done 1591. `infra_83_bm_elem_general` is provisional on the two remaining stubs.
- Quotes: aec.tex 2103 "Fixed distinguished data are included in this request."; aec.tex 3341 "choose a pair X = F(J) ≤ Y, Y ≃ F(Z)"; aec.tex 3343 "L = F(J + W)".
- Next leaf: `infra_83_bm_elem_term_general` (occTerm, vtxH, transfer of the term through `B.tv` and `ExpWit83.vtx`). Then `infra_83_bm_elem_rep_general` (repLH, ExpWit83.repL, BMChartMatch83).

### ba_mark route (Dec 9)
aec.tex 3379: "The host-order embedding identifies u with u_* and embeds X_H into X. The mixed stationary prescription first shows that the mark in Y_H realizes p_{X_H}." aec.tex 3303 (Definition 8.1): "for every arrow X → X', including an arrow between eligible levels, p_{X'} is the free extension of p_X, after identifying the base by that arrow."

(1) `SameGaloisType t1 t2 e1 e2` (`AEC/Section6/TupleOver.lean`) is an amalgam over the common base. It asks for an eligible object `top` and two permitted arrows `f1`, `f2` from the two hosts into `top` such that `f1 ∘ incl1 = f2 ∘ incl2` on every vertex, and such that `f1` and `f2` carry corresponding tuple entries to the same occurrence of `top` (indices matched by `e1`, `e2`). For `infra_83_ba_mark_general` the two tuples are `asTuple (D.incl) (D.b)`, the mark of `Y_H` over `X_H`, and `P.assign (D.X I hI)`, the prescribed type `p_{X_H}`.

(2) The sample half is `MarkedPair.realizes` (`AEC/Section8/MarkedPair.lean`): a marked pair stores `SameGaloisType (asTuple incl b) (P.assign X) realEq refl`. `Sample83G.M` is such a pair. Grep of `assign` in `infra_83_samples*.lean` and `BAMatch83.lean` finds nothing; the fact is on the pair, not on the expansion. `StationaryPrescription.TiedAlongGeneral` (`AEC/Section8/TiedAlongGeneral.lean`) then says that for a permitted arrow `f`, `SameGaloisType (P.assign X) ((P.assign Y).restrict f) (arity X ≃ arity Y) refl`. Applied to `toA : X_H → sample X` from `infra_83_bm_toA_general`, that is "u_* realizes p_{X_H} over toA(X_H)", once the sample's `realizes` is restricted along `toA` (`TupleOver.restrict` in `AEC/Section6/FreeExtension.lean`; symmetry and `SameGaloisType.trans_via` exist).

(3) Nothing supplies `tp(b / X_H) = tp(u_* / toA(X_H))`.
- `D.VertexLS` and aec.tex 3373 "Each witness model is an isomorphic copy of its sample model" are the finite vertex LS models used to prove `X_H → Y_H → L_H` componentwise strong. They are not an arrow of a model containing all of `X_H` and the mark.
- `markSupp` and `hmarkC`: the mark is a closed constant (`markC`), so it lies in the value on every nonempty finite suborder. That places the entries; it does not identify their type over the whole of `X_H` with a sample mark.
- `hmark`: an order embedding of `H` carries the mark to the mark. Naturality between index orders, not a comparison with the sample along `toA`.
- `infra_82_mixed_preserve_lift_mark` is tied freeness of a mark along a `MarkedArrow` between two `MarkedPair`s. `(X_H, Y_H, b)` becomes a `MarkedPair` only in `Template83G.val`, which chooses `realEq` from `BoundedArity`, whose first conjunct is this theorem.
- Grep of `SameGaloisType` with `mark` or `asTuple` in `AEC/Section8` finds no lemma identifying `asTuple D.incl D.b` with a sample tuple. The homogeneous data kept on `Hull83.ColorSample` are colors of finite tuples, not `MarkedPair.realizes`.

### ba_mark route, retracted gap (Dec 9) — INTERPRETATION
The gap note above is retracted. 3379 "The host-order embedding identifies u with u_*" is read as the permitted arrow `G : L_H → Sm.L` from `infra_83_bm_toA_general` (3378 "Extend the partial matches to embeddings of the entire orders J_H, W_H into the respective sample orders"). Not a repair of the English proof.
- `infra_galois_transport_permitted` (sorry, Section 7): a permitted arrow of the host preserves the Galois type over the base. No such lemma existed (`infra_82_mark_ext_general` is only for a `MarkedArrow`).
- `infra_83_ba_mark_locate_general` (sorry): `G` sends each `markC` entry of `Y_H` to `toL` of the sample mark.
- `infra_83_ba_mark_transport_general` (sorry): along `toLH`, `G`, and `toL`, with `hcomm` and the location, `tp(b / X_H) = tp(u_* / toA(X_H))`.
- `infra_83_ba_mark_sample_general` (sorry): `MarkedPair.realizes` of the sample, reindexed by `σ` and restricted along `toA`.
- `infra_83_ba_mark_join_general` (sorry): the composite. `SameGaloisType.trans_via` is one-vertex; `infra_79s_trans_at` needs amalgamation at the sample level, which the hypotheses do not give.
- `realEq` is the one-liner `hmarkC.e.trans (P.arity X_H).symm`, passed into the join.
- REPAIR OF STUB DECOMPOSITION: `hSL : DDFixedAt` is added to `infra_83_ba_mark_general`, the hypothesis `infra_83_bm_toA_general` already takes (aec.tex 2103 "Fixed distinguished data are included in this request"). The caller `infra_83_bounded_arity_isolation_general` already has it.
- Edges: the four Section 8 stubs → `infra_83_ba_mark_general`; `infra_galois_transport_permitted` → `infra_83_ba_mark_transport_general`.

### infra_83_ba_mark_sample_general proved (Dec 9)
`MarkedPair.realizes` is reindexed by `σ` and restricted along `toA` (`infra_82_sameGalois_restrict_general`). The index `σ ((σ.trans realEq).symm (realEq k)) = k` is `Equiv.symm_trans_apply`, `Equiv.apply_symm_apply`, and `Equiv.symm_apply_apply`, applied by `congrArg` to the whole occurrence, not by `rw` under the vertex projection. Axioms `propext`, `Classical.choice`, `Quot.sound`.

### infra_83_ba_mark_transport_general proved (Dec 9)
The amalgam is `toLH` then `G` into `L`, against `toL`. `hcomm` makes the two base inclusions agree and `hloc` makes the mark entries agree. That is the composite of `infra_galois_transport_permitted` along those three arrows: the intermediate arrows are identities on a common top, so the witnesses paste without `infra_79s_trans_at`. Axioms `propext`, `Classical.choice`, `Quot.sound`.

### infra_83_ba_mark_locate_general proved (Dec 9)
English (aec.tex 3379, 3378). On a singleton, `2|s| = 2 ≤ N`. `markSupp` is the support, `infra_83_bm_elem_general` matches the entry through `G`, and `infra_83_bm_mark_general` says that match is the sample mark. Axioms `propext`, `Classical.choice`, `Quot.sound`.

### infra_galois_transport_permitted proved (Dec 9)
A permitted arrow `f` of the host is one leg of the amalgam and the identity on the target is the other, so the tuple and its image have the same Galois type over the base. The identity on elements is `Language.Embedding.refl_apply`. Axioms `propext`, `Classical.choice`, `Quot.sound`.

### infra_83_ba_mark_sample_general fill attempted (Dec 9)
`MarkedPair.realizes` is the right amalgam. Reindexing the mark by `σ` and then `restrict` along `toA` is `infra_82_sameGalois_restrict_general`. The index step `σ ((σ.trans realEq).symm i) = realEq.symm i` is `Equiv.symm_trans_apply` then `Equiv.apply_symm_apply`, and it is not definitional, so `rw` does not see that subterm inside the occurrence equality even though it prints as the pattern. Sorry restored.

### Handoff (Dec 9, after c4261108)
- `282bbd90`: pre-split `infra_83_ba_mark_general`. INTERPRETATION: 3379 "identifies u with u_*" is `G : L_H → L` (3378). Stubs: `infra_galois_transport_permitted`, `infra_83_ba_mark_locate_general`, `infra_83_ba_mark_transport_general`, `infra_83_ba_mark_sample_general`, `infra_83_ba_mark_join_general`. `realEq` is the one-liner `hmarkC.e.trans (P.arity X_H).symm`. REPAIR OF STUB DECOMPOSITION: `hSL` added (aec.tex 2103), already present at the caller.
- `c4261108`: `infra_galois_transport_permitted` proved. Axioms the standard three.
- Sample fill stopped as above. Sorry restored.
- Sorry count 43. Done 1605. Board check 0 problems.
- Next leaf: `infra_83_ba_mark_locate_general` (column 1; aec.tex 3379 "The host-order embedding identifies u with u_*", 3378 "Extend the partial matches to embeddings of the entire orders J_H, W_H"). `infra_83_bm_mark_general` already matches a `markC` entry to the sample mark once `infra_83_bm_elem_general` supplies the term condition on a singleton (`markSupp`, `2 ≤ N`).

### infra_83_ba_mark_join_general stopped (Dec 9)
Sorry left in place. Two separate gaps.

The three identifications are `htr` (the mark in `Y_H` with the reindexed sample mark, both index maps `Equiv.refl`), `hsam` (that sample mark with `(P.assign M.X).restrict toA`, index `σ.trans M.realEq` against `Equiv.refl`), and `htie.symm` (that restricted assignment with `P.assign X_H`, index `Equiv.refl` against `(P.arity X_H).trans (P.arity M).symm`). The hosts of the mark in `Y_H` and of `P.assign X_H` are at level `#I`. The hosts of the sample mark and of `P.assign M.X` are at `E.Sm.M.μ`. `WorkingScheme.vertex_card` and injectivity of `toA` give `#I ≤ E.Sm.M.μ`, so `infra_79s_trans_at` would compose each step at the sample level given `General.AmalgamationAt W E.Sm.M.hμ`. The join statement has no amalgamation hypothesis. Membership `E.μ ∈ R` for an arbitrary eligible subclass does not supply one: `infra_79s_amalgam_subclass` returns a subclass of `R`. `SameGaloisType.trans_via`, `infra_78_trans_via_mixed`, `infra_612_galois_trans_mid_any`, and `infra_712_trans_level` are stated for a one-vertex scheme. `General.isolation_trans` and `GaloisTransAt83` ask for all three hosts at one level.

The index is a second gap. `infra_82_sgt_uncommon_general` would send a composite to `(σ.trans M.realEq).trans (((P.arity X_H).trans (P.arity M).symm).symm)`. That composite equals `e.trans (P.arity X_H).symm` when `σ = e.trans (M.realEq.trans (P.arity M)).symm`, which is the `σ` built inside `infra_83_bm_mark_general` from `hmarkC`. `infra_83_ba_mark_locate_general` returns `∃ σ` and the occurrence equality, and the join's `e` is a separate argument. `SameGaloisType.symm` and the `Equiv` round-trip lemmas do not identify an arbitrary `e : bIdx ≃ Fin P.n` with that composite.

`infra_83_ba_mark_general` and `infra_83_bounded_arity_isolation_general` still carry `sorryAx` from this sorry. `infra_83_ba_match_general` and `infra_83_isolation_matched_general` are `propext`, `Classical.choice`, `Quot.sound`.

### Handoff (Dec 9, after 60f8521c)
- `bb0f3b64`: `infra_83_ba_mark_locate_general` proved. A singleton support, `2 ≤ N`, `infra_83_bm_mark_general`. Axioms the standard three.
- `2721e197`: `infra_83_ba_mark_transport_general` proved. One amalgam, `toLH` then `G` against `toL`. Axioms the standard three.
- `60f8521c`: `infra_83_ba_mark_sample_general` proved. Whole-occurrence `congrArg` for the reindex. Axioms the standard three.
- `infra_83_ba_mark_join_general` stopped as above. Sorry left in place.
- Sorry count 40. Done 1608.
- Next leaf: `infra_83_ba_mark_join_general` (column 1). aec.tex 3379: "The host-order embedding identifies u with u_* and embeds X_H into X. The mixed stationary prescription first shows that the mark in Y_H realizes p_{X_H}." The missing step is Galois transitivity at the sample level (`General.AmalgamationAt W E.Sm.M.hμ`) together with exporting `σ = e.trans (M.realEq.trans (P.arity M)).symm` from `infra_83_bm_mark_general`.

### infra_83_ba_mark_join_general proved (Dec 9)
REPAIR OF STUB DECOMPOSITION (not of the paper). aec.tex 2643: "At sufficiently closed levels, C has amalgamation." aec.tex 3339: "on a further class of sufficiently closed eligible levels." `infra_83_values_general` replaces its input class by the subclass from `infra_79s_amalgam_subclass` and passes `hamR` through `infra_83_bounded_arity_isolation_general` and `infra_83_ba_mark_general`. Lemma 8.3's statement does not take `R`, and nothing in Section 9+ calls these theorems. The join's conclusion is `∃ realEq`, built as `σ.trans ((M.realEq.trans (P.arity M)).trans (P.arity X_H).symm)`. `infra_79s_trans_at` composes the three identifications at `E.Sm.M.μ`, using `#I ≤ E.Sm.M.μ` from `vertex_card` and injectivity of `toA`. The index equality is `Equiv.symm_trans`, `Equiv.symm_symm`, and `Equiv.trans_assoc`. With no vertices the value clause is vacuous and the witness is the empty-diagram isomorphism of Definition 5.2. Axioms `propext`, `Classical.choice`, `Quot.sound`. The same three axioms for `infra_83_ba_mark_general`, `infra_83_bounded_arity_isolation_general`, and `lemma_8_3`.

### Handoff (Dec 9, after 2a617b7d)
- `abb8d74b`: amalgamation at sample levels; the join index is `∃ realEq` from the located `σ`. Callers updated. Sorry left in the join.
- `2a617b7d`: `infra_83_ba_mark_join_general` proved. Axioms the standard three. `lemma_8_3` and the bounded-arity chain are done.
- Sorry count 39. Done 1617.
- Next leaf: `infra_10_7_st_chain` (column 1). aec.tex 4082: "Take a strong section N ≤_K B of size λ₀ containing M₀, Z, and all the copies. Their finite sublists have product type over M₀. The independent-list and finite-domination conclusions of Theorem 7.13 give a continuous witness chain (A_i: i ≤ θ) inside N, starting at M₀, in which x_i is free over A_i from M₀ and is included in A_{i+1}."

### Lemma 8.4 route (Dec 9)

aec.tex 3399–3419:

Lemma 8.4 (Testing beside an isolated small upper object). Let ν < µ be sufficiently closed levels where Lemma 8.3 holds. Suppose A ≤ U, A ≤ C, C ≤ T, T' are underlying arrows, A, U are at level ν, and C, T, T' are at level µ. Suppose (A, U, b) is a small marked pair inside T, its specified image (A, U', b') is inside T', and the map U ≅ U' fixes A. Suppose further that b/C and b'/C are the prescribed free extensions and corresponding bounded tuples of U, U', jointly with the marks, have equal types over C. For each σ < ν there is a bound k(σ) < ν, uniform in these objects, with the following property. If v ∈ T and v' ∈ T' have length at most σ, their comparisons on joint tests from U and C of total size at most k(σ) determine their comparisons on all such tests of total size < ν. Tests in U' are read by the specified map.

Proof. Present (A, U, b) as F^b(H) on a well-order of size ν. Given a questioned bounded tuple from C, include it over A in a level-ν subobject V ≤ C. Append a universal strip to H, retaining size ν, to obtain H'. The base presentation of the pair template is a natural term presentation into the already working scheme C. The presentation-invariant universal-strip result embeds V over A into A_{H'}. Corollary 6.7 then embeds A_{H'} into C over this copy of V. The joint bounded diagrams of U and A_{H'} inside T are the diagrams of the natural layout U_H ∪ A_{H'} inside U_{H'}. (8) Indeed, each bounded tuple of U, together with b, is isolated over A, whereas the marginal of b over A_{H'} is the prescribed free extension. Lemma 7.2 determines its joint type. The argument applies both to (8) and to the specified image inside T'. It includes equalities between the two parts of the layout; an additional actual overlap is not ignored. For a bounded candidate tuple in either ambient, each bounded test over the layout has a local realization in U_{H'}, by mixed diagram saturation in C. Apply Lemma 6.4 to lift its comparisons to a placed comparison over (8). The layout has two well-ordered horizontal segments with designated term parts. Proposition 6.3 gives a bound depending on the candidate arity and the fixed template, not on H, H' or V. If the two candidates disagree on the questioned test, their placed comparisons disagree and yield a witness within that bound. Its second-part parameters lie in A_{H'}, already embedded into C; its first-part parameters lie in the original U. This is the required small witness. Close ν under the testing and placement costs for this fixed layout. All padded-order repetitions here concern the horizontal top presentation as a functor into C. Its extension to padded orders uses chain closure of C, not of C^b.

`Lemma84Conclusion` (`ResultsSupport.lean`) is this statement. The tail `T` is the class of sufficiently closed levels, `k ν σ` is `k(σ)` at level `ν` (uniform: it does not depend on `M`, `C`, `T`), `#α ≤ σ` is the length of `v, v'`, and `#ιU + #ιC` is the total size of a joint test from `U` and `C`. The marked arrow `iso`, bijective on both components, with `iso.onX` then `aC' = aC`, is "U ≅ U' fixes A". The commuting squares are "the small pair inside T" and "its image inside T'". `SameGaloisType` with `P.assign C` is "b/C is the prescribed type"; the free-extension clause of that type is the prescription's tied reading (aec.tex 3303). interpretation, not a restatement: the statement is not stronger or weaker than the text, so it is not rewritten. The amalgamation subclass is built when the proof chooses `T`, as in `infra_83_values_general`, from `infra_79s_amalgam_subclass` (aec.tex 2643). REPAIR OF STUB DECOMPOSITION (not of the paper): `lemma_8_4` gains Lemma 8.3's standing hypotheses (`[CategoricalUnbounded K]`, `hfix`, `hTA`, `hord`, `hElig`; aec.tex 3301, 3303), because the proof presents the pair by Lemma 8.3 (aec.tex 3407). No Section 9+ caller.

Tools. Present the pair: `lemma_8_3` / `infra_83_remaining` (`Lemma83Conclusion`, clause that every marked pair at a tail level is a value of `F^b`). Level-ν subobject: `HasMixedDownward.downward` (Definition 5.2(2)). Strip `H'`: `stripAppend`, `stripAppend_card`, `stripInl` (`infra_67s_strip_embed.lean`). Embed `V` into `A_{H'}`: `infra_67s_strip_embed` (aec.tex 2761, Proposition 6.15, the presentation-invariant strip). Corollary 6.7: `infra_67s_realize_larger` (aec.tex 2664). Bound `k(σ)`: `testingClosed` on `Infra72TestingTail.g`, from Proposition 6.3 via `general_lemma_6_5_testing` (aec.tex 2606, 3415, 3417). Joint type of the layout: `general_lemma_7_2` (aec.tex 2816). Local realization: `IsSaturated.saturated` (Definition 5.2(3)). Placed comparison: `general_lemma_6_4` and `general_proposition_6_3` (aec.tex 2630, 2606). The any-scheme determination that disagreement of `v, v'` produces a witness inside that bound, read back in `U` and in `C`, is not yet a theorem. The single-model form is `infra_84_thin_witness`. Lemma 8.2 is not used in this proof (it is cited by Theorem 8.6).

### Handoff (Dec 9, after d4fe624b)
- `09f7dd3d`: pre-split of `infra_84_core`. `Lemma84Conclusion` is not restated. `lemma_8_4` takes Lemma 8.3's standing hypotheses (REPAIR OF STUB DECOMPOSITION, aec.tex 3301, 3303, 3407). Stubs: present, subobject, strip, embed, Corollary 6.7, bound, determine. `infra_84_core` is the assembly.
- `8b564ae6`: `infra_84_present_general` is `infra_83_remaining`. Axioms the standard three.
- `52c91c19`: `infra_84_cor67_general` is `infra_67s_realize_larger`. Axioms the standard three.
- `ca988246`: `infra_84_strip_general` is `stripAppend` of `RetFiber` with `stripAppend_card`. Axioms the standard three.
- `a15b26a3`: `infra_84_embed_general` is `infra_72_testing_tail` then `infra_67s_strip_embed`. Axioms the standard three.
- `d4fe624b`: `infra_84_bound_general` reads `g` off that testing tail. Axioms the standard three.
- Sorry count 40. Done 1622.
- Still sorry: `infra_84_subobject_general` (aec.tex 3407 "include it over A in a level-ν subobject V ≤ C"; `HasMixedDownward.downward` places the tuple, and the arrow from `A` still has to factor through that subobject) and `infra_84_determine_general` (aec.tex 3411–3416, the layout comparison; the any-scheme port of `infra_84_thin_witness`).
- Next leaf: `infra_84_subobject_general` (column 1, Section 8). aec.tex 3407: "Given a questioned bounded tuple from C, include it over A in a level-ν subobject V ≤ C."

### infra_84_subobject_general proved (Dec 9)
`HasMixedDownward.downward` places the image of `A → C` together with the questioned tuple. Both lists have size at most `ν`, and `ν` is infinite, so the joint list has size at most `ν`. `General.factorImage` is coherence: it supplies `i : A → V` with `i` then `j` equal to the given arrow. Axioms `propext`, `Classical.choice`, `Quot.sound`.

### Lemma 8.4 determination (aec.tex 3409–3416)
"The joint bounded diagrams of U and A_{H'} inside T are the diagrams of the natural layout U_H ∪ A_{H'} inside U_{H'}. (8) Indeed, each bounded tuple of U, together with b, is isolated over A, whereas the marginal of b over A_{H'} is the prescribed free extension. Lemma 7.2 determines its joint type. The argument applies both to (8) and to the specified image inside T'. It includes equalities between the two parts of the layout; an additional actual overlap is not ignored. For a bounded candidate tuple in either ambient, each bounded test over the layout has a local realization in U_{H'}, by mixed diagram saturation in C. Apply Lemma 6.4 to lift its comparisons to a placed comparison over (8). The layout has two well-ordered horizontal segments with designated term parts. Proposition 6.3 gives a bound depending on the candidate arity and the fixed template, not on H, H' or V. If the two candidates disagree on the questioned test, their placed comparisons disagree and yield a witness within that bound. Its second-part parameters lie in A_{H'}, already embedded into C; its first-part parameters lie in the original U."

Single-model file `Layout84Assembly.lean`. These use `SingleModelData` and `oneVertexShape` (`PUnit`, one carrier, `X.model.carrier`, `Language.Substructure.closure` of that carrier, `diagram_iso` on one vertex, `bound84`): `infra_84_thin_witness_unrestricted`, `infra_84_single_of_thin_witness`, `infra_84_witness_of_relative_rigidity`, `Layout84Setup.determinesOverBase_of_generators`, `infra_84_thin_witness`, `infra_84_thin_witness_of_relative_generators`, `infra_84_thin_witness_of_base_marks`, `infra_84_thin_witness_of_empty_marks`. `lemma84Conclusion_iff_thin_witness` only repackages quantifiers, but it is stated for `Layout84Setup`. `infra_84_thin_witness_general` in `Lemma84Steps.lean` is the old vacuous `∃ T, True`. What carries to an arbitrary scheme is the quantifier order of `Lemma84Conclusion`, the cardinal arithmetic, and the cited tools: `general_lemma_7_2`, `IsSaturated`, `general_lemma_6_4`, `infra_84_bound_general`. The witness that a disagreement produces parameters in `U` and in `A_{H'}` does not carry over unchanged.

### Handoff (Dec 9, after 3d5f0f81)
- `ab036b0e`: `infra_84_subobject_general` proved. Downward closure on the image of `A` plus the tuple, then `General.factorImage`. Axioms the standard three.
- `75958e69`: pre-split of `infra_84_determine_general` into layout type, local saturation, placed comparison, the bound step, the small witness, and the thin-witness assembly.
- `c557b505`: `infra_84_local_sat_general` is `IsSaturated` from the working package.
- `0c75c0af`: `infra_84_bound_step_general` is `infra_84_bound_general`.
- `61a86a3a`: `infra_84_placed_general` is `general_lemma_6_4`.
- `dd35460c`: `infra_84_layout_type_general` is `general_lemma_7_2`.
- `3d5f0f81`: `infra_84_thin_scheme_general` returns the witness it is given. The comparison itself is `infra_84_small_witness_general`, still sorry. Its single-model proof uses one vertex.
- Sorry count 39. Done 1628.
- Next leaf: `infra_84_small_witness_general` (column 1, Section 8). aec.tex 3416: "If the two candidates disagree on the questioned test, their placed comparisons disagree and yield a witness within that bound. Its second-part parameters lie in A_{H'}, already embedded into C; its first-part parameters lie in the original U."

### Lemma 8.4 layout comparison, real split (aec.tex 3409–3416)

REPAIR OF STUB DECOMPOSITION (not of the paper). `infra_84_small_witness_general` concluded `Lemma84Conclusion`, so it was Lemma 8.4 renamed, and `infra_84_determine_general` only passed that proof through. The stubs below conclude the intermediate claims of the proof. Only the assembly, `infra_84_determine_general`, concludes `Lemma84Conclusion`.

aec.tex 3409–3416:

The joint bounded diagrams of U and A_{H'} inside T are the diagrams of the natural layout U_H ∪ A_{H'} inside U_{H'}. (8) Indeed, each bounded tuple of U, together with b, is isolated over A, whereas the marginal of b over A_{H'} is the prescribed free extension. Lemma 7.2 determines its joint type. The argument applies both to (8) and to the specified image inside T'. It includes equalities between the two parts of the layout; an additional actual overlap is not ignored. For a bounded candidate tuple in either ambient, each bounded test over the layout has a local realization in U_{H'}, by mixed diagram saturation in C. Apply Lemma 6.4 to lift its comparisons to a placed comparison over (8). The layout has two well-ordered horizontal segments with designated term parts. Proposition 6.3 gives a bound depending on the candidate arity and the fixed template, not on H, H' or V. If the two candidates disagree on the questioned test, their placed comparisons disagree and yield a witness within that bound. Its second-part parameters lie in A_{H'}, already embedded into C; its first-part parameters lie in the original U. This is the required small witness.

Quantifiers of `Lemma84Conclusion` (`ResultsSupport.lean`). Levels `ν < μ`, with `ν, μ` in a tail `T` of the eligible class. `A` and `U` are the two components of a marked pair `M` at level `ν`; `C`, `T`, and `T'` are objects at level `μ`. The pair `(A, U, b)` sits in `T` along `A → C → T` and `U → T`. Its specified image `(A, U', b')` sits in `T'`, and the marked arrow `U ≃ U'` fixes `A` (`iso.onX` then `A' → C` equals `A → C`) and is bijective on both components. `b/C` and `b'/C` are the prescribed free extensions (`SameGaloisType` with `P.assign C`). Corresponding bounded tuples of `U` and `U'`, jointly with the marks, have equal types over `C`. Then `∀ σ < ν`, the bound satisfies `k ν σ < ν`, and `k` does not depend on `M`, `C`, `T`, or `T'`. For candidates `v ∈ T` and `v' ∈ T'` of length at most `σ`: if `v` and `v'` agree on every joint test from `U` and `C` of total size at most `k(σ)`, then they agree on every such test of total size `< ν`. A test in `U'` is the `U`-part read by the specified map.

One questioned test is one pair of lists, `ZU` from `U` and `ZC` from `C`, of total size `< ν`, on which those candidates are compared. For that test the proof builds `V ≤ C` containing `ZC` over `A` (`Infra84Subobject`), the strip `H'` and its base `A_{H'}`, the embedding `V → A_{H'}` over `A` (`Infra84Embed`), the arrow `A_{H'} → C` over `V` (Corollary 6.7), and layout (8): `U_H ∪ A_{H'}` inside `U_{H'}`, glued over `A`. Those objects are the fields of `Infra84Built`. The five stubs before the assembly conclude, in turn: the joint type of `(u, b)` with a tuple of `A_{H'}` inside `T` equals its type in (8), and the same in `T'` through `U ≃ U'` (one concatenated list, so an overlap is part of the type); a local realization, at the level of `U_{H'}`, of a bounded candidate against a bounded test witnessed in `C`; the well-ordered clause of Lemma 6.4, whose placed tuple is that realization lifted over (8); the Proposition 6.3 function `g(max(σ, ℵ₀))`, independent of `H`, `H'`, and `V`, and strictly below `ν` on the testing tail; and, from a disagreement on the questioned test, one disagreeing joint test of size at most that bound whose first part lies in `U` and whose second part factors through `A_{H'} → C`.

### infra_84_layout_bound_general proved (Dec 9)
The testing tail's `g` (`infra_72_testing_tail`, Proposition 6.3) does not depend on `H`, `H'`, or `V`. On that tail `ℵ₀ < ν`, so for `σ < ν` the argument `max(σ, ℵ₀)` is infinite and still below `ν`, and the tail is closed under `g` there. Thus `k(σ) = g(max(σ, ℵ₀)) < ν`. Axioms `propext`, `Classical.choice`, `Quot.sound`.

### infra_84_local_real_general proved (Dec 9)
A bounded list already placed in `U_{H'}` and a bounded test extending it, witnessed in `C`, are realized at the level of `U_{H'}` by `IsSaturated.saturated` (Definition 5.2(3)). The same clause covers a candidate read in `T` or in `T'`. Axioms `propext`, `Classical.choice`, `Quot.sound`.

Stopped at `infra_84_layout_type_general`. The statement (`AEC/Section8/infra_84_layout_type_general.lean`) is: for every `Infra84Frame` `F` there exists `B : Infra84Built F` such that for every `u` from `U` with `#ι < ν` and every `z` from `A_{H'}` with `#β < ν`,

`SameGaloisType (B.jointT u z) (B.jointUH u z)`, the same for `B.jointT'` through `U ≃ U'`, and `DiagramEq` of both joint lists with the layout list.

`Infra84Built` asks for `V ≤ C` covering the questioned `C`-tuple, `A_{H'}`, `V → A_{H'}` over `A`, `A_{H'} → C` over `V`, and layout (8) inside `U_{H'}` with the marginal of `b` equal to `P.assign` of `A_{H'}`. The frame supplies only the Lemma 8.4 arrows, the prescribed extensions over `C`, and the equal types over `C`. It does not assume a working package, categoricity, Lemma 8.3, or the strip, embedding, and Corollary 6.7 lemmas the paper uses to build that layout. With those hypotheses added, the construction is still the any-scheme port of `infra_84_layout_exists` (one vertex: Lemma 8.3(3), a level-`ν` hull, the strip, Corollary 6.7) followed by `general_lemma_7_2` for every bounded `u`. That port is not a theorem.

### Handoff (Dec 9, after 61cf9c1d)
- `e7ca1f11`: real split of the layout comparison. Only `infra_84_determine_general` concludes `Lemma84Conclusion`; it is the contrapositive of the small witness, with `k(σ) = g(max(σ, ℵ₀))`. `infra_84_placed_general` is the well-ordered clause of Lemma 6.4 (layout (8) has two well-ordered segments). `infra_84_thin_scheme_general` is the comparison `c ≤ k → k < ν → c < ν`.
- `4d0193b1`: `infra_84_layout_bound_general` proved. Axioms the standard three.
- `61cf9c1d`: `infra_84_local_real_general` proved. Axioms the standard three.
- Sorry count 40. Done 1629.
- Next leaf: `infra_84_layout_type_general` (column 1, Section 8). aec.tex 3411–3413: "The joint bounded diagrams of U and A_{H'} inside T are the diagrams of the natural layout U_H ∪ A_{H'} inside U_{H'}. (8) Indeed, each bounded tuple of U, together with b, is isolated over A, whereas the marginal of b over A_{H'} is the prescribed free extension. Lemma 7.2 determines its joint type. The argument applies both to (8) and to the specified image inside T'. It includes equalities between the two parts of the layout; an additional actual overlap is not ignored."

### Lemma 8.4 layout type, split (aec.tex 3407, 3411–3413)

aec.tex 3407: "Present (A, U, b) as F^b(H) on a well-order of size ν. Given a questioned bounded tuple from C, include it over A in a level-ν subobject V ≤ C. Append a universal strip to H, retaining size ν, to obtain H'. The base presentation of the pair template is a natural term presentation into the already working scheme C. The presentation-invariant universal-strip result embeds V over A into A_{H'}. Corollary 6.7 then embeds A_{H'} into C over this copy of V."

aec.tex 3411–3413: "The joint bounded diagrams of U and A_{H'} inside T are the diagrams of the natural layout U_H ∪ A_{H'} inside U_{H'}. (8) Indeed, each bounded tuple of U, together with b, is isolated over A, whereas the marginal of b over A_{H'} is the prescribed free extension. Lemma 7.2 determines its joint type. The argument applies both to (8) and to the specified image inside T'. It includes equalities between the two parts of the layout; an additional actual overlap is not ignored."

REPAIR OF STUB DECOMPOSITION (not of the paper). The previous `infra_84_layout_type_general` took only a frame and concluded the layout together with every joint-type comparison. The frame does not carry a working package or Lemma 8.3, and the paper claims the comparison at sufficiently closed levels where Lemma 8.3 holds (aec.tex 3399, 3407). The statement is now those comparisons on a tail, assembled from the construction and the type steps. Only this assembly states all four conjuncts. `grep -n "theorem" ` on `DiagramEq` in `AEC/Section4` and `AEC/Section6` finds no theorem turning `SameGaloisType` into `DiagramEq`; the any-scheme tool is `infra_79s_diagramEq_of_sameGalois` in Section 7. Isolation is the marked pair's `dominated` field (Definition 7.4): `tp(b, u / A)` relative to `b`, mark first.

### infra_84_iso_over_A proved (Dec 9)
`MarkedPair.dominated` is `AllDominated`: for `#ι < M.μ`, `tp(b, u / A)` is isolated relative to `b`. `M.μ = ν`, so the bound `#ι < ν` rewrites along that equality. Axioms `propext`, `Classical.choice`, `Quot.sound`.

### infra_84_built_V proved (Dec 9)
`infra_84_subobject_general` is applied at level `M.μ`, which equals `ν`. The questioned `C`-tuple is at most the size of the joint test, hence at most `ν`. The image of `A → C` and the tuple both land in `V`. Axioms `propext`, `Classical.choice`, `Quot.sound`.

`infra_84_joint_diag` was not filled. `SameGaloisType` yields `DiagramEq` through `infra_79s_diagramEq_of_sameGalois`, whose lists are indexed by `idx ⊕ β`, and `diagram_preserved` applies only when that index is shorter than both host levels. The value lists are indexed by `(ι ⊕ bIdx) ⊕ β`. The step needs those two bounds (they follow from `#ι < ν`, `#β < ν`, and finiteness of the mark) and a reindex along `Equiv.sumEmpty`.

### Amalgamation on the Lemma 8.4 tail (Dec 9)

REPAIR OF STUB DECOMPOSITION (not of the paper). aec.tex 2643: "At sufficiently closed levels, C has amalgamation." aec.tex 3399: the levels of Lemma 8.4 are "sufficiently closed levels where Lemma 8.3 holds." The tail in `infra_84_built` was only required to sit inside the Lemma 8.3 tail. Comparing the marginal of `b` over `A_{H'}` with the prescribed type uses `infra_79s_trans_at`, which needs `General.AmalgamationAt` at the level of `T`. The tail is therefore also an amalgamation subclass, the same cut `infra_83_values_general` takes from `infra_79s_amalgam_subclass`. `infra_84_built_marg` takes that amalgamation at `F.μ`.

### infra_84_built_marg proved (Dec 9)
`b/C` is `P.assign C`. Restricting along `A_{H'} → C` and using `P.TiedAlongGeneral` puts both the prescribed type of `A_{H'}` and the restricted mark over `A_{H'}`. `infra_79s_trans_at` composes them at level `μ`, where amalgamation is assumed. The `T'` reading is the same with `b'` through `U ≃ U'`. The reindex of the mark's coordinates uses `Equiv.symm_trans_apply` and `Equiv.symm_apply_apply`. Axioms `propext`, `Classical.choice`, `Quot.sound`.

### infra_84_built_strip proved (Dec 9)
Lemma 8.3 presents `(A, U, b)` as the value on a well-order `I` of size `ν`. `stripAppend_card` keeps `I` followed by the universal strip at size `ν`, and that order is well-founded, so the order-embedding clause of Lemma 8.3 supplies the marked arrow `F^b(H) → F^b(H')`. Axioms `propext`, `Classical.choice`, `Quot.sound`.

### infra_84_built_embed proved (Dec 9)
REPAIR OF STUB DECOMPOSITION (not of the paper). The previous statement asked for `V → AH` into an arbitrary `AH`. `Infra84Embed` embeds an extension of the presentation `G(J)` into `G(J)` with the universal strip. On the common tail of that testing tail and Corollary 6.7: `f ≫ emb` is the presentation arrow of `J ↪o J ⊕ strip`, because both arrows agree on the bijective presentation equivalence `e`, and `emb ≫ jAH` is the given `V → C` by Corollary 6.7 with base `V`. Axioms `propext`, `Classical.choice`, `Quot.sound`.

### infra_84_joint_T and infra_84_joint_Tprime left sorry (Dec 9)
Each concludes `SameGaloisType` of `B.jointT u z` (hosted in `T` at level `μ`) with `B.jointUH u z` (hosted in `U_{H'}` at level `ν`), and the same for `T'`. `general_lemma_7_2` identifies tuples whose hosts are at one common level (`q.ν = μ` and `qB.ν = μ`). These two hosts are not at one level, and `Infra84Built` has no arrow `U_{H'} → T` along which to move the layout tuple up to `μ`. Sorry left in place.

### infra_84_joint_diag left sorry (Dec 9)
`infra_79s_diagramEq_of_sameGalois` with an empty parameter list, then `WorkingScheme.diagram_reindex` along `Equiv.sumEmpty`, produces `DiagramEq` of the reindexed concatenated lists. Identifying those lists with `.val` sticks: the sum-empty equivalence is taken at one tuple's index while `alignJoint` on the other tuple is built at the other index, and `rw` will not rewrite `(Equiv.refl).symm` across that mismatch. Sorry restored to the committed statement, which does not yet include the bounds `#ι < ν` and `#β < ν`.

### general_lemma_7_2 is single-level (Dec 9)
`general_lemma_7_2` (AEC/Section7/GeneralPackage.lean) requires `q.ν = μ` and `qB.ν = μ` for the same tail level `μ`, and both the base and the extension are objects at that level. It is not a mixed-level comparison. The lift `H' ↪o H''` with `#H'' = μ` is required; it is not skipped. Its conclusion is `IsFreeLift`, whose first conjunct is `SameGaloisType` of a tuple with the restriction of another along a base arrow, together with an isolating fragment. It does not by itself identify two tuples hosted in different objects.

### infra_84_built left sorry (Dec 9)
The statement is: on a tail contained in the Lemma 8.3 tail and in an amalgamation subclass, every frame with both levels in the tail has an `Infra84Built` and the `T`/`T'` marginals. `infra_84_built_V` supplies `V ≤ C` over `A = F.M.X`. `infra_84_built_strip` supplies `A_{H'}` and `U_{H'}` as the Lemma 8.3 value of `H` followed by the universal strip, and the marked arrow from `F.M`. `infra_84_built_embed` supplies `V → G(J ⊕ strip)` and `G(J ⊕ strip) → C`, where `G` is the presentation object `TT.N.pres`, and the triangle `f ≫ emb` starts at `G(J)`. Nothing identifies `G(J)` with `F.M.X`, or `G(J ⊕ strip)` with `(D.val (stripAppend …)).X`. The layout triangle `iAV ≫ emb = aAH` therefore cannot be formed: `iAV` starts at `F.M.X` and the embedding triangle starts at `G(J)`. Sorry left in place. The statement was not restated.

### infra_84_joint_T and infra_84_joint_Tprime left sorry, after the lift (Dec 9)
`infra_84_joint_T` states: for a built layout `B`, the marginals, `#ι < ν`, isolation of `(b, u)` over `A`, and `#β < ν`,
`SameGaloisType (B.jointT u z) (B.jointUH u z) (Equiv.refl _) (Equiv.refl _)`.
`infra_84_joint_Tprime` is the same with `B.jointT'`. `general_lemma_7_2` is single-level, so the comparison was routed through `infra_84_lift_mu`. That lemma returns a marked arrow `D.val(H') → D.val(H'')` with `#H'' = μ`. `Infra84Built` does not record that `B.UH` is `D.val(H').Y`, so there is no permitted arrow `B.UH → U_{H''}` to which `infra_galois_transport_permitted` applies, and no arrow was added from `U_{H'}` to `T`. `general_lemma_7_2` concludes `IsFreeLift`, whose Galois conjunct identifies a tuple with the restriction of another along a base arrow; it does not identify `B.jointT` with `B.jointUH`. Sorry left in place. The statements were not restated. `joint_Tprime` is the same gap, read through `U ≃ U'`.

### infra_84_joint_diag proved (Dec 9)
`infra_79s_diagramEq_of_sameGalois` identifies the diagrams of the `alignJoint` lists on one index, the joint index plus an empty parameter list. `infra_84_align_common` says each of those lists, composed with one shared `e`, is the concatenated `.val` list. `infra_79s_dEq_transport` carries the diagram along that `e`. The index is shorter than both host levels: `#ι < ν`, `#β < ν`, the mark is finite, and `ν` is infinite, with `ν < μ` for the host in `T`. Axioms `propext`, `Classical.choice`, `Quot.sound`. The node stays provisional while `infra_84_joint_T` and `infra_84_joint_Tprime` are unfinished.

### infra_84_align_common proved (Dec 9)
One equivalence `e`, built as `Equiv.sumEmpty` at the index `(ι ⊕ bIdx) ⊕ β`, sends each concatenated list to the empty-parameter joint used by `alignJoint`. Both the `T` list and the `T'` list use that same `e`, as does the layout list. `funext` and a case split on the three summands reduce the equality. Axioms `propext`, `Classical.choice`, `Quot.sound`.

### infra_84_lift_mu proved (Dec 9)
`H''` is `H' ⊕ₗ lvlOrder μ`. Since `ν ≤ μ` and `μ` is infinite, the sum has size `μ`, so it lies on the Lemma 8.3 tail. `Lemma83Data.arrows` along `stripInl` is the marked arrow: permitted on both components, the inclusions commute, and the mark is sent to the mark. Axioms `propext`, `Classical.choice`, `Quot.sound`.

### infra_84_lift_mu and infra_84_align_common (stubs, Dec 9)
REPAIR OF STUB DECOMPOSITION (not of the paper). `infra_84_lift_mu` extends a well-order `H'` of size `ν` to `H' ⊕ₗ lvlOrder μ` and takes the Lemma 8.3 marked arrow (aec.tex 3369, mixed sizes). `infra_84_align_common` is one equivalence `e : (ι ⊕ bIdx) ⊕ β ≃ ((ι ⊕ bIdx) ⊕ β) ⊕ PEmpty`, shared by the `T`, `T'`, and layout lists.

### infra_84_joint_U and infra_84_joint_C left sorry (Dec 9)
`infra_84_joint_U` states, for every frame, `IsFreeLift` of `tp(b, u/A)` in `U` along `B.aAH` to the tuple in `U_{H'}`. `general_lemma_7_2` returns a tail of sufficiently closed levels and applies only there. Nothing puts `F.ν` on that tail. It also requires `SameGaloisType` of the tuple with its restriction along `B.aAH`, and `IsFreeLift` of the `b`-marginal. The stub assumes only isolation of `(b, u)`. `B.aAH` is not definitionally the template arrow: `hAH` is an `HEq` with `(D.val H').X`. Sorry left in place.

`infra_84_joint_C` states `IsTiedFreeMixed` along `A → C` for every frame. `general_lemma_7_2_mixed` likewise applies only on its tail, and it requires the extension and marginal hypotheses. The frame records that the mark `b/C` is the prescribed type, not that the joint `(b, u)/C` is the mixed free lift of `(b, u)/A`. Sorry left in place.

### Presentation interface for the strip embedding (Dec 9)
aec.tex 3407: "The base presentation of the pair template is a natural term presentation into the already working scheme C. The presentation-invariant universal-strip result embeds V over A into A_{H'}." aec.tex 3345: "Proposition 6.15, in its presentation-invariant form".

`Infra72TestingTail.N` has type `General.NaturalPresentation W fs (fun J => IsPadded J)`, with `fs : W.template.FiniteSupport`. `infra_84_embed_general` only calls `infra_72_testing_tail` and `infra_67s_strip_embed`. The strip proof uses `N.pres`, `N.e`, `N.adm_mono`, and `general_615_tower_exhaust`, whose arrow equation is `W.template.onOrder`, not an arbitrary template's `onOrder`. `NaturalPresentation.e` identifies `(W.template.present J).obj v` with `N.pres J`. `D.eX` identifies `(D.template.present J).obj (Sum.inl v)` with `(D.val J).X`. Those sources are not the same type, and `(D.val J).X` is an object at `(D.val J).μ`, not a `pres` field of a `NaturalPresentation` of `W.template`. The missing field is a `NaturalPresentation.e` (and the matching `onOrder` equation) whose source is `W.template.present`, which the chart base copy of the doubled template does not provide. Part B stops here.

`infra_84_layout_type_general`, `infra_84_determine_general`, and `lemma_8_4` each still depend on `sorryAx`.

### Handoff (Dec 9, after 07962b3e)
- `d2643a01`: stub `infra_72s_tiedFree_restrict_factor`.
- `de28fd81`: that restriction proved. Axioms the standard three.
- `07962b3e`: `infra_84_joint_restrict` is the instance along `A → A_{H'} → C`. Provisional on `infra_84_joint_C`. Axioms the standard three.
- `infra_84_joint_U` and `infra_84_joint_C` stay sorry: Lemma 7.2 applies on a closure tail, and the extension and marginal side conditions are not hypotheses of those stubs.
- Part B stopped. The strip proof is tied to `W.template`, not to `D.eX`.
- Sorry count 48. Done 1638.
- Next leaf: `infra_84_joint_U` (column 1, Section 8). aec.tex 3412: "each bounded tuple of U, together with b, is isolated over A, whereas the marginal of b over A_{H'} is the prescribed free extension. Lemma 7.2 determines its joint type." The level `ν` has to lie on the tail `general_lemma_7_2` returns. `infra_85_core` was not started. aec.tex 3423: "At further sufficiently closed levels, C^b has unions of increasing chains of total size equal to the level."

### Handoff (Dec 9, after 67b79fce)
- `e15bc344`: stubs. `Lemma84Conclusion` chooses the tail before `σ`, and `(b, u)` is only `#ι < ν`, so the tail is `infra_72s_diagonal` (every infinite `σ` below the level) chained by `infra_84_tail` from `W.eligible` into `D.T`, then the strip testing tail and Corollary 6.7. `A_{H'}` is `(D.val H').X`. `aAH` is `presIso.onX ≫ step.onX`. `hAH` is deleted. New inputs `infra_84_joint_U_ext`, `infra_84_joint_U_marg`, `infra_84_joint_C_marg`. The frame carries `ν, μ ∈ T` and `Infra84Ready`.
- `67b79fce`: `infra_84_joint_U_ext` proved from `hglue`. Axioms `propext`, `Classical.choice`, `Quot.sound`.
- `infra_72s_diagonal` and `infra_84_tail` stay sorry. `infra_72s_tied_of_isolated_mixed` already returns one tail for every size below the level. The same-level clause needs `retAmalgamationTail`, whose Lean result is a `Tail`. The stub asks for an `EligibleSubclass`, and `CountablySupClosed` of that retraction tail is not a lemma (`general_tail_closed_under` only returns a `Tail`; its docstring says the intersection is closed under countable suprema).
- Sorry count 53. Done 1639.
- Next leaf: `infra_72s_diagonal` (column 1, Section 7). aec.tex 3401: "Let ν < µ be sufficiently closed levels where Lemma 8.3 holds." aec.tex 3420: "Close ν under the testing and placement costs for this fixed layout." Package the retraction tail as an eligible subclass, then `isolation_free` at every `σ` with `succ σ < ν`. `infra_84_joint_U_marg` and `infra_84_joint_C_marg` are the other open column-1 nodes. `infra_85_core` was not started. aec.tex 3423: "At further sufficiently closed levels, C^b has unions of increasing chains of total size equal to the level."

### infra_84_joint_U_ext proved (Dec 9)
`hglue` is `M.incl ≫ layU = aAH ≫ layA`, with `aAH = presIso.onX ≫ step.onX`. Reading both tuples in `U_{H'}` by `layU` and the identity identifies them. Axioms checked with the standard three.

### Lemma 8.4 tail against σ (Dec 9)
interpretation of aec.tex 3401 "Let ν < µ be sufficiently closed levels where Lemma 8.3 holds" and aec.tex 3420 "Close ν under the testing and placement costs for this fixed layout."

`Lemma84Conclusion` is `∃ T, ∃ k, ∀ ν ∈ T, ∀ σ, σ < ν → k ν σ < ν ∧ …`. The tail is chosen before `σ`. The Lemma 7.2 tuple `(b, u)` in `infra_84_joint_U` is bounded by `hu : #ι < F.ν`, not by `σ`. `general_lemma_7_2` and `general_lemma_7_2_mixed` each take one `σ` and return a tail on which the lemma applies to tuples of size at most that `σ` (`retAmalgamationTail` of a class closed under `succ (succ σ)`, and the mixed chain through `infra_72s_tied_of_isolated_mixed`). A level `ν` has to lie on that tail for every infinite `σ < ν`.

`infra_84_diagonal_tail` (`Lemma84Single.lean`) closes `recursionClosedLevels` for a single model. `general_tail_closed_under` closes one bound function `g(σ) < μ` for every `σ < μ`. Neither is membership in the `σ`-dependent Lemma 7.2 tail. The any-scheme diagonal is `infra_72s_diagonal`. `D.T` is only a `Tail`, while Lemma 7.2 takes an `EligibleSubclass`, so `infra_84_tail` starts from `W.eligible` and returns a tail contained in `D.T`.

`A_{H'}` is `(D.val H').X`. `aAH` is `presIso.onX ≫ step.onX`. `hAH` is deleted.

### infra_84_joint_restrict proved (Dec 9)
Instance of `infra_72s_tiedFree_restrict_factor` along `A → A_{H'} → C`, using `B.aAH ≫ B.jAH = F.aC`. The mark index is finite, so together with `#ι < ν` the joint index is below `ν`. The conclusion is `IsTiedFreeMixed`, the predicate the general lemma produces. Axioms `propext`, `Classical.choice`, `Quot.sound`.

### infra_72s_tiedFree_restrict_factor proved (Dec 9)
A mixed sequence-move along `A → A'` pushes along `A' → B` to a mixed sequence-move along `A → B`, because `f₀ ≫ j = f`. The tied-free diagram over `B` is the anchored joint of the restricted tuple. Axioms `propext`, `Classical.choice`, `Quot.sound`.

### infra_72s_tiedFree_restrict_factor (stub, Dec 9)
General port of the single-model `infra_72_tiedFree_restrict_factor`. Levels `ν ≤ ν' ≤ μ`. Not a paper statement.

### Handoff (Dec 9, after 192e2c25)
- `192e2c25`: `general_lemma_7_2_mixed` proved by packaging `infra_72s_tied_of_isolated_mixed` and `infra_72s_mixed_isolated`. Axioms the standard three. Stubs `infra_84_joint_U`, `infra_84_joint_C`, `infra_84_joint_restrict`, `infra_84_joint_params`.
- `infra_84_built_embed` and `infra_84_built` stay sorry. The testing-tail presentation is not the base copy of `D.template`.
- `infra_84_layout_type_general`, `infra_84_determine_general`, and `lemma_8_4` are not sorry-free.
- Sorry count 49. Done 1637.
- Next leaf: `infra_84_joint_U` (column 1, Section 8). aec.tex 3412: "each bounded tuple of U, together with b, is isolated over A, whereas the marginal of b over A_{H'} is the prescribed free extension. Lemma 7.2 determines its joint type." Apply `general_lemma_7_2` at level `ν` along `B.aAH`. `infra_85_core` was not started.

### Lemma 7.2 mixed, any scheme (Dec 9)
aec.tex 3112–3118: "Suppose A ≤ B, q = tp(u, c/A) is isolated relative to u, and an actual coupling over B satisfies tp(u/B) = tp(u/A)^fr_B. Then tp(u, c/B) = q^fr_B. Moreover this type is isolated relative to u, using the same isolating fragment as q. The second assertion also holds when A is at a smaller eligible level than B, provided (u, c) and the required uniform bounds are below the level of A." aec.tex 3329: "Their joint types with the marks lift freely by the mixed-level form of Lemma 7.2."

`TupleOver.restrict`, `SameGaloisType`, and `IsFreeLift` already take a permitted arrow `asSystem hν A → asSystem hμ B`. The general mixed tied-freeness is `General.IsTiedFreeMixed` (`GeneralVocabulary.lean`). The any-scheme pieces `infra_72s_mixed_move`, `infra_72s_mixed_answer`, `infra_72s_mixed_ext`, `infra_72s_mixed_marg`, `infra_72s_tied_of_isolated_mixed`, and `infra_72s_mixed_isolated` are proved. `general_lemma_7_2_mixed` is their packaging: tied freeness of the joint and the isolating fragment pushed along `f`. Restricting a mixed tied-free extension along a level-`ν` factor is the single-model `infra_72_tiedFree_restrict_factor`; the general section form for the marginal is `infra_72s_mixed_marg`. There is no general lemma yet that restricts the whole free lift along `A → A_{H'} → C`. That is `infra_84_joint_restrict`.

### infra_84_built_embed and infra_84_built left sorry (Dec 9)
`infra_84_built_embed` asks for `V → (D.val (J ⊕ strip)).X` by post-composing `infra_84_built_embed_pres` with `infra_84_strip_iso`. The iso needs a carrier equivalence from the base copy of `D.template.present (J ⊕ strip)` to `TT.N.pres (J ⊕ strip)`. `TT.N.e` identifies `W.template.present` of that order with `TT.N.pres`. `D.template` is a doubled template, and the base copy built for Lemma 8.3 is `W.template` on a chart of the well-order (`FbPresent`), not `W.template.present (J ⊕ strip)`. `Lemma83Data` does not supply the missing equivalence, so the post-composition does not typecheck. Sorry left in place. `infra_84_built` needs that arrow for `emb : V → AH`. Sorry left in place.

### Handoff (Dec 9, after dff124b1)
- `6f524013`: `Infra84Built` records the presentation isomorphism, the strip arrow, and `HEq` identifications of `AH` and `UH` with `(D.val H').X` and `(D.val H').Y`. Stubs `infra_84_strip_iso`; `infra_84_built_embed` restated onto `(D.val (J ⊕ strip)).X`, with the presentation-level proof kept as `infra_84_built_embed_pres`. `infra_84_lift_mu` is unchanged.
- `dff124b1`: `infra_84_strip_iso` proved. Axioms the standard three.
- `infra_84_built_embed`, `infra_84_built`, `infra_84_joint_T`, and `infra_84_joint_Tprime` stay sorry. The testing-tail presentation and `D.template.present` are not identified, and Lemma 7.2's base sits at level `μ` while `A_{H'}` sits at level `ν`.
- `infra_84_layout_type_general`, `infra_84_determine_general`, and `lemma_8_4` are not sorry-free.
- Sorry count 43. Done 1636.
- Next leaf: `infra_84_built_embed` (column 1, Section 8). aec.tex 3407: "The presentation-invariant universal-strip result embeds V over A into A_{H'}. Corollary 6.7 then embeds A_{H'} into C over this copy of V." `infra_85_core` was not started. Its statement is aec.tex 3423: "At further sufficiently closed levels, C^b has unions of increasing chains of total size equal to the level."

### Handoff (Dec 9, after 1b5bcd14)
- `74b422ff`: `infra_84_built_embed` proved for the strip presentation `G(J)`, not an arbitrary `A_{H'}`. Axioms the standard three.
- `23f2ad13`: stubs `infra_84_lift_mu` and `infra_84_align_common`. `general_lemma_7_2` is single-level (`q.ν = μ` and `qB.ν = μ`).
- `5bceea89`: `infra_84_lift_mu` proved. `H'' = H' ⊕ₗ lvlOrder μ`. Axioms the standard three.
- `1b5bcd14`: `infra_84_align_common` and `infra_84_joint_diag` proved. The diagram node is provisional on `infra_84_joint_T` and `infra_84_joint_Tprime`. Axioms the standard three.
- `infra_84_built` stays sorry. `G(J)` is not identified with `F.M.X`, and `G(J ⊕ strip)` is not identified with the Lemma 8.3 value of the strip.
- `infra_84_layout_type_general` is not closed. `infra_84_determine_general` and `lemma_8_4` are not sorry-free; both still depend on `sorryAx`.
- Sorry count 42. Done 1636. Provisional 103.
- Next leaf: `infra_84_joint_T` (column 1, Section 8). aec.tex 3412: "Lemma 7.2 determines its joint type." `infra_84_built` is the other open column-1 node in Section 8. `infra_85_core` was not started.

### infra_84_built_embed, infra_84_built, and the joint types left sorry (Dec 9)
`infra_84_built_embed` now asks for `V → (D.val (J ⊕ strip)).X` and `(D.val (J ⊕ strip)).X → C` over the presentation arrow `G(J) → V`. `infra_84_built_embed_pres` produces those arrows into `TT.N.pres (J ⊕ strip)`. `infra_84_strip_iso` turns `D.eX` into a permitted arrow only from a scheme object whose carriers are the base copy of `D.template.present`. `TT.N.e` identifies `W.template.present J` with `G(J)`. Lemma 8.3's base copy is `W.template` on a chart of the well-order (`FbPresent`, `Ch 0 I`), and `Lemma83Data` does not identify that term model with `W.template.present J`. The post-composition therefore has no carrier equivalence to apply. Sorry left in place.

`infra_84_built` needs that arrow for `emb : V → AH` with `AH` the base of `D.val H'`. The presentation isomorphism and the strip arrow `D.val H → D.val H'` are recorded on `Infra84Built`, but they do not by themselves embed the hull `V`. Sorry left in place.

`infra_84_joint_T` states `SameGaloisType (B.jointT u z) (B.jointUH u z) (Equiv.refl _) (Equiv.refl _)`. `general_lemma_7_2` quantifies over a base object at the same level `μ` as both hosts (`A : W.Object μ`, `q.ν = μ`, `qB.ν = μ`). `B.jointT` is hosted in `T` at level `μ` but its base is `A_{H'}` at level `ν`. `infra_84_lift_mu` moves `U_{H'}` to a host at level `μ`; it does not move the base up to `μ`. `hUH` identifies `B.UH` with `(D.val H').Y`, so the pullback arrow exists as data, and still lands in a tuple over the level-`ν` base. Sorry left in place. `infra_84_joint_Tprime` is the same statement read through `U ≃ U'`.

`infra_84_layout_type_general`, `infra_84_determine_general`, and `lemma_8_4` each depend on `sorryAx`.

### infra_84_strip_iso proved (Dec 9)
`D.eX` and a scheme object with the same base-copy carriers, both commuting with the specified edges, give a bijective system arrow by `conjugate83` along the identity of the base copy. After rewriting `(D.val J).μ = ν`, the arrow is same-level, so `IsOrdinaryScheme` makes it a structural isomorphism and therefore permitted. Axioms `propext`, `Classical.choice`, `Quot.sound`. The same statement applies to `J` followed by the universal strip.

### Infra84Built pinned to the Lemma 8.3 value (stubs, Dec 9)
REPAIR OF STUB DECOMPOSITION (not of the paper). aec.tex 3407: "Present (A, U, b) as F^b(H) on a well-order of size ν. ... Append a universal strip to H, retaining size ν, to obtain H'. The base presentation of the pair template is a natural term presentation into the already working scheme C." `Infra84Built` now records the presentation isomorphism `(A, U, b) ≅ D.val H`, the strip embedding `H ↪o H'`, the template arrow `D.val H → D.val H'`, and `HEq` identifications of `AH` and `UH` with `(D.val H').X` and `(D.val H').Y`. `infra_84_strip_iso` is the bijective arrow from a scheme object with the base-copy carriers to `(D.val J).X`, via `D.eX` and the `X`-edge clause of `D.values`. `infra_84_built_embed` is restated so its codomain is `(D.val (J ⊕ strip)).X`; the presentation-level proof is kept as `infra_84_built_embed_pres`. `infra_84_lift_mu` already starts at `D.val H'`, which `hUH` identifies with `B.UH`, so its statement is unchanged.

### Handoff (Dec 9, after 83978b7e)
- `b9237a9e`: the layout tail is an amalgamation subclass (aec.tex 2643, 3399). `infra_84_built_marg` takes `General.AmalgamationAt` at `μ`.
- `4fda5af0`: `infra_84_built_marg` proved. Axioms the standard three.
- `83978b7e`: `infra_84_built_strip` proved. Axioms the standard three.
- Sorry count 44. Done 1633.
- Next leaf: `infra_84_built_embed` (column 1, Section 8). aec.tex 3407: "The presentation-invariant universal-strip result embeds V over A into A_{H'}. Corollary 6.7 then embeds A_{H'} into C over this copy of V." The present statement quantifies over an arbitrary `A_{H'}`; the lemmas apply to the strip presentation produced with `H'`.

### Handoff (Dec 9, after e60924ef)
- `a614f526`: split of `infra_84_layout_type_general`. The comparisons are stated on a tail where Lemma 8.3 holds (aec.tex 3399, 3407). Only the assembly states all four conjuncts.
- `4917f87b`: `infra_84_iso_over_A` proved from `MarkedPair.dominated`. Axioms the standard three.
- `e60924ef`: `infra_84_built_V` proved from `infra_84_subobject_general`. Axioms the standard three.
- Sorry count 46. Done 1631.
- Next leaf: `infra_84_built_marg` (column 1, Section 8). aec.tex 3412: "whereas the marginal of b over A_{H'} is the prescribed free extension." Inside `U_{H'}` this is `Infra84Built.hfree`; inside `T` and `T'` it is `b/C` and `b'/C` restricted along `A_{H'} → C`.

### Lemma 8.4 tails (input and output)

REPAIR OF STUB DECOMPOSITION (not of the paper). aec.tex 3399: "Let ν < µ be sufficiently closed levels where Lemma 8.3 holds." aec.tex 3417: "Close ν under the testing and placement costs for this fixed layout." aec.tex 2132: "The intersection with the bound-closure class is still closed under strictly increasing countable suprema."

| Tail | Input | Output | How it is built |
|---|---|---|---|
| `D.T` | `EligibleSubclass` | `Tail` | `lemma_8_4` takes `Lemma83Conclusion` from `infra_83_remaining`: `infra_83_value_iso` on `W.eligible` (`EligibleSubclass` to `EligibleSubclass`), then `infra_83_values_general` on that class. The values theorem takes `EligibleSubclass R` and returns `Tail` (`T ⊆ R`). Inside, the class is cut by amalgamation, matched isolation, and arity removal, each `EligibleSubclass` to `EligibleSubclass`, and `infra_83_eval_colours_general` sets `T = {μ ∈ R \| ℵ₀ < μ ∧ \|L\| < μ ∧ ∀ v, \|Lab v\| < μ}`. That is a size filter, not the closure points of a bound function. |
| `retAmalgamationTail` (`GeneralPackage.lean`) | `EligibleSubclass` | `Tail` | Calls `general_proposition_6_15`, then `{μ ∈ T \| labelSup fs < μ}`. Proposition 6.15 takes `EligibleSubclass` and returns `Tail`: `general_levelClosure`, then `general_tail_closed_under` of the Lemma 6.5 testing function. |
| `infra_72s_tied_of_isolated_mixed` | `EligibleSubclass` | `EligibleSubclass` | One tail for every tuple of size `< ν`. It calls `infra_72_tied_of_isolated_scheme`, which calls `infra_72_tied_of_isolated_scheme_pos`, which calls `infra_72_testing_tail`. That testing tail is `testingClosed C g` cut by `eligibleTail` above `succ (labelSup fs)`. It is not `retAmalgamationTail` and it does not call `general_proposition_6_15`. |
| Strip `TT` (`infra_84_embed_general`) | `EligibleSubclass` | `EligibleSubclass` (`TT.subclass`) | `infra_72_testing_tail` on the input class. |
| Corollary 6.7 (`infra_84_cor67_general`, `hE67`) | `EligibleSubclass` | `EligibleSubclass` | `infra_67s_realize_larger`. |
| `general_tail_closed_under` | `EligibleSubclass`, a `LevelClosure`, a function `g` | `Tail` | The set `{μ ∈ C.tail \| ℵ₀ < μ ∧ ∀ σ, ℵ₀ ≤ σ → σ < μ → g σ < μ}`. The docstring quotes aec.tex 2132: closed under countable suprema. The Lean conclusion does not record `CountablySupClosed`. |

Chain order for `infra_84_tail`. EligibleSubclass to EligibleSubclass first: `W.eligible`, then `TT.subclass`, then Corollary 6.7. Lemma 8.3's input accepts an `EligibleSubclass`, and its output is a `Tail`, so it is not in that prefix. Then `eligibleTail _ (succ (succ ℵ₀))`. Then the Tail-valued steps: `retAmalgamationTail` of that eligible tail, and `D.T`.

Those two `Tail`s cannot be stacked. `retAmalgamationTail` is built as the closure points of a function (`general_tail_closed_under`). `D.T` is not. The stub `infra_general_tail_closed_under_subclass` strengthens that closure from `Tail` to `EligibleSubclass`. `infra_general_tail_closed_under_of_subclass` is the Tail corollary (`⟨h.1, h.2.1⟩`). The proved `general_tail_closed_under` is not routed through the sorry, so Convention 5.3's existing proof does not take on `sorryAx`. `infra_72s_diagonal` returns a `Tail`: same-level Lemma 7.2 does not need the retraction tail to be an `EligibleSubclass`.

### infra_general_tail_closed_under_subclass proved (Dec 9)
REPAIR OF STUB DECOMPOSITION. aec.tex 2132: the intersection with the bound-closure class is closed under strictly increasing countable suprema. The set of `general_tail_closed_under` is `testingClosed C g`. `testingClosed_countablySupClosed` supplies `CountablySupClosed`, and `general_closedTail_under` supplies unboundedness, so the set is an `EligibleSubclass`. `infra_general_tail_closed_under_of_subclass` forgets that to a `Tail`. The original `general_tail_closed_under` keeps its proof. Axioms `propext`, `Classical.choice`, `Quot.sound`.

### infra_72s_diagonal proved (Dec 9)
The mixed tail `infra_72s_tied_of_isolated_mixed` is an `EligibleSubclass`. `eligibleTail` at `succ (succ ℵ₀)` stays one. `retAmalgamationTail` of that class is a `Tail`. At each of its levels, `General.isolation_free` with `σ := ℵ₀` and `General.isolation_restrict` are the two conjuncts of `Lemma72SameLevel`, as in `general_lemma_7_2` (`GeneralPackage.lean`). The mixed clause is the tied-free conclusion for every pair in the tail and every tuple of size `< ν`. Axioms `propext`, `Classical.choice`, `Quot.sound`.

### infra_84_tail left sorry (Dec 9)
The statement is unchanged and still `sorry`:

`infra_84_tail` takes `hElig : EligibleSubclass W.eligible W.eligible` and an arbitrary `D : Lemma83Data W P`, and concludes `∃ T, Tail W.eligible T ∧ T ⊆ D.T ∧ Infra84Ready W W.eligible T`.

After the eligible-subclass prefix (`TT.subclass`, Corollary 6.7) and `eligibleTail _ (succ (succ ℵ₀))`, the two Tail-valued pieces are `retAmalgamationTail` of that class and `D.T`. `infra_general_tail_closed_under_subclass` makes the closure points of `general_tail_closed_under` an `EligibleSubclass`, and `retAmalgamationTail` is a threshold of that closure (`general_proposition_6_15`, then `{μ | labelSup fs < μ}`), so that side can be fed to a function that accepts an `EligibleSubclass`. `D.T` cannot. `Lemma83Data.hT` is only a `Tail`. `EvalCol83G.restrict` builds a `Lemma83Data` on any unbounded subset of a real Lemma 8.3 tail, including one that misses the testing class. An `EligibleSubclass` and that `Tail` need not meet in an unbounded set, so `T ⊆ D.T` is not provable from the hypotheses. Sorry left in place.

`infra_84_layout_type_general`, `infra_84_determine_general`, and `lemma_8_4` each still depend on `sorryAx` (together with `propext`, `Classical.choice`, `Quot.sound`).

No strip steps labelled (s1)–(s4) are in `HOLES-NOTES.md` or `scratch/NEXT-PROMPT.md`.

### Handoff (Dec 9, after 2a43a570)
- `69165db9`: the diagonal returns a `Tail`, and `infra_general_tail_closed_under_subclass` is stubbed. `Lemma72SameLevel` also records `isolation_restrict`.
- `c3d1c71c`: `infra_72s_diagonal` proved. Axioms the standard three.
- `2a43a570`: the bound-closure set is an `EligibleSubclass`. Axioms the standard three. `general_tail_closed_under` stays the proved `Tail` form.
- `infra_84_tail` stays sorry. The statement asks for a subtail of an arbitrary `Lemma83Data.T`.
- Sorry count 52. Done 1641.
- Next leaf: `infra_84_joint_U_marg` (column 1, Section 8, no hard predecessor). aec.tex 3412: "the marginal of b over A_{H'} is the prescribed free extension." `MarkedPair.realizes` identifies `b/A` with `P.assign` of `A`, `StationaryPrescription.along` is the free lift of that assignment along `B.aAH`, and `Infra84Built.hfree` identifies the marginal in `U_{H'}` with `P.assign` of `A_{H'}`. The missing step is transport of `IsFreeLift` along those two `SameGaloisType`s, including the approximation sequence. `infra_85_core` was not started. aec.tex 3423: "At further sufficiently closed levels, C^b has unions of increasing chains of total size equal to the level."

### Ready subclass before Lemma 8.3 (stubs, Dec 9)

REPAIR OF STUB DECOMPOSITION (not of the paper). aec.tex 3399: "Let ν < µ be sufficiently closed levels where Lemma 8.3 holds." aec.tex 3417: "Close ν under the testing and placement costs for this fixed layout." (The prompt's lines 3401 and 3420 are these two sentences.)

Read-only check of the pieces:

| Piece | Output now | Eligible subclass? |
|---|---|---|
| `retAmalgamationTail` | `Tail` | The set is not `testingClosed` cut by `T5`. `general_proposition_6_15` returns exactly the set of `general_tail_closed_under`, which is `testingClosed C g` for the testing function of its presentation, and that set is already contained in `T5`. `retAmalgamationTail` then cuts by `labelSup fs < μ` (`GeneralPackage.lean` 227). That cut is `eligibleTail` at `succ (labelSup)`. `infra_general_tail_closed_under_subclass` plus `EligibleSubclass.tail` make the set an `EligibleSubclass`. The amalgam and retraction clauses are the existing proof. `retAmalgamationTail`'s statement stays a `Tail`. |
| `infra_72s_tied_of_isolated_mixed` | `EligibleSubclass` | Already. It is the testing tail of `infra_72_testing_tail`, not a call of `general_tail_closed_under`. |
| Strip `TT.subclass` | `EligibleSubclass` | Already (`infra_72_testing_tail`). |
| Corollary 6.7 | `EligibleSubclass` | Already (`infra_67s_realize_larger`, from `infra_67s_amalgam_at_mu`). |

None of the four is a `Tail` that cannot be an eligible subclass. `infra_84_ready_subclass` asks for `Infra84Ready` on the whole eligible subclass. `infra_84_tail` builds `D` by `infra_83_values_general` on that class, so `D.T ⊆ E`, and readiness is on `D.T`. `infra_84_determine_general` uses that `D` instead of `Lemma83Data.of hpres`.

`infra_freeLift_congr_src` and `infra_freeLift_congr_tgt` live next to `IsFreeLift` (`AEC/Section6/FreeExtension.lean`). Each concludes one free lift, not the marginal of Lemma 8.4. `joint_U_marg` is `MarkedPair.realizes`, `StationaryPrescription.along`, `Infra84Built.hfree`, and these two. `IsTiedFreeMixed` is a different predicate. No mixed transport is added in this stub; `joint_C_marg` adds one only if the fill cannot read the marginal off `IsFreeLift`.

### infra_72s_ret_subclass proved (Dec 9)
The class is `eligibleTail` of `infra_general_tail_closed_under_subclass` at `succ (labelSup fs)`. At each such level the amalgam and the approximate retraction are the argument of `retAmalgamationTail`, with the strip arrow from `general_615_tower_exhaust`. `retAmalgamationTail` is unchanged. Axioms `propext`, `Classical.choice`, `Quot.sound`.

### infra_84_ready_subclass proved (Dec 9)
The class is the retraction subclass of the mixed tail of Corollary 6.7's subclass of the strip testing tail, cut by `eligibleTail` at `succ (succ ℵ₀)`. Same-level Lemma 7.2 is `isolation_free` at `ℵ₀` and `isolation_restrict`. The mixed clause is `infra_72s_tied_of_isolated_mixed`. Readiness is the whole class. Axioms `propext`, `Classical.choice`, `Quot.sound`.

### infra_84_tail proved (Dec 9)
`infra_84_ready_subclass` is the eligible class `E`. `infra_83_value_iso` cuts it to a subclass on which marked pairs at one level are isomorphic, and `infra_83_values_general` builds the template there, so `D.T ⊆ E`. Readiness restricts from `E` to `D.T`. The order arrows are `infra_83_order_arrows`, and the presentation clause is the one in `infra_83_from_values`. `infra_84_determine_general` uses this `D`. Axioms `propext`, `Classical.choice`, `Quot.sound`.

`infra_84_layout_type_general`, `infra_84_determine_general`, and `lemma_8_4` still depend on `sorryAx`, because the joint-type steps are unfinished. The other axioms are the standard three.

### Handoff (Dec 9, after e492e26c)
- `46d2087a`: stubs. Ready subclass before Lemma 8.3; free-lift transport. The prompt is `scratch/NEXT-PROMPT-84.md`.
- `6e8aff1c`: `infra_72s_ret_subclass` proved. Axioms the standard three.
- `e492e26c`: `infra_84_ready_subclass` proved. Axioms the standard three.
- `98a038da`: `infra_84_tail` proved. `D` is `infra_83_values_general` on the ready class. Axioms the standard three.
- Sorry count 53. Done 1644.
- Next leaf: `infra_freeLift_congr_src` (column 1, Section 6). Move `ApproximationSequence` and `IsMajorityValue` across `SameGaloisType p p' e' (Equiv.refl _)`, and reindex the free-lift equivalence by `e'.symm.trans e`. Then `infra_freeLift_congr_tgt`. `joint_U_marg` is `MarkedPair.realizes`, `StationaryPrescription.along`, `Infra84Built.hfree`, and these two. No mixed transport was added. The strip steps (s1)–(s4) are in `scratch/NEXT-PROMPT-84.md`. `infra_85_core` was not started.

### infra_freeLift_congr_src left sorry (Dec 9)
`IsFreeLift` has two fields. Neither moves along `SameGaloisType p p' e' (Equiv.refl p'.idx)` from the hypotheses of `infra_freeLift_congr_src`. Sorry left in place.

The first field is `SameGaloisType p (q.restrict f hf) e (Equiv.refl q.idx)`. A witness is a common extension of `p.host`. A witness for `p` and `p'` is a common extension of `p.host` and `p'.host`. The conclusion needs a common extension of `p'.host` and `q.host`. That is transitivity of Galois types, `infra_79s_trans_at`, which needs `General.AmalgamationAt` at a level bounding both hosts, plus `IsWorkingPackage`. The stub has neither, and no bound `p.ν ≤ l`. `infra_galois_transport_permitted` pushes one tuple along a permitted arrow of its own host, over the same base. It does not replace `p` by a Galois-equivalent tuple on a different host.

The second field is `∃ I : ApproximationSequence p, ∀ Z, #ι ≤ I.τ → ∃ Z0 xs, IsMajorityValue I Z0 q.hν q.host xs`. The sequence's `few_exceptions` compares `typeJoint Z` in `p.host` with `seqJoint (family i) Z` in the base. `infra_79s_seq_diagram_transfer` moves the family along `e'` once those diagrams agree with the diagrams of `p'`. The agreement is `infra_79s_diagramEq_of_sameGalois`, and that lemma needs `#(p.idx ⊕ ι) < p.ν` and `< p'.ν` because `diagram_preserved` only applies to lists shorter than the host level (`WorkingScheme.lean`). `ApproximationSequence` gives `#ι ≤ τ` and `#(κIndex × p.idx) < μ` at the base level. It does not give `τ < p.ν` or `#p.idx < p.ν`. A query of size `τ` need not be a legal diagram in the host, so the sequence is not known to be invariant.

### infra_freeLift_congr_tgt left sorry (Dec 9)
Same two fields, on the target. Sorry left in place.

`SameGaloisType q (q'.restrict)` is not the conclusion. The conclusion's Galois conjunct is `SameGaloisType p (q'.restrict f hf) (e.trans e') (Equiv.refl q'.idx)`. The given witness identifies `p` with `q.restrict`, whose inclusion is `f ≫ q.incl` and whose host is `q.host`. Replacing `q` by `q'` replaces that inclusion by `f ≫ q'.incl` and that host by `q'.host`. Composing the two Galois witnesses is again `infra_79s_trans_at`, which needs amalgamation. `hs` identifies `q` with `q'` over `B`, so the hosts of `q` and `q'` need not be the same object.

The majority list `xs` is a list in `q.host`. `IsMajorityValue` for `q'` asks for a list in `q'.host`. Nothing in `IsFreeLift` supplies an arrow `q.host → q'.host`, so the list does not move with `SameGaloisType q q'`. The approximation sequence itself stays on `p` and does not need to move, but the theorem does not go through while the Galois conjunct and the majority list do not.

### infra_84_joint_C_marg proved (Dec 9)
`Infra84Frame.hb` is `SameGaloisType` of the image mark with `P.assign` of `C`. `StationaryPrescription.along` is an untied `IsFreeLift` of the assignment, so it does not give `General.IsTiedFreeMixed`. The mixed transports `infra_79s_tiedFreeMixed_left_congr` and `infra_79s_tiedFreeMixed_right_congr` already exist, and `infra_82_mark_tied_general` assembles them with `P.TiedAlongGeneral`. That hypothesis is aec.tex 3303 ("for every arrow X → X', including an arrow between eligible levels, p_{X'} is the free extension of p_X") and is already a hypothesis of `lemma_8_4`. The commuting square is `hsq`, the source realization is `MarkedPair.realizes`, and the image realization is `hb`. The `T'` form matches `iso.onY` of `b` with `M'.b` by `iso.preserves_mark` and `iso.markMap`. No new mixed-transport stub. Axioms `propext`, `Classical.choice`, `Quot.sound`.

### infra_84_joint_U_marg left sorry (Dec 9)
The planned assembly is `MarkedPair.realizes`, `StationaryPrescription.along`, `Infra84Built.hfree`, and the two free-lift congruences. Those congruences stay sorry, for the reason above. A direct reading of the Galois conjunct is `infra_galois_transport_permitted` along `layU`: `hglue` says `incl ≫ layU = aAH ≫ layA`, so the mark in `Y` and the marginal in `U_{H'}` read over `A` have the same type. The approximation-sequence conjunct is not part of that transport. `IsFreeLift` asks for an `ApproximationSequence` of the mark whose majority lists live in `U_{H'}`. Lemma 6.9 (`infra_69s_exists_seq`) produces one on an eligible subclass, from `IsWorkingPackage`, with `τ < ν`. `infra_84_joint_U_marg` assumes neither the package nor that subclass. Sorry left in place.

`infra_84_layout_type_general`, `infra_84_determine_general`, and `lemma_8_4` are provisional. Each still has axiom `sorryAx`, together with `propext`, `Classical.choice`, and `Quot.sound`. The strip steps (s1)–(s4) in `scratch/NEXT-PROMPT-84.md` were not started.

### Handoff (Dec 9, after d1d6f810)
- `d11a98cd`: `infra_freeLift_congr_src` stays sorry. The Galois conjunct needs amalgamation, and the approximation sequence has no host-level bound for diagram transport.
- `a914ec24`: `infra_freeLift_congr_tgt` stays sorry. The target host of the majority list need not be the new host.
- `d1d6f810`: `infra_84_joint_C_marg` and `infra_84_joint_C_marg_prime` proved from `infra_82_mark_tied_general` and `P.TiedAlongGeneral`. Axioms the standard three.
- `infra_84_joint_U_marg` stays sorry. `infra_84_joint_C` is open.
- Sorry count 51. Done 1645.
- Next leaf: `infra_84_joint_C` (column 1, Section 8). aec.tex 3405 and 3412: inside `T`, the joint with the mark is the mixed free lift over `C`. `F.ready.mixed` is mixed Lemma 7.2. The extension type is the host arrow `uT` (`hsq`). `infra_85_core` was not started.

### Free-lift transport restated (stubs, Dec 9)

REPAIR OF STUB DECOMPOSITION (not of the paper). aec.tex 2710 is Theorem 6.10. aec.tex 2105: an arrow "sends every list to a D-equal list under every arrow".

`infra_freeLift_congr_src` and `infra_freeLift_congr_tgt` left `FreeExtension.lean`. The target step is now `infra_freeLift_push_tgt`: a permitted arrow of the host pushes the tuple (`incl ≫ h`, entries `h.mapOcc`), and `diagram_preserved` needs `#idx` and the named sequence's `τ` below both levels of that arrow. The source step keeps the Galois move and adds `IsWorkingPackage`, `General.AmalgamationAt` at the host level, `#p.idx < μ`, and `I.τ < μ`, with both hosts at level `μ`. `infra_84_joint_U_marg` takes `hpack`, the ready predicate, amalgamation at `M.μ`, `#b < μ`, and `ℵ₀ < μ`. Those are the ready-level data of `lemma_8_4`.

### infra_freeLift_push_tgt left sorry (Dec 9)
The statement is unchanged and still `sorry`:

`infra_freeLift_push_tgt` takes the Galois conjunct and a named approximation sequence of `IsFreeLift p q f hf e`, a permitted arrow `g : q.host → H'`, and `#p.idx < q.ν`, `#p.idx < ρ`, `I.τ < q.ν`, `I.τ < ρ`. It concludes `IsFreeLift p qPush f hf e`, where `qPush` has host `H'`, inclusion `q.incl ≫ g`, and entries `g.mapOcc`.

### infra_freeLift_congr_src proved (Dec 9)
`SameGaloisType.swap_refl`, `unswap_refl`, and `infra_79s_trans_at` at `General.AmalgamationAt W p.hν` identify `p'` with `q.restrict`. The index `(e'.symm.trans e, refl)` is the same witness reindexed by `congrArg`. `infra_79s_diagramEq_of_sameGalois` and `infra_79s_seq_diagram_transfer` move the named sequence, using `#p.idx < μ` and `I.τ < μ`. Majority lists reindex by `Equiv.sumCongr`. Axioms `propext`, `Classical.choice`, `Quot.sound`.

The majority list pushes along `g`: `diagram_preserved` sends `xs` to a D-equal list in `H'`, and `diagram_trans` keeps the comparison with the rows in the base. That half is not the obstruction.

The Galois conjunct is `SameGaloisType p (qPush.restrict f) e (Equiv.refl _)`. A witness is a pair of arrows from the two hosts into a common object. The given witness has an arrow `f2 : q.host → top`. Post-composing `f2` with `g` still starts at `q.host`, so it is not an arrow out of `H'`. `infra_galois_transport_permitted` identifies `q` with `qPush` by the witness `(g, refl)` and top `H'`. Chaining that identification with `p ~ q` is transitivity (`infra_79s_trans_at`), which needs `General.AmalgamationAt`. The stub does not assume amalgamation. Sorry left in place.

`infra_84_joint_U_marg` stays sorry. Its assembly is `realizes`, `along`, `hfree`, `infra_freeLift_congr_src`, and `infra_freeLift_push_tgt` along `layU`. The push is the missing piece. `infra_84_layout_type_general`, `infra_84_determine_general`, and `lemma_8_4` are still provisional, each with `sorryAx`, `propext`, `Classical.choice`, and `Quot.sound`. The strip steps (s1)–(s4) were not started.

### Handoff (Dec 9, after 439e9bd3)
- `f4186190`: free-lift transport restated. Source congruence names amalgamation and `τ < μ`. Target step is `infra_freeLift_push_tgt`. `infra_84_joint_U_marg` takes `hpack`, readiness, amalgamation, and the level bounds.
- `e245c23c`: `infra_freeLift_push_tgt` stays sorry. Post-composing the Galois arrow does not produce an arrow out of the new host.
- `439e9bd3`: `infra_freeLift_congr_src` proved. Axioms the standard three.
- Sorry count 50. Done 1646.
- Next leaf: `infra_84_joint_C` (column 1, Section 8). aec.tex 3405 and 3412: inside `T`, the joint with the mark is the mixed free lift over `C`. `infra_84_joint_U_marg` stays blocked on `infra_freeLift_push_tgt`. `infra_85_core` was not started.

### Push uses same-level amalgamation (stub, Dec 9)

REPAIR OF STUB DECOMPOSITION (not of the paper). aec.tex 2643: "At sufficiently closed levels, C has amalgamation."

Read-only check of `layU`. `Infra84Built.UH` is a `W.Object F.M.μ F.M.hμ`, and `layU` is a `SystemArrow` from `W.asSystem F.M.hμ F.M.Y` to `W.asSystem F.M.hμ UH`. Both ends are at level `F.M.μ`. `Infra84Frame.hM` says `M.μ = ν`. The arrow is same-level, so `General.AmalgamationAt` at `q.hν` is the right hypothesis, not a mixed amalgamation. `infra_84_joint_U_marg` already takes that hypothesis at `F.M.hμ` and passes it to the push. The push also records `ρ = q.ν` and `p.ν ≤ q.ν`, which `infra_79s_trans_at` uses at that level.

### infra_freeLift_push_tgt proved (Dec 9)
The witness `(g, refl)` shows `q.restrict f` and the pushed tuple, read back over `A`, have the same Galois type. The inclusion is `f ≫ q.incl ≫ g` by `Language.Embedding.comp_assoc`. `infra_79s_trans_at` at `q.ν`, using `hap`, attaches the free lift's witness `p ~ q.restrict f`. Each majority list is pushed by `diagram_preserved`; the joint `p.idx ⊕ ι` is shorter than both levels because `#p.idx` and `I.τ` are. Axioms `propext`, `Classical.choice`, `Quot.sound`.

### Handoff (Dec 9, after 99141678)
- `ac0ce559`: `infra_freeLift_push_tgt` takes `General.AmalgamationAt` at `q.ν`. `layU` is same-level at `M.μ = ν`. `infra_84_joint_U_marg` already has that hypothesis.
- `99141678`: `infra_freeLift_push_tgt` proved. Axioms the standard three.
- `infra_84_joint_U_marg` is open. The push keeps the base, and the marginal's target is over `A_{H'}` while the mark is over `A`; `hglue` identifies the two inclusions.
- `infra_84_layout_type_general`, `infra_84_determine_general`, and `lemma_8_4` are still provisional, each with `sorryAx`, `propext`, `Classical.choice`, and `Quot.sound`. The strip steps (s1)–(s4) were not started.
- Sorry count 49. Done 1647.
- Next leaf: `infra_84_joint_U_marg` (column 1, Section 8). aec.tex 3412: "the marginal of b over A_{H'} is the prescribed free extension." `infra_85_core` was not started.

### infra_84_joint_U_marg proved (Dec 9)

interpretation (aec.tex 3409–3412). "The joint bounded diagrams of U and A_{H'} inside T are the diagrams of the natural layout U_H ∪ A_{H'} inside U_{H'}. (8) Indeed, each bounded tuple of U, together with b, is isolated over A, whereas the marginal of b over A_{H'} is the prescribed free extension."

The free-lift witness for `b` over `A` is the mark, read along the identity. `infra_freeLift_push_tgt` sends that witness along `layU`. The push does not change the base: the resulting tuple still sits over `A`, with inclusion `M.incl ≫ layU`. `hglue` is `congrArg` on that whole inclusion, and `Language.Embedding.comp_refl` drops the identity, so the inclusion is `aAH ≫ layA`. That is the inclusion of the `A_{H'}`-tuple read back along `aAH`, which is the Galois conjunct of the stated free lift. The length-zero sequence has an empty row index. `IsFreeLift`'s majority clause does not read the query list, so the same sequence is a majority witness for queries from `A_{H'}`. `infra_freeLift_congr_src` is not used: the source is already the mark, and the base change is this restriction identity. The edge from `infra_freeLift_congr_src` is removed. Axioms the standard three.

### infra_84_joint_C proved (Dec 9)

interpretation (aec.tex 3405 "b/C and b'/C are the prescribed free extensions", and 3412 "each bounded tuple of U, together with b, is isolated over A"). `F.ready.mixed` is Lemma 7.2 with `A` at `M.μ` and `C` at `μ`. The extension is `infra_galois_transport_permitted` along `uT`, and `hsq` rewrites the inclusion by `congrArg`. The mark is finite because it realizes a finite prescription, so `#(b ⊕ u) < M.μ`. The marginal hypothesis is the mark, matched to the first summand by `cases` on the tuple equality. Axioms the standard three.

`infra_84_joint_Cprime` stays sorry. Its isolation hypothesis is `IsRelativelyIsolated` of the joint in `U`, and the conclusion is the mixed free lift of the image joint in `U'`. Lemma 7.2 needs the fragment of that image joint. The isomorphism `U ≃ U'` is not applied to the fragment in the statement.

### Handoff (Dec 9, after dd380322)
- `de25479f`: `infra_84_joint_U_marg` proved. The mark pushes along `layU`, and `hglue` is the reading back along `aAH`. Axioms the standard three.
- `dd380322`: `infra_84_joint_C` proved by `F.ready.mixed`. `infra_84_joint_restrict` moved from provisional to done because that dependency closed. `infra_84_joint_Cprime` stays sorry: its fragment is the joint in `U`, not the image joint in `U'`.
- `infra_84_layout_type_general`, `infra_84_determine_general`, and `lemma_8_4` are still provisional, each with `sorryAx`, `propext`, `Classical.choice`, and `Quot.sound`. The strip steps (s1)–(s4) were not started.
- Sorry count 47. Done 1650.
- Next leaf: `infra_84_joint_U` (column 1, Section 8). aec.tex 3412: "Lemma 7.2 determines its joint type." `F.ready.same` asks for a `σ` with `ℵ₀ ≤ σ < M.μ` and `# (b ⊕ u) ≤ σ`. The statement does not give `ℵ₀ < M.μ`, so there is no such `σ` when the level is `ℵ₀`. `A_{H'}` is an object at `B.base.hμ`, and `hlev'` only equates the cardinal with `M.μ`. `infra_85_core` was not started.

### Joint bound and image isolation (stub, Dec 9)

REPAIR OF STUB DECOMPOSITION (not of the paper).

(a) aec.tex 2088, Convention 5.1: "An eligible level is an infinite cardinal belonging to the class of cardinals on which the particular construction under consideration has been established." That is `WorkingScheme.eligible_infinite`: `ℵ₀ ≤ μ`, not `ℵ₀ < μ`. The strict bound is already on the frame. `testingClosed` is "Levels of a closure tail strictly above `ℵ₀`", and `Infra84Ready.hembed` supplies a testing tail containing `F.T`. Since `F.ν ∈ F.T`, `(TT.mem).2.1` is `ℵ₀ < F.ν`, and `hM` rewrites it to `ℵ₀ < M.μ`. `infra_84_joint_U` keeps its statement.

(b) aec.tex 3412: "each bounded tuple of U, together with b, is isolated over A." aec.tex 3413: "The argument applies both to (8) and to the specified image inside T'." `infra_84_iso_isolated` sends that isolation along `F.iso : U ≃ U'` over `A`. `infra_84_joint_Cprime` will apply `F.ready.mixed` to the image fragment, with parameters carried by `iso.onX` and entries by `iso.onY`. The stub does not conclude the mixed free lift.

### Handoff (Dec 9, after 1207e675)
- `1207e675`: stub. `infra_84_joint_U` is unchanged. `ℵ₀ < M.μ` is derived from `F.ready.hembed` and `testingClosed` (`(TT.mem).2.1`), not added as a hypothesis. `infra_84_iso_isolated` is the new open leaf; `infra_84_joint_Cprime` is blocked on it.
- `infra_84_joint_U` stays sorry. `F.ready.same` at `σ = #(b ⊕ u) + ℵ₀` is available once `ℵ₀ < M.μ` is read off the testing tail, and the marginal matches by `cases` on the tuple equality. The call still needs `A_{H'}` as a `W.Object F.M.μ F.M.hμ`. It is a `W.Object B.base.μ B.base.hμ`, and `B.hlev' : B.base.μ = F.M.μ` does not let `▸` retarget `W.Object`.
- `infra_84_iso_isolated` stays sorry. A vertexwise inverse is permitted by coherence (`K.coherence` on each vertex, then `W.coherent`), and `diagram_preserved` along `iso.onY` moves the isolating diagram. The last square, from the original host to `U'`, does not elaborate: `iso.onY` is typed at `F.M.Y`, while the Galois witness's host is `asTuple.host`.
- `infra_84_layout_type_general`, `infra_84_determine_general`, and `lemma_8_4` are still provisional, each with `sorryAx`, `propext`, `Classical.choice`, and `Quot.sound`. The strip steps (s1)–(s4) were not started.
- Sorry count 48. Done 1650.
- Next leaf: `infra_84_iso_isolated` (column 1, Section 8). aec.tex 3412: "each bounded tuple of U, together with b, is isolated over A." `infra_85_core` was not started.

### Same-level 7.2 along an equal cardinal (INTERPRETATION)

INTERPRETATION of Lean bookkeeping only. aec.tex:3118: "Moreover this type is isolated relative to u, using the same isolating fragment as q." The level in that sentence is the cardinal. `Lemma72SameLevel` is the proposition `F.ready.same` returns, and the membership proof is bound inside it. `infra_72s_same_level_congr` is that proposition at `μ` implies the same proposition at `ν`, given `ν = μ`, by `subst h; exact id`. It does not retarget a `W.Object`. `infra_84_joint_U` applies it to `B.hlev' : B.base.μ = F.M.μ` and calls the result on `A_{H'} : W.Object B.base.μ B.base.hμ`. The source tuple is carried by quantifying the level as a free cardinal and substituting `B.hlev'.symm`, then `proof_irrel` on the two membership proofs. No cast of `A_{H'}` to `W.Object F.M.μ`.

### infra_84_joint_T and infra_84_joint_Tprime stay sorry

aec.tex 3412: "Lemma 7.2 determines its joint type." aec.tex 3413: "The argument applies both to (8) and to the specified image inside T'." The stated conclusion is `SameGaloisType` of `jointT` (resp. `jointT'`) with `jointUH`. `infra_84_joint_params` turns that into an equality of the `(b, u)` readings over `A_{H'}`. Those readings are not the same proposition: `infra_84_joint_U` concludes `IsFreeLift` along `aAH` (Galois type of the source with the layout tuple read back over `A`, plus a majority sequence), and `infra_84_joint_restrict` concludes `IsTiedFreeMixed` along `aAH` only after `aAH ≫ jAH = aC`, which is not a field of `Infra84Built`. `infra_610s_unique` identifies two `IsTiedFreeMixed` lifts, on a tail it constructs, and the layout side is not an `IsTiedFreeMixed`. The frame does not place `ν` on that uniqueness tail. The image in `T'` has the same gap. Sorry restored; nothing in the statements was changed.

The strip steps (s1)–(s4) were not started.

### Handoff (Dec 9, after 1e0d2b79)
- `885bd282`: `infra_84_iso_isolated` proved. Isolation of `(b, u)` passes along `U ≃ U'` by `diagram_preserved`, with parameters under `iso.onX` and entries under `iso.onY`. Axioms the standard three.
- `fdc966ec`: `infra_72s_same_level_congr`. INTERPRETATION, aec.tex 3118. `subst` on the cardinal; membership proofs agree by proof irrelevance.
- `f0801632`: `infra_84_joint_U` proved at `B.base.μ` with `σ = #(b ⊕ u) + ℵ₀`. `8e1d26a1` records the edge.
- `f50ac08c`: `infra_84_joint_Cprime` proved. The image fragment is `infra_84_iso_isolated`; `F.ready.mixed` is Lemma 7.2 for it.
- `1e0d2b79`: `infra_84_joint_params` and the `T'` twin. The amalgam of the `(b, u)` equality identifies the coordinates of `z` by the commuting square.
- `infra_84_joint_T` and `infra_84_joint_Tprime` stay sorry (see above).
- `infra_84_layout_type_general`, `infra_84_determine_general`, and `lemma_8_4` are still provisional, each with `sorryAx`, `propext`, `Classical.choice`, and `Quot.sound`.
- Sorry count 43. Done 1655.
- Next leaf: `infra_84_joint_T` (column 1, Section 8). aec.tex 3412: "Lemma 7.2 determines its joint type." `infra_85_core` was not started.

### Ready uniqueness (stub, Dec 9)

REPAIR OF STUB DECOMPOSITION. aec.tex 3412: "Lemma 7.2 determines its joint type." aec.tex 3413: "The argument applies both to (8) and to the specified image inside T'." aec.tex 2710: "There is a specified actual type p_B over B, called its free lift, extending p." `Infra84Ready.unique` is the uniqueness half of `infra_610s_unique` on the ready class: two `IsTiedFreeMixed` lifts along one permitted arrow, at levels `ν ≤ μ` in `T`, are one `SameGaloisType`. `infra_84_ready_subclass` stays proved. Its class is cut by that theorem's tail with `EligibleSubclass.inter`, and the older clauses restrict along the inclusion. `infra_84_tail` restricts `unique` the same way. `infra_84_layout_tiedFree` is the layout tuple as `IsTiedFreeMixed` along `aAH`, the arrow of the `T` reading from `infra_84_joint_restrict` (which uses `B.aAH ≫ B.jAH = F.aC`). It does not conclude the joint with `z`. `infra_84_joint_T` and `infra_84_joint_Tprime` will apply `F.ready.unique` to that pair and then adjoin `z`.

### infra_84_layout_tiedFree stays sorry

The stated conclusion is `General.IsTiedFreeMixed B.aAH` of `(b, u)` in `U_{H'}`. `infra_84_joint_U` concludes `IsFreeLift` along `aAH`. That clause does not yield tied freeness: `AEC/Audit/FreeFromVacuous.lean` records that the majority witness need not read the query, and `infra_84_joint_C_marg` (aec.tex 3405 "b/C and b'/C are the prescribed free extensions") already says the untied `IsFreeLift` of an assignment does not give `General.IsTiedFreeMixed`. The tied marginal uses `P.TiedAlongGeneral`, which this statement does not assume. `infra_84_joint_restrict` is tied freeness of the `T` reading, not of the layout tuple. Sorry kept; the statement was not changed.

### infra_84_joint_T and infra_84_joint_Tprime stay sorry

aec.tex 3412: "Lemma 7.2 determines its joint type." `F.ready.unique` asks `qB.ν = μ` and `qB'.ν = μ` for the common base level `μ`. The layout tuple is hosted at `F.M.μ`, and `B.hlev'` makes that the level of `A_{H'}`. The `T` reading from `infra_84_joint_restrict` is `(⟨F.μ, …, F.Tt, …⟩).restrict B.jAH`, so its host level stays `F.μ`. The frame has `ν < μ` (`F.hνμ`) and `M.μ = ν`, so `F.μ` is not the level of `A_{H'}`. The two lifts are not a pair `unique` can be applied to. The image in `T'` has the same host. Sorry kept.

### Strip (s1) stops on template composition

`PresentationData.pushOcc_comp` (`AEC/Section6/General615.lean:1546`) rewrites the strip by `W.template.onOrder_comp`. That is `TermTemplate.onOrder_comp` (`AEC/Section5/TermTemplate.lean:81-85`): `(onOrder (f.trans g)).onVertex v x = (onOrder g).onVertex v ((onOrder f).onVertex v x)`. The same call is at `General615.lean:2886` and `:3036`. It is a field of every term template, not a fact that exists only for `W.template`, but the proved strip is written against `W.template`, and retyping `NaturalPresentation` would turn that proof into a sorry. (s1) is not committed. (s2)–(s4) wait on it.

### Handoff (Dec 9, after dbc02241)
- `dbc02241`: `Infra84Ready.unique` is Theorem 6.10's uniqueness half on the ready class. `infra_84_ready_subclass` stays proved; the class is `E0 ∩ Tu` by `EligibleSubclass.inter`. `infra_84_layout_tiedFree` is the new open stub. `infra_84_joint_T` and `infra_84_joint_Tprime` are blocked on it.
- `infra_84_layout_tiedFree`, `infra_84_joint_T`, and `infra_84_joint_Tprime` stay sorry (see above).
- `infra_84_layout_type_general`, `infra_84_determine_general`, and `lemma_8_4` are still provisional, each with `sorryAx`, `propext`, `Classical.choice`, and `Quot.sound`.
- Sorry count 44. Done 1655.
- Next leaf: `infra_84_layout_tiedFree` (column 1, Section 8). aec.tex 3412: "Lemma 7.2 determines its joint type." `infra_85_core` was not started.

### Section of the T reading (stub, Dec 9)

REPAIR OF STUB DECOMPOSITION. aec.tex 2802: "A type over an object at a smaller eligible level is computed in a section of that level; Corollary 6.7 makes this independent of the section." aec.tex 3412: "Lemma 7.2 determines its joint type." `infra_84_layout_tiedFree` now takes `hTA : P.TiedAlongGeneral`, the hypothesis already on `infra_84_built` (line 39), passed through `infra_84_layout_type_general` into `infra_84_joint_T` and `infra_84_joint_Tprime`. `infra_84_T_section` says the reading of `(b, u)` in `Tt` over `A_{H'}`, hosted at `F.μ`, has the same Galois type as a tuple over `A_{H'}` hosted at level `B.base.μ`, and the same for `Tt'` through `iso`. The index equiv is `Equiv.refl`. `F.ready.unique` will be applied to that section and the layout tuple, both hosted at the base level, and `infra_79s_trans_at` carries the equality back to the reading in `Tt`.

### Generic strip (stub, Dec 9)

REPAIR OF STUB DECOMPOSITION. aec.tex 2761: "In addition to its fixed template F, one may use a presentation G". `NaturalPresentation` in `General615.lean` stays the proved presentation of `W.template`. `NaturalPresentationT` is the same data for an arbitrary `Tm : TermTemplate K S`. `infra_615T_pushOcc_comp` is the copy of `General615.lean:1538`, and the rewrite at `:1546` will be `Tm.onOrder_comp` (`TermTemplate.lean:81-85`). `infra_615T_scheme_arrow_glue` is the copy of `General615.lean:2846`; the rewrites at `:2886` and `:3036` will be the same law. Both theorems are sorry.

### The strip glue stays sorry

`infra_615_scheme_arrow_glue` (`AEC/Section6/General615.lean:2863`) begins by calling `infra_615_scheme_stage_strong` (`:2762`), and that lemma takes `N : NaturalPresentation W fs Adm`. The presentation there is `W.template`. The rewrites at `:2886` and `:3036` are `W.template.onOrder_comp`, the field `TermTemplate.onOrder_comp` (`TermTemplate.lean:81-85`), which `infra_615T_pushOcc_comp` already proves for an arbitrary template. The copy of the glue stops at `stage_strong`, because that lemma is stated only for `NaturalPresentation`. `General615.lean` is unchanged. `infra_615T_scheme_arrow_glue` stays sorry.

### Handoff (Dec 9, after 6c0521b8)

- `e3479b21`: the joint in `T` is the layout type. The section and the layout are the one free lift, and Corollary 6.7 pushes the witness back into `Tt`.
- `7fdc5a32`: the image joint in `T'` is the same free lift. `F.htypes` carries the reading in `T` to the image in `T'`. `infra_84_joint_diag` becomes done.
- `d7b51a20`: `NaturalPresentationT` is a presentation of an arbitrary term template. `infra_615T_pushOcc_comp` and `infra_615T_scheme_arrow_glue` are the strip stubs. `General615.lean` is unchanged.
- `6c0521b8`: `infra_615T_pushOcc_comp` is the composition law, by `Tm.onOrder_comp`.
- `infra_84_layout_type_general`, `infra_84_determine_general`, and `lemma_8_4` are still provisional, each with `sorryAx`, `propext`, `Classical.choice`, and `Quot.sound`.
- Sorry count 42. Done 1661.
- Next leaf: `infra_615T_scheme_arrow_glue` (the strip glue; see above). The open Section 8 embedding is `infra_84_built_embed`. aec.tex 3407: "The presentation-invariant universal-strip result embeds V over A into A_{H'}." `infra_85_core` was not started.

### infra_84_built_embed proved (Dec 10)

The proof now composes the universal-strip embedding with Corollary 6.7 and targets
`(D.val (stripAppend J (RetFiber ν)) hJs).X`. The level equality is eliminated inside a local
helper polymorphic in an independent strip index `I`; this avoids dependent elimination over an
index expression that itself contains `ν`. At the common level, `diagram_empty` and `diagram_iso`
give a structural isomorphism from the testing-tail presentation to the Lemma 8.3 value. The
composed arrow is permitted, and Corollary 6.7 gives its extension into `C`.

Verified with `lake build AEC.Section8.infra_84_built_embed`; `#print axioms` reports only
`propext`, `Classical.choice`, and `Quot.sound`. The separate `infra_84_built` theorem still has
its own `sorry`. The board now marks this node done, marks `infra_615T_scheme_arrow_glue` done,
and reopens `infra_84_built` now that its dependency is complete.
