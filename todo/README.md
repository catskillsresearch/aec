# todo/ — standalone hole files

One file per open `sorry` in the repo (catskillsresearch/aec), cut from commit `21cf6809a8`
on 2026-12-08 (ET). Each file:

* imports only `Mathlib`;
* copies verbatim, in dependency order, every repo definition, structure, instance and
  abbrev the target needs (full bodies, original namespaces / `open` / `variable` / universes);
* includes the repo lemmas it needs as statements only, proved `by admit`
  (`-- proved in repo: <file>`);
* also includes the repo results the paper's proof cites (Theorem/Proposition/Lemma/Corollary/
  Claim/Definition N.M named in the excerpt), lemmas `by admit` marked
  `-- cited by the proof; proved in repo` or `-- cited by the proof; OPEN in repo (sorry)`,
  with a "Cited results and their scope" block above the target giving each one's repo name,
  status and docstring;
* ends with the target theorem, its paper excerpt, and its `sorry` (the only `sorry` in the file).

Files whose header has a WARNING cite a result that is still open in the repo, or that the repo
has only in a narrower form (one-vertex / single-model scheme) than the hole needs; see
"Holes that need missing results" below.

Check a file from the repo root with either

    lake build todo.<name>            # e.g. lake build todo.infra_10_2_type
    lake env lean todo/<name>.lean

`lake build todo.<name>` uses the `todo` lean_lib at the end of
`lakefile.toml`. It is not a default target, so a plain `lake build` still builds only `AEC`.
Lake prints a harmless warning that the file imports Mathlib without `module`; the files are
deliberately plain (non-module) Lean so they can be pasted anywhere.
Every extracted constant (target, definitions, lemma statements) was checked to elaborate to
exactly the same type as in the repo.

| file | original location | lines | defs (full) | lemmas (admit) | compiles | cited-result warnings |
|---|---|---:|---:|---:|---|---|
| `general_proposition_7_5_scheme_embed.lean` | `AEC/Section7/general_proposition_7_5_scheme_embed.lean`:31 | 2648 | 110 | 26 | yes | needs general-scheme Theorem 7.9; repo has only the one-vertex / single-model case |
| `general_proposition_7_8_scheme.lean` | `AEC/Section7/general_proposition_7_8_scheme.lean`:30 | 2619 | 112 | 27 | yes | — |
| `infra_10_1_moved_realization.lean` | `AEC/Section10/infra_10_1_moved_realization.lean`:23 | 1789 | 73 | 22 | yes | needs general-scheme Theorem 6.10; repo has only the one-vertex / single-model case |
| `infra_10_2_type.lean` | `AEC/Section10/infra_10_2_type.lean`:23 | 976 | 38 | 4 | yes | — |
| `infra_10_6_pB_lift.lean` | `AEC/Section10/infra_10_6_pB_lift.lean`:24 | 1861 | 70 | 6 | yes | — |
| `infra_10_6_scheme.lean` | `AEC/Section10/infra_10_6_scheme.lean`:23 | 1702 | 61 | 6 | yes | — |
| `infra_10_7_st_chain.lean` | `AEC/Section10/infra_10_7_st_chain.lean`:23 | 3231 | 133 | 29 | yes | — |
| `infra_10_7_st_local.lean` | `AEC/Section10/infra_10_7_st_local.lean`:23 | 2341 | 93 | 26 | yes | — |
| `infra_10_8_prescription.lean` | `AEC/Section10/infra_10_8_prescription.lean`:23 | 527 | 14 | 0 | yes | — |
| `infra_10_9_bad_pair.lean` | `AEC/Section10/infra_10_9_bad_pair.lean`:23 | 468 | 16 | 0 | yes | — |
| `infra_11_10_orbit_bound.lean` | `AEC/Section11/infra_11_10_orbit_bound.lean`:23 | 1102 | 48 | 3 | yes | — |
| `infra_11_10_separating.lean` | `AEC/Section11/infra_11_10_separating.lean`:23 | 737 | 37 | 0 | yes | — |
| `infra_11_10_tree.lean` | `AEC/Section11/infra_11_10_tree.lean`:23 | 777 | 41 | 0 | yes | — |
| `infra_11_10_zero_ktype.lean` | `AEC/Section11/infra_11_10_zero_ktype.lean`:29 | 2091 | 83 | 9 | yes | cites Proposition 10.7, which is still OPEN in the repo; cites Corollary 10.10, which is still OPEN in the repo |
| `infra_11_11_free_lift.lean` | `AEC/Section11/infra_11_11_free_lift.lean`:23 | 1499 | 69 | 1 | yes | — |
| `infra_11_11_product_pos.lean` | `AEC/Section11/infra_11_11_product_pos.lean`:23 | 2474 | 109 | 6 | yes | cites Claim 11.10, which is still OPEN in the repo |
| `infra_11_11_type_bridge.lean` | `AEC/Section11/infra_11_11_type_bridge.lean`:26 | 1545 | 67 | 1 | yes | cites Proposition 11.7, which is still OPEN in the repo |
| `infra_11_12_bounded.lean` | `AEC/Section11/infra_11_12_bounded.lean`:23 | 685 | 37 | 0 | yes | — |
| `infra_11_12_chosen.lean` | `AEC/Section11/infra_11_12_chosen.lean`:23 | 687 | 37 | 0 | yes | — |
| `infra_11_12_finite_bound.lean` | `AEC/Section11/infra_11_12_finite_bound.lean`:23 | 2173 | 99 | 23 | yes | — |
| `infra_11_12_finite_hull.lean` | `AEC/Section11/infra_11_12_finite_hull.lean`:23 | 2950 | 130 | 26 | yes | — |
| `infra_11_13_dominated.lean` | `AEC/Section11/infra_11_13_dominated.lean`:23 | 1967 | 89 | 2 | yes | cites Claim 11.11, which is still OPEN in the repo |
| `infra_11_13_embed.lean` | `AEC/Section11/infra_11_13_embed.lean`:23 | 1971 | 90 | 2 | yes | cites Claim 11.11, which is still OPEN in the repo |
| `infra_11_6_pointed.lean` | `AEC/Section11/infra_11_6_pointed.lean`:23 | 585 | 28 | 0 | yes | — |
| `infra_11_7_objects.lean` | `AEC/Section11/infra_11_7_objects.lean`:24 | 2124 | 92 | 25 | yes | cites Proposition 11.6, which is still OPEN in the repo |
| `infra_11_9_amalgam.lean` | `AEC/Section11/infra_11_9_amalgam.lean`:23 | 634 | 31 | 0 | yes | — |
| `infra_11_9_extend.lean` | `AEC/Section11/infra_11_9_extend.lean`:23 | 612 | 30 | 0 | yes | — |
| `infra_12_2_step.lean` | `AEC/Section12/infra_12_2_step.lean`:23 | 643 | 31 | 0 | yes | — |
| `infra_12_3_above.lean` | `AEC/Section12/infra_12_3_above.lean`:23 | 734 | 32 | 0 | yes | — |
| `infra_12_5_raw.lean` | `AEC/Section12/infra_12_5_raw.lean`:23 | 554 | 19 | 0 | yes | — |
| `infra_12_6_above.lean` | `AEC/Section12/infra_12_6_above.lean`:23 | 504 | 16 | 0 | yes | — |
| `infra_14_2_su_ls_closure.lean` | `AEC/Section14/infra_14_2_su_ls_closure.lean`:34 | 894 | 37 | 1 | yes | cites Lemma 14.2, which is still OPEN in the repo |
| `infra_14_2_su_small.lean` | `AEC/Section14/infra_14_2_su_small.lean`:32 | 972 | 37 | 3 | yes | cites Lemma 14.2, which is still OPEN in the repo; cites Corollary 10.10, which is still OPEN in the repo |
| `infra_14_2_su_system.lean` | `AEC/Section14/infra_14_2_su_system.lean`:37 | 941 | 38 | 2 | yes | cites Lemma 14.2, which is still OPEN in the repo |
| `infra_14_3_step.lean` | `AEC/Section14/infra_14_3_step.lean`:23 | 739 | 33 | 1 | yes | cites Theorem 12.2, which is still OPEN in the repo |
| `infra_14_5_point.lean` | `AEC/Section14/infra_14_5_point.lean`:28 | 2163 | 80 | 11 | yes | cites Proposition 10.6, which is still OPEN in the repo; cites Proposition 10.2, which is still OPEN in the repo; cites Corollary 14.4, which is still OPEN in the repo; cites Corollary 10.10, which is still OPEN in the repo |
| `infra_713_prime_hull.lean` | `AEC/Section7/infra_713_prime_hull.lean`:31 | 1862 | 71 | 7 | yes | cites Proposition 10.7, which is still OPEN in the repo |
| `infra_713s_continuity.lean` | `AEC/Section7/infra_713s_continuity.lean`:26 | 2624 | 117 | 24 | yes | — |
| `infra_713s_lift.lean` | `AEC/Section7/infra_713s_lift.lean`:26 | 2408 | 98 | 23 | yes | needs general-scheme Proposition 6.12; repo has only the one-vertex / single-model case |
| `infra_713s_unique.lean` | `AEC/Section7/infra_713s_unique.lean`:26 | 2910 | 125 | 26 | yes | needs general-scheme Lemma 7.12; repo has only the one-vertex / single-model case |
| `infra_79s_galois_trans.lean` | `AEC/Section7/infra_79s_galois_trans.lean`:23 | 2472 | 106 | 24 | yes | needs general-scheme Proposition 7.8; repo has only the one-vertex / single-model case |
| `infra_79s_identify.lean` | `AEC/Section7/infra_79s_identify.lean`:27 | 1039 | 38 | 0 | yes | — |
| `infra_79s_lift_base.lean` | `AEC/Section7/infra_79s_lift_base.lean`:23 | 801 | 28 | 0 | yes | — |
| `infra_79s_lift_continuity.lean` | `AEC/Section7/infra_79s_lift_continuity.lean`:23 | 2483 | 109 | 24 | yes | — |
| `infra_79s_lift_free.lean` | `AEC/Section7/infra_79s_lift_free.lean`:23 | 1909 | 80 | 22 | yes | needs general-scheme Theorem 6.10; repo has only the one-vertex / single-model case |
| `infra_79s_m76_approx.lean` | `AEC/Section7/infra_79s_m76_approx.lean`:23 | 1017 | 38 | 0 | yes | — |
| `infra_79s_m76_fragment.lean` | `AEC/Section7/infra_79s_m76_fragment.lean`:23 | 2233 | 95 | 25 | yes | — |
| `infra_79s_m76_marginal.lean` | `AEC/Section7/infra_79s_m76_marginal.lean`:23 | 1018 | 38 | 0 | yes | — |
| `infra_79s_m76_restrict.lean` | `AEC/Section7/infra_79s_m76_restrict.lean`:23 | 989 | 37 | 0 | yes | — |
| `infra_79s_retraction_pair.lean` | `AEC/Section7/infra_79s_retraction_pair.lean`:24 | 825 | 28 | 0 | yes | — |
| `infra_79s_tied_congr.lean` | `AEC/Section7/infra_79s_tied_congr.lean`:23 | 985 | 37 | 0 | yes | — |
| `infra_79s_tied_type.lean` | `AEC/Section7/infra_79s_tied_type.lean`:23 | 2477 | 106 | 24 | yes | needs general-scheme Proposition 7.8; repo has only the one-vertex / single-model case |
| `infra_82_mark_push_tied.lean` | `AEC/Section8/infra_82_mark_push_tied.lean`:24 | 2342 | 96 | 26 | yes | — |
| `infra_82_mark_reflect_general.lean` | `AEC/Section8/ReflectGeneral.lean`:174 | 1207 | 48 | 0 | yes | — |
| `infra_82_mixed_mark_pos.lean` | `AEC/Section8/infra_82_mixed_mark_pos.lean`:23 | 2477 | 104 | 26 | yes | — |
| `infra_82_mixed_preserve_compute_type.lean` | `AEC/Section8/infra_82_mixed_preserve_compute_type.lean`:23 | 1287 | 52 | 0 | yes | — |
| `infra_82_mixed_preserve_lift_list.lean` | `AEC/Section8/infra_82_mixed_preserve_lift_list.lean`:23 | 2490 | 104 | 26 | yes | — |
| `infra_82_mixed_reflect_types.lean` | `AEC/Section8/infra_82_mixed_reflect_types.lean`:23 | 1200 | 48 | 0 | yes | — |
| `infra_82_orbit_same_level_image_test.lean` | `AEC/Section8/infra_82_orbit_same_level_image_test.lean`:23 | 1270 | 50 | 0 | yes | — |
| `infra_83_from_values.lean` | `AEC/Section8/infra_83_from_values.lean`:24 | 1330 | 49 | 0 | yes | — |
| `infra_83_values_general.lean` | `AEC/Section8/infra_83_values_general.lean`:23 | 1260 | 48 | 0 | yes | — |
| `infra_84_core.lean` | `AEC/Section8/infra_84_core.lean`:23 | 1243 | 47 | 1 | yes | — |
| `infra_85_core.lean` | `AEC/Section8/infra_85_core.lean`:23 | 1173 | 45 | 0 | yes | — |
| `infra_86_scheme.lean` | `AEC/Section8/infra_86_scheme.lean`:23 | 1250 | 48 | 0 | yes | — |
| `infra_9_1_above.lean` | `AEC/Section9/infra_9_1_above.lean`:23 | 1078 | 42 | 0 | yes | — |
| `infra_9_2_above.lean` | `AEC/Section9/infra_9_2_above.lean`:23 | 1153 | 43 | 2 | yes | cites Proposition 9.1, which is still OPEN in the repo |
| `infra_9_3_succ.lean` | `AEC/Section9/infra_9_3_succ.lean`:23 | 2542 | 114 | 23 | yes | cites Theorem 8.6, which is still OPEN in the repo |
| `infra_9_6_above.lean` | `AEC/Section9/infra_9_6_above.lean`:23 | 963 | 36 | 1 | yes | — |
| `infra_9_7_above.lean` | `AEC/Section9/infra_9_7_above.lean`:23 | 993 | 39 | 1 | yes | — |
| `infra_9_8_above.lean` | `AEC/Section9/infra_9_8_above.lean`:23 | 966 | 37 | 1 | yes | — |

## Holes that need missing results

* `general_proposition_7_5_scheme_embed`: needs general-scheme Theorem 7.9; repo has only the one-vertex / single-model case
* `infra_10_1_moved_realization`: needs general-scheme Theorem 6.10; repo has only the one-vertex / single-model case
* `infra_11_10_zero_ktype`: cites Proposition 10.7, which is still OPEN in the repo
* `infra_11_10_zero_ktype`: cites Corollary 10.10, which is still OPEN in the repo
* `infra_11_11_product_pos`: cites Claim 11.10, which is still OPEN in the repo
* `infra_11_11_type_bridge`: cites Proposition 11.7, which is still OPEN in the repo
* `infra_11_13_dominated`: cites Claim 11.11, which is still OPEN in the repo
* `infra_11_13_embed`: cites Claim 11.11, which is still OPEN in the repo
* `infra_11_7_objects`: cites Proposition 11.6, which is still OPEN in the repo
* `infra_14_2_su_ls_closure`: cites Lemma 14.2, which is still OPEN in the repo
* `infra_14_2_su_small`: cites Lemma 14.2, which is still OPEN in the repo
* `infra_14_2_su_small`: cites Corollary 10.10, which is still OPEN in the repo
* `infra_14_2_su_system`: cites Lemma 14.2, which is still OPEN in the repo
* `infra_14_3_step`: cites Theorem 12.2, which is still OPEN in the repo
* `infra_14_5_point`: cites Proposition 10.6, which is still OPEN in the repo
* `infra_14_5_point`: cites Proposition 10.2, which is still OPEN in the repo
* `infra_14_5_point`: cites Corollary 14.4, which is still OPEN in the repo
* `infra_14_5_point`: cites Corollary 10.10, which is still OPEN in the repo
* `infra_713_prime_hull`: cites Proposition 10.7, which is still OPEN in the repo
* `infra_713s_lift`: needs general-scheme Proposition 6.12; repo has only the one-vertex / single-model case
* `infra_713s_unique`: needs general-scheme Lemma 7.12; repo has only the one-vertex / single-model case
* `infra_79s_galois_trans`: needs general-scheme Proposition 7.8; repo has only the one-vertex / single-model case
* `infra_79s_lift_free`: needs general-scheme Theorem 6.10; repo has only the one-vertex / single-model case
* `infra_79s_tied_type`: needs general-scheme Proposition 7.8; repo has only the one-vertex / single-model case
* `infra_9_2_above`: cites Proposition 9.1, which is still OPEN in the repo
* `infra_9_3_succ`: cites Theorem 8.6, which is still OPEN in the repo
