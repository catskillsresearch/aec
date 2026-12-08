# todo/ — standalone hole files

One file per open `sorry` in the repo (catskillsresearch/aec), cut from commit `04e27013b3`
on 2026-12-08 (ET). Each file:

* imports only `Mathlib`;
* copies verbatim, in dependency order, every repo definition, structure, instance and
  abbrev the target needs (full bodies, original namespaces / `open` / `variable` / universes);
* includes the repo lemmas it needs as statements only, proved `by admit`
  (`-- proved in repo: <file>`);
* ends with the target theorem, its paper excerpt, and its `sorry` (the only `sorry` in the file).

Check a file from the repo root with either

    lake build todo.<name>            # e.g. lake build todo.infra_10_2_type
    lake env lean todo/<name>.lean

`lake build todo.<name>` uses the `todo` lean_lib added (uncommitted) at the end of
`lakefile.toml`. It is not a default target, so a plain `lake build` still builds only `AEC`.
Lake prints a harmless warning that the file imports Mathlib without `module`; the files are
deliberately plain (non-module) Lean so they can be pasted anywhere.
Each target's statement was checked to elaborate to exactly the same type as in the repo.

| file | original location | lines | defs (full) | lemmas (admit) | compiles |
|---|---|---:|---:|---:|---|
| `infra_10_1_moved_realization.lean` | `AEC/Section10/infra_10_1_moved_realization.lean`:23 | 923 | 32 | 0 | yes |
| `infra_10_2_type.lean` | `AEC/Section10/infra_10_2_type.lean`:23 | 282 | 10 | 0 | yes |
| `infra_10_5_omit_union.lean` | `AEC/Section10/infra_10_5_omit_union.lean`:23 | 445 | 17 | 0 | yes |
| `infra_10_6_pB.lean` | `AEC/Section10/infra_10_6_pB.lean`:24 | 1123 | 40 | 2 | yes |
| `infra_10_6_scheme.lean` | `AEC/Section10/infra_10_6_scheme.lean`:23 | 977 | 33 | 2 | yes |
| `infra_10_8_prescription.lean` | `AEC/Section10/infra_10_8_prescription.lean`:23 | 488 | 14 | 0 | yes |
| `infra_10_9_bad_pair.lean` | `AEC/Section10/infra_10_9_bad_pair.lean`:23 | 429 | 16 | 0 | yes |
| `infra_11_10_orbit_bound.lean` | `AEC/Section11/infra_11_10_orbit_bound.lean`:23 | 641 | 36 | 0 | yes |
| `infra_11_10_separating.lean` | `AEC/Section11/infra_11_10_separating.lean`:23 | 657 | 35 | 0 | yes |
| `infra_11_10_tree.lean` | `AEC/Section11/infra_11_10_tree.lean`:23 | 699 | 39 | 0 | yes |
| `infra_11_11_dominated.lean` | `AEC/Section11/infra_11_11_dominated.lean`:23 | 1391 | 62 | 1 | yes |
| `infra_11_11_free_lift.lean` | `AEC/Section11/infra_11_11_free_lift.lean`:23 | 1159 | 50 | 1 | yes |
| `infra_11_11_product_pos.lean` | `AEC/Section11/infra_11_11_product_pos.lean`:23 | 1289 | 56 | 1 | yes |
| `infra_11_12_bounded.lean` | `AEC/Section11/infra_11_12_bounded.lean`:23 | 646 | 37 | 0 | yes |
| `infra_11_12_chosen.lean` | `AEC/Section11/infra_11_12_chosen.lean`:23 | 648 | 37 | 0 | yes |
| `infra_11_12_finite_bound.lean` | `AEC/Section11/infra_11_12_finite_bound.lean`:23 | 647 | 36 | 0 | yes |
| `infra_11_12_finite_hull.lean` | `AEC/Section11/infra_11_12_finite_hull.lean`:23 | 640 | 36 | 0 | yes |
| `infra_11_13_dominated.lean` | `AEC/Section11/infra_11_13_dominated.lean`:23 | 1340 | 62 | 0 | yes |
| `infra_11_13_embed.lean` | `AEC/Section11/infra_11_13_embed.lean`:23 | 1141 | 51 | 0 | yes |
| `infra_11_6_pointed.lean` | `AEC/Section11/infra_11_6_pointed.lean`:23 | 546 | 28 | 0 | yes |
| `infra_11_7_objects.lean` | `AEC/Section11/infra_11_7_objects.lean`:24 | 1172 | 53 | 0 | yes |
| `infra_11_9_amalgam.lean` | `AEC/Section11/infra_11_9_amalgam.lean`:23 | 595 | 31 | 0 | yes |
| `infra_11_9_extend.lean` | `AEC/Section11/infra_11_9_extend.lean`:23 | 573 | 30 | 0 | yes |
| `infra_12_2_step.lean` | `AEC/Section12/infra_12_2_step.lean`:23 | 604 | 31 | 0 | yes |
| `infra_12_3_above.lean` | `AEC/Section12/infra_12_3_above.lean`:23 | 695 | 32 | 0 | yes |
| `infra_12_5_raw.lean` | `AEC/Section12/infra_12_5_raw.lean`:23 | 552 | 19 | 0 | yes |
| `infra_12_6_above.lean` | `AEC/Section12/infra_12_6_above.lean`:23 | 502 | 16 | 0 | yes |
| `infra_14_2_plus.lean` | `AEC/Section14/infra_14_2_plus.lean`:23 | 613 | 30 | 0 | yes |
| `infra_14_2_subcubes.lean` | `AEC/Section14/infra_14_2_subcubes.lean`:23 | 677 | 32 | 0 | yes |
| `infra_14_3_step.lean` | `AEC/Section14/infra_14_3_step.lean`:23 | 637 | 31 | 0 | yes |
| `infra_14_4_zero.lean` | `AEC/Section14/infra_14_4_zero.lean`:24 | 560 | 28 | 0 | yes |
| `infra_14_5_point.lean` | `AEC/Section14/infra_14_5_point.lean`:24 | 402 | 15 | 0 | yes |
| `infra_82_finite_realization.lean` | `AEC/Section8/infra_82_finite_realization.lean`:23 | 1162 | 45 | 1 | yes |
| `infra_82_mark_push_tied.lean` | `AEC/Section8/infra_82_mark_push_tied.lean`:24 | 677 | 25 | 0 | yes |
| `infra_82_mark_reflect_general.lean` | `AEC/Section8/ReflectGeneral.lean`:174 | 1205 | 48 | 0 | yes |
| `infra_82_mixed_mark_pos.lean` | `AEC/Section8/infra_82_mixed_mark_pos.lean`:23 | 1234 | 50 | 0 | yes |
| `infra_82_mixed_preserve_compute_type.lean` | `AEC/Section8/infra_82_mixed_preserve_compute_type.lean`:23 | 1285 | 52 | 0 | yes |
| `infra_82_mixed_preserve_lift_list.lean` | `AEC/Section8/infra_82_mixed_preserve_lift_list.lean`:23 | 1247 | 50 | 0 | yes |
| `infra_82_mixed_reflect_types.lean` | `AEC/Section8/infra_82_mixed_reflect_types.lean`:23 | 1198 | 48 | 0 | yes |
| `infra_82_orbit_same_level_image_test.lean` | `AEC/Section8/infra_82_orbit_same_level_image_test.lean`:23 | 1268 | 50 | 0 | yes |
| `infra_83_from_values.lean` | `AEC/Section8/infra_83_from_values.lean`:24 | 1252 | 48 | 0 | yes |
| `infra_83_values_general.lean` | `AEC/Section8/infra_83_values_general.lean`:23 | 1164 | 46 | 0 | yes |
| `infra_84_core.lean` | `AEC/Section8/infra_84_core.lean`:23 | 1241 | 47 | 1 | yes |
| `infra_85_core.lean` | `AEC/Section8/infra_85_core.lean`:23 | 1171 | 45 | 0 | yes |
| `infra_86_scheme.lean` | `AEC/Section8/infra_86_scheme.lean`:23 | 1224 | 48 | 0 | yes |
| `infra_9_1_above.lean` | `AEC/Section9/infra_9_1_above.lean`:23 | 1076 | 42 | 0 | yes |
| `infra_9_2_above.lean` | `AEC/Section9/infra_9_2_above.lean`:23 | 829 | 29 | 0 | yes |
| `infra_9_3_succ.lean` | `AEC/Section9/infra_9_3_succ.lean`:23 | 2348 | 110 | 22 | yes |
| `infra_9_6_above.lean` | `AEC/Section9/infra_9_6_above.lean`:23 | 961 | 36 | 1 | yes |
| `infra_9_7_above.lean` | `AEC/Section9/infra_9_7_above.lean`:23 | 991 | 39 | 1 | yes |
| `infra_9_8_above.lean` | `AEC/Section9/infra_9_8_above.lean`:23 | 964 | 37 | 1 | yes |

## Being restated, omitted

These holes' statements are about to change, so no file is made for them yet:

* `infra_10_7_same_type` — `AEC/Section10/infra_10_7_same_type.lean`:34 — being restated, omitted
* `infra_11_10_zero` — `AEC/Section11/infra_11_10_zero.lean`:23 — being restated, omitted
