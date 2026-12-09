# Proof holes (AEC / eventual categoricity)

A **done** node is verified or axiom-clean with its hard prerequisites satisfied. An unfinished tip is **open** only when all its hard prerequisites are satisfied. Soft edges do not affect status. The previous long-form narrative (statement audits, counterexamples, cascade notes) is in [`HOLES-NOTES.md`](HOLES-NOTES.md).

**Updated:** 2026-12-09T11:59:41Z\
**`sorry` tokens in `AEC/`:** 46 · 37 open · 30 blocked · 0 idk · 1640 done + 105 provisional · 1812 nodes.

**Live board:** [`holes.html`](holes.html) (graph embedded; or `scripts/serve_holes.sh` → http://127.0.0.1:8771/holes.html).

```bash
python3 scripts/axioms_check.py  # optional, after lake build → holes-axioms.json
python3 scripts/build_holes.py   # refreshes HOLES.md, holes-graph.json, holes-edges.txt, holes.html
python3 scripts/check_board_view.py
scripts/serve_holes.sh           # http://127.0.0.1:8771/holes.html
```

## Status changes on last rebuild

| Id | Was | Now |
|---|---|---|
| `infra_83_bm_toA_general` | open | blocked |

## Open now

| Node | Kind | Label | File | Blocked by |
|---|---|---|---|---|
| `infra_10_6_scheme` | infra | 10.6 pointed working scheme | `AEC/Section10/infra_10_6_scheme.lean` |  |
| `infra_10_7_prime_hull` | infra | Prop 10.7 helper: placed all-dominated hull over A + ys (uses Thm 7.13(3) primeness) | `AEC/Section10/infra_10_7_prime_hull.lean` |  |
| `infra_10_7_st_chain` | infra | 10.7 converse: Theorem 7.13 chain in a λ₀-section | `AEC/Section10/infra_10_7_st_chain.lean` |  |
| `infra_10_7_st_local` | infra | 10.7 converse: local character + Prop 6.12 base change | `AEC/Section10/infra_10_7_st_local.lean` |  |
| `infra_10_8_prescription` | infra | 10.8 anchored prescription | `AEC/Section10/infra_10_8_prescription.lean` |  |
| `infra_10_9_bad_pair` | infra | 10.9 colimit versus many points | `AEC/Section10/infra_10_9_bad_pair.lean` |  |
| `infra_11_10_tb_build` | infra | Claim 11.10: tree of extensions and rich leaves | `AEC/Section11/infra_11_10_tb_build.lean` |  |
| `infra_11_11_free_lift` | infra | Claim 11.11 free lift | `AEC/Section11/infra_11_11_free_lift.lean` |  |
| `infra_11_12_cu_indep` | infra | Claim 11.12 chosen: the new pieces are independent | `AEC/Section11/infra_11_12_cu_indep.lean` |  |
| `infra_11_12_cu_reflect` | infra | Claim 11.12 chosen: spans reflect along the union map | `AEC/Section11/infra_11_12_cu_reflect.lean` |  |
| `infra_11_12_cu_span` | infra | Claim 11.12 chosen: span identities in both directions | `AEC/Section11/infra_11_12_cu_span.lean` |  |
| `infra_11_12_fb_dominated` | infra | 11.12 domination makes tp(a_n/U) free from X (G_L) | `AEC/Section11/infra_11_12_fb_dominated.lean` |  |
| `infra_11_12_fb_product` | infra | 11.12 some a_n and d have product over X (G_L) | `AEC/Section11/infra_11_12_fb_product.lean` |  |
| `infra_11_12_fh_image` | infra | 11.12 the image U is a G_L subextension | `AEC/Section11/infra_11_12_fh_image.lean` |  |
| `infra_11_12_fh_scheme` | infra | 11.12 all-dominated hull over X + d embedded into Y (scheme) | `AEC/Section11/infra_11_12_fh_scheme.lean` |  |
| `infra_11_5_glue_pointed` | infra | Lemma 11.5: last axis, glued system pointed | `AEC/Section11/infra_11_5_glue_pointed.lean` |  |
| `infra_11_6_arrows` | infra | infra_11_6_arrows | `AEC/Section11/infra_11_6_arrows.lean` |  |
| `infra_11_6_presents` | infra | infra_11_6_presents | `AEC/Section11/infra_11_6_presents.lean` |  |
| `infra_11_6_template` | infra | infra_11_6_template | `AEC/Section11/infra_11_6_template.lean` |  |
| `infra_12_2_step` | infra | Thm 12.2 one shape | `AEC/Section12/infra_12_2_step.lean` |  |
| `infra_12_3_above` | infra | Lem 12.3 above a threshold | `AEC/Section12/infra_12_3_above.lean` |  |
| `infra_12_5_raw` | infra | Lem 12.5 testing bound | `AEC/Section12/infra_12_5_raw.lean` |  |
| `infra_12_6_above` | infra | Lem 12.6 above a threshold | `AEC/Section12/infra_12_6_above.lean` |  |
| `infra_83_ba_mark_general` | infra | 8.3 mark realizes p_{X_H} (general) | `AEC/Section8/infra_83_ba_mark_general.lean` |  |
| `infra_83_bm_elem_general` | infra | Lemma 8.3 (scheme): one entry of Y_H matched with an actual sample element u_* | `AEC/Section8/infra_83_bm_elem_general.lean` |  |
| `infra_83_bm_img_general` | infra | Lemma 8.3 (scheme): the retraction images of a matched entry lie in the embedded X_H | `AEC/Section8/infra_83_bm_img_general.lean` |  |
| `infra_83_bm_tr_arrow_general` | infra | Lemma 8.3 (scheme): the host-order arrow induced by a chart embedding | `AEC/Section8/infra_83_bm_tr_arrow_general.lean` |  |
| `infra_83_bm_tr_comm_general` | infra | Lemma 8.3 (scheme): the host-order arrows commute with the inclusions | `AEC/Section8/infra_83_bm_tr_comm_general.lean` |  |
| `infra_83_bm_tr_dd_general` | infra | Lemma 8.3 (scheme): the host-order arrow preserves the distinguished data | `AEC/Section8/infra_83_bm_tr_dd_general.lean` |  |
| `infra_83_bm_tr_strong_general` | infra | Lemma 8.3 (scheme): the host-order arrow is componentwise strong | `AEC/Section8/infra_83_bm_tr_strong_general.lean` |  |
| `infra_84_core` | infra | Lem 8.4 testing bound | `AEC/Section8/infra_84_core.lean` |  |
| `infra_85_core` | infra | Lem 8.5 chain unions above a threshold | `AEC/Section8/infra_85_core.lean` |  |
| `infra_86_scheme` | infra | Thm 8.6 doubled scheme | `AEC/Section8/infra_86_scheme.lean` |  |
| `infra_9_1_above` | infra | Prop 9.1 above a threshold | `AEC/Section9/infra_9_1_above.lean` |  |
| `infra_9_6_above` | infra | Thm 9.6 above a threshold | `AEC/Section9/infra_9_6_above.lean` |  |
| `infra_9_7_above` | infra | Lem 9.7 above a threshold | `AEC/Section9/infra_9_7_above.lean` |  |
| `infra_9_8_above` | infra | Thm 9.8 above a threshold | `AEC/Section9/infra_9_8_above.lean` |  |

## Blocked (IDK)

_None._

## Paper results

A done row certifies the Lean statement at the scope shown. In particular, a Path A result does not prove the paper's claim for arbitrary working schemes. See the [6.15–7.13 package scope](HOLES-NOTES.md#sections-615713-package-scope), [mixed-level primeness (7.9)](HOLES-NOTES.md#theorem-79-scope), [tied freeness over a witnessing chain (7.11)](HOLES-NOTES.md#lemma-711-scope), [chain existence and whole-list uniqueness (7.12)](HOLES-NOTES.md#lemma-712-scope), and [lifting, continuity and realization of bounded lists (7.13)](HOLES-NOTES.md#theorem-713-scope).

| Status | Node | Label | File | Blocked by |
|---|---|---|---|---|
| done | `AllDominated.append` | Prop 7.5 riders: all-dominated over X+b gives all-dominated over X+(b,x) for bounded x (prescribed bounded tuple match in clauses 1-2) | `AEC/Section7/PrescribedMatch.lean` |  |
| done | `NatRel.exists_placedTester` | Prop 4.8/6.3 placed tester for an abstract natural diagram relation (port of PlacedTesting) | `AEC/Section7/GeneralPlacedTesting.lean` |  |
| done | `NaturalPresentation.exists_adm_hull` | Admissible size-mu enlargement carrying a bounded placement (adm_mono) | `AEC/Section6/General615.lean` |  |
| done | `NaturalPresentation.exists_ext` | Admissible extension of any order (adm_padded: append a well-order of eligible size) | `AEC/Section6/General615.lean` |  |
| done | `NaturalPresentation.exists_termRep` | Every occurrence of N(M) is a realized term (Def 5.2(2), realize_surjective) | `AEC/Section6/General615.lean` |  |
| done | `NaturalPresentation.natDiag_along` | NatDiag preserved along order embeddings | `AEC/Section6/General615.lean` |  |
| done | `NaturalPresentation.natDiag_block` | Lemma 4.6 for a scheme: disjoint block transpositions for NatDiag (1818) | `AEC/Section6/General615.lean` |  |
| done | `NaturalPresentation.natDiag_of_along` | NatDiag reflected along order embeddings | `AEC/Section6/General615.lean` |  |
| done | `NaturalPresentation.natDiag_of_diagramEq` | Diagram equality in one admissible presentation gives NatDiag | `AEC/Section6/General615.lean` |  |
| done | `NaturalPresentation.natDiag_of_repeatsAlong` | Lemma 4.6 orbit argument for N (1826) | `AEC/Section6/General615.lean` |  |
| done | `NaturalPresentation.natDiag_param_count_wo` | Lemma 6.1 (first sentence) over a well-order: <= chi parameter patterns, pigeonhole via natDiag_pattern (2578) | `AEC/Section6/General615.lean` |  |
| done | `NaturalPresentation.natDiag_pattern` | NatDiag depends only on the order pattern (Def 5.2(3), 2387) | `AEC/Section6/General615.lean` |  |
| done | `NaturalPresentation.natDiag_refl` | NatDiag reflexive | `AEC/Section6/General615.lean` |  |
| done | `NaturalPresentation.natDiag_reindex` | NatDiag passes to reindexed sublists | `AEC/Section6/General615.lean` |  |
| done | `NaturalPresentation.natDiag_symm` | NatDiag symmetric | `AEC/Section6/General615.lean` |  |
| done | `NaturalPresentation.natDiag_trans` | NatDiag transitive | `AEC/Section6/General615.lean` |  |
| done | `NaturalPresentation.natDiag_transfer` | Natural diagram independent of the admissible presentation used (from N.natural) | `AEC/Section6/General615.lean` |  |
| done | `NaturalPresentation.param_count` | Lemma 6.1 (first sentence) for N: two of > chi tuples have one diagram over <= chi parameters (2578) | `AEC/Section6/General615.lean` |  |
| done | `PlacementRel.compact_placement` | PlacementRel: compact placement over a well-ordered base (Prop 4.9 / Lemma 6.4 argument) | `AEC/Section7/GeneralCompactPlacement.lean` |  |
| done | `PlacementRel.noEvent` | PlacementRel: no-event comparison (aec.tex 1854) | `AEC/Section7/GeneralCompactPlacement.lean` |  |
| done | `PlacementRel.normalForm` | PlacementRel: Lemma 4.6 on the slots (normal form of a no-event placement) | `AEC/Section7/GeneralCompactPlacement.lean` |  |
| done | `PlacementRel.of_along_eq` | PlacementRel: lists equal after an embedding are related | `AEC/Section7/GeneralCompactPlacement.lean` |  |
| done | `PlacementRel.padded_compact_placement` | Lemma 6.4 padded clause for an abstract natural diagram relation (2630) | `AEC/Section7/GeneralCompactPlacement.lean` |  |
| done | `RemoveArityLevels83.exists` | Lemma 8.3 (scheme): the arity-removal levels exist inside any eligible subclass | `AEC/Section8/RemoveArity83.lean` |  |
| done | `SingleModelData.hasTermPresentations` | Def 5.2(2) presentation clause (HasTermPresentations: finite-support term data, F(I) objects, substitution arrows incl. mixed levels, every object iso to a presentation) for the single-model scheme | `AEC/Section5/SingleModelPresentation.lean` |  |
| done | `SingleModelData.term_natural` | Def 5.2(3) term-list naturality across levels, single-model scheme | `AEC/Section5/SingleModelPresentation.lean` |  |
| done | `TermTemplate.FiniteSupport.withFixedSupport` | Prop 5.7 proof: split labels over J make H ↦ F(J ⊕ₗ H) a finite-support term template (Def 5.2(2) term data for the named template; splitPattern, splitPos_pair) | `AEC/Section5/FixedSupportTerms.lean` |  |
| done | `WorkingScheme.isWorkingPackageCore_withTemplate` | Prop 5.7 proof: replacing the template (withTemplate) keeps the four non-presentation clauses; the named scheme gets template F.withFixedSupport I0 | `AEC/Section5/NamedPresentation.lean` |  |
| done | `bound84_lt` | 8.4 bound84 < nu | `AEC/Section8/Layout84Assembly.lean` |  |
| provisional | `claim_11_10` | Clm 11.10 | `AEC/Section11/Results.lean` | `infra_11_10_assemble` |
| provisional | `claim_11_11` | Clm 11.11 | `AEC/Section11/Results.lean` | `infra_11_11_assemble` |
| provisional | `claim_11_12` | Clm 11.12 | `AEC/Section11/Results.lean` | `infra_11_12_assemble` |
| provisional | `claim_11_13` | Clm 11.13 | `AEC/Section11/Results.lean` | `infra_11_13_assemble` |
| provisional | `corollary_10_10` | Cor 10.10 | `AEC/Section10/Results.lean` | `infra_10_10_assemble` |
| provisional | `corollary_14_4` | Cor 14.4 | `AEC/Section14/Results.lean` | `infra_14_4_assemble` |
| done | `corollary_6_16` | Cor 6.16 | `AEC/Section6/Results.lean` |  |
| done | `corollary_6_7` | Cor 6.7 | `AEC/Section6/Results.lean` |  |
| provisional | `corollary_9_2` | Cor 9.2 | `AEC/Section9/Results.lean` | `infra_9_2_assemble` |
| done | `diagEq_entry_eq` | diagram equality transports entry equalities (diagram_iso) | `AEC/Section6/General615.lean` |  |
| done | `exists_split` | Prop 5.7 proof: every increasing list on J ⊕ₗ H splits as fixed J-positions then H-positions (SplitLabel, splitPos, splitPos_strictMono, sumLexEmbedRight_splitPos); first piece of the split-label finite supports of F(J+H) | `AEC/Section5/FixedSupportTerms.lean` |  |
| done | `general_54_directed_union` | Lemma 5.4 directed unions (scheme) | `AEC/Section7/GeneralPresentationF.lean` |  |
| done | `general_54_padded_arrow` | Lemma 5.4 arrows between padded orders | `AEC/Section7/GeneralPresentationF.lean` |  |
| done | `general_54_padded_natural` | Lemma 5.4 naturality on padded orders | `AEC/Section7/GeneralPresentationF.lean` |  |
| done | `general_54_padded_object` | Lemma 5.4 padded F(I) is an object | `AEC/Section7/GeneralPresentationF.lean` |  |
| done | `general_54_wellOrdered_directed` | Lemma 5.4 well-ordered subsets directed | `AEC/Section7/GeneralPresentationF.lean` |  |
| done | `general_615_move_tests` | general 6.15: support closure S moving tests, keeping order pattern and side of V (Lemma 6.14) | `AEC/Section6/General615.lean` |  |
| done | `general_615_realize_in_substrip` | general 6.15 step 1: realize a bounded tuple in a substrip of G(Jt) | `AEC/Section6/General615.lean` |  |
| done | `general_615_realize_over_S` | general 6.15: saturation in E(S u V) realizes z* over all terms on S | `AEC/Section6/General615.lean` |  |
| done | `general_615_saturated_in_object` | general 6.15: bounded saturation realized inside the object | `AEC/Section6/General615.lean` |  |
| done | `general_615_shift_to_star` | general 6.15: Lemma 12.6 chain D(z,q) = D(z,q') = D(z*,q') = D(z*,q) at one test size | `AEC/Section6/General615.lean` |  |
| done | `general_615_shift_to_substrip` | general 6.15 step 1b: shift a placed tuple into a substrip (Lemma 12.6 analog) | `AEC/Section6/General615.lean` |  |
| done | `general_615_supports` | general 6.15: supporting positions of a bounded tuple of G(J) | `AEC/Section6/General615.lean` |  |
| done | `general_615_tower_exhaust` | general 6.15 step 3: tower exhaustion with edge naturality | `AEC/Section6/General615.lean` |  |
| done | `general_615_tower_step` | general 6.15 step 2: omega-tower step on bounded lists | `AEC/Section6/General615.lean` |  |
| done | `general_64_frozen` | Lemma 6.4 with bounded frozen data, with retention (2630, 4905) | `AEC/Section6/General615.lean` |  |
| done | `general_64_frozen_local` | Lemma 6.4 frozen data: local diagrams over G(I) and the frozen tuple | `AEC/Section6/General615.lean` |  |
| done | `general_64_local` | Lemma 6.4 local placements by saturation in X (3640) | `AEC/Section6/General615.lean` |  |
| done | `general_64_padded` | general Lemma 6.4, padded clause (base not well-ordered) | `AEC/Section6/General615.lean` |  |
| done | `general_64_wellOrdered` | general Lemma 6.4, well-ordered base | `AEC/Section6/General615.lean` |  |
| done | `general_65_testing_padded` | Lemma 6.5 testing sentence over an admissible (padded) base: reduction to well-ordered bases | `AEC/Section6/General615.lean` |  |
| done | `general_65_testing_wellOrdered` | Lemma 6.5 testing sentence over a well-ordered base (from placed 6.3 + 6.4) | `AEC/Section6/General615.lean` |  |
| done | `general_66_amalgamation` | Theorem 6.6, amalgamation clause for a scheme (2643) | `AEC/Section6/General615.lean` |  |
| done | `general_66_necessity` | Theorem 6.6, types: identification implies agreement (2643) | `AEC/Section6/General615.lean` |  |
| done | `general_66_sufficiency` | Theorem 6.6, types: agreement at g implies an identifying amalgam (2643) | `AEC/Section6/General615.lean` |  |
| done | `general_75_closed_tail` | Prop 7.5 closed eligible tail (general ordinary scheme) | `AEC/Section7/GeneralPrimeness.lean` |  |
| done | `general_75_embed` | Prop 7.5 clause 1 embed (general ordinary scheme) | `AEC/Section7/GeneralPrimeness.lean` |  |
| done | `general_75_iso` | Prop 7.5 clause 2 iso (general ordinary scheme) | `AEC/Section7/GeneralPrimeness.lean` |  |
| done | `general_75_place` | Prop 7.5 place/saturation step (general ordinary scheme) | `AEC/Section7/GeneralPrimeness.lean` |  |
| done | `general_75_product_free` | Prop 7.5 clause 3 product freeness (general ordinary scheme) | `AEC/Section7/GeneralPrimeness.lean` |  |
| done | `general_corollary_6_16` | general Cor 6.16 | `AEC/Section7/GeneralPackage.lean` |  |
| done | `general_lemma_6_17` | general Lemma 6.17 | `AEC/Section7/GeneralPackage.lean` |  |
| done | `general_lemma_6_1_scheme` | Lemma 6.1 for a working scheme (with specified maps) | `AEC/Section6/general_lemma_6_1_scheme.lean` |  |
| done | `general_lemma_6_4` | general Lemma 6.4: compact placement for the template G | `AEC/Section6/General615.lean` |  |
| done | `general_lemma_6_5` | general Lemma 6.5: placed comparison of a bounded tuple in an enlargement | `AEC/Section6/General615.lean` |  |
| done | `general_lemma_6_5_testing` | general Lemma 6.5 testing sentence: TestingBoundAt for a NaturalPresentation, one g for all levels | `AEC/Section6/General615.lean` |  |
| done | `general_lemma_7_11` | Lem 7.11 (Path A only) | `AEC/Section7/GeneralPackage.lean` |  |
| done | `general_lemma_7_12` | Lem 7.12 (Path A only) | `AEC/Section7/GeneralPackage.lean` |  |
| done | `general_lemma_7_2` | general Lemma 7.2 | `AEC/Section7/GeneralPackage.lean` |  |
| done | `general_lemma_7_6` | general Lemma 7.6 | `AEC/Section7/GeneralPackage.lean` |  |
| done | `general_levelClosure` | general level closure | `AEC/Section7/GeneralPackage.lean` |  |
| done | `general_presentationData_F` | G = F presentation data (Lemma 5.4) | `AEC/Section7/GeneralPresentationF.lean` |  |
| done | `general_proposition_6_12_scheme` | Prop 6.12 (products of bounded types), arbitrary working scheme | `AEC/Section6/general_proposition_6_12_scheme.lean` |  |
| done | `general_proposition_6_15` | general Prop 6.15 (G natural across levels) | `AEC/Section7/GeneralPackage.lean` |  |
| done | `general_proposition_6_3` | general Prop 6.3: placed tester g for a NaturalPresentation over well-ordered bases (Def 6.2 layouts) | `AEC/Section6/General615.lean` |  |
| done | `general_proposition_7_3` | general Prop 7.3 | `AEC/Section7/general_proposition_7_3.lean` |  |
| done | `general_proposition_7_5` | Prop 7.5 (Path A only) | `AEC/Section7/GeneralPackage.lean` |  |
| done | `general_proposition_7_5_scheme_embed` | Prop 7.5(1) (any scheme) embedding | `AEC/Section7/general_proposition_7_5_scheme_embed.lean` |  |
| done | `general_proposition_7_5_scheme_product_free` | Prop 7.5 (3) (scheme): product with the mark gives freeness over Y | `AEC/Section7/general_proposition_7_5_scheme_product_free.lean` |  |
| done | `general_proposition_7_8` | Prop 7.8 (Path A only) | `AEC/Section7/GeneralPackage.lean` |  |
| done | `general_proposition_7_8_scheme` | Prop 7.8 (arbitrary working scheme) | `AEC/Section7/general_proposition_7_8_scheme.lean` |  |
| done | `general_tail_closed_under` | general: closure tail closed under a bound g (Convention 5.3) | `AEC/Section6/General615.lean` |  |
| done | `general_tail_pad_closed` | tail levels are closed under the profile-count recursion (2761, Conv 5.3) | `AEC/Section6/General615.lean` |  |
| done | `general_theorem_6_10_scheme` | Thm 6.10 (scheme): stationary free extension, mixed levels | `AEC/Section6/general_theorem_6_10_scheme.lean` |  |
| done | `general_theorem_6_6` | general Theorem 6.6: amalgamation and types for a scheme (over G(I)) | `AEC/Section6/General615.lean` |  |
| done | `general_theorem_7_13` | Thm 7.13 (Path A only) | `AEC/Section7/GeneralPackage.lean` |  |
| done | `general_theorem_7_13_scheme` | Theorem 7.13, arbitrary working scheme | `AEC/Section7/GeneralTheorem713Scheme.lean` |  |
| done | `general_theorem_7_9` | Thm 7.9 (Path A only) | `AEC/Section7/GeneralPackage.lean` |  |
| done | `general_theorem_7_9_scheme` | Theorem 7.9 (any working scheme) | `AEC/Section7/GeneralTheorem79Scheme.lean` |  |
| done | `general_theorem_7_9_scheme_exists` | 7.9 (any scheme) existence | `AEC/Section7/GeneralTheorem79Scheme.lean` |  |
| done | `lemma_10_1` | Lem 10.1 | `AEC/Section10/Results.lean` |  |
| done | `lemma_10_4` | Lem 10.4 | `AEC/Section10/Results.lean` |  |
| provisional | `lemma_10_8` | Lem 10.8 | `AEC/Section10/Results.lean` | `infra_10_8_assemble` |
| done | `lemma_11_2` | Lem 11.2 | `AEC/Section11/Results.lean` |  |
| done | `lemma_11_4` | Thm 11.4 | `AEC/Section11/Results.lean` |  |
| provisional | `lemma_11_5` | Thm 11.5 | `AEC/Section11/Results.lean` | `infra_11_5_glue` |
| provisional | `lemma_12_3` | Lem 12.3 | `AEC/Section12/Results.lean` | `infra_12_3_assemble` |
| provisional | `lemma_12_5` | Lem 12.5 | `AEC/Section12/Results.lean` | `infra_12_5_assemble` |
| provisional | `lemma_12_6` | Lem 12.6 | `AEC/Section12/Results.lean` | `infra_12_6_assemble` |
| done | `lemma_13_2` | Thm 13.2 | `AEC/Section13/Results.lean` |  |
| done | `lemma_13_3` | Thm 13.3 | `AEC/Section13/Results.lean` |  |
| done | `lemma_13_4` | Thm 13.4 | `AEC/Section13/Results.lean` |  |
| done | `lemma_14_2` | Lem 14.2 | `AEC/Section14/Results.lean` |  |
| done | `lemma_2_1` | Thm 2.1 | `AEC/Section2/Results.lean` |  |
| done | `lemma_2_2` | Thm 2.2 | `AEC/Section2/Results.lean` |  |
| done | `lemma_2_5` | Thm 2.5 | `AEC/Section2/Results.lean` |  |
| done | `lemma_3_10` | Thm 3.10 | `AEC/Section3/Results.lean` |  |
| done | `lemma_3_2` | Thm 3.2 | `AEC/Section3/Results.lean` |  |
| done | `lemma_3_3` | Thm 3.3 | `AEC/Section3/Results.lean` |  |
| done | `lemma_3_4` | Thm 3.4 | `AEC/Section3/Results.lean` |  |
| done | `lemma_3_6` | Thm 3.6 | `AEC/Section3/Results.lean` |  |
| done | `lemma_3_7` | Thm 3.7 | `AEC/Section3/Results.lean` |  |
| done | `lemma_3_8` | Thm 3.8 | `AEC/Section3/Results.lean` |  |
| done | `lemma_4_1` | Thm 4.1 | `AEC/Section4/Results.lean` |  |
| done | `lemma_4_10` | Lem 4.10 | `AEC/Section4/Results.lean` |  |
| done | `lemma_4_5` | Lem 4.5 | `AEC/Section4/Results.lean` |  |
| done | `lemma_4_6` | Lem 4.6 | `AEC/Section4/BlockInterchange.lean` |  |
| done | `lemma_4_7` | Lem 4.7 | `AEC/Section4/Results.lean` |  |
| done | `lemma_5_4` | Lem 5.4 | `AEC/Section5/Results.lean` |  |
| done | `lemma_5_5` | Lem 5.5 | `AEC/Section5/Results.lean` |  |
| done | `lemma_6_1` | Lem 6.1 | `AEC/Section6/Results.lean` |  |
| done | `lemma_6_11` | Lem 6.11 | `AEC/Section6/AverageDescentTied.lean` |  |
| done | `lemma_6_14` | Thm 6.14 | `AEC/Section6/Results.lean` |  |
| done | `lemma_6_17` | Lem 6.17 | `AEC/Section6/DescentRetractionTied.lean` |  |
| done | `lemma_6_4` | Lem 6.4 | `AEC/Section6/Results.lean` |  |
| done | `lemma_6_5` | Lem 6.5 | `AEC/Section6/Results.lean` |  |
| done | `lemma_6_9` | Lem 6.9 | `AEC/Section6/Results.lean` |  |
| done | `lemma_7_11` | Lem 7.11 | `AEC/Section7/Results.lean` |  |
| done | `lemma_7_12` | Lem 7.12 | `AEC/Section7/Results.lean` |  |
| done | `lemma_7_12_bounded` | Lemma 7.12(2) for bounded individual tuples | `AEC/Section7/Results.lean` |  |
| done | `lemma_7_12_existence` | Lemma 7.12(1): product-independent lists have all-dominated-increment tied chains | `AEC/Section7/Lemma712Products.lean` |  |
| done | `lemma_7_12_uniqueness` | Lemma 7.12(2): lists with tied chains and equal marginals have one whole amalgam | `AEC/Section7/Lemma712Uniqueness.lean` |  |
| done | `lemma_7_2` | Lem 7.2 | `AEC/Section7/Results.lean` |  |
| done | `lemma_7_2_mixed` | Lem 7.2 last sentence (mixed levels), Results statement | `AEC/Section7/Results.lean` |  |
| done | `lemma_7_6` | Lem 7.6 | `AEC/Section7/Results.lean` |  |
| done | `lemma_8_2` | Lem 8.2 | `AEC/Section8/Results.lean` |  |
| provisional | `lemma_8_3` | Lem 8.3 | `AEC/Section8/Results.lean` | `infra_83_assemble` |
| provisional | `lemma_8_4` | Lem 8.4 | `AEC/Section8/Results.lean` | `infra_84_assemble` |
| provisional | `lemma_8_5` | Lem 8.5 | `AEC/Section8/Results.lean` | `infra_85_assemble` |
| done | `lemma_9_5` | Lem 9.5 | `AEC/Section9/Results.lean` |  |
| provisional | `lemma_9_7` | Lem 9.7 | `AEC/Section9/Results.lean` | `infra_9_7_assemble` |
| done | `proposition_10_2` | Prop 10.2 | `AEC/Section10/Results.lean` |  |
| provisional | `proposition_10_6` | Prop 10.6 | `AEC/Section10/Results.lean` | `infra_10_6_assemble` |
| provisional | `proposition_10_7` | Prop 10.7 | `AEC/Section10/Results.lean` | `infra_10_7_assemble` |
| provisional | `proposition_11_6` | Prop 11.6 | `AEC/Section11/Proposition116.lean` | `infra_11_6_assemble` |
| provisional | `proposition_11_7` | Prop 11.7 | `AEC/Section11/Results.lean` | `infra_11_7_assemble` |
| done | `proposition_13_1` | Thm 13.1 | `AEC/Section13/Results.lean` |  |
| done | `proposition_2_3` | Thm 2.3 | `AEC/Section2/Results.lean` |  |
| done | `proposition_3_9` | Thm 3.9 | `AEC/Section3/Results.lean` |  |
| done | `proposition_4_2` | Thm 4.2 | `AEC/Section4/Results.lean` |  |
| done | `proposition_4_3` | Prop 4.3 | `AEC/Section4/Results.lean` |  |
| done | `proposition_4_8` | Prop 4.8 | `AEC/Section4/Results.lean` |  |
| done | `proposition_4_9` | Prop 4.9 | `AEC/Section4/Results.lean` |  |
| done | `proposition_5_6` | Prop 5.6 | `AEC/Section5/Results.lean` |  |
| done | `proposition_5_7` | Prop 5.7 | `AEC/Section5/Results.lean` |  |
| done | `proposition_5_8` | Prop 5.8 | `AEC/Section5/Results.lean` |  |
| done | `proposition_5_9` | Prop 5.9 | `AEC/Section5/Results.lean` |  |
| done | `proposition_6_12` | Prop 6.12 | `AEC/Section6/ProductTied.lean` |  |
| done | `proposition_6_13` | Prop 6.13 | `AEC/Section6/LocalCharacterTied.lean` |  |
| done | `proposition_6_15` | Prop 6.15 | `AEC/Section6/Results.lean` |  |
| done | `proposition_6_3` | Prop 6.3 | `AEC/Section6/Results.lean` |  |
| done | `proposition_7_3` | Prop 7.3 | `AEC/Section7/Results.lean` |  |
| done | `proposition_7_5` | Prop 7.5 | `AEC/Section7/Results.lean` |  |
| done | `proposition_7_5_product_free` | Prop 7.5(3) (paper clause, tail form) | `AEC/Section7/ProductFreeLevel.lean` |  |
| done | `proposition_7_8` | Prop 7.8 | `AEC/Section7/Results.lean` |  |
| provisional | `proposition_9_1` | Prop 9.1 | `AEC/Section9/Results.lean` | `infra_9_1_assemble` |
| done | `splitRealize_map` | Prop 5.7 proof: split-label realization in F(J ⊕ₗ H) is surjective (splitRealize_surjective) and substitution along H ↪o H' is F(id ⊕ f) (splitRealize_map) | `AEC/Section5/FixedSupportTerms.lean` |  |
| done | `stationary_free_extension_exists` | Infra: free-lift existence | `AEC/Section6/StationaryFreeExtension.lean` |  |
| done | `theorem_10_5` | Thm 10.5 | `AEC/Section10/Results.lean` |  |
| provisional | `theorem_10_9` | Thm 10.9 | `AEC/Section10/Results.lean` | `infra_10_9_assemble` |
| provisional | `theorem_11_9` | Thm 11.9 | `AEC/Section11/Results.lean` | `infra_11_9_assemble` |
| provisional | `theorem_12_2` | Thm 12.2 | `AEC/Section12/Results.lean` | `infra_12_2_assemble` |
| done | `theorem_13_5` | Thm 13.5 | `AEC/Section13/Results.lean` |  |
| provisional | `theorem_14_3` | Thm 14.3 | `AEC/Section14/Results.lean` | `infra_14_3_assemble` |
| provisional | `theorem_14_5` | Thm 14.5 | `AEC/Section14/Results.lean` | `infra_14_5_assemble` |
| provisional | `theorem_1_2` | Thm 1.2 | `AEC/Section1/Results.lean` | `infra_1_2_assemble` |
| provisional | `theorem_1_3` | Thm 1.3 | `AEC/Section1/Results.lean` | `infra_1_3_assemble` |
| done | `theorem_2_6` | Thm 2.6 | `AEC/Section2/Results.lean` |  |
| done | `theorem_3_11` | Thm 3.11 | `AEC/Section3/Results.lean` |  |
| done | `theorem_3_5` | Thm 3.5 | `AEC/Section3/Results.lean` |  |
| done | `theorem_4_11` | Thm 4.11 | `AEC/Section4/Results.lean` |  |
| done | `theorem_6_10` | Thm 6.10 | `AEC/Section6/Results.lean` |  |
| done | `theorem_6_6` | Thm 6.6 | `AEC/Section6/Results.lean` |  |
| done | `theorem_7_13` | Thm 7.13 | `AEC/Section7/Results.lean` |  |
| done | `theorem_7_9` | Thm 7.9 | `AEC/Section7/Results.lean` |  |
| provisional | `theorem_8_6` | Thm 8.6 | `AEC/Section8/Results.lean` | `infra_86_assemble` |
| provisional | `theorem_9_3` | Thm 9.3 | `AEC/Section9/Results.lean` | `infra_9_3_assemble` |
| provisional | `theorem_9_6` | Thm 9.6 | `AEC/Section9/Results.lean` | `infra_9_6_assemble` |
| provisional | `theorem_9_8` | Thm 9.8 | `AEC/Section9/Results.lean` | `infra_9_8_assemble` |
| done | `tpB_coherent_colors_formula2_demand` | Lemma 8.3: coherent colors with formulas on coordinates and increasing pairs, under the joint size/saturation demand | `AEC/Section8/HullColorsFormula83.lean` |  |

## All nodes by section

### Section 1

| Status | Node | Kind | Label | Blocked by |
|---|---|---|---|---|
| provisional | `infra_1_2_assemble` | infra | theorem_1_2 assemble | `infra_1_2_remaining`, `theorem_14_5` |
| done | `infra_1_2_closure` | infra | theorem_1_2: closure / packaging into the stated conclusion |  |
| done | `infra_1_2_coherence` | infra | theorem_1_2: coherence / arrows / diagrams |  |
| done | `infra_1_2_key_estimate` | infra | theorem_1_2: key estimate / bound / isolation step |  |
| done | `infra_1_2_main_construction` | infra | theorem_1_2: main construction or reduction from English |  |
| provisional | `infra_1_2_remaining` | infra | infra_1_2_remaining: remaining hole upstream of infra_1_2_assemble | `infra_1_3_remaining` |
| done | `infra_1_2_setup` | infra | theorem_1_2: setup / hypotheses / standing conventions |  |
| provisional | `infra_1_3_assemble` | infra | theorem_1_3 assemble | `infra_1_3_remaining`, `theorem_14_5` |
| done | `infra_1_3_closure` | infra | theorem_1_3: closure / packaging into the stated conclusion |  |
| done | `infra_1_3_coherence` | infra | theorem_1_3: coherence / arrows / diagrams |  |
| done | `infra_1_3_key_estimate` | infra | theorem_1_3: key estimate / bound / isolation step |  |
| done | `infra_1_3_main_construction` | infra | theorem_1_3: main construction or reduction from English |  |
| provisional | `infra_1_3_remaining` | infra | infra_1_3_remaining: remaining hole upstream of infra_1_3_assemble | `theorem_14_5` |
| done | `infra_1_3_setup` | infra | theorem_1_3: setup / hypotheses / standing conventions |  |
| provisional | `theorem_1_2` | goal | Thm 1.2 | `infra_1_2_assemble` |
| provisional | `theorem_1_3` | goal | Thm 1.3 | `infra_1_3_assemble` |

### Section 2

| Status | Node | Kind | Label | Blocked by |
|---|---|---|---|---|
| done | `lemma_2_1` | goal | Thm 2.1 |  |
| done | `lemma_2_2` | goal | Thm 2.2 |  |
| done | `lemma_2_5` | goal | Thm 2.5 |  |
| done | `proposition_2_3` | goal | Thm 2.3 |  |
| done | `theorem_2_6` | goal | Thm 2.6 |  |

### Section 3

| Status | Node | Kind | Label | Blocked by |
|---|---|---|---|---|
| done | `lemma_3_10` | goal | Thm 3.10 |  |
| done | `lemma_3_2` | goal | Thm 3.2 |  |
| done | `lemma_3_3` | goal | Thm 3.3 |  |
| done | `lemma_3_4` | goal | Thm 3.4 |  |
| done | `lemma_3_6` | goal | Thm 3.6 |  |
| done | `lemma_3_7` | goal | Thm 3.7 |  |
| done | `lemma_3_8` | goal | Thm 3.8 |  |
| done | `proposition_3_9` | goal | Thm 3.9 |  |
| done | `theorem_3_11` | goal | Thm 3.11 |  |
| done | `theorem_3_5` | goal | Thm 3.5 |  |

### Section 4

| Status | Node | Kind | Label | Blocked by |
|---|---|---|---|---|
| done | `fid_46_packaging` | fid | fid_46_packaging |  |
| done | `infra_countable_back_and_forth` | infra | Infra: ω back-and-forth → iso |  |
| done | `infra_pair_coloring_glue` | infra | Infra: pair-color glue |  |
| done | `infra_rank_slice` | infra | Infra: rank-slice V_β |  |
| done | `infra_relcode_joint_canonical` | infra | Infra: RelCode ⇒ joint canon |  |
| done | `infra_relcode_orbit_record` | infra | Infra: RelCode = orbit record |  |
| done | `infra_stable_diagram_realize` | infra | Infra: D.same ⇒ strong map |  |
| done | `infra_type_u_witness_set` | infra | Infra: Type-u witness set |  |
| done | `infra_zeta_model_existence` | infra | Infra: ∃ model size ζ |  |
| done | `lemma_4_1` | goal | Thm 4.1 |  |
| done | `lemma_4_10` | goal | Lem 4.10 |  |
| done | `lemma_4_5` | goal | Lem 4.5 |  |
| done | `lemma_4_6` | goal | Lem 4.6 |  |
| done | `lemma_4_7` | goal | Lem 4.7 |  |
| done | `proposition_4_2` | goal | Thm 4.2 |  |
| done | `proposition_4_3` | goal | Prop 4.3 |  |
| done | `proposition_4_8` | goal | Prop 4.8 |  |
| done | `proposition_4_9` | goal | Prop 4.9 |  |
| done | `theorem_4_11` | goal | Thm 4.11 |  |

### Section 5

| Status | Node | Kind | Label | Blocked by |
|---|---|---|---|---|
| done | `TermTemplate.FiniteSupport.withFixedSupport` | goal | Prop 5.7 proof: split labels over J make H ↦ F(J ⊕ₗ H) a finite-support term template (Def 5.2(2) term data for the named template; splitPattern, splitPos_pair) |  |
| done | `WorkingScheme.isWorkingPackageCore_withTemplate` | goal | Prop 5.7 proof: replacing the template (withTemplate) keeps the four non-presentation clauses; the named scheme gets template F.withFixedSupport I0 |  |
| done | `exists_split` | goal | Prop 5.7 proof: every increasing list on J ⊕ₗ H splits as fixed J-positions then H-positions (SplitLabel, splitPos, splitPos_strictMono, sumLexEmbedRight_splitPos); first piece of the split-label finite supports of F(J+H) |  |
| done | `fid_523_natural_term_diagrams` | fid | fid_523_natural_term_diagrams |  |
| done | `fid_52_exhaustion_chain` | fid | Def 5.2(4) exhaustion: ℕ-chain form (paper 2389) |  |
| done | `fid_52_presentation_clause` | fid | fid_52_presentation_clause |  |
| done | `infra_55_enumerate_added` | infra | Infra: enumerate added |  |
| done | `infra_55_one_point_cut` | infra | Infra: one-point cut |  |
| done | `infra_55_pattern_realize` | infra | Infra: pattern realize |  |
| done | `infra_57_named_term_presentations` | infra | Prop 5.7 presentation clause for named scheme |  |
| done | `infra_eligible_reclass` | infra | Infra: eligible reclass T |  |
| done | `infra_named_working_package` | infra | Infra: named package xfer |  |
| done | `infra_named_working_scheme` | infra | Infra: named WorkingScheme |  |
| done | `infra_single_model_package` | infra | Infra: single-model package |  |
| done | `infra_single_model_scheme` | infra | Infra: single-model WorkingScheme |  |
| done | `infra_template_fixed_support` | infra | Infra: template F(J+H) |  |
| done | `lemma_5_4` | goal | Lem 5.4 |  |
| done | `lemma_5_5` | goal | Lem 5.5 |  |
| done | `proposition_5_6` | goal | Prop 5.6 |  |
| done | `proposition_5_7` | goal | Prop 5.7 |  |
| done | `proposition_5_8` | goal | Prop 5.8 |  |
| done | `proposition_5_9` | goal | Prop 5.9 |  |
| done | `splitRealize_map` | goal | Prop 5.7 proof: split-label realization in F(J ⊕ₗ H) is surjective (splitRealize_surjective) and substitution along H ↪o H' is F(id ⊕ f) (splitRealize_map) |  |

### Section 6

| Status | Node | Kind | Label | Blocked by |
|---|---|---|---|---|
| done | `audit_free_from_vacuous` | audit | Audit: untied IsFreeFrom vacuous |  |
| done | `corollary_6_16` | goal | Cor 6.16 |  |
| done | `corollary_6_7` | goal | Cor 6.7 |  |
| done | `fid_615_arbitrary_strip` | fid | Proposition 6.15 at the paper's strength: an arbitrary fresh convex strip (arbitrary arrangement of countably many disjoint convex level-size substrips) inserted into J; every same-level extension of P.E(J) embeds strongly into P.E(J+) over P.E(J) |  |
| done | `fid_67_general_package` | fid | Sections 6.15–7.13 package (Path A scope) |  |
| done | `general_lemma_6_1_scheme` | goal | Lemma 6.1 for a working scheme (with specified maps) |  |
| done | `general_proposition_6_12_scheme` | goal | Prop 6.12 (products of bounded types), arbitrary working scheme |  |
| done | `general_theorem_6_10_scheme` | goal | Thm 6.10 (scheme): stationary free extension, mixed levels |  |
| done | `infra_610_chart_of_B` | infra | E5a chart of B |  |
| done | `infra_610_chart_prescriptions` | infra | Infra: E5 chart prescriptions on B |  |
| done | `infra_610_chart_support` | infra | E5c chart support |  |
| done | `infra_610_choose_chi` | infra | E5a choose chi |  |
| done | `infra_610_closed_level` | infra | Infra: ClosedLevel for P.g |  |
| done | `infra_610_free_root` | infra | E5a empty-good free-root |  |
| done | `infra_610_galois_tests_of_placement` | infra | Infra: E7 Galois diagram tests |  |
| done | `infra_610_hPlace_empty` | infra | place_z: empty hPlace z~qPres0 |  |
| done | `infra_610_hPlace_full` | infra | place_z: full hPlace joint |  |
| done | `infra_610_isFreeLift_same_galois` | infra | E5 restore SameGaloisType in IsFreeLift |  |
| done | `infra_610_majority_matches_root` | infra | E5d match majority to placed root |  |
| done | `infra_610_majority_of_placement` | infra | Infra: majority clause after placement |  |
| done | `infra_610_majority_prescription` | infra | Infra: majority prescriptions on chart of B |  |
| done | `infra_610_majority_qPres` | infra | E5b majority qPres |  |
| done | `infra_610_move_query` | infra | Infra: move query B→A over sequence |  |
| done | `infra_610_moved_majority` | infra | E5d moved majority |  |
| done | `infra_610_param_freeing_qPres` | infra | E5b param-freeing qPres |  |
| done | `infra_610_place_on_B` | infra | Infra: place majority on chart of B |  |
| done | `infra_610_place_prescriptions` | infra | Infra: E6 Lem 6.4 place prescriptions |  |
| done | `infra_610_place_z_as_free_lift` | infra | E6 Lem 6.4 / Thm 6.6 p vs chartRoot |  |
| done | `infra_610_place_z_prop49` | infra | place_z: Prop 4.9 z/hPlace package |  |
| done | `infra_610_placement_mu_hull` | infra | E6 μ-hull of chart∪z in E(J) |  |
| done | `infra_610_placement_root_on_B` | infra | E6 Lem 6.4 placement root on B |  |
| done | `infra_610_placement_saturate_to_B` | infra | E6 saturate Prop 4.9 placement into B |  |
| done | `infra_610_pull_root_agrees_free_ref` | infra | E6 pull-root free via AgreeOn vs r0 |  |
| done | `infra_610_pull_z_to_B` | infra | E6 pull zN into B via empty exists_transport |  |
| done | `infra_610_qPres_inl_matches_empty` | infra | place_z: qPres head ~ empty via hcoh |  |
| done | `infra_610_reflect_joint_eB` | infra | place_z: reflect joint E(I)→B |  |
| done | `infra_610_reflected_matches_chartRoot` | infra | E5 glue: reflected vs chartRoot |  |
| done | `infra_610_root_galois` | infra | E5e placed-root galois |  |
| done | `infra_610_root_majority` | infra | E5d root majority |  |
| done | `infra_610_same_galois` | infra | Infra: SameGaloisType for free lift |  |
| done | `infra_610_same_galois_tests_chartRoot` | infra | E7 glue: chartRoot Galois tests |  |
| done | `infra_610_tied_free_lift` | infra | Infra 6.10 tied free lift |  |
| done | `infra_610_transport_joint` | infra | E6 per-param transport joint into B |  |
| done | `infra_610s_exist` | infra | Thm 6.10 (scheme): existence of the tied free lift |  |
| done | `infra_610s_move_mixed` | infra | Thm 6.10 (scheme): moving a bounded query into A |  |
| done | `infra_610s_ta_answer` | infra | Thm 6.10 (scheme): the majority answer is independent of the move |  |
| done | `infra_610s_ta_chart` | infra | Thm 6.10 (scheme): B has a well-ordered padded chart |  |
| done | `infra_610s_ta_good` | infra | Thm 6.10 (scheme): a long sequence has a good row on each query |  |
| done | `infra_610s_ta_move` | infra | Thm 6.10 (scheme): move a query of B into A over the whole sequence |  |
| done | `infra_610s_ta_place` | infra | Thm 6.10 (scheme): Lemma 6.4 realizes the majority prescriptions on a well-ordered chart of B |  |
| done | `infra_610s_tied_at` | infra | Thm 6.10 (scheme): majority placement over B |  |
| done | `infra_610s_unique` | infra | Thm 6.10 (scheme): two tied free lifts have one type |  |
| done | `infra_611_tied` | infra | Lemma 6.11 same level (tied average criterion) |  |
| done | `infra_611_tied_mixed` | infra | Lemma 6.11 mixed levels nu < mu (tied) |  |
| done | `infra_612_exists_level_copy` | infra | Level-mu copy of a tuple hosted at any level (direct witness) |  |
| done | `infra_612_exists_level_copy_arrow` | infra | Level-mu copy of a tuple with its arrow into the original host |  |
| done | `infra_612_finiteLevel_copy` | infra | A level-mu copy of a finite product (partial products mu-types) is one |  |
| done | `infra_612_finiteLevel_exists` | infra | Level-form finite products exist (soundness of 6.12 (5),(6)) |  |
| done | `infra_612_galois_trans_cross_level_of_base_end` | infra | Galois transitivity through a mu-level middle, one end at mu |  |
| done | `infra_612_galois_trans_last_base` | infra | Galois transitivity with the last host at mu (first and middle any level) |  |
| done | `infra_612_galois_trans_mid_any` | infra | Galois transitivity with ends at mu, middle host at any level |  |
| done | `infra_612_isProductTied_copy` | infra | A level-mu copy of a tied product is a tied product |  |
| done | `infra_612_same_galois_left_large` | infra | Thm 6.6 testing criterion with the first host at any level |  |
| done | `infra_612_tiedFreeMixed_copy` | infra | A level copy of a tied free lift is a tied free lift |  |
| done | `infra_612_tied_assoc` | infra | Prop 6.12 (4) associativity (tied) |  |
| done | `infra_612_tied_assoc_copies` | infra | Associativity for level-mu copies of triple products |  |
| done | `infra_612_tied_assoc_level_joints` | infra | Prop 6.12 (4) associativity, products at A's level (tied) |  |
| done | `infra_612_tied_base_change` | infra | Prop 6.12 (7) base change (p⊗q)^B = p_B⊗q^B (tied) |  |
| done | `infra_612_tied_base_change_copies` | infra | Base change for level-mu' copies |  |
| done | `infra_612_tied_base_change_level_joints` | infra | Prop 6.12 (7) base change, joints at base levels (tied) |  |
| done | `infra_612_tied_exists` | infra | Prop 6.12 (1) existence of tied product |  |
| done | `infra_612_tied_exists_witness_aux` | infra | Tied product witness with free lift at level mu |  |
| done | `infra_612_tied_finite` | infra | Prop 6.12 (5,6) finite products: permutation invariance and projections (tied) |  |
| done | `infra_612_tied_finite_perm_level` | infra | Prop 6.12 (5) permutation invariance, products at A's level (tied) |  |
| done | `infra_612_tied_finite_proj_level` | infra | Prop 6.12 (6) projections, products at A's level (tied) |  |
| done | `infra_612_tied_indep_copies` | infra | Prop 6.12 (2) independence for mu-level copies of joints (tied) |  |
| done | `infra_612_tied_indep_level_joints` | infra | Prop 6.12 (2) independence, joints at A's level (tied) |  |
| done | `infra_612_tied_indep_same_level` | infra | Prop 6.12 (2) independence, single level (tied) |  |
| done | `infra_612_tied_independence` | infra | Prop 6.12 (2) independence of choices (tied) |  |
| done | `infra_612_tied_symm_copies` | infra | Symmetry for level-mu copies of joints at any levels |  |
| done | `infra_612_tied_symm_core` | infra | Symmetry core (diagram-form joint hypotheses) |  |
| done | `infra_612_tied_symm_level_joints` | infra | Prop 6.12 (3) symmetry, joints at A's level (tied) |  |
| done | `infra_612_tied_symmetry` | infra | Prop 6.12 (3) symmetry p⊗q = q⊗p (tied) |  |
| done | `infra_612s_assoc` | infra | Prop 6.12 (scheme): associativity (actual µ-types) |  |
| done | `infra_612s_base_change` | infra | Prop 6.12 (scheme): base change (p ⊗ q)^B = p_B ⊗ q^B across levels |  |
| done | `infra_612s_exist` | infra | Prop 6.12 (scheme): existence of p ⊗ q |  |
| done | `infra_612s_indep` | infra | Prop 6.12 (scheme): independence of choices (actual µ-types) |  |
| done | `infra_612s_perm` | infra | Prop 6.12 (scheme): permutation invariance of finite products |  |
| done | `infra_612s_proj` | infra | Prop 6.12 (scheme): finite products commute with coordinate projections |  |
| done | `infra_612s_symm` | infra | Prop 6.12 (scheme): symmetry (actual µ-types) |  |
| done | `infra_613_freeFrom_trans` | infra | Infra: IsFreeFrom transitivity |  |
| done | `infra_613s_bounded` | infra | Prop 6.13 (scheme): local character at a bounded query size |  |
| done | `infra_613s_local` | infra | Prop 6.13 (scheme): local character, free from some stage |  |
| done | `infra_613s_trans` | infra | Prop 6.13 (scheme): transitivity of tied freeness |  |
| done | `infra_613s_trap` | infra | Prop 6.13 (scheme): long sequence trapped in one stage |  |
| done | `infra_613s_upto` | infra | Prop 6.13 (scheme): testing reduction for tied freeness |  |
| done | `infra_615_terminal` | infra | Infra: terminal fresh strip |  |
| done | `infra_615s_level_iso` | infra | Prop 6.15 (scheme, presentation-invariant form): F(J) ≅ any object at its level |  |
| done | `infra_61s_profile_card` | infra | Lemma 6.1 (scheme): at most χ profiles |  |
| done | `infra_61s_profile_embed` | infra | Lemma 6.1 (scheme): one profile = order embedding fixing P |  |
| done | `infra_61s_same_profile_diag` | infra | Lemma 6.1 (scheme): one profile = one diagram |  |
| done | `infra_67s_amalgam_at_mu` | infra | Cor 6.7 (scheme): a level-µ amalgam of A → B (level ν) and A → N over A |  |
| done | `infra_67s_chart_suborder` | infra | Cor 6.7 (scheme): chart N ≅ G(µ), a presentation suborder G(S), |S| = ν, receiving A |  |
| done | `infra_67s_realize_back` | infra | Cor 6.7 (scheme): saturation at µ returns the amalgam to N |  |
| done | `infra_67s_realize_larger` | infra | Cor 6.7 (scheme): realization into a larger level |  |
| done | `infra_67s_strip_embed` | infra | Cor 6.7 (scheme): Prop 6.15 at the source level ν for a strip appended after J |  |
| done | `infra_69_anchor_bound` | infra | Infra: anchor bound |  |
| done | `infra_69_assemble` | infra | Infra: assemble approx seq |  |
| done | `infra_69_chart_iso` | infra | Infra: chart iso |  |
| done | `infra_69_choose_supports` | infra | Infra: choose supports |  |
| done | `infra_69_copy_cluster` | infra | Infra: copy cluster |  |
| done | `infra_69_cut_clusters` | infra | Infra: cut clusters |  |
| done | `infra_69_diagram_transport` | infra | Infra: diagram transport |  |
| done | `infra_69_disjoint_regions` | infra | Infra: disjoint regions |  |
| done | `infra_69_finitary_exceptions` | infra | Infra: finitary exceptions |  |
| done | `infra_69_hit_bound` | infra | Infra: hit bound |  |
| done | `infra_69_include_shared` | infra | Infra: include shared |  |
| done | `infra_69_interpret_copies` | infra | Infra: interpret copies |  |
| done | `infra_69_lem61_off_hits` | infra | Infra: Lem 6.1 off hits |  |
| done | `infra_69_no_internal_hits` | infra | Infra: no internal hits |  |
| done | `infra_69_off_hit_diagramEq` | infra | Infra: off-hit DiagramEq |  |
| done | `infra_69_pad_count` | infra | Infra: down-set profile count |  |
| done | `infra_69_pad_downset` | infra | Infra: down-set profile code |  |
| done | `infra_69_pad_exists_closed` | infra | Infra: recursion-closed levels |  |
| done | `infra_69_pad_obstruction` | infra | Infra: padded profile obstruction |  |
| done | `infra_69_pad_recursion` | infra | Infra: σ⁺ profile recursion |  |
| done | `infra_69_pad_recursion_closed` | infra | Infra: recursion below the level |  |
| done | `infra_69_pad_stage_card` | infra | Infra: σ⁺ stage cardinals |  |
| done | `infra_69_place_on_fills` | infra | Infra: place on cut-filling chart |  |
| done | `infra_69_place_type` | infra | Infra: place type |  |
| done | `infra_69_present_padded` | infra | Infra: present padded |  |
| done | `infra_69_recursion_tail` | infra | Infra: recursion-closed tail |  |
| done | `infra_69_richness_arity` | infra | Infra: richness arity |  |
| done | `infra_69_separators` | infra | Infra: separators |  |
| done | `infra_69_shared_supports` | infra | Infra: shared supports |  |
| done | `infra_69_slot_assignment` | infra | Infra: slot assignment |  |
| done | `infra_69_subtuple_uniform` | infra | Infra: subtuple uniform |  |
| done | `infra_69_transfer_tuple` | infra | Infra: push occurrences |  |
| done | `infra_69_uniformity_bounds` | infra | Infra: uniformity bounds |  |
| done | `infra_69_whole_block_diff` | infra | Infra: whole-block diff |  |
| done | `infra_69s_exists_seq` | infra | Lemma 6.9 (scheme): long approximation sequences |  |
| done | `infra_78_copies_persist_at_limits` | infra | Prop 7.8: copies persist over X_i at cf > lambda limits |  |
| done | `infra_78_tied_local_character` | infra | Tied local character + base monotonicity (Prop 6.13 tied form) |  |
| done | `lemma_6_1` | goal | Lem 6.1 |  |
| done | `lemma_6_11` | goal | Lem 6.11 |  |
| done | `lemma_6_14` | goal | Thm 6.14 |  |
| done | `lemma_6_17` | goal | Lem 6.17 |  |
| done | `lemma_6_4` | goal | Lem 6.4 |  |
| done | `lemma_6_5` | goal | Lem 6.5 |  |
| done | `lemma_6_9` | goal | Lem 6.9 |  |
| done | `proposition_6_12` | goal | Prop 6.12 |  |
| done | `proposition_6_13` | goal | Prop 6.13 |  |
| done | `proposition_6_15` | goal | Prop 6.15 |  |
| done | `proposition_6_3` | goal | Prop 6.3 |  |
| done | `stationary_free_extension_exists` | goal | Infra: free-lift existence |  |
| done | `theorem_6_10` | goal | Thm 6.10 |  |
| done | `theorem_6_6` | goal | Thm 6.6 |  |

### Section 7

| Status | Node | Kind | Label | Blocked by |
|---|---|---|---|---|
| done | `audit_7_12_vacuous` | audit | Audit: lemma_7_12 vacuous (empty chain) |  |
| done | `fid_72_mixed_sentence` | fid | fid_72_mixed_sentence |  |
| done | `fid_75_clauses` | fid | fid_75_clauses |  |
| done | `fid_79_clauses` | fid | fid_79_clauses |  |
| done | `general_proposition_7_5_scheme_embed` | goal | Prop 7.5(1) (any scheme) embedding |  |
| done | `general_proposition_7_5_scheme_product_free` | goal | Prop 7.5 (3) (scheme): product with the mark gives freeness over Y |  |
| done | `general_proposition_7_8_scheme` | goal | Prop 7.8 (arbitrary working scheme) |  |
| done | `general_theorem_7_13_scheme` | goal | Theorem 7.13, arbitrary working scheme |  |
| done | `general_theorem_7_9_scheme` | goal | Theorem 7.9 (any working scheme) |  |
| done | `general_theorem_7_9_scheme_exists` | goal | 7.9 (any scheme) existence |  |
| done | `infra_711_induction` | infra | Lemma 7.11 induction assembly |  |
| done | `infra_711_limit` | infra | Lemma 7.11 limit step |  |
| done | `infra_711_successor` | infra | Lemma 7.11 successor step |  |
| done | `infra_711_tied_chain` | infra | Def 7.10 tied list-linked witnessing chain |  |
| done | `infra_712_free_marks` | infra | 7.12(1) freeness of marks |  |
| done | `infra_712_free_step` | infra | 7.12(1) one freeness step |  |
| done | `infra_712_limit` | infra | 7.12(1) limit step |  |
| done | `infra_712_prechain` | infra | 7.12(1) pre-chain construction |  |
| done | `infra_712_products` | infra | 7.12(1) products of b_i with earlier marks |  |
| done | `infra_712_products_L` | infra | 7.12(1) products in the list: b_i tied-product with finite earlier selections |  |
| done | `infra_712_products_level` | infra | 7.12: plain finite tied products -> level products |  |
| done | `infra_712_products_transfer` | infra | Tied products transfer along level Galois identifications + chain-to-list glue |  |
| done | `infra_712_recursion` | infra | 7.12(1) recursion assembly |  |
| done | `infra_712_succ` | infra | 7.12(1) successor step |  |
| done | `infra_712_trans_level` | infra | Galois transitivity, all hosts at the level, any index size |  |
| done | `infra_712b_chain_succ` | infra | 7.12(2) bounded: successor step of the common-object recursion for bounded entries |  |
| done | `infra_712b_free_pull` | infra | 7.12(2) bounded: free_pull for a bounded entry |  |
| done | `infra_712u_base` | infra | 7.12(2) base of the common objects: first stage maps back onto A |  |
| done | `infra_712u_chain_succ` | infra | 7.12(2) successor step in chain form (both witnessing chains) |  |
| done | `infra_712u_common` | infra | 7.12(2): common level-mu object receiving both chains' last stages, identifying marks |  |
| done | `infra_712u_common_long` | infra | 7.12(2) common object for lists with |delta| > mu (total length <= mu, so all but <= mu entries empty) |  |
| done | `infra_712u_common_short` | infra | 7.12(2) common object for lists with |delta| <= mu |  |
| done | `infra_712u_good` | infra | 7.12(2) common-object recursion valid at every stage |  |
| done | `infra_712u_limit` | infra | 7.12(2) limit: arrows out of a continuous stage factor through the directed union |  |
| done | `infra_712u_limit_finish` | infra | 7.12(2) validity at a limit from any packed limit; onto steps pass to limits |  |
| done | `infra_712u_marks` | infra | 7.12(2): two witnessing chains' marks have the same type |  |
| done | `infra_712u_nontriv_card` | infra | 7.12(2) at most mu nontrivial indices for a list of total length <= mu |  |
| done | `infra_712u_nontrivial_card` | infra | 7.12(2) at most mu non-surjective successor steps in a level-mu witnessing chain |  |
| done | `infra_712u_packed` | infra | 7.12(2) packed successor and limit steps (arrows as carrier functions + IsArr predicate) |  |
| done | `infra_712u_packed_limit_cofinal` | infra | 7.12(2) packed limit over a cofinal set of at most mu earlier stages |  |
| done | `infra_712u_packed_limit_stable` | infra | 7.12(2) stable limit: system constant from some b < k keeps N_b |  |
| done | `infra_712u_reduce` | infra | 7.12 assembled from the marks statement |  |
| done | `infra_712u_step` | infra | 7.12(2) successor comparison: b_i and the common free lift c have the same type over M_i |  |
| done | `infra_712u_succ` | infra | 7.12(2) successor of the common objects N_j (both chains, marks identified) |  |
| done | `infra_712u_trivial_R` | infra | 7.12(2) trivial successor step (empty entry, onto steps): keep N |  |
| done | `infra_713_continuity` | infra | Thm 7.13 (2) level-wise |  |
| done | `infra_713_continuity_same_level` | infra | Thm 7.13 (2), same-level case mu' = mu |  |
| done | `infra_713_continuity_up` | infra | Thm 7.13 (2), levels mu' > mu |  |
| done | `infra_713_continuity_up_of_pi_mixed` | infra | 7.13(2) at mu' > mu from (1b) across levels |  |
| done | `infra_713_finite_base_change` | infra | Finite tied product (level) under tied free base change |  |
| done | `infra_713_finite_base_change_mixed` | infra | Finite level tied product under mixed tied free base change |  |
| done | `infra_713_finite_continuity_level` | infra | Finite tied continuity from the bottom stage, level form |  |
| done | `infra_713_lift` | infra | Thm 7.13 (1b) level-wise |  |
| done | `infra_713_lift_det` | infra | Thm 7.13 (1b-ii): tied free lift determined by finite data |  |
| done | `infra_713_lift_pi` | infra | Thm 7.13 (1b-i): tied free lift of a PI list is PI |  |
| done | `infra_713_lift_pi_mixed` | infra | Thm 7.13 (1b) across levels: mixed tied free lift of a PI list is PI |  |
| done | `infra_713_pi_core` | infra | Finite products from tied free factor/selection lifts |  |
| done | `infra_713_productTied_base_change` | infra | Binary tied product under tied free base change (level) |  |
| done | `infra_713_productTied_base_change_mixed` | infra | Binary tied product under mixed tied free base change |  |
| done | `infra_713_productTied_congr_joint` | infra | Tied product: replace joint by a same-Galois level joint |  |
| done | `infra_713_realize` | infra | Thm 7.13 (3) level-wise |  |
| done | `infra_713_realize_finite` | infra | Thm 7.13 (3) for a finite list |  |
| done | `infra_713_realize_infinite` | infra | Thm 7.13 (3) for an infinite list (bounded marks) |  |
| done | `infra_713_realize_of_general` | infra | Thm 7.13 (3) from general Thm 7.9 |  |
| done | `infra_713_tiedFreeMixed_base_sameGalois` | infra | Source transfer of mixed tied freeness along SameGaloisType |  |
| done | `infra_713_tiedFree_of_finite` | infra | Tied freeness of a bounded PI list from its finite subtuples |  |
| done | `infra_713_tiedFree_reindex` | infra | Finite projections of tied free lifts are tied free lifts |  |
| done | `infra_713_tiedFree_reindex_mixed` | infra | Finite projections of mixed tied free lifts |  |
| done | `infra_713_tied_exists_level` | infra | Existence of a tied product with level joint |  |
| done | `infra_713_tied_move_mixed` | infra | Mixed tied move (query copy over an approximation sequence, mu -> mu') |  |
| done | `infra_713_unique_long` | infra | Thm 7.13 (1a) for |delta| > mu (bounded total) |  |
| done | `infra_713_unique_short` | infra | Thm 7.13 (1a) for |delta| <= mu |  |
| done | `infra_713s_cf_project` | infra | Thm 7.13 continuity: finite projections of a tied free lift |  |
| done | `infra_713s_cf_project_mixed` | infra | Thm 7.13 (scheme): finite projections of tied free lifts, mixed levels |  |
| done | `infra_713s_cont_finite` | infra | Thm 7.13 continuity: finite sublists tied free at the union |  |
| done | `infra_713s_cont_whole` | infra | Thm 7.13 continuity: finite data determine the whole lift |  |
| done | `infra_713s_continuity` | infra | Theorem 7.13 (2), arbitrary scheme |  |
| done | `infra_713s_finite_base_change` | infra | Thm 7.13 (scheme): base change of level finite products |  |
| done | `infra_713s_finite_base_change_mixed` | infra | Thm 7.13 (scheme): base change of level finite products, mixed levels |  |
| done | `infra_713s_finite_to_level` | infra | Thm 7.13 (scheme): plain finite products are level products on level copies |  |
| done | `infra_713s_lift` | infra | Theorem 7.13 (1b), arbitrary scheme |  |
| done | `infra_713s_lift_det` | infra | Thm 7.13 (scheme): the lift is determined by its finite projections |  |
| done | `infra_713s_lift_proj` | infra | Thm 7.13 (scheme): finite projections of the lift are products |  |
| done | `infra_713s_lift_proj_mixed` | infra | Thm 7.13 (scheme): finite projections of a tied free lift are products, mixed levels |  |
| done | `infra_713s_unique` | infra | Theorem 7.13 (1a), arbitrary scheme |  |
| done | `infra_713s_wf_claim` | infra | Lemma 7.11 (scheme, pre-chain): induction on the stage |  |
| done | `infra_713s_wf_first` | infra | Lemma 7.11 (scheme): first stage |  |
| done | `infra_713s_wf_limit` | infra | Lemma 7.11 (scheme): limit stage |  |
| done | `infra_713s_wf_products` | infra | Lemma 7.12(1) (scheme): products of a mark with earlier marks |  |
| done | `infra_713s_wf_sc_bc` | infra | Lemma 7.11 (scheme): successor, free base change of x ⊗ b_i |  |
| done | `infra_713s_wf_sc_pair` | infra | Lemma 7.11 (scheme): successor, finite product rules for (x, b_i) |  |
| done | `infra_713s_wf_sc_prod` | infra | Lemma 7.11 (scheme): successor, product over M_i |  |
| done | `infra_713s_wf_step` | infra | Lemma 7.12(1) (scheme): one freeness step |  |
| done | `infra_713s_wf_succ` | infra | Lemma 7.11 (scheme): successor stage |  |
| done | `infra_713s_witness` | infra | Lemma 7.12 (scheme): witnessing chains exist |  |
| done | `infra_713s_witness_unique` | infra | Lemma 7.12 (scheme): witnessed lists have one whole type |  |
| done | `infra_713s_wp_list` | infra | Lemma 7.12(1) (scheme): products in the list |  |
| done | `infra_713s_wp_transfer` | infra | Lemma 7.12(1) (scheme): transfer of tied products along Galois identifications |  |
| done | `infra_713s_wt_free` | infra | Lemma 7.12(1) (scheme): freeness of the marks |  |
| done | `infra_713s_wt_limit` | infra | Lemma 7.12(1) (scheme): limit step |  |
| done | `infra_713s_wt_prechain` | infra | Lemma 7.12(1) (scheme): the pre-chain in a common ambient |  |
| done | `infra_713s_wt_succ` | infra | Lemma 7.12(1) (scheme): successor step |  |
| done | `infra_713s_wu_base_R` | infra | Lemma 7.12(2) (scheme): the base state of the common-object recursion at the least stage |  |
| done | `infra_713s_wu_cof_R` | infra | Lemma 7.12(2) (scheme): the limit step by a coherent union over a cofinal set of at most µ stages |  |
| done | `infra_713s_wu_common` | infra | Lemma 7.12(2) (scheme): the common objects N_i and the final common ambient identifying every mark |  |
| done | `infra_713s_wu_good` | infra | Lemma 7.12(2) (scheme): the common-object recursion is valid at every stage |  |
| done | `infra_713s_wu_limit` | infra | Lemma 7.12(2) (scheme): limit step of the common objects (coherent unions) |  |
| done | `infra_713s_wu_limit_finish` | infra | Lemma 7.12(2) (scheme): a limit state receiving both stages, from coherent arrows at earlier stages |  |
| done | `infra_713s_wu_long` | infra | Lemma 7.12(2) (scheme): the common objects for chains with |δ| > µ (empty entries; onto steps keep the common object) |  |
| done | `infra_713s_wu_nonsurj_card` | infra | Lemma 7.12(2) (scheme): a chain of total size < µ has at most µ non-onto steps at a vertex |  |
| done | `infra_713s_wu_nontriv_card` | infra | Lemma 7.12(2) (scheme): at most µ indices are nontrivial (nonempty entry or a non-onto step on either chain) |  |
| done | `infra_713s_wu_recursion` | infra | Lemma 7.12(2) (scheme): the common object for chains of any length (the recursion at the last stage) |  |
| done | `infra_713s_wu_short` | infra | Lemma 7.12(2) (scheme): the common objects for chains with |δ| ≤ µ (recursion: successor and limit steps) |  |
| done | `infra_713s_wu_stable_R` | infra | Lemma 7.12(2) (scheme): the limit step where the common object is eventually constant (retained) |  |
| done | `infra_713s_wu_stable_side` | infra | Lemma 7.12(2) (scheme): one chain side of a limit where the common object is eventually constant |  |
| done | `infra_713s_wu_succ` | infra | Lemma 7.12(2) (scheme): successor step of the common objects (free lift over N_i, two amalgamations identifying the marks with c) |  |
| done | `infra_713s_wu_succ_R` | infra | Lemma 7.12(2) (scheme): the successor step of the packed common-object recursion |  |
| done | `infra_713s_wu_trivial_R` | infra | Lemma 7.12(2) (scheme): at a trivial successor (empty entry, onto steps) the common object is retained |  |
| done | `infra_72_marginal_galois` | infra | Lem 7.2 marginal Galois type along the move |  |
| done | `infra_72_mixed_differing_test` | infra | Lemma 7.2 mixed: testing over B at an eligible level (no recursion closure at B) |  |
| done | `infra_72_mixed_level` | infra | Lemma 7.2 last sentence: clause 2 with A at a smaller eligible level than B |  |
| done | `infra_72_mixed_tied_unique` | infra | Lemma 7.2 mixed: uniqueness of mixed tied-free extensions over B, bounds at the level of A |  |
| done | `infra_72_over_B_isolation` | infra | Infra 7.2 over-B isolation |  |
| done | `infra_72_tied_of_isolated_scheme` | infra | Lem 7.2 tied extension on a scheme |  |
| done | `infra_72_tied_of_isolated_scheme_pos` | infra | Lem 7.2 tied extension with extra points |  |
| done | `infra_72s_mi_over_A` | infra | Lem 7.2(2) Moreover, mixed, any scheme: competitor read over A |  |
| done | `infra_72s_mixed_answer` | infra | Lem 7.2 mixed (scheme): answer in the sections carried back to the host of qB |  |
| done | `infra_72s_mixed_ext` | infra | Lem 7.2 mixed (scheme): extension hypothesis read in the level-ν sections |  |
| done | `infra_72s_mixed_isolated` | infra | Lem 7.2(2) Moreover clause, mixed-level form, any scheme |  |
| done | `infra_72s_mixed_marg` | infra | Lem 7.2 mixed (scheme): marginal tp(u/B) = tp(u/A)_{B^fr} read in the level-ν sections |  |
| done | `infra_72s_mixed_move` | infra | Lem 7.2 mixed (scheme): a query from B read in a level-ν section B₀ |  |
| done | `infra_72s_tied_of_isolated_mixed` | infra | Lem 7.2(2) mixed-level form, any scheme |  |
| done | `infra_73_alt2_tied_marginal` | infra | Infra 7.3 alt2 tied marginal |  |
| done | `infra_73_block_restriction` | infra | Infra 7.3 block restriction |  |
| done | `infra_73_tied_of_isolated` | infra | Infra 7.3 tied of isolated |  |
| done | `infra_73s_alt2_exists` | infra | Prop 7.3 (scheme): exhaustiveness — no fragment of size ≤ h(σ) gives alternative 2 (block restriction) |  |
| done | `infra_73s_alt2_of_block` | infra | Prop 7.3 (scheme): the second alternative from a block arrow |  |
| done | `infra_73s_block_restrict` | infra | Prop 7.3 (scheme): block restriction — fragment Z_0 and a block arrow A → A for every competitor |  |
| done | `infra_73s_br_core` | infra | Prop 7.3 (scheme): the block copy A_* → A containing the list, with equal restrictions of every competitor |  |
| done | `infra_73s_br_fix` | infra | Prop 7.3 (scheme): bounded diagram homogeneity fixes the list in the block copy |  |
| done | `infra_73s_br_moved` | infra | Prop 7.3 (scheme): q answers a test and its block-moved copy alike |  |
| done | `infra_73s_br_place` | infra | Prop 7.3 (scheme): a Lemma 6.4 placement of q over F(I) ≅ A |  |
| done | `infra_73s_br_seq` | infra | Prop 7.3 (scheme): a sublist of length (τ+ℵ₀)⁺ of an approximation list is one |  |
| done | `infra_73s_exclusive` | infra | Prop 7.3 (scheme): exclusivity — an isolated type is not in alternative 2 |  |
| done | `infra_73s_restrict_fixed` | infra | Prop 7.3 (scheme): an arrow A → A fixing a long approximation list keeps q |  |
| done | `infra_73s_tied_of_fixed` | infra | Prop 7.3 (scheme): an arrow A → A fixing a long approximation list makes q tied free along it |  |
| done | `infra_73s_uniform_fragment` | infra | Prop 7.3 (scheme): an isolated type has an isolating fragment of size at most h(σ) |  |
| done | `infra_74_alldom_reindex` | infra | Def 7.4 all-domination reindexing |  |
| done | `infra_75_back` | infra | Prop 7.5(2) back step |  |
| done | `infra_75_back_base` | infra | 7.5 back step along the base arrow |  |
| done | `infra_75_back_beyond` | infra | 7.5 back step off the current chains |  |
| done | `infra_75_back_det` | infra | 7.5 back step determined by the match |  |
| done | `infra_75_back_edge` | infra | 7.5 back step along an edge |  |
| done | `infra_75_back_empty` | infra | 7.5 back step for an empty list |  |
| done | `infra_75_back_fresh` | infra | 7.5 back step off the base arrow |  |
| done | `infra_75_back_freshpoint` | infra | 7.5 back step at a fresh point |  |
| done | `infra_75_back_outer` | infra | 7.5 back step outside the current edges |  |
| done | `infra_75_back_pos` | infra | 7.5 back step for a nonempty list |  |
| done | `infra_75_back_walk` | infra | 7.5 back step along a chain |  |
| done | `infra_75_baf_union` | infra | Prop 7.5(2) union |  |
| done | `infra_75_equiv_family_commutes` | infra | Prop 7.5(2) family commutes with edges |  |
| done | `infra_75_equiv_family_iso` | infra | Prop 7.5(2) family isomorphism |  |
| done | `infra_75_forth` | infra | Prop 7.5(2) forth step |  |
| done | `infra_75_forth_base` | infra | 7.5 forth step along the base arrow |  |
| done | `infra_75_forth_beyond` | infra | 7.5 forth step off the current chains |  |
| done | `infra_75_forth_det` | infra | 7.5 forth step determined by the match |  |
| done | `infra_75_forth_edge` | infra | 7.5 forth step along an edge |  |
| done | `infra_75_forth_empty` | infra | 7.5 forth step for an empty list |  |
| done | `infra_75_forth_fresh` | infra | 7.5 forth step off the base arrow |  |
| done | `infra_75_forth_freshpoint` | infra | 7.5 forth step at a fresh point |  |
| done | `infra_75_forth_outer` | infra | 7.5 forth step outside the current edges |  |
| done | `infra_75_forth_pos` | infra | 7.5 forth step for a nonempty list |  |
| done | `infra_75_forth_walk` | infra | 7.5 forth step along a chain |  |
| done | `infra_75_free_eval_level` | infra | Prop 7.5(3) level: free evaluation of x on bounded tests from Y |  |
| done | `infra_75_iso_arbitrary` | infra | Prop 7.5(2) paper leaf (arbitrary W) |  |
| done | `infra_75_iso_core` | infra | Prop 7.5(2) back-and-forth |  |
| done | `infra_75_match_chain` | infra | Prop 7.5(2) match chain |  |
| done | `infra_75_match_schedule` | infra | Prop 7.5(2) match schedule |  |
| done | `infra_75_product_free_level` | infra | Prop 7.5(3) tied, actual coupling, level joints |  |
| done | `infra_75_tests_reduction` | infra | Prop 7.5(3) level: testing reduction |  |
| done | `infra_75s_base_congr` | infra | Prop 7.5(3) (scheme): tied freeness depends on the base tuple only through bounded diagrams |  |
| done | `infra_75s_embed_down` | infra | Prop 7.5(1) (scheme): the type of b' over X is the type of its preimage in the section |  |
| done | `infra_75s_embed_same` | infra | Prop 7.5(1) (scheme): recursive copy construction into a level-μ target |  |
| done | `infra_75s_embed_section` | infra | Prop 7.5(1) (scheme): level-μ section of a larger target through which X → N factors |  |
| done | `infra_75s_es_lists` | infra | Prop 7.5 proof (scheme): exhausting lists and union-to-arrow |  |
| done | `infra_75s_es_step` | infra | Prop 7.5 proof (scheme): recursion step |  |
| done | `infra_75s_pf_product` | infra | Prop 7.5 (3) (scheme): x has product with (b, c) for bounded c in Y |  |
| done | `infra_75s_pf_project` | infra | Prop 7.5 (3) (scheme): free evaluation by symmetry and projection |  |
| done | `infra_75s_pf_tests` | infra | Prop 7.5 (3) (scheme): testing theorem for tied freeness |  |
| done | `infra_75s_target_push` | infra | Prop 7.5(3) (scheme): tied freeness pushed along the host of the free lift |  |
| done | `infra_75s_type_amalgam` | infra | Prop 7.5(3) (scheme): type-identifying amalgamation at one level |  |
| done | `infra_76_arbitrary_fragment` | infra | Infra 7.6 arbitrary W descent |  |
| done | `infra_78_anchor_answers` | infra | Prop 7.8: same approximation answers on restriction (two base arrows agreeing on the anchors) |  |
| done | `infra_78_anchor_iso` | infra | Prop 7.8: bounded diagram homogeneity A ~ X carrying the anchors I_p |  |
| done | `infra_78_anchor_transport` | infra | Prop 7.8: anchor isomorphism X ~ A carrying I_p, with the same approximation answers |  |
| done | `infra_78_assembly_glue` | infra | Prop 7.8 assembly glue for p realized at the level of X |  |
| done | `infra_78_assembly_levels` | infra | Prop 7.8: level choices rho = 2^lambda, kappa > rho^+, closures at lambda, theta, sigma2 theta |  |
| done | `infra_78_assembly_levels_in` | infra | Prop 7.8 level choices inside a cofinal set of closed levels |  |
| done | `infra_78_bookkeeping_assembly` | infra | Prop 7.8: assemble R_i subset S_i along the matrix |  |
| done | `infra_78_bookkeeping_closure` | infra | Prop 7.8: bookkeeping closures R_i subset S_i |  |
| done | `infra_78_bookkeeping_req1_high_cof` | infra | Prop 7.8: closure requirement 1 at cf > lambda |  |
| done | `infra_78_bookkeeping_req2_high_cof` | infra | Prop 7.8: closure requirement 2 at cf > lambda |  |
| done | `infra_78_bookkeeping_sets_abstract` | infra | Prop 7.8: bookkeeping sets along a directed system (successor/limit) |  |
| done | `infra_78_bookkeeping_sets_construction` | infra | Prop 7.8: build R_i subset S_i along a given pair-chain |  |
| done | `infra_78_bookkeeping_sets_instantiate` | infra | Prop 7.8: instantiate bookkeeping sets on the pair-chain |  |
| done | `infra_78_bookkeeping_stage_local` | infra | Prop 7.8: stage-local bookkeeping closure for one pair |  |
| done | `infra_78_cand_coverage` | infra | Prop 7.8 recursion: candidate lists from S_i, list count, failing-list/coverage property |  |
| done | `infra_78_cardinal_closure` | infra | Prop 7.8: cardinal closure for lambda^+ steps |  |
| done | `infra_78_chain_stage_free` | infra | Def 7.7 stage hypothesis from matrix invariant (5) via cancellation |  |
| done | `infra_78_chain_union_kappa` | infra | Prop 7.8 limit step: chain unions of objects at level kappa |  |
| done | `infra_78_code_copies_bounded` | infra | Prop 7.8: bounded Lemma 6.9 copies (closure req. 2 supply) |  |
| done | `infra_78_coherent_chain_engine` | infra | Prop 7.8 recursion: generic coherent-chain engine from successor/limit operators |  |
| done | `infra_78_cross_level_galois` | infra | Cross-level Galois identification (Thm 6.6, one host above base level) |  |
| done | `infra_78_def77_at_congr` | infra | Def 7.7 at a level is invariant under Galois type |  |
| done | `infra_78_def77_bounded_marks` | infra | Def 7.7 for bounded marks at small cofinality (paper hypothesis of the general Prop 7.8) |  |
| done | `infra_78_def77_meet_of_closed` | infra | Tail meet when the Def 7.7 levels are closed |  |
| done | `infra_78_def77_tail_meet` | infra | Def 7.7 tail meets the matrix closure tail |  |
| done | `infra_78_def77_transfer_lift` | infra | Def 7.7 transfers to a mixed tied free lift |  |
| done | `infra_78_engine_matrix_instantiate` | infra | Prop 7.8 recursion: instantiate the chain engine for the rho^+ matrix |  |
| done | `infra_78_finite_continuity` | infra | Infra 7.8 finite continuity |  |
| done | `infra_78_fixed_list_eventually_free` | infra | Prop 7.8: fixed list eventually free along a chain |  |
| done | `infra_78_fodor` | infra | Pressing-down on rho^+ (Fodor) |  |
| done | `infra_78_general` | infra | General Prop 7.8: bounded mark satisfying Def 7.7, |b| <= theta |  |
| done | `infra_78_general_assembly` | infra | Prop 7.8 general: matrix assembly for bounded marks |b| <= theta |  |
| done | `infra_78_general_assembly_closed` | infra | Prop 7.8 assembly for bounded marks (closed-level Def 7.7) |  |
| done | `infra_78_general_closed` | infra | General Prop 7.8 under the closed-level reading of Def 7.7 |  |
| done | `infra_78_general_finite` | infra | Prop 7.8 general form, finite marks |  |
| done | `infra_78_general_limit_invariant` | infra | Prop 7.8 general: invariant (5) at a limit from freeness over some stage |  |
| done | `infra_78_general_of_closed_def77` | infra | General Prop 7.8 for marks with closed Def 7.7 levels |  |
| done | `infra_78_general_of_tail_meet` | infra | infra_78_general from the tail meet |  |
| done | `infra_78_general_small_cof` | infra | Prop 7.8 general: invariant (5) at matrix limits with cf(delta) <= |b| |  |
| done | `infra_78_hF_of_def77` | infra | Def 7.7 discharges the continuity oracle |  |
| done | `infra_78_iso_rename` | infra | Prop 7.8: base change of relative isolation / Galois type along a structural isomorphism X ~ A (renaming U) |  |
| done | `infra_78_isolated_stage` | infra | Prop 7.8: a stage where every list is isolated |  |
| done | `infra_78_isolated_stage_core` | infra | Prop 7.8: a stage where every cIdx-list from S_i is isolated (Fodor contradiction) |  |
| done | `infra_78_isolated_stage_padding` | infra | Prop 7.8: shorter lists at the isolated stage (padding / subtuple projection) |  |
| done | `infra_78_isolation_over_A` | infra | Prop 7.8: Lemma 7.6 at the shrink: tp(b,c/A) (in the level-lambda section U) isolated relative to b for every c in U, |c| <= theta |  |
| done | `infra_78_isolation_transfer` | infra | Prop 7.8: Lemma 7.6 transfer and A ~ X transport |  |
| done | `infra_78_lemma_7_6_mixed` | infra | Mixed-level Lemma 7.6 |  |
| done | `infra_78_limit_inv5_cocone_def77` | infra | Invariant (5) at a limit for a covering cocone under Def 7.7 |  |
| done | `infra_78_limit_invariant5` | infra | Prop 7.8 limit step: invariant (5) at limits (bounded-mark Def 7.7) |  |
| done | `infra_78_limit_pair` | infra | Prop 7.8 limit step: union pair, cocone arrows, comm square, ContAtLimits at delta |  |
| done | `infra_78_marginal_anchor` | infra | Prop 7.8: I_p still determines the marginal; tp(b/A) carried to p by the anchor isomorphism |  |
| done | `infra_78_marginal_general_level` | infra | Prop 7.8: marginal identification for p hosted above the level of X |  |
| done | `infra_78_marginal_identify_level` | infra | Prop 7.8: I_p determines the marginal; tp(b/A) carried to p (p realized at the level of X) |  |
| done | `infra_78_marginal_section` | infra | Prop 7.8: the mark computed in the level-lambda section U, over X along phi >> gu |  |
| done | `infra_78_matrix` | infra | rho^+ matrix data (Prop 7.8) |  |
| done | `infra_78_matrix_assembly_level` | infra | Prop 7.8 assembly for p realized at the level of X |  |
| done | `infra_78_matrix_bookkeeping_ops` | infra | Prop 7.8 recursion: concrete bookkeeping update Rnext and candidate-list selection cand |  |
| done | `infra_78_matrix_construction` | infra | Prop 7.8: rho^+ matrix with invariant (5) |  |
| done | `infra_78_matrix_limit_step` | infra | Prop 7.8: matrix limit step (unions, CompLaw, ContAtLimits, (5) at limits) |  |
| done | `infra_78_matrix_limit_step_def77` | infra | Prop 7.8 matrix limit step under Def 7.7 (no cofinality) |  |
| done | `infra_78_matrix_limit_step_gen` | infra | Prop 7.8 matrix limit step, cofinality hypothesis replaced by mark continuity |  |
| done | `infra_78_matrix_mark_ops` | infra | Prop 7.8 recursion: concrete successor operator and limit mark data (mark/base as plain stage data) |  |
| done | `infra_78_matrix_operators` | infra | Prop 7.8 recursion: concrete successor/limit operators for the pair-chain engine |  |
| done | `infra_78_matrix_recursion` | infra | Prop 7.8: interleaved rho^+ recursion of pairs and bookkeeping sets |  |
| done | `infra_78_matrix_successor_step` | infra | Prop 7.8: matrix successor step (nonfree extension + amalgam, invariant (5)) |  |
| done | `infra_78_mixed_level_isolation` | infra | Infra 7.8 mixed-level isolation |  |
| done | `infra_78_mixed_ls_pair` | infra | Prop 7.8: mixed Lowenheim-Skolem for pairs (closure req. 1) |  |
| done | `infra_78_nonfree_extension_tied` | infra | Prop 7.8: tied nonfree extension at a failing stage |  |
| done | `infra_78_pair_chain_matrix` | infra | Prop 7.8 recursion: plain-map/arrow conversion and pair-chain matrix from the engine |  |
| done | `infra_78_presentation_arrow` | infra | Prop 7.8: a level-kappa object X_0 with an arrow X -> X_0 |  |
| done | `infra_78_rc_inv5_all_def77` | infra | Invariant (5) at every recursion stage under Def 7.7 |  |
| done | `infra_78_rc_stage_seed` | infra | Every recursion stage with (5) carries the seed |  |
| done | `infra_78_recursion_outputs` | infra | Prop 7.8 recursion: verification of the required outputs |  |
| done | `infra_78_recursion_plumbing` | infra | Prop 7.8 recursion: transfinite plumbing over rho^+ (coherent partial matrices) |  |
| done | `infra_78_recursion_succ_stage` | infra | Prop 7.8 recursion: successor stage in pair form (identity or nonfree extension) |  |
| done | `infra_78_rnext_closure` | infra | Prop 7.8 recursion: concrete bookkeeping update Rnext (stage-local closure) and its properties |  |
| done | `infra_78_sameGalois_of_hostRel` | infra | Host relation gives same Galois type |  |
| done | `infra_78_same_level_type_amalgam` | infra | Prop 7.8: type-identifying amalgamation at kappa |  |
| done | `infra_78_seed_lift` | infra | Prop 7.8: Y_0, p0 : X_0 -> Y_0 and b0 carrying the mixed tied free lift of p in matrix mark form |  |
| done | `infra_78_seed_stage` | infra | Prop 7.8: the seed X -> X_0, Y_0 with the mixed free lift of p, R_0 = closure of iota(I_p) + b |  |
| done | `infra_78_seq_diagram_transfer` | infra | Prop 7.8: the fixed list I_p is an approximation sequence for any tuple with the same small-test diagrams |  |
| done | `infra_78_stage_transport` | infra | Prop 7.8: the seed mark and base map carried to every matrix stage |  |
| done | `infra_78_stationary_combinatorics` | infra | Prop 7.8 stationary combinatorics |  |
| done | `infra_78_theta_chain` | infra | Prop 7.8 theta-shrink: theta^+ recursion of pairs A_alpha <= U_alpha with approximation copies |  |
| done | `infra_78_theta_free_identity` | infra | Prop 7.8 theta-shrink: tied majority free-extension identity tp(b,c/X_i) = tp(b,c/A)^fr |  |
| done | `infra_78_theta_shrink` | infra | Prop 7.8: theta^+ shrink to level-lambda A <= U |  |
| done | `infra_78_theta_shrink_closure_level` | infra | Prop 7.8: the matrix level is recursion-closed at a sigma >= lambda >= theta^+ (closure hypothesis of infra_78_theta_shrink) |  |
| done | `infra_78_theta_shrink_inj` | infra | Prop 7.8 theta-shrink assembled at the recursion matrix (joint lists (b,c) without repeated entries) |  |
| done | `infra_78_theta_shrink_repeats` | infra | Prop 7.8 theta-shrink for joint lists (b,c) with repeated entries |  |
| done | `infra_78_theta_union` | infra | Prop 7.8 theta-shrink: union of a directed family of level-lambda pairs into X_i -> Y_i |  |
| done | `infra_78_tiedFreeMixed_forward` | infra | Prop 7.8: mixed tied freeness and small-test diagrams carried forward along the upper arrow of a commuting square |  |
| done | `infra_78_tiedFreeMixed_left_congr` | infra | Prop 7.8: mixed tied freeness depends only on the small-test diagrams of the restricted type |  |
| done | `infra_78_tiedFreeMixed_trans` | infra | Prop 7.8: mixed transitivity of tied freeness (seed free lift + invariant (5)) |  |
| done | `infra_78_tiedFreeMixed_trans_gen2` | infra | General mixed-mixed transitivity of tied freeness (arbitrary marks and bijections) |  |
| done | `infra_78_tiedFreeMixed_trans_mm` | infra | Mixed-mixed transitivity of tied freeness |  |
| done | `infra_78_tiedFree_cancel` | infra | Cancellation of tied freeness X -> A -> B |  |
| done | `infra_78_tiedFree_trans` | infra | Transitivity of tied freeness |  |
| done | `infra_78_tiedFree_trans_gen` | infra | Transitivity of tied freeness, general top |  |
| done | `infra_78_tied_base_mono` | infra | Tied freeness base monotonicity (part b) |  |
| done | `infra_78_tied_free_lift_mixed` | infra | Mixed-level tied free lift |  |
| done | `infra_78_tied_local_bounded` | infra | Tied local character at bounded arity (part a, bounded) |  |
| done | `infra_78_tied_restrict` | infra | Tied freeness restricts (part c) |  |
| done | `infra_78_tied_testing_reduction` | infra | Tied freeness: testing reduction to all arities |  |
| done | `infra_78_tuple_amalgam_large_cat` | infra | Thm 6.6 clause 2, large host of categorical size >= t(mu) |  |
| done | `infra_78_tuple_amalgam_large_categorical` | infra | Thm 6.6 clause 2, large host of any categorical size |  |
| done | `infra_78s_anchors` | infra | Prop 7.8 (scheme): the anchor list I_p at a sufficient testing arity |  |
| done | `infra_78s_eb_engine` | infra | Prop 7.8 (scheme): the engine of the ρ⁺ recursion — seed, successor operator and unions give the continuous matrix of stages |  |
| done | `infra_78s_eb_limit` | infra | Prop 7.8 (scheme): the limit step — unions of stages, Definition 7.7 preserves invariant (5) |  |
| done | `infra_78s_eb_matrix` | infra | Prop 7.8 (scheme): the ρ⁺ recursion — continuous pairs with bookkeeping sets and invariant (5), successor stages serving the requests of the preceding stage, and the successor dichotomy |  |
| done | `infra_78s_eb_req1` | infra | Prop 7.8 (scheme): closure requirement 1 at stages of cofinality > λ |  |
| done | `infra_78s_eb_req2` | infra | Prop 7.8 (scheme): closure requirement 2 at stages of cofinality > λ |  |
| done | `infra_78s_eb_seed` | infra | Prop 7.8 (scheme): the seed stage X_0 ≤ Y_0 with R_0 = I_p, S_0 = R_0 ∪ b |  |
| done | `infra_78s_eb_succ` | infra | Prop 7.8 (scheme): the successor step — bookkeeping closures and the dichotomy (Prop 7.3, type-identifying amalgamation) |  |
| done | `infra_78s_el_cocone` | infra | Prop 7.8 (scheme): the union pair at a limit stage of the matrix |  |
| done | `infra_78s_el_galois` | infra | Prop 7.8 (scheme): the mark keeps realizing p in the union pair |  |
| done | `infra_78s_el_inv5` | infra | Prop 7.8 (scheme): invariant (5) at a limit stage |  |
| done | `infra_78s_el_inv5_fin` | infra | Prop 7.8 (scheme): invariant (5) at a limit stage, finite mark |  |
| done | `infra_78s_el_inv5_tied` | infra | Prop 7.8 (scheme): invariant (5) at a limit stage, bounded mark with Definition 7.7 |  |
| done | `infra_78s_en_build` | infra | Prop 7.8 (scheme): the ρ⁺ recursion of pairs X_i ≤ Y_i with bookkeeping, requirements 1, 2 and the successor dichotomy |  |
| done | `infra_78s_en_levels` | infra | Prop 7.8 (scheme): the levels λ < ρ = ρ^λ, ρ⁺ < κ |  |
| done | `infra_78s_en_seed` | infra | Prop 7.8 (scheme): the seed X → X_0 ≤ Y_0 with a realization b of the tied free lift of p |  |
| done | `infra_78s_engine` | infra | Prop 7.8 (scheme): engine instantiation — levels ρ, κ, seed and the matrix X_i ≤ Y_i with requirements 1, 2 and the dichotomy |  |
| done | `infra_78s_er_local` | infra | Prop 7.8 (scheme): local character at a stage of cofinality > λ |  |
| done | `infra_78s_er_transfer` | infra | Prop 7.8 (scheme): free-extension transfer of copies to a larger base |  |
| done | `infra_78s_es_galois` | infra | Prop 7.8 (scheme): a tuple over X hosted at κ with the bounded diagrams of p has the type p (the free lift extends p) |  |
| done | `infra_78s_es_present` | infra | Prop 7.8 (scheme): the presentation arrow X → X_0 to the larger level κ |  |
| done | `infra_78s_pair` | infra | Prop 7.8 (scheme): matrix at level κ and shrink to A ≤ U |  |
| done | `infra_78s_rename_iso` | infra | Prop 7.8 (scheme): renaming U along X ≃ A keeps isolation |  |
| done | `infra_78s_return` | infra | Prop 7.8 (scheme): homogeneity return A ≃ X carrying tp(b/A) to p |  |
| done | `infra_78s_sb_chain` | infra | Prop 7.8 (scheme): the θ⁺-chain of level-λ pairs A_α ≤ U_α inside R_i, S_i, with λ copies in the chain of every bounded list from the chain |  |
| done | `infra_78s_sb_regular` | infra | Prop 7.8 (scheme): regularity of θ⁺ — at most θ stages are bounded |  |
| done | `infra_78s_sb_select` | infra | Prop 7.8 (scheme): a bounded subsequence of the copies, below the limit cardinal λ |  |
| done | `infra_78s_sb_step` | infra | Prop 7.8 (scheme): one step of the θ⁺-chain — a level-λ pair inside R_i, S_i holding the requested sets, with λ copies in its base of every bounded list from the requested top set |  |
| done | `infra_78s_sb_union` | infra | Prop 7.8 (scheme): the union pair A ≤ U of an increasing chain of level-λ pairs inside X_i ≤ Y_i |  |
| done | `infra_78s_sc_close` | infra | Prop 7.8 (scheme): the successor bookkeeping closure |  |
| done | `infra_78s_sc_dich` | infra | Prop 7.8 (scheme): the successor extension with the dichotomy |  |
| done | `infra_78s_scc_copy` | infra | Prop 7.8 (scheme): Lemma 6.9 copies of a top list |  |
| done | `infra_78s_scc_pair` | infra | Prop 7.8 (scheme): mixed Löwenheim–Skolem pairs |  |
| done | `infra_78s_sh_build` | infra | Prop 7.8 (scheme): the θ⁺-chain of level-λ pairs inside X_i ≤ Y_i and its union A ≤ U, with bounded copies of every small subtuple inside A |  |
| done | `infra_78s_sh_majority` | infra | Prop 7.8 (scheme): majority characterization of free extension at mixed level (tp(b, c/X_i) = tp(b, c/A)^fr_{X_i}) |  |
| done | `infra_78s_shrink` | infra | Prop 7.8 (scheme): shrink to a level-λ pair A ≤ U with freeness and isolation over A |  |
| done | `infra_78s_st_fodor` | infra | Prop 7.8 (scheme): one fixed failing list on a stationary set (Fodor) |  |
| done | `infra_78s_st_free` | infra | Prop 7.8 (scheme): eventual freeness of a fixed list along the matrix |  |
| done | `infra_78s_st_union` | infra | Prop 7.8 (scheme): final union X_∞ ≤ Y_∞ of the ρ⁺ matrix |  |
| done | `infra_78s_stage` | infra | Prop 7.8 (scheme): stage choice (stationary set, Fodor, local character) |  |
| done | `infra_78s_tied_base_mono` | infra | Prop 7.8 (scheme): base monotonicity of tied freeness |  |
| done | `infra_78s_tied_reindex` | infra | Prop 7.8 (scheme): tied freeness of a marked list is invariant under reindexing |  |
| done | `infra_78s_tied_restrict` | infra | Prop 7.8 (scheme): restriction of tied freeness along X → A → B |  |
| done | `infra_79_assemble` | infra | Thm 7.9 assembly from its parts |  |
| done | `infra_79_descent` | infra | Thm 7.9 descent: isolation over A descends to A' (Lemma 6.17 + mixed Lemma 7.6) |  |
| done | `infra_79_descent_bounded` | infra | Thm 7.9 descent step for a bounded mark |  |
| done | `infra_79_existence` | infra | Thm 7.9 existence: all-dominated realization of a finite p |  |
| done | `infra_79_existence_at_bounded` | infra | Thm 7.9 existence clause for a bounded mark with Def 7.7, at one level |  |
| done | `infra_79_existence_general` | infra | Thm 7.9 general existence, any host level |  |
| done | `infra_79_existence_of_parts` | infra | Thm 7.9 existence clause from its parts |  |
| done | `infra_79_general` | infra | General Thm 7.9: bounded marginal satisfying Def 7.7 (level-wise) |  |
| done | `infra_79_general_primeness` | infra | Primeness clause of general Thm 7.9 |  |
| done | `infra_79_identify` | infra | Thm 7.9 identify A' with X carrying the marginal of b to p |  |
| done | `infra_79_identify_bounded` | infra | Thm 7.9 identification step for a bounded mark |  |
| done | `infra_79_lift_isolate` | infra | Thm 7.9 lift X to a closed level lambda > nu and isolate (Prop 7.8, theta = nu) |  |
| done | `infra_79_lift_isolate_bounded` | infra | Thm 7.9 lift and isolate for a bounded mark with Def 7.7 |  |
| done | `infra_79_primeness_mixed` | infra | Thm 7.9 embedding clause, ambient above the level of X |  |
| done | `infra_79_primeness_mixed_bounded` | infra | Thm 7.9 mixed-level primeness for a bounded mark |  |
| done | `infra_79_primeness_same_level` | infra | Thm 7.9 embedding clause, ambient at the level of X |  |
| done | `infra_79_primeness_same_level_bounded` | infra | Thm 7.9 same-level primeness for a bounded mark |  |
| done | `infra_79_retraction_pair` | infra | Thm 7.9 retraction-closed level-nu pair A' <= U' inside B <= U |  |
| done | `infra_79_retraction_pair_bounded` | infra | Thm 7.9 retraction pair for a bounded mark |  |
| done | `infra_79_tail` | infra | Thm 7.9 tail: closedTail of 7.8 meets the Section 6 closed levels unboundedly |  |
| done | `infra_79_tiedFreeMixed_right_congr` | infra | Mixed tied freeness transported along a Galois type of the upper tuple |  |
| done | `infra_79s_anchor_answers` | infra | Thm 7.9 (scheme): an arrow agreeing on the anchors keeps the small-test answers |  |
| done | `infra_79s_anchor_iso` | infra | Thm 7.9 (scheme): bounded diagram homogeneity gives an iso carrying anchors |  |
| done | `infra_79s_anchor_transport` | infra | Thm 7.9 (scheme): the iso A' ≃ X carries the anchors and keeps the answers |  |
| done | `infra_79s_descent` | infra | 7.9 (any scheme) descent |  |
| done | `infra_79s_galois_trans` | infra | Types over X compose through a level-λ tuple |  |
| done | `infra_79s_id_section` | infra | Thm 7.9 (scheme): the mark in the level-ν section has the restricted large type |  |
| done | `infra_79s_id_seq` | infra | Thm 7.9 (scheme): Lemma 6.9 approximation sequence for the restricted large mark |  |
| done | `infra_79s_id_testing` | infra | Thm 7.9 (scheme): Theorem 6.6 bounded testing for hosts above the base level |  |
| done | `infra_79s_identify` | infra | 7.9 (any scheme) identify A' ≃ X |  |
| done | `infra_79s_lift` | infra | Thm 7.9 (scheme) lift to level λ |  |
| done | `infra_79s_lift_base` | infra | Thm 7.9 (scheme): presentation arrow to level λ |  |
| done | `infra_79s_lift_continuity` | infra | Def 7.7 continuity passes to the free lift |  |
| done | `infra_79s_lift_free` | infra | Tied-free lift across levels (any scheme) |  |
| done | `infra_79s_lift_isolate` | infra | 7.9 (any scheme) lift and isolate |  |
| done | `infra_79s_m76_approx` | infra | Lemma 7.6 mixed: bounded Z ⊆ A controls the lifts over W |  |
| done | `infra_79s_m76_fragment` | infra | Lemma 7.6 mixed: bounded isolating fragment of q_B |  |
| done | `infra_79s_m76_free_lift` | infra | Lemma 7.6 mixed: lift q_A' freely to B |  |
| done | `infra_79s_m76_majority` | infra | Lemma 7.6 mixed (scheme): majority evaluation of a query from B against a tied-free lift |  |
| done | `infra_79s_m76_marginal` | infra | Lemma 7.6 mixed: lifts keep the u-marginal |  |
| done | `infra_79s_m76_restrict` | infra | Lemma 7.6 mixed: restriction identifies q_A' with q_A |  |
| done | `infra_79s_mixed_76` | infra | Lemma 7.6 mixed levels (any scheme) |  |
| done | `infra_79s_rename` | infra | 7.9 (any scheme) transport along A' ≃ X |  |
| done | `infra_79s_restrict_type` | infra | Same type over B restricts to same type over X |  |
| done | `infra_79s_retraction_pair` | infra | 7.9 (any scheme) retraction pair |  |
| done | `infra_79s_rp_closure` | infra | Thm 7.9 (scheme): closure construction for (6) |  |
| done | `infra_79s_rp_family` | infra | Thm 7.9 (scheme): ν approximate retractions (Cor 6.16) |  |
| done | `infra_79s_seq_shrink` | infra | Lemma 7.6 mixed (scheme): an approximation sequence cut to length (τ+ℵ₀)⁺ |  |
| done | `infra_79s_tied_congr` | infra | Tied freeness depends only on the type |  |
| done | `infra_79s_tied_trans` | infra | Theorem 7.9 (scheme): transitivity of mixed tied freeness along X → A → B |  |
| done | `infra_79s_tied_type` | infra | Tied freeness depends only on the type over B |  |
| done | `infra_79s_transport` | infra | Thm 7.9 (scheme) transport to 7.8's realization |  |
| done | `infra_7_10_list_chain` | infra | Def 7.10 list-linked witnessing chain |  |
| done | `lemma_7_11` | goal | Lem 7.11 |  |
| done | `lemma_7_12` | goal | Lem 7.12 |  |
| done | `lemma_7_12_bounded` | goal | Lemma 7.12(2) for bounded individual tuples |  |
| done | `lemma_7_12_existence` | goal | Lemma 7.12(1): product-independent lists have all-dominated-increment tied chains |  |
| done | `lemma_7_12_uniqueness` | goal | Lemma 7.12(2): lists with tied chains and equal marginals have one whole amalgam |  |
| done | `lemma_7_2` | goal | Lem 7.2 |  |
| done | `lemma_7_2_mixed` | goal | Lem 7.2 last sentence (mixed levels), Results statement |  |
| done | `lemma_7_6` | goal | Lem 7.6 |  |
| done | `proposition_7_3` | goal | Prop 7.3 |  |
| done | `proposition_7_5` | goal | Prop 7.5 |  |
| done | `proposition_7_5_product_free` | goal | Prop 7.5(3) (paper clause, tail form) |  |
| done | `proposition_7_8` | goal | Prop 7.8 |  |
| done | `theorem_7_13` | goal | Thm 7.13 |  |
| done | `theorem_7_9` | goal | Thm 7.9 |  |

### Section 7

| Status | Node | Kind | Label | Blocked by |
|---|---|---|---|---|
| done | `infra_711_succ_assembly` | infra | 7.11 successor from the product over M_i |  |
| done | `infra_711_succ_base_change` | infra | 7.11 successor: products lift freely to M_i |  |
| done | `infra_711_succ_pair` | infra | 7.11 successor: (x, b_i) has tied products with selections below i |  |
| done | `infra_711_succ_product` | infra | 7.11 successor: x and b_i have tied product over M_i |  |
| done | `infra_711_succ_product_glue` | infra | 7.11 successor product from pair + base change |  |
| done | `infra_75_eval_product` | infra | 7.5(3) steps (i)-(iii): x has tied product with (b,Z) over X for every bounded test Z ⊆ Y |  |
| done | `infra_75_eval_project` | infra | 7.5(3) step (iv): products with every (b,Z) give free evaluation of x on bounded tests |  |
| done | `infra_75_free_eval_glue` | infra | infra_75_free_eval_of_parts: free evaluation from eval_product and eval_project |  |

### Section 8

[Lemma 8.4 witness scope](HOLES-NOTES.md#lemma-84-witness-scope): `infra_84_thin_witness` is proved on tails with uniformly small lists determining the queried entries over the base. This covers relative generators, base-realized marks and all empty prescriptions. The unrestricted designated-witness Prop remains unproved: the whole-host tester need not return parameters in U and C. The scoped theorem does not discharge Lemma 8.4 or its use in Lemma 8.5.

| Status | Node | Kind | Label | Blocked by |
|---|---|---|---|---|
| done | `AllDominated.append` | goal | Prop 7.5 riders: all-dominated over X+b gives all-dominated over X+(b,x) for bounded x (prescribed bounded tuple match in clauses 1-2) |  |
| done | `NatRel.exists_placedTester` | goal | Prop 4.8/6.3 placed tester for an abstract natural diagram relation (port of PlacedTesting) |  |
| done | `NaturalPresentation.exists_adm_hull` | goal | Admissible size-mu enlargement carrying a bounded placement (adm_mono) |  |
| done | `NaturalPresentation.exists_ext` | goal | Admissible extension of any order (adm_padded: append a well-order of eligible size) |  |
| done | `NaturalPresentation.exists_termRep` | goal | Every occurrence of N(M) is a realized term (Def 5.2(2), realize_surjective) |  |
| done | `NaturalPresentation.natDiag_along` | goal | NatDiag preserved along order embeddings |  |
| done | `NaturalPresentation.natDiag_block` | goal | Lemma 4.6 for a scheme: disjoint block transpositions for NatDiag (1818) |  |
| done | `NaturalPresentation.natDiag_of_along` | goal | NatDiag reflected along order embeddings |  |
| done | `NaturalPresentation.natDiag_of_diagramEq` | goal | Diagram equality in one admissible presentation gives NatDiag |  |
| done | `NaturalPresentation.natDiag_of_repeatsAlong` | goal | Lemma 4.6 orbit argument for N (1826) |  |
| done | `NaturalPresentation.natDiag_param_count_wo` | goal | Lemma 6.1 (first sentence) over a well-order: <= chi parameter patterns, pigeonhole via natDiag_pattern (2578) |  |
| done | `NaturalPresentation.natDiag_pattern` | goal | NatDiag depends only on the order pattern (Def 5.2(3), 2387) |  |
| done | `NaturalPresentation.natDiag_refl` | goal | NatDiag reflexive |  |
| done | `NaturalPresentation.natDiag_reindex` | goal | NatDiag passes to reindexed sublists |  |
| done | `NaturalPresentation.natDiag_symm` | goal | NatDiag symmetric |  |
| done | `NaturalPresentation.natDiag_trans` | goal | NatDiag transitive |  |
| done | `NaturalPresentation.natDiag_transfer` | goal | Natural diagram independent of the admissible presentation used (from N.natural) |  |
| done | `NaturalPresentation.param_count` | goal | Lemma 6.1 (first sentence) for N: two of > chi tuples have one diagram over <= chi parameters (2578) |  |
| done | `PlacementRel.compact_placement` | goal | PlacementRel: compact placement over a well-ordered base (Prop 4.9 / Lemma 6.4 argument) |  |
| done | `PlacementRel.noEvent` | goal | PlacementRel: no-event comparison (aec.tex 1854) |  |
| done | `PlacementRel.normalForm` | goal | PlacementRel: Lemma 4.6 on the slots (normal form of a no-event placement) |  |
| done | `PlacementRel.of_along_eq` | goal | PlacementRel: lists equal after an embedding are related |  |
| done | `PlacementRel.padded_compact_placement` | goal | Lemma 6.4 padded clause for an abstract natural diagram relation (2630) |  |
| done | `RemoveArityLevels83.exists` | goal | Lemma 8.3 (scheme): the arity-removal levels exist inside any eligible subclass |  |
| done | `SingleModelData.hasTermPresentations` | goal | Def 5.2(2) presentation clause (HasTermPresentations: finite-support term data, F(I) objects, substitution arrows incl. mixed levels, every object iso to a presentation) for the single-model scheme |  |
| done | `SingleModelData.term_natural` | goal | Def 5.2(3) term-list naturality across levels, single-model scheme |  |
| done | `bound84_lt` | goal | 8.4 bound84 < nu |  |
| done | `diagEq_entry_eq` | goal | diagram equality transports entry equalities (diagram_iso) |  |
| done | `fid_86_marked_arrows` | fid | fid_86_marked_arrows |  |
| done | `general_54_directed_union` | goal | Lemma 5.4 directed unions (scheme) |  |
| done | `general_54_padded_arrow` | goal | Lemma 5.4 arrows between padded orders |  |
| done | `general_54_padded_natural` | goal | Lemma 5.4 naturality on padded orders |  |
| done | `general_54_padded_object` | goal | Lemma 5.4 padded F(I) is an object |  |
| done | `general_54_wellOrdered_directed` | goal | Lemma 5.4 well-ordered subsets directed |  |
| done | `general_615_move_tests` | goal | general 6.15: support closure S moving tests, keeping order pattern and side of V (Lemma 6.14) |  |
| done | `general_615_realize_in_substrip` | goal | general 6.15 step 1: realize a bounded tuple in a substrip of G(Jt) |  |
| done | `general_615_realize_over_S` | goal | general 6.15: saturation in E(S u V) realizes z* over all terms on S |  |
| done | `general_615_saturated_in_object` | goal | general 6.15: bounded saturation realized inside the object |  |
| done | `general_615_shift_to_star` | goal | general 6.15: Lemma 12.6 chain D(z,q) = D(z,q') = D(z*,q') = D(z*,q) at one test size |  |
| done | `general_615_shift_to_substrip` | goal | general 6.15 step 1b: shift a placed tuple into a substrip (Lemma 12.6 analog) |  |
| done | `general_615_supports` | goal | general 6.15: supporting positions of a bounded tuple of G(J) |  |
| done | `general_615_tower_exhaust` | goal | general 6.15 step 3: tower exhaustion with edge naturality |  |
| done | `general_615_tower_step` | goal | general 6.15 step 2: omega-tower step on bounded lists |  |
| done | `general_64_frozen` | goal | Lemma 6.4 with bounded frozen data, with retention (2630, 4905) |  |
| done | `general_64_frozen_local` | goal | Lemma 6.4 frozen data: local diagrams over G(I) and the frozen tuple |  |
| done | `general_64_local` | goal | Lemma 6.4 local placements by saturation in X (3640) |  |
| done | `general_64_padded` | goal | general Lemma 6.4, padded clause (base not well-ordered) |  |
| done | `general_64_wellOrdered` | goal | general Lemma 6.4, well-ordered base |  |
| done | `general_65_testing_padded` | goal | Lemma 6.5 testing sentence over an admissible (padded) base: reduction to well-ordered bases |  |
| done | `general_65_testing_wellOrdered` | goal | Lemma 6.5 testing sentence over a well-ordered base (from placed 6.3 + 6.4) |  |
| done | `general_66_amalgamation` | goal | Theorem 6.6, amalgamation clause for a scheme (2643) |  |
| done | `general_66_necessity` | goal | Theorem 6.6, types: identification implies agreement (2643) |  |
| done | `general_66_sufficiency` | goal | Theorem 6.6, types: agreement at g implies an identifying amalgam (2643) |  |
| done | `general_75_closed_tail` | goal | Prop 7.5 closed eligible tail (general ordinary scheme) |  |
| done | `general_75_embed` | goal | Prop 7.5 clause 1 embed (general ordinary scheme) |  |
| done | `general_75_iso` | goal | Prop 7.5 clause 2 iso (general ordinary scheme) |  |
| done | `general_75_place` | goal | Prop 7.5 place/saturation step (general ordinary scheme) |  |
| done | `general_75_product_free` | goal | Prop 7.5 clause 3 product freeness (general ordinary scheme) |  |
| done | `general_corollary_6_16` | goal | general Cor 6.16 |  |
| done | `general_lemma_6_17` | goal | general Lemma 6.17 |  |
| done | `general_lemma_6_4` | goal | general Lemma 6.4: compact placement for the template G |  |
| done | `general_lemma_6_5` | goal | general Lemma 6.5: placed comparison of a bounded tuple in an enlargement |  |
| done | `general_lemma_6_5_testing` | goal | general Lemma 6.5 testing sentence: TestingBoundAt for a NaturalPresentation, one g for all levels |  |
| done | `general_lemma_7_11` | goal | Lem 7.11 (Path A only) |  |
| done | `general_lemma_7_12` | goal | Lem 7.12 (Path A only) |  |
| done | `general_lemma_7_2` | goal | general Lemma 7.2 |  |
| done | `general_lemma_7_6` | goal | general Lemma 7.6 |  |
| done | `general_levelClosure` | goal | general level closure |  |
| done | `general_presentationData_F` | goal | G = F presentation data (Lemma 5.4) |  |
| done | `general_proposition_6_15` | goal | general Prop 6.15 (G natural across levels) |  |
| done | `general_proposition_6_3` | goal | general Prop 6.3: placed tester g for a NaturalPresentation over well-ordered bases (Def 6.2 layouts) |  |
| done | `general_proposition_7_3` | goal | general Prop 7.3 |  |
| done | `general_proposition_7_5` | goal | Prop 7.5 (Path A only) |  |
| done | `general_proposition_7_8` | goal | Prop 7.8 (Path A only) |  |
| done | `general_tail_closed_under` | goal | general: closure tail closed under a bound g (Convention 5.3) |  |
| done | `general_tail_pad_closed` | goal | tail levels are closed under the profile-count recursion (2761, Conv 5.3) |  |
| done | `general_theorem_6_6` | goal | general Theorem 6.6: amalgamation and types for a scheme (over G(I)) |  |
| done | `general_theorem_7_13` | goal | Thm 7.13 (Path A only) |  |
| done | `general_theorem_7_9` | goal | Thm 7.9 (Path A only) |  |
| done | `infra_615_gap_transfer_arbitrary` | infra | 6.15 gap transfer for an arbitrary strip |  |
| done | `infra_615_order_amalgam` | infra | infra 6.15: amalgam of two orders over a common suborder, of bounded size |  |
| done | `infra_615_realize_in_substrip` | infra | 6.15 one-substrip realization (arbitrary convex substrip) |  |
| done | `infra_615_scheme_arrow_glue` | infra | Scheme tower exhaust: union + SystemArrow + permitted + base |  |
| done | `infra_615_scheme_stage_lifts` | infra | Scheme tower exhaust: stage lifts of covering lists into G(X n) |  |
| done | `infra_615_scheme_stage_strong` | infra | Scheme tower exhaust: retained strong stage maps into G(X n) |  |
| done | `infra_615_scheme_strong_of_lifts` | infra | Scheme exists_strong_of_liftsTuple: strong images of stage enumerations |  |
| done | `infra_615_scheme_vertex_tower` | infra | Scheme tower exhaust: vertexwise strong towers covering B |  |
| done | `infra_615_stripTower_of_strip` | infra | 6.15 omega-tower of a fresh strip (StripTower) |  |
| done | `infra_615_strip_enlargement` | infra | 6.15 standard enlargement J + (N x lvlOrder mu) with its extension embedding |  |
| done | `infra_72_ext_align_mixed` | infra | Lemma 7.2 mixed, step (b): hExt alignment across levels |  |
| done | `infra_72_level_hull` | infra | Level-nu hull between A and B containing a small list |  |
| done | `infra_72_marginal_over_A_mixed` | infra | Lemma 7.2 mixed, step (a): same u-marginal over A |  |
| done | `infra_72_tiedFreeMixed_of_sameGalois` | infra | Lemma 7.2 mixed, step (d): mixed tied freeness transfers along equal types over B |  |
| done | `infra_72_tiedFree_restrict_factor` | infra | Mixed tied freeness restricts to a level-nu factor A -> B0 -> B |  |
| done | `infra_72_tied_of_isolated_mixed` | infra | Lemma 7.2 mixed tied step (mixed infra_73_tied_of_isolated), bounds at nu only |  |
| done | `infra_78_closedTowerT_sup_mem` | infra | closure tower inside eligible subclass T |  |
| done | `infra_81_prescription_iso` | infra | Def 8.1: prescription commutes with isomorphisms |  |
| done | `infra_82_amalgam_eligible` | infra | 8.2 amalgamation tail is eligible |  |
| done | `infra_82_assemble` | infra | 8.2 assemble English clauses (1)–(5) |  |
| done | `infra_82_base_homogeneity_cross_single` | infra | Lemma 8.2(5) for P.scheme: bounded diagram homogeneity between two bases |  |
| done | `infra_82_base_homogeneity_single` | infra | Lemma 8.2(4) for P.scheme: bounded diagram homogeneity in the base |  |
| done | `infra_82_closure_bounds` | infra | 8.2 closure puts bounds below small level |  |
| done | `infra_82_comparison_preservation_single` | infra | Lemma 8.2(5) for P.scheme, preservation direction |  |
| done | `infra_82_comparison_reflection_single` | infra | 8.2(5) reflection for P.scheme (N-orbit equality implies M-orbit equality) |  |
| done | `infra_82_comparison_single` | infra | Lemma 8.2(5) for P.scheme: comparisons preserved and reflected (small level to larger level) |  |
| done | `infra_82_diag_eq_transfer` | infra | Equal entries transfer along DiagramEq at equal levels |  |
| done | `infra_82_diagram_iso_cross` | infra | Cross-system diagram_iso at equal levels (bijective permitted iso matching lists) |  |
| done | `infra_82_exists_general` | infra | 8.2 existence via Thm 7.9 (general W) |  |
| done | `infra_82_finite_realization` | infra | 8.2 finite all-dominated realization |  |
| done | `infra_82_iso_any` | infra | Lemma 8.2(2) for P.scheme at every eligible level |  |
| done | `infra_82_iso_extend_general` | infra | 8.2 base iso extends to pair iso (general W) |  |
| done | `infra_82_iso_single` | infra | Lemma 8.2(2) pair iso for P.scheme |  |
| done | `infra_82_isolated_fixing_iso` | infra | Isolated types are invariant under base self-arrows fixing the fragment |  |
| done | `infra_82_lemma_8_2_single` | infra | Lean lemma_8_2 statement for the Prop 5.6 scheme |  |
| done | `infra_82_mark_positional_general` | infra | Lem 8.2 mark map positional up to type (any scheme) |  |
| done | `infra_82_mark_positional_mixed` | infra | Mark map of a marked arrow is positional up to type (P.scheme, mixed levels) |  |
| done | `infra_82_mark_push_tied` | infra | Lem 8.2 carried tuple is tied free |  |
| done | `infra_82_mark_reflect_general` | infra | Lem 8.2 reflection, mark marginal (general W) |  |
| done | `infra_82_mark_reflect_single` | infra | Lemma 8.2(5) reflection, mark marginal (P.scheme) |  |
| done | `infra_82_mark_tied_along_mixed` | infra | Tied freeness of the mark along marked arrows, mixed levels (P.scheme) |  |
| done | `infra_82_mark_tied_along_single` | infra | Tied freeness of the mark along same-level marked arrows (P.scheme) |  |
| done | `infra_82_mark_tied_general` | infra | Lem 8.2 the carried mark is tied free (any levels) |  |
| done | `infra_82_mark_transport_cross_single` | infra | Mark transport between two pairs at a larger level along a base isomorphism (P.scheme) |  |
| done | `infra_82_mark_type_auto_single` | infra | Lemma 8.2(4) for P.scheme: base automorphisms keep tp(b/X) positionwise |  |
| done | `infra_82_mark_type_iso_general` | infra | Lem 8.2 base isomorphisms carry the mark type (any scheme) |  |
| done | `infra_82_mark_type_iso_single` | infra | Lemma 8.2(5) for P.scheme: base isomorphisms carry the mark type |  |
| done | `infra_82_marked_arrow_ext_single` | infra | Lemma 8.2(4) for P.scheme: marked arrows extend tp(b,t/X) |  |
| done | `infra_82_marked_pair_exists` | infra | Lemma 8.2 (1) for the Prop 5.6 scheme: every object sits in a marked pair |  |
| done | `infra_82_mixed_compute_diag` | infra | Lem 8.2 mixed preservation: joint diagram transport |  |
| done | `infra_82_mixed_compute_marg` | infra | Lem 8.2 mixed preservation: mark marginal transport |  |
| done | `infra_82_mixed_mark` | infra | Lem 8.2 mixed-level mark |  |
| done | `infra_82_mixed_mark_pos` | infra | Lem 8.2 nonempty mixed mark |  |
| done | `infra_82_mixed_preserve_above` | infra | Lem 8.2 mixed preservation above a threshold |  |
| done | `infra_82_mixed_preserve_compute` | infra | Lem 8.2 lists compute transported types |  |
| done | `infra_82_mixed_preserve_compute_type` | infra | Lem 8.2 transported lists share a Galois type |  |
| done | `infra_82_mixed_preserve_general` | infra | 8.2 mixed-level preservation (general W) |  |
| done | `infra_82_mixed_preserve_lift` | infra | Lem 8.2 joint types lift freely |  |
| done | `infra_82_mixed_preserve_lift_empty` | infra | Lem 8.2 empty mixed lift |  |
| done | `infra_82_mixed_preserve_lift_list` | infra | Lem 8.2 nonempty mixed list |  |
| done | `infra_82_mixed_preserve_lift_mark` | infra | Lem 8.2 empty list is the mark |  |
| done | `infra_82_mixed_preserve_lift_rest` | infra | Lem 8.2 nonempty mixed lift |  |
| done | `infra_82_mixed_preserve_match` | infra | Lem 8.2 match approximation lists |  |
| done | `infra_82_mixed_preserve_test` | infra | Lem 8.2 pair test at the large level |  |
| done | `infra_82_mixed_reflect_above` | infra | Lem 8.2 mixed reflection above a threshold |  |
| done | `infra_82_mixed_reflect_general` | infra | 8.2 mixed-level reflection (general W) |  |
| done | `infra_82_mixed_reflect_homo` | infra | Lem 8.2 small-base homogeneity |  |
| done | `infra_82_mixed_reflect_realize` | infra | Lem 8.2 realize the list in the small base |  |
| done | `infra_82_mixed_reflect_transport` | infra | Lem 8.2 transport the approximation list |  |
| done | `infra_82_mixed_reflect_types` | infra | Lem 8.2 small pair isomorphism test |  |
| done | `infra_82_mixed_reflection` | infra | Lemma 8.2(5) mixed-level preservation/reflection |  |
| done | `infra_82_orbit_base_auto_single` | infra | Lemma 8.2(4) for P.scheme: the base automorphism |  |
| done | `infra_82_orbit_criterion_single` | infra | Lemma 8.2(4) reduction for P.scheme: base automorphism criterion |  |
| done | `infra_82_orbit_diagram_cross_single` | infra | Lemma 8.2(5) for P.scheme: diagram transport between two pairs |  |
| done | `infra_82_orbit_diagram_single` | infra | Lemma 8.2(4) for P.scheme: diagram transport (b', f t1, f Z) ~ (b', f t2, f alpha Z) |  |
| done | `infra_82_orbit_preservation_of_tied_single` | infra | Lemma 8.2(4) for P.scheme given tied freeness of the mark and diagonal closure |  |
| done | `infra_82_orbit_preservation_single` | infra | Lemma 8.2(4) for P.scheme: same-level arrows preserve bounded pair orbits |  |
| done | `infra_82_orbit_same_level_above` | infra | Lem 8.2 same-level orbits above a threshold |  |
| done | `infra_82_orbit_same_level_general` | infra | 8.2 same-level orbit preservation (general W) |  |
| done | `infra_82_orbit_same_level_image` | infra | Lem 8.2 pair isomorphism of the image |  |
| done | `infra_82_orbit_same_level_image_empty` | infra | Lem 8.2 empty image orbit |  |
| done | `infra_82_orbit_same_level_image_pos` | infra | Lem 8.2 nonempty image orbit |  |
| done | `infra_82_orbit_same_level_image_test` | infra | Lem 8.2 image pair orbit from the type-joint diagram |  |
| done | `infra_82_orbit_same_level_image_vertex` | infra | Lem 8.2 nonempty image orbit on a vertex |  |
| done | `infra_82_orbit_same_level_joint` | infra | Lem 8.2 joint type lifts freely |  |
| done | `infra_82_orbit_same_level_joint_empty` | infra | Lem 8.2 empty joint |  |
| done | `infra_82_orbit_same_level_joint_pos` | infra | Lem 8.2 nonempty joint |  |
| done | `infra_82_orbit_same_level_lists` | infra | Lem 8.2 match approximation lists |  |
| done | `infra_82_orbit_same_level_mark` | infra | Lem 8.2 mark is a free extension |  |
| done | `infra_82_orbit_same_level_mark_empty` | infra | Lem 8.2 empty mark |  |
| done | `infra_82_orbit_same_level_mark_pos` | infra | Lem 8.2 nonempty mark |  |
| done | `infra_82_orbit_tail_single` | infra | Lemma 8.2(4) for P.scheme: diagonal closure on the clause-(3) tail |  |
| done | `infra_82_pair_extend` | infra | Lemma 8.2 (2) for the Prop 5.6 scheme: a base isomorphism extends to a marked-pair arrow |  |
| done | `infra_82_pair_extend_mixed` | infra | Cross-level marked-pair extension for P.scheme |  |
| done | `infra_82_pointed_all` | infra | Lemma 8.2(3) for P.scheme at every level |  |
| done | `infra_82_pointed_general` | infra | 8.2 pointed iff via Prop 7.5 (general W) |  |
| done | `infra_82_pointed_single` | infra | Lemma 8.2(3) pointed iff for P.scheme |  |
| done | `infra_82_pointed_sufficiency_general` | infra | 8.2 pointed sufficiency (← via Prop 7.5, general W) |  |
| done | `infra_82_prop75_baf_arbitrary` | infra | Prop 7.5(2) tail projection of infra_75_iso_arbitrary |  |
| done | `infra_82_prop75_iso_arbitrary` | infra | 8.2 Prop 7.5 iso for arbitrary schemes (empty + BAF hyp) |  |
| done | `infra_82_prop75_iso_general` | infra | 8.2 Prop 7.5 iso clause (Path A / SingleModelData) |  |
| done | `infra_82_prop75_iso_pathA` | infra | 8.2 Prop 7.5 iso clause for Path A (infra_75_iso wrapper) |  |
| done | `infra_82_reflect_large_swap` | infra | Lem 8.2 reflection: the second list computes the image joint |  |
| done | `infra_82_reflect_realize_single` | infra | 8.2(5) reflection core: lists of the large base are realized in the small pair with the same joint diagram |  |
| done | `infra_82_reflect_small_realization` | infra | Lemma 8.2(5) reflection: realize the transported approximation list inside the small base |  |
| done | `infra_82_reflect_small_type` | infra | Lem 8.2 reflection: small-level type match |  |
| done | `infra_82_reflect_type_transport` | infra | Lemma 8.2(5) reflection: the small isomorphism transports the joint type |  |
| done | `infra_82_remaining` | infra | infra_82_remaining: remaining hole upstream of infra_82_assemble |  |
| done | `infra_82_saturate_inside` | infra | Saturation inside the object (realization in the small base) |  |
| done | `infra_82_tiedFreeMixed_base_equiv` | infra | Mixed tied freeness under a reindexed change of base tuple |  |
| done | `infra_83_FZ_piece_for_list` | infra | F(Z_u) piece for one bounded list: for Y' identified with F(Z), T with #T = nu and phi o incl' in F(T), and at most nu occurrences w, some S containing T with #S = nu, a piece X' <= Y_u <= Y' with strong psiY : Y_u -> F(S), phi o j = F(S -> Z) o psiY, and a preimage d of w |  |
| done | `infra_83_JLW_convex` | infra | Lemma 8.3, stage 3, sub-plan 3f.6: W_H = J^L_I minus J^L_X is convex in the colimit order J^L_I (paper: insert into J a fresh convex strip) |  |
| done | `infra_83_JLW_nonempty` | infra | Lemma 8.3, stage 3, sub-plan 3f.9c: W_H is nonempty (the W-coordinate (i,2) of a hull is not an X-chart point) |  |
| done | `infra_83_JLX_cut` | infra | Lemma 8.3, stage 3, sub-plan 3f.8: a point of J^L_X lies below all of W_H or above all of W_H |  |
| done | `infra_83_JLX_mem` | infra | Lemma 8.3, stage 3, sub-plan 3f.5: the X-chart part J^L_X of the L-colimit J^L_I is well defined (membership of a colimit point is the X-chart predicate of any representative) |  |
| done | `infra_83_JL_card_lt` | infra | Lemma 8.3, stage 3, sub-plan 3f.9b: #J^L_I < lam |  |
| done | `infra_83_JZW_template` | infra | Lemma 8.3 proof: X → Y → L template from three-sort skeleton colors (J in X, Z in Y, W in the fresh strip of L), strong natural induced maps F_X(I) → F_Y(I) → F_L(I), presentation with values F_L(I) |  |
| done | `infra_83_JZ_colors` | infra | Lemma 8.3 proof: coherent type colors of two-sort skeleton bundles (J-skeleton in X, Z-skeleton copy in Y) in LS-expanded samples |  |
| done | `infra_83_JZ_template` | infra | Lemma 8.3 proof: X → Y template from the two-sort skeleton colors (F_X = hulls of J-coordinates, F_Y = hulls of J,Z-coordinates; presentation of K with values F_Y(I); strong natural F_X(I) → F_Y(I)) |  |
| done | `infra_83_J_colors` | infra | Lemma 8.3 proof: coherent type colors of the J-skeleton sequences in LS-expanded samples (one-sort bundles, arbitrarily large homogeneous LS-closed samples) |  |
| done | `infra_83_L_chart_at` | infra | Lemma 8.3, stage 3, sub-plan 3d.3b: chart of one L-piece, L_k = F(H_k) with the chart facts |  |
| done | `infra_83_L_chart_functor` | infra | Lemma 8.3, stage 3, sub-plan 3d.5: the L-chart embeddings are functorial and fix the coordinates |  |
| done | `infra_83_L_chart_natural` | infra | Lemma 8.3, stage 3, sub-plan 3d.4: the L-piece maps are F of order embeddings of the charts |  |
| done | `infra_83_L_colimit_data` | infra | Lemma 8.3, stage 3, sub-plan 3d: colimit data (charts L_k = F(H^L_k), functorial orders, colimit L(I) = F(J_H + W_H)) for the full-language L-pieces, coordinates (a, 2) |  |
| done | `infra_83_L_coord` | infra | Lemma 8.3, stage 3, sub-plan 3d.3: charts of all L-pieces (choose over infra_83_L_chart_at) |  |
| done | `infra_83_L_coord_pts` | infra | Lemma 8.3, stage 3, sub-plan 3d.3a: the coordinates (a,2) of the L-hull are chart points, strictly increasing in the chart order |  |
| done | `infra_83_L_hull_eq_chart` | infra | Lemma 8.3, stage 3, sub-plan 3d.2: a full-language-closed set containing an L-chart point is E of its chart (set level) |  |
| done | `infra_83_S3_demand_saturated` | infra | Lemma 8.3: from the stage-0 demand, a sample above lambda whose J and strip W are lambda-order-saturated |  |
| done | `infra_83_XH_F_pieces` | infra | Lemma 8.3: X' = F o H' as piece functors, with bijective strong limit maps |  |
| done | `infra_83_XH_chart_functor` | infra | Lemma 8.3: the chart order embeddings of X' form a functor carrying coordinates to coordinates |  |
| done | `infra_83_XH_chart_natural` | infra | Lemma 8.3: every X'-piece map is F of an order embedding of the X-charts |  |
| done | `infra_83_XH_colimit_data` | infra | Lemma 8.3: colimit data F_X'(I) = F(J'_I), natural in I, coordinates g_I : I embeds in J'_I, #J'_I <= |I^<omega| ls K |  |
| done | `infra_83_XH_colimit_dataT` | infra | Lemma 8.3, sub-plan 3a: type-level colimit data of the X-pieces (XColimit83: charts, XChartFacts83, functor h, naturality, ColimitDataT83 with m, coordinates and the full form m_I(canon_s x) = F(iota_s)(eps_s x)); ColimitData83 is now Nonempty of ColimitDataT83 over some charts |  |
| done | `infra_83_XH_coord` | infra | Lemma 8.3: charts X'_k = F(H'_k) of the X-sort pieces with coordinates, skeleton = chart-X points, order and labels |  |
| done | `infra_83_XH_pieces` | infra | Lemma 8.3: the X-sort pieces X'_k of the Y-pieces with strong natural inclusion into Y |  |
| done | `infra_83_XH_sort` | infra | Lemma 8.3 (P.scheme): take X_H as the X-sort part of the Y_H term hull (paper: chart sorts of the whole evaluated term data); X_H = F(J_H) with J_H its X-chart, both directions of generation |  |
| done | `infra_83_XH_sort_pieces` | infra | For the template colors, in each piece-k witness sample the Y-hull of the J/Z-coordinates meets the X-copy exactly in F of its own (nonempty) X-chart: the paper's X_H at piece level |  |
| done | `infra_83_XH_sort_sample` | infra | Sample level: the Y-language hull of any family meets the X-copy exactly in F of its own X-chart (X_H = F(J_H) for X_H the X-sort of the whole hull) |  |
| done | `infra_83_XH_sort_sample_iso` | infra | Lemma 8.3: in a witness sample the X-sort set of the Y-piece is the part mapped into the X-copy (both directions of generation) |  |
| done | `infra_83_XY_embed_general` | infra | Lemma 8.3 (scheme): the transports F(J_I) → F(Z_I) → F(J_I + W_I) exist as embeddings, determined by the representations |  |
| done | `infra_83_XY_incl_transport` | infra | Lemma 8.3 proof: X ⊆ Y in J/Z coordinates: strong natural ι_I : F(J_I) → F(Z_I) with ι_I ∘ m^X_I = m^Y_I ∘ η_I |  |
| done | `infra_83_XY_lam_general` | infra | Lemma 8.3 (scheme): X_H → Y_H → L_H is F(inl) |  |
| done | `infra_83_XY_natural_general` | infra | Lemma 8.3 (scheme): the transports are system arrows, natural in I |  |
| done | `infra_83_XY_strong_general` | infra | Lemma 8.3 (scheme): the transports are strong |  |
| done | `infra_83_XY_transport_general` | infra | Lemma 8.3 (scheme): inclusions F(J_I) → F(Z_I) → F(J_I + W_I) |  |
| done | `infra_83_X_hull_eq_FJ` | infra | Lemma 8.3 proof: in the pair2 template, the X-sort piece over J_H is (isomorphic to) F(J_H) over the J-skeleton, via restricted labels generating X from the J-skeleton (Lab83.labR_of_mem, closure_skeleton_eq) |  |
| done | `infra_83_X_label_clause` | infra | Lemma 8.3 proof: X-sample-like structures interpret the X-labels as Lab83.labFun through g on X (exported restricted-label identity from the pair samples; concrete samples satisfy it) |  |
| done | `infra_83_X_pieces_iso` | infra | Lemma 8.3 proof: X_k ≅ F(J_k): every X-piece (X-language hull of the J-coordinates of the witness bundle) has a bijective τ-embedding onto F of its chart, compatible with the sample identification (sample-like class now includes τ-compatibility of g) |  |
| done | `infra_83_X_pieces_setlevel` | infra | Lemma 8.3 proof: strengthened admitted class (LS-closed and sample-like); colors record that J-coordinates are chart points; in every witness sample the X-piece's image is exactly F(J_H) for its chart (set level, through the sample identification g) |  |
| done | `infra_83_X_to_L_chart` | infra | Lemma 8.3, stage 3, sub-plan 3f.1: the X-chart orders embed naturally in the L-chart orders (X_H = F(J_H) inside L_H = F(J_H + W_H)) |  |
| done | `infra_83_X_to_L_colimit` | infra | Lemma 8.3, stage 3, sub-plan 3f.7: colimit of the X-to-L chart embeddings, J_H embeds in J^L_I with image J^L_X |  |
| done | `infra_83_X_to_L_eps` | infra | Lemma 8.3, stage 3, sub-plan 3f.15b: the L-chart image of the L-hull element of eta_k x is F(iota_k) of the X-chart image of x (X_H = F(J_H) inside L_H) |  |
| done | `infra_83_YL_hom` | infra | Lemma 8.3, stage 3, sub-plan 3f.15a: the Y-pieces embed in the L-pieces by a natural family of strong embeddings (Y_H inside L_H = F(J_H + W_H)) |  |
| done | `infra_83_Y_hull_eq_FZ` | infra | Lemma 8.3 proof: in the pair3 template, the Y-sort piece over Z_H is isomorphic to F(Z_H) (transported labels generate Y from the ι-image of the Z-skeleton) |  |
| done | `infra_83_Y_label_clause` | infra | Lemma 8.3 proof: Y-labels act as e₀ ∘ labFun in Y-sample-like structures |  |
| done | `infra_83_Y_samplelike` | infra | Lemma 8.3 proof: Y-side sample-like data (τ-embedding e₀ : F(Z) → L with Y closed under the Y-language incl. mark, Y chart generation, Y-chart relation, X ⊆ Y), Y-hull = e₀(F(Z_H)) through g, coherent colors over X- and Y-sample-like structures |  |
| done | `infra_83_arrow_of_chain` | infra | Recursion-and-union skeleton of the nested-list arity removal: if M is the union of an increasing chain of strong substructures A n and every strong g : A n -> N extends to a strong g' : A (n+1) -> N, then any strong g0 : A 0 -> N extends to a strong f : M -> N |  |
| done | `infra_83_arrow_of_chain_seq` | infra | Sequence form of arrow_of_chain: compatible strong G n : A n -> N on an exhausting chain of strong substructures glue to a strong f : M -> N extending every G n (lets the chain carry an invariant) |  |
| done | `infra_83_arrow_of_cover` | infra | Compatible strong embeddings on a strong directed cover of M (images covering M) glue to one strong f : M -> N extending them (via Lemma 2.1 limit in K, M identified with the limit); the union step of the nested-list arity removal |  |
| done | `infra_83_arrow_of_dominated_chain` | infra | Constructive primeness along a dominated chain (Prop 7.5(1) per step + union): Y exhausted by pieces A n with steps adding marks c n (< mu) all-dominated over A n; if V realizes each g-pushed type of c n over A n, every arrow A 0 -> V extends to Y -> V |  |
| done | `infra_83_arrow_of_dominated_chain_inv` | infra | Dominated-chain primeness with an invariant: step realizations needed only for arrows g : A n -> V satisfying Inv n g, each Prop 7.5(1) extension re-establishing Inv; the glued F : Y -> V extends g0 and restricts to Inv-arrows on every A n (removes the too-strong all-g realization hypothesis) |  |
| done | `infra_83_arrow_of_model_chain` | infra | Abstract-chain form of arrow_of_chain for scheme pieces given as arrows: strong pieces A n with strong steps and strong e n : A n -> M covering M; one-step extensions of strong arrows into N give a strong f : M -> N extending g0 (reduced via ranges of e n) |  |
| done | `infra_83_arrow_of_model_chain_seq` | infra | Sequence form of arrow_of_model_chain: compatible strong G n : A n -> N (G(n+1) o s n = G n) on an exhausting chain of strong pieces glue to a strong f : M -> N with f o e n = G n for all n |  |
| done | `infra_83_arrow_of_substructure_cover` | infra | Substructure form of arrow_of_cover: a directed family of strong substructures covering M with compatible strong arrows g_A : A -> N glues to a strong f : M -> N extending each g_A (directed system subSystem83 by inclusion) |  |
| provisional | `infra_83_assemble` | infra | lemma_8_3 assemble English steps | `infra_83_remaining` |
| open | `infra_83_ba_mark_general` | infra | 8.3 mark realizes p_{X_H} (general) |  |
| blocked | `infra_83_ba_match_general` | infra | 8.3 matching a bounded list with a sample tuple (general) | `infra_83_bm_elem_general`, `infra_83_bm_img_general`, `infra_83_bm_toA_general` |
| done | `infra_83_bm_chart_dom_general` | infra | Lemma 8.3 (scheme): the partial chart match is a function on term-named positions |  |
| done | `infra_83_bm_chart_mono_general` | infra | Lemma 8.3 (scheme): the partial chart match is an order embedding |  |
| done | `infra_83_bm_charts_general` | infra | Lemma 8.3 (scheme): the partial chart matches extended to J_H → J and W_H → W |  |
| open | `infra_83_bm_elem_general` | infra | Lemma 8.3 (scheme): one entry of Y_H matched with an actual sample element u_* |  |
| open | `infra_83_bm_img_general` | infra | Lemma 8.3 (scheme): the retraction images of a matched entry lie in the embedded X_H |  |
| done | `infra_83_bm_mark_general` | infra | Lemma 8.3 (scheme): the matched mark is the sample mark |  |
| done | `infra_83_bm_ret_general` | infra | Lemma 8.3 (scheme): the distinguished retraction indices of the matched sample |  |
| done | `infra_83_bm_sample_general` | infra | Lemma 8.3 (scheme): an actual sample homogeneous through arity N with an order copy of H and saturation ≥ κ |  |
| blocked | `infra_83_bm_toA_general` | infra | Lemma 8.3 (scheme): the host-order arrows toA : X_H → X and G : L_H → L | `infra_83_bm_tr_arrow_general`, `infra_83_bm_tr_comm_general`, `infra_83_bm_tr_dd_general`, `infra_83_bm_tr_strong_general` |
| open | `infra_83_bm_tr_arrow_general` | infra | Lemma 8.3 (scheme): the host-order arrow induced by a chart embedding |  |
| open | `infra_83_bm_tr_comm_general` | infra | Lemma 8.3 (scheme): the host-order arrows commute with the inclusions |  |
| open | `infra_83_bm_tr_dd_general` | infra | Lemma 8.3 (scheme): the host-order arrow preserves the distinguished data |  |
| open | `infra_83_bm_tr_strong_general` | infra | Lemma 8.3 (scheme): the host-order arrow is componentwise strong |  |
| provisional | `infra_83_bounded_arity_isolation_general` | infra | 8.3 bounded-arity isolation (general) | `infra_83_ba_mark_general`, `infra_83_ba_match_general` |
| done | `infra_83_bounded_list_match` | infra | Lemma 8.3 (P.scheme): positions of a bounded list u (<= q horizontal indices per entry) and of r_i(u) match an actual sample homogeneous at bounded arity with an order copy of H; the partial order maps extend (order saturation > lambda) to J_H -> J, W_H -> W, and F of them embeds X_H into X identifying u with u* |  |
| done | `infra_83_bundleOf_orderMap` | infra | Bundles along an order embedding are the bundles of the image support |  |
| done | `infra_83_bundleOf_placeSucc` | infra | Sample bundles enumerated by s ⊆ t agree along the position map |  |
| done | `infra_83_bundled_finpieces` | infra | Lemma 8.3 proof: FinPieces K from bundled samples (hull maps along Prod.map e id) |  |
| done | `infra_83_bundled_presentation` | infra | Lemma 8.3 proof: enumeration data and EM order presentation for bundled hull pieces |  |
| done | `infra_83_bundled_type_colors` | infra | Lemma 8.3 proof: coherent type colors for bundled samples (one sequence per order sort per index); hulls generalized to arbitrary variable types |  |
| done | `infra_83_card_codes` | infra | at least #X_I retraction indices have codes in the matched base when codes cover it |  |
| done | `infra_83_card_codes_cofinite` | infra | Removing finitely many indices from an infinite bijective preimage keeps its size |  |
| done | `infra_83_chain_ls_expansion` | infra | Lemma 8.3 proof: LS witness expansion of L respecting a strong chain X ⊆ Y ⊆ L (X, Y closed under all expanded functions; nonempty closed sets strong) |  |
| done | `infra_83_chartYM_emb` | infra | The Y-chart predicate is preserved and reflected by pairLangM3-embeddings |  |
| done | `infra_83_chart_coord_natural` | infra | Chart transition order embeddings move coordinates: h_e(j_k a) = j_l(e a) (X and Y) |  |
| done | `infra_83_chart_coords_increasing` | infra | Lemma 8.3 proof: the coordinate maps j_k : Fin (k+1) → H_k (X) and z_k (Y) of the piece charts are strictly increasing (PieceChart.mono) |  |
| done | `infra_83_chart_generation` | infra | Lemma 8.3 proof: both directions of generation for X: a set closed under the X-restricted labels and the chosen representation positions meets X exactly in F(J_S), J_S its chart |  |
| done | `infra_83_chart_generation_Y` | infra | Lemma 8.3 proof: both directions of generation for Y ≅ F(Z): transported representation positions (repTFun/repTStr) and S ∩ range e = e(F(Z_S)) for sets closed under transported labels and positions |  |
| done | `infra_83_chart_order_colors` | infra | Lemma 8.3 proof: chart-order clauses in the X/Y sample-like classes (chartLt_X, chartLt_Y name the chart orders through g) and coherent colors recording two-variable formulas on increasing coordinate pairs; the pairMS2 colors record that increasing J- (Z-) coordinates are in chart order |  |
| done | `infra_83_chart_order_general` | infra | Lemma 8.3 (scheme): chart orders are linear orders on the chart sorts |  |
| done | `infra_83_chart_relations` | infra | Lemma 8.3 proof: chart relations (X-/Y-chart predicates, chart orders) in the full language pairLangR4; template with chart relations (colors record the charts and their orders) |  |
| done | `infra_83_chart_sub_of_points` | infra | X-chart of a matched piece lies in the image of X' from its points: if gY o inclu = F(emb) o F(e0) o psi with psi onto and every X-chart point of T lies in e0[J0], then F of the chart of T lies in gY[X'] (input (iii), hsub of piece_XH_of_chart) |  |
| done | `infra_83_charts_size_general` | infra | Lemma 8.3 (scheme): chart orders on H have size  |  |
| done | `infra_83_clause3_single` | infra | Lemma 8.3 (P.scheme), faithful clause (3) for any family of values of the right levels |  |
| done | `infra_83_colMap_functor` | infra | Lemma 8.3: order maps of the chart colimits are functorial |  |
| done | `infra_83_colim_card_eq` | infra | Lemma 8.3 proof: colimit orders J_I, Z_I have size |I| at tail levels (|I| ≥ max(ℵ₀, LS K)) |  |
| done | `infra_83_color_coherence` | infra | Lemma 8.3 proof: extracted colors are coherent under sub-tuple restriction maps (EM-limit compatibility), generic |  |
| done | `infra_83_color_tower` | infra | Lemma 8.3 proof: generic coherent color extraction (Theorem 2.6 tower) for any thinning-closed family of colored samples |  |
| done | `infra_83_color_tower_section2` | infra | Lemma 8.3 reuse check: Section 2 coherent colors (JointSample for FamilyCode/tupleCode) are an instance of the generic tower |  |
| done | `infra_83_colors_formula` | infra | Lemma 8.3 proof: coherent colors recording prescribed coordinate formulas; witness bundles satisfy them |  |
| done | `infra_83_conclusion_of_marked_values` | infra | Lemma 8.3 proof (P.scheme): faithful Lemma83Conclusion from a pair template (data of infra_83_pair_template_clauses) whose values are marked pairs on a tail (realizes via arity + all-dominated); clause (3) by infra_83_clause3_single |  |
| done | `infra_83_conclusion_of_marked_values_idx` | infra | Lemma 8.3 assembly with per-value mark indexing (bIdx_I ≃ Fin n) |  |
| done | `infra_83_conclusion_of_realizing_onto_values` | infra | Lemma 8.3 proof (P.scheme): faithful Lemma83Conclusion from pair-template data on a tail inside the Lemma 8.2 tail once the values (R) realize p and (O) prime arrows into Y_I over X_I hitting mk_I are onto (any mark indexing) |  |
| done | `infra_83_descent_of_tuple_retractions` | infra | Thm 7.9 descent step (mixed levels nu<=l, bounded mark) with the whole-object image hypothesis replaced by retraction images of each bounded tuple toU(b',c) only |  |
| done | `infra_83_directed_cover_strong` | infra | Lemma 8.3 proof: a model covered by a strong directed system, strong in N through it, is strong in N |  |
| done | `infra_83_dominated_iff_pieces` | infra | All-domination checked on pieces: Y is all-dominated over X + b iff for every bounded c and every piece X <= Y_u <= Y holding a preimage d of (b, c), tp(d/X) in Y_u is isolated relative to its b-part (pieces exist by piece_with_tuple) |  |
| done | `infra_83_dominated_iff_primeness` | infra | All-domination iff constructive primeness on the Theorem 7.9 tail: for finite b, Y is all-dominated over X+b iff Y maps over X (b to b') into every all-dominated V over X+b' with the same type; so full_single_of_primeness loses nothing |  |
| done | `infra_83_dominated_iff_primeness_at` | infra | Pointwise at every closed level: all-domination of a finite mark iff constructive primeness (forward by infra_79_primeness_same_level, backward by dominated_of_primeness_at) |  |
| done | `infra_83_dominated_iff_small_pieces_at` | infra | At a closed level, all-domination of a finite mark iff isolation (relative to the mark, over X) of (b, M) for every small strong submodel M of Y containing b; the small-pieces reduction loses nothing |  |
| done | `infra_83_dominated_of_bounded_lists_at` | infra | At a closed level, with strong monotone finite-support pieces Piece J (size <= lam < mu) covering Y and an exhaustion D n of the indices, the mark is all-dominated once each nested bounded-width list (elements over <= n indices of D n) is isolated with the mark relative to it over X (nested_lists + dominated_of_lists_at) |  |
| done | `infra_83_dominated_of_lists_at` | infra | At a closed level a finite mark is all-dominated once Y is covered by a directed family of strong witness substructures, each inside one of nested small lists s n with (b, s n) isolated relative to b over X (embed_of_lists + dominated_of_primeness_at) |  |
| done | `infra_83_dominated_of_local_arrows` | infra | All-domination from per-list arrows into isolating pairs: if for every bounded c an arrow h_c : Y -> Y'_c makes tp(h_c(b), h_c(c)/X) isolated relative to h_c(b) over the pushed inclusion, then Y is all-dominated over X + b (local form of dominated_pull for arity removal) |  |
| done | `infra_83_dominated_of_marked_matches` | infra | All-domination of Y' over X'+b from per-bounded-tuple matches into marked sample pairs with Cor 6.16 families (nu indices sending u*=(N.b o tau, c*) into toA[X'], u* identified with (b,c) over X'); isolation from N.dominated |  |
| done | `infra_83_dominated_of_matched_tuples` | infra | All-domination of Y' over X'+b from per-bounded-tuple matching data into closed-level sample pairs (identification of (b,c) with u*, retraction images of u* in toA[X'], isolation of tp(u*/A) rel b*); matching may vary with c |  |
| done | `infra_83_dominated_of_piece_isolation` | infra | All-domination from isolation on pieces: if for every bounded c a piece X <= Y_u <= Y holds a preimage d of (b, c) with tp(d/X) in Y_u isolated relative to its b-part, then Y is all-dominated over X + b (relIso_push along j) |  |
| done | `infra_83_dominated_of_primeness` | infra | Arity removal reduced to constructive primeness: on the Theorem 7.9 tail, Y is all-dominated over X + b (finite b) once Y maps over X onto b' into every all-dominated V over X + b' with tp(b'/X) = tp(b/X) (Theorem 7.9 existence + dominated_pull); no arity bound on c |  |
| done | `infra_83_dominated_of_primeness_at` | infra | Arity removal via constructive primeness at a closed level: on the Lemma 8.3 tail (closedTail and 615-closed), Y is all-dominated over X + b once Y maps over X onto b' into every all-dominated realization V of tp(b/X) (Theorem 7.9 existence at the level + dominated_pull) |  |
| done | `infra_83_dominated_of_realizes_onto` | infra | Lemma 8.3 proof (P.scheme): at a Lemma 8.2 tail level, a realizing tuple b of X <= Y gives all-domination when every arrow into Y over X hitting b from a pair mark is onto (primeness + domination push) |  |
| done | `infra_83_dominated_of_retraction_pair` | infra | Lemma 8.3 proof (P.scheme): (7) by Lemma 6.17 retractions + Lemma 7.6: a pair with a same-level pair arrow into an all-dominated pair carrying a retraction family (almost fixing X', images of Y inside X) is all-dominated |  |
| done | `infra_83_dominated_of_retraction_pair_mixed` | infra | Lemma 8.3 proof (P.scheme): cross-level — a pair at a closed level nu with a pair arrow into an all-dominated pair at a closed level l >= nu carrying nu retractions (almost fixing X', images of Y inside X) is all-dominated (Thm 7.9 descent step) |  |
| done | `infra_83_dominated_of_small_pieces_at` | infra | At a closed level a finite mark b is all-dominated if every small strong submodel M of Y containing b has (b, M) isolated relative to b over X (tower from exists_strong_tower, countable cofinality; then dominated_of_tower_at) |  |
| done | `infra_83_dominated_of_tower_at` | infra | At a closed level a finite mark b of X <= Y is all-dominated once Y has one exhausting countable tower of small strong submodels M n (b in M 0) with each (b, M n) isolated relative to b over X (embed_of_tower + dominated_of_primeness_at) |  |
| done | `infra_83_dominated_of_tower_matches_at` | infra | At a closed level a finite mark is all-dominated once Y has an exhausting countable tower of small strong submodels containing it whose stage lists (b, M n) each have a sample match (toA into a sample base at a closed level >= mu, mu retractions almost fixing A, retraction images of the matched list in toA[X], type over X = restricted sample type, sample type isolated relative to the mark): isolation_of_matched_tuple per stage + dominated_of_tower_at |  |
| done | `infra_83_dominated_of_tuple_retractions` | infra | All-domination along an arrow of pairs into an all-dominated pair from retraction images of each bounded tuple (b,c) only (tuple (7) + host transfer + Lemma 7.6); no whole-object image hypothesis |  |
| done | `infra_83_dominated_reindex` | infra | All-domination of a mark is invariant under relabelling its index type by a bijection (via infra_82_isolated_reindex_mark); bridge from Pr.assign indices to the template ULift (Fin n) |  |
| done | `infra_83_eX_bijective` | infra | In ret-sample data the X-identification eX : F(J) -> X is bijective (surjective + F o incl o eX = F(emb) injective) |  |
| done | `infra_83_eligible_list_data` | infra | At an eligible #I, a model N ≃ F.limit I with finite pieces of size <= ls K carries an exhaustion D n of I (|D n| < #I) and monotone strong covering finite-support pieces of size <= ls K < #I: every input of dominated_of_bounded_lists_at except list isolation |  |
| done | `infra_83_em_extension_generic` | infra | Lemma 8.3 proof: generic EM order presentation from FinPieces with enumeration data (PieceEnum: small labels enumerating pieces, distinguished singleton element with distinct copies) |  |
| done | `infra_83_em_functor_generic` | infra | Lemma 8.3 proof: generic EM values are functorial (E(f) strong, E(id) = id, E(g∘f) = E(g)∘E(f)) for any FinPieces |  |
| done | `infra_83_em_natural_maps` | infra | Lemma 8.3 proof: natural strong maps of pieces (X -> Y -> L components) induce strong maps of EM values, natural in the index order |  |
| done | `infra_83_em_pieces_system` | infra | Lemma 8.3 proof: generic EM directed system and direct limit in K for any functor of finite pieces (FinPieces); Section 2 pieces as instance |  |
| done | `infra_83_em_presentation_section2` | infra | Lemma 8.3 reuse check: Section 2 pieces carry PieceEnum data (generic presentation instance) |  |
| done | `infra_83_embed_of_lists` | infra | List-based tower (Prop 7.5(1) without strong-submodel stages): if Y is covered by a directed family of strong witness substructures each inside one of nested small lists s n, and every (b, s n) is isolated relative to b over X, then Y maps over X into every N realizing tp(b/X), b to b' (element-wise map from consistent realizations; strong on each witness via the Galois amalgam; glued by arrow_of_substructure_cover) |  |
| done | `infra_83_embed_of_tower` | infra | Prop 7.5(1) along one chosen tower: if Y is exhausted by a countable tower of small strong submodels M n (b in M 0) and each (b, M n) is isolated relative to b over X, Y maps over X into every N realizing tp(b/X) sending b to b'; infra_75_embed with AllDominated replaced by isolation on the given stages (the paper's arity removal with bounded-width stages) |  |
| done | `infra_83_eval_chartlink_general` | infra | Lemma 8.3 (scheme): chart positions of J_H, W_H term-defined on their supports |  |
| done | `infra_83_eval_colours_general` | infra | 8.3 colours evaluated on H (general) |  |
| done | `infra_83_eval_dd_general` | infra | Lemma 8.3 (scheme): distinguished data carried by the evaluated maps |  |
| done | `infra_83_eval_dd_incl_general` | infra | Lemma 8.3 (scheme): the inclusion and Y_H -> L_H carry the distinguished data |  |
| done | `infra_83_eval_dd_maps_general` | infra | Lemma 8.3 (scheme): the order maps of the evaluation carry the distinguished data |  |
| done | `infra_83_eval_mark_general` | infra | Lemma 8.3 (scheme): the mark of Y_H, carried by F^b(f), named by closed terms |  |
| done | `infra_83_eval_occ_general` | infra | Lemma 8.3 (scheme): occurrences of Y_H in the expansion, vertex reducts |  |
| done | `infra_83_eval_rep_general` | infra | Lemma 8.3 (scheme): occurrences of Y_H in the evaluation are terms, carry their vertex sort and their J + W representation |  |
| done | `infra_83_eval_ret_general` | infra | Lemma 8.3 (scheme): retractions of the evaluation and their supports |  |
| done | `infra_83_eval_small_general` | infra | Lemma 8.3 (scheme): values of F^b on finite suborders are bounded below the level |  |
| done | `infra_83_eval_supp_general` | infra | Lemma 8.3 (scheme): horizontal supports and representation equalities |  |
| done | `infra_83_eval_template_general` | infra | 8.3 template read off the evaluation on H (general) |  |
| done | `infra_83_eval_wit_general` | infra | Lemma 8.3 (scheme): vertex LS witness covers of the evaluated maps |  |
| done | `infra_83_evaluate_on_H_general` | infra | 8.3 evaluate template on H (general) |  |
| done | `infra_83_exists_gap` | infra | A (nu^+)-order-saturated order J, nu regular, has a nu-gap: a lower set A such that fewer than nu points of A are bounded above in A and fewer than nu points of A^c are bounded below in A^c (strictly increasing nu-sequence by extend_strictMono, its lower hull, saturation of the cut (range, S')); the cut where Lemma 8.3 inserts the fresh convex strip |  |
| done | `infra_83_expansion_transport` | infra | Transport of a pair-language expansion along a tau-isomorphism: if A0's L-structure has phi-reduct its L'-structure and e : A0 = A as L'-structures, the induced L-structure on A has phi-reduct the L'-structure of A (hAf/hAr of piece_clauses_of_match for scheme values) |  |
| done | `infra_83_finPieces_pieces` | infra | Generic EM value F.limit I: if every F.obj k has size <= lam, the pieces range(canon(J ∪ {i0})) for finite J ⊆ I are monotone, size <= lam, strong and covering (template piece data for Y_I ≅ FY.limit I) |  |
| done | `infra_83_finite_support` | infra | Finite supports in F(Z): every element of an order presentation value F(Z) has a finite support s, lying in F(S) for every nonempty S containing s (realize_surjective, realize_map); supplies the support sets of piece_of_support |  |
| done | `infra_83_from_values` | infra | Lem 8.3 presentation of the values |  |
| done | `infra_83_full_single_of_bounded_lists` | infra | Lemma 8.3 (full_single) reduces to, at each closed well-ordered level: realization of the prescription by the template mark, plus strong monotone covering finite-support pieces of Y_I of size <= lam < #I over an index type with exhaustion D n (|D n| < #I) such that each nested bounded-width list is isolated with the mark relative to it over X_I |  |
| done | `infra_83_full_single_of_dominated` | infra | Lemma 8.3 from the pair-language templates once, at each closed well-ordered level, the template mark realizes the prescription and is all-dominated over X_I (equivalent to the primeness form) |  |
| done | `infra_83_full_single_of_dominated_target` | infra | Lemma 8.3 from the templates once, at each closed well-ordered level, the template mark realizes the prescription and Y_I maps over X_I into some V where the image of the mark is all-dominated (pulled back by dominated_pull) |  |
| done | `infra_83_full_single_of_pieces` | infra | Lemma 8.3 (P.scheme) reduced to realization plus isolation on pieces: Lemma83Conclusion holds once, at every closed-tail well-order I, the template mark realizes the prescribed type and every bounded (mk_I, c) type is isolated on some piece X_I <= Y_u <= Y_I holding a preimage |  |
| done | `infra_83_full_single_of_primeness` | infra | Lemma 8.3 (P.scheme) reduced to realization plus constructive primeness: Lemma83Conclusion holds once at every closed-tail well-order I the template mark realizes the prescribed type and Y_I maps over X_I (carrying the mark) into every all-dominated realization of the mark's type at level #I; no width bound on dominated tuples |  |
| done | `infra_83_full_single_of_realization_target` | infra | Lemma 8.3 from the templates once, at each closed well-ordered level, Y_I maps over X_I into some V where the image of the template mark realizes the prescription and is all-dominated (both pulled back: realizes_pull, dominated_pull); Theorem 7.9 existence supplies V, the template arrow h remains |  |
| done | `infra_83_full_single_of_ret_evals` | infra | Lemma 8.3 (P.scheme) reduced to arrows into retraction-expanded samples with >= #I evaluation indices mapping Y_I into X_I |  |
| done | `infra_83_full_single_of_sample_arrows` | infra | Lemma 8.3 (P.scheme) reduced to retraction-carrying arrows from the template values into marked sample pairs |  |
| done | `infra_83_full_single_of_sample_families` | infra | Lemma 8.3 (P.scheme) reduced to arrows into marked samples whose Cor 6.16 family has >= #I members sending Y_I into X_I |  |
| done | `infra_83_full_single_of_small_pieces` | infra | Lemma 8.3 from the templates once, at each closed well-ordered level, the template mark realizes the prescription and every small strong submodel of Y_I holding the mark is isolated relative to it over X_I (exact form of the remaining all-domination input) |  |
| done | `infra_83_full_single_of_template_arrows` | infra | Lemma 8.3 from the templates once, at each closed well-ordered level, Y_I maps over X_I into every all-dominated realization (V,b') of the prescribed type carrying the mark to b' up to a relabelling ULift(Fin n) = idx; Theorem 7.9 existence at closed levels supplies (V,b'), realization and all-domination pulled back. Remaining: the template arrow (constructive primeness of Y_I) |  |
| done | `infra_83_full_single_of_template_list_matches` | infra | Lemma 8.3 (full_single) reduces to realization of the template mark plus, for every template piece system and n, a sample match of (mark, nestedList n) into an actual sample pair A <= U at a closed level >= #I (toA : X_I -> A, #I almost-fixing retractions, retraction images in toA[X_I], same Galois type along toA, tp(dU/A) isolated rel. mark); isolation discharged via isolation_of_matched_tuple |  |
| done | `infra_83_full_single_of_template_list_piece_arrows` | infra | Lemma 8.3 (full_single) from realization of the template mark + for every template piece system and n, piece-arrow data for (mark, nestedList n) into a marked sample pair (piece Y_u over X_I with preimage d, h over toA, marks to N.b∘tau, >= #I good Cor 6.16 indices); this is the planned tip infra_83_dominated_of_list_piece_arrows |  |
| done | `infra_83_full_single_of_template_list_piece_data` | infra | Lemma 8.3 (full_single) from realization + per (D, Piece, n) template-side piece data for (mark, nestedList n) (strong psi : X_I -> F(J0), e0, gY : Y_u -> F(Jp) in F[N.Y], L0-reading with ret = G, sort meet, marks) into a ret-sample marked pair; via infra_83_one_match_of_piece |  |
| done | `infra_83_full_single_of_template_lists` | infra | Lemma 8.3 (full_single) reduces to: at each closed well-ordered level, realization of the prescription by the template mark, and isolation (relative to the mark over X_I) of the mark with each nested bounded-width list for any exhaustion D of I and monotone strong covering finite-support pieces of Y_I of size <= ls K; the piece data itself is now supplied by the template |  |
| done | `infra_83_full_single_of_towers` | infra | Lemma 8.3 from the templates once, at each closed well-ordered level, the template mark realizes the prescription and Y_I has one exhausting countable tower of small strong submodels containing the mark whose stages are isolated relative to the mark over X_I |  |
| done | `infra_83_full_single_of_value_matches` | infra | Lemma83Conclusion for the constructed pair template from bounded-list matches of each value (per bounded c: marked sample N, toA : X_I -> N.X, >= #I Cor 6.16 indices sending u* into toA[X_I], tp(mk_I,c/X_I) = tp(u*/N.X)|toA); no whole-value arrow |  |
| done | `infra_83_full_single_reduction` | infra | Lemma 8.3 (P.scheme) reduced, for the constructed pair template (infra_83_pair_template_clauses), to (R) values realize p and (O) onto prime arrows on the Lemma 8.2 tail |  |
| done | `infra_83_gY_strong_of_FZ` | infra | Strongness of gY from a Y_H = F(Z_H) identification: if the piece is identified with F(Z0) by a strong psiY and gY = F(eZ) o psiY for an order embedding eZ, then gY is strong |  |
| done | `infra_83_good_codes_of_match` | infra | at least #X_I evaluation indices send matched Y_I into matched X_I (closure + sort intersection + eval law + code cover) |  |
| done | `infra_83_good_of_closure` | infra | good evaluation indices from closure of Y_I under ret and the sort intersection Y_I ∩ X = X_I |  |
| done | `infra_83_good_of_ret_eval` | infra | Good retraction indices from the retraction evaluation g(code_i, F y) = F(incl(r_i y)) |  |
| done | `infra_83_homogeneous_hulls_general` | infra | 8.3 homogeneous finite hulls (general) |  |
| done | `infra_83_hull_card_le` | infra | The term hull of v : iota -> M has at most max aleph0 #(iota ⊕ Σ L.Functions) elements (a quotient of L.Term iota): source of the piece-size bound F.obj k <= lam for template_list_data |  |
| done | `infra_83_hull_card_le_finite` | infra | For a finite tuple the term hull has at most max aleph0 #(Σ L.Functions) elements |  |
| done | `infra_83_hull_closed_strong` | infra | Lemma 8.3 proof: submodels containing the LS hull N_s of each of their finite subsets are strong |  |
| done | `infra_83_hull_emb_const` | infra | matches of template hulls carry designated constants (marks) to the sample's constants |  |
| done | `infra_83_hull_emb_ext` | infra | Embeddings of a term hull are determined by the generators (compatibility of partial matches) |  |
| done | `infra_83_hull_emb_term` | infra | matches of template hulls evaluate terms at the matched generators |  |
| done | `infra_83_hull_eq_card` | infra | Chart colimit orders have #I ≤ #J_I ≤ #(Finset I)·LS(K) (so #J_I = #I on levels ≥ LS(K)) |  |
| done | `infra_83_hull_eq_coord_embedding` | infra | F_X(I) ≅ F(J_I) / F_Y(I) ≅ F(Z_I) now also give I ↪o J_I (coordinates of the chart colimit) |  |
| done | `infra_83_hull_finpieces` | infra | Lemma 8.3 proof: hull pieces of an expansion with vertex LS witnesses form FinPieces K |  |
| done | `infra_83_hull_image_closed` | infra | Image of a hull piece stays in a closed set: if every element of the piece is a term in generators v, mN is an L-embedding, and T is closed under L-functions and contains mN(v i), then mN[A] is inside T (the range clause gY x in F[M.Y] from the Y-copy closure) |  |
| done | `infra_83_hull_in_sort` | infra | Lemma 8.3 proof: in LS-closed samples, hulls of tuples from a function-closed strong sort (X or Y) are strong submodels of that sort |  |
| done | `infra_83_hull_match_compat` | infra | Partial matches of hull pieces into one sample are compatible along position maps |  |
| done | `infra_83_hull_mk_realize` | infra | Term-hull elements are terms evaluated at the generators |  |
| done | `infra_83_hull_presentation` | infra | Lemma 8.3 proof: enumerated hull pieces and the EM order presentation of expanded samples |  |
| done | `infra_83_hull_range` | infra | Lemma 8.3, 3g.12 (open): the Y-hull image lies in F[M.Y]: g(m_s(yHull x')) in range F |  |
| done | `infra_83_hullstrong_substructures` | infra | Lemma 8.3 proof: vertex LS witnesses — strong closed substructures give HullStrong |  |
| done | `infra_83_isolation_descend_pair` | infra | Lemma 8.3 proof (P.scheme): 'the actual sample pair is all-dominated' — Lemma 7.6 applied to (7) along an arrow of pairs: bounded tuples with tied-free lift have tp(b,c/X) isolated relative to b; and all-domination descends when (7) holds for every bounded tuple |  |
| done | `infra_83_isolation_matched_general` | infra | 8.3 isolation from a matched tuple (general) |  |
| done | `infra_83_isolation_of_matched_tuple` | infra | Bounded-arity step for one matched tuple: X_H -> X by toA, u in Y_H identified with u* in the sample (Galois type over X_H), only retraction images of u* in toA[X_H], tp(u*/X) isolated rel b* => tp(u/X_H) isolated rel b (tuple (7) + left congr + mixed Lemma 7.6); no arrow of Y_H |  |
| done | `infra_83_joint_S3_good` | infra | Joint ret-admitted samples (homogeneous through n, size ≥ κ) live in structures where every finite part of X is fixed by μ codes whose ret-translates send Y into X |  |
| done | `infra_83_joint_demand` | infra | Lemma 8.3 proof: coherent color extraction retaining size and order saturation as one cardinal demand |  |
| done | `infra_83_joint_extension` | infra | Lemma 8.3, stage 3, sub-plan 3f.12: the joint extension e_L : J^L_I -> J+ of the matched positions (J_H into emb[J], W_H into W) |  |
| done | `infra_83_joint_extension_abstract` | infra | Lemma 8.3, stage 3, sub-plan 3f.11: order-theoretic joint extension of a partial map Q -> emb[A] + W + emb[A^c] with Q = Low + W_H + Up (extend into the three saturated pieces and glue) |  |
| done | `infra_83_kapL_X` | infra | Lemma 8.3, stage 3, sub-plan 3f.4: kappa^L_s extends the X-match (kappa^L_s o iota = emb o kappa_s) |  |
| done | `infra_83_kapL_compat` | infra | Lemma 8.3, stage 3, sub-plan 3f.3: kappa^L_s is compatible along s subset t |  |
| done | `infra_83_kapL_le_iff` | infra | Lemma 8.3, stage 3, sub-plan 3f.9: the matches kappa^L_s of positions of small supports glue to a strictly monotone map on J^L_I (order of positions iff order of matches) |  |
| done | `infra_83_kapL_strictMono` | infra | Lemma 8.3, stage 3, sub-plan 3f.2: the sort-2 match kappa^L_s is strictly monotone |  |
| done | `infra_83_kapL_val` | infra | Lemma 8.3, 3g.5: the hull match is read through kappa^L_s on the whole L-hull: F(kappa^L_s)(eps_s hl) = g(m_s hl) |  |
| done | `infra_83_labFun_natural` | infra | Lemma 8.3 proof: labels are natural under E(f): labFun a (E(f) ∘ x) = E(f) (labFun a x) |  |
| done | `infra_83_label_symbols` | infra | Lemma 8.3 proof: old template labels as function symbols (labLang E) interpreted on E(I); labels realize support terms on the skeleton, so the skeleton generates E(I) |  |
| done | `infra_83_label_transport` | infra | Lemma 8.3 proof: labels transported along an injection e : E(I) → N (for the Y-sort, Y ≅ F(Z)); range e closed, transported skeleton generates range e |  |
| done | `infra_83_large_saturated_samples` | infra | Lemma 8.3 proof: arbitrarily large κ-order-saturated pair samples on the tail (samples_strip over a saturated padded dense J) |  |
| done | `infra_83_lemma_8_3_full_single` | infra | Lemma 8.3 for P.scheme, faithful form: Lemma83Conclusion P.scheme Pr (template values are the marked pairs incl. edge and marks; arrows of (2) are F^b(f) as marked arrows; every pair isomorphic as marked pair to a value) |  |
| done | `infra_83_lemma_8_3_full_single_closed` | infra | Lemma 8.3 with tail inside infra_615_closed |  |
| done | `infra_83_lemma_8_3_single` | infra | Lean lemma_8_3 statement for the Prop 5.6 scheme |  |
| done | `infra_83_lemma_8_3_weak_single` | infra | Weaker cycle-95 form of Lemma 8.3 for P.scheme (doubled template; vertexwise isos unrelated to the pair edge/marks; some marked arrow per order embedding) |  |
| done | `infra_83_limit_into_sample` | infra | The bundled-piece EM value F(I) embeds strongly into a homogeneous sample, generators to bundles |  |
| done | `infra_83_list_piece_tail_of_stages` | infra | Lemma 8.3: the tail of ListPieceData83 (the piece data of one nested list) assembled from stages 0-5 |  |
| done | `infra_83_list_realizations` | infra | List-based tower, realizations: for small lists s n of Y with each (b, s n) isolated relative to b over X and N realizing tp(b/X), there are realizations s' n in N matching (b, s n) over X for every n and consistent along entries repeated in s (n+1) (iterated infra_75_place; no strong-submodel stages) |  |
| done | `infra_83_ls_expanded_samples` | infra | Lemma 8.3 proof: large order-saturated samples X = F(J) ≤ Y ≤ L = F(J⁺) with L expanded by vertex LS witnesses (reduct L, nonempty closed sets strong, X and Y closed) |  |
| done | `infra_83_ls_pair_lang` | infra | Lemma 8.3 proof: LS-closedness passes to further expansions of lsLang K (HullStrong for the pair language) and hulls of tuples from closed sorts stay in the sort |  |
| done | `infra_83_ls_presentation` | infra | Lemma 8.3 proof (single sort): K with arbitrarily large models has an order presentation from coherent types of LS-closed expansions |  |
| done | `infra_83_ls_system` | infra | Lemma 8.3 proof: coherent finite-subset LS system over an arbitrary index type |  |
| done | `infra_83_m_yHull_mk` | infra | The hull match of a Y-piece class is the sample value of the Y-term at the bundle |  |
| done | `infra_83_map_unique_of_surj` | infra | Chart transition order embeddings h_e are unique (F(h₁)∘ε = F(h₂)∘ε, ε surjective ⇒ h₁ = h₂) |  |
| done | `infra_83_mark_hull_val` | infra | Lemma 8.3, 3g.9: the hull match reads the template mark constant as the sample mark: g(m_s(yHull markY_i)) = F(markY M i) |  |
| done | `infra_83_mark_language` | infra | Lemma 8.3 proof: the mark as designated terms: n mark constants (n = Pr.n fixed by the prescription), interpretation, closure, countable |  |
| done | `infra_83_mark_positions` | infra | Mark positions of a piece tuple: every tuple d of a one-vertex piece indexed by Fin n + cIdx has d (inl a) = <*, m a> with m k := (d (inl k)).2 (hdm of the piece data) |  |
| done | `infra_83_mark_values` | infra | Lemma 8.3 proof: the mark of a sample indexed by Fin Pr.n (markY) and Y closed under the mark constants |  |
| done | `infra_83_marked_iff_pieces` | infra | Marked pairs checked on one piece holding the mark: (X <= Y, b) is marked iff b0 realizes the prescribed type in a piece Y0 holding it and every bounded (b, c) type is isolated on every piece holding a preimage |  |
| done | `infra_83_marked_of_marked_matches` | infra | Template-side pair X'<=Y' with finite b is marked (b realizes p_X' and Y' all-dominated over X'+b) from per-bounded-tuple matches into marked sample pairs with Cor 6.16 families; no arrow of the whole Y' |  |
| done | `infra_83_marked_of_marked_matches_card` | infra | Marked from bounded matches where each match only needs at least nu Cor 6.16 indices whose images of u* lie in toA[X'] (retain exactly nu: infra_83_pick_retained) |  |
| done | `infra_83_marked_of_pieces` | infra | Marked from pieces: X <= Y with mark b is marked once a piece X <= Y0 <= Y holding a preimage of b realizes the prescribed type there (realizes_push) and every bounded c has a piece holding a preimage of (b, c) with relatively isolated type |  |
| done | `infra_83_marked_of_sample_arrow` | infra | Lemma 8.3 proof (P.scheme): a pair with a mark-preserving pair arrow into a marked sample pair at a closed level >= its own, carrying a retraction family into the image of X, is marked (realizes + all-dominated) |  |
| done | `infra_83_marked_of_sample_tuples` | infra | A pair with an arrow of pairs into a marked sample pair is marked (realizes p_X, all-dominated over X+b) given only that the nu retractions send each bounded tuple (b,c) into the image of X |  |
| done | `infra_83_marked_pair_transport` | infra | Lemma 8.3 proof (P.scheme): marked pairs are invariant under an onto arrow of the upper object (realizes with the same realEq, all-domination), MarkedPair.pushY |  |
| done | `infra_83_marked_sub_pair` | infra | Lemma 8.3 proof (P.scheme): a sub-pair X <= Y of a marked pair over X containing the mark is marked (realizes with the same realEq + all-dominated), MarkedPair.pullY |  |
| done | `infra_83_match_cut` | infra | Lemma 8.3, stage 3, sub-plan 3f.10: the matched positions respect the cut of W_H (X-chart positions below W_H go into emb[A], above into emb[A^c], W_H positions into the strip W) |  |
| done | `infra_83_mix_hullVal_match` | infra | Matches of the X and Y sublanguage pieces into a sample commute with the mixed sort map (template ηXY) |  |
| done | `infra_83_mix_pair_into_sample` | infra | The mixed sublanguage template pair X_I ≤ Y_I (subLangMixHom) maps strongly into a homogeneous sample, commuting with the inclusion |  |
| done | `infra_83_mix_pair_into_sample_along` | infra | Mixed sublanguage template pair into a homogeneous sample along I ↪o S.α |  |
| done | `infra_83_mix_pair_into_saturated_sample` | infra | The mixed template pair of a small well-order maps strongly into an order-saturated homogeneous sample |  |
| done | `infra_83_nested_lists` | infra | Nested bounded-width lists from an exhaustion D n (size < mu) of the index set: with pieces Piece J over finite J of size <= lam < mu covering Y, the lists of elements in a piece over <= n indices of D n are small, nested, and absorb every piece (entries of list n have width <= n) |  |
| done | `infra_83_one_match_of_piece` | infra | Lemma 8.3 proof (P.scheme): one bounded-list match from template-side piece data (arrows toA, h, tau from gY; count from the bounded retraction clause hcnt for the tested list only) |  |
| done | `infra_83_orderEmbOfFin_placeSucc` | infra | Position maps of supports commute with increasing enumerations |  |
| done | `infra_83_orderPieces_cocone` | infra | Order cocones ι_s : H_(|s|-1) ↪o J induce strong maps (F∘H)(I) → F(J) restricting to F(ι_s) |  |
| done | `infra_83_orderPieces_cocone_bij` | infra | Covering order cocones make (F∘H)(I) → F(J) a strong bijection |  |
| done | `infra_83_orderPieces_hom` | infra | F along functors of orders: natural order embeddings g_k induce strong PiecesHom k ↦ F(g_k) |  |
| done | `infra_83_orderPieces_iso_limit` | infra | F faithful on order embeddings; F(order iso) surjective; natural order isos give strong bijective maps of EM values of F-along-order functors |  |
| done | `infra_83_order_arrows` | infra | Lem 8.3 order arrows |  |
| done | `infra_83_order_arrows_mixed` | infra | Lemma 8.3(2) cross-level order arrows for P.scheme |  |
| done | `infra_83_order_colimit` | infra | Directed colimit J_I of a functor of linear orders over finite supports of I: linear order, compatible order embeddings ι_s, F(ι_s) cover F(J_I) |  |
| done | `infra_83_order_colimit_card` | infra | Size of J_I: #J_I ≤ #(finite supports)·κ; coherent strictly increasing coordinates give I ↪o J_I |  |
| done | `infra_83_order_colimit_natural` | infra | J_I universal property (lift) and naturality in I: f : I ↪o I' induces J_f : J_I ↪o J_I' on generators ι_s x ↦ ι_{f(s)}(h(indexCast f s) x) |  |
| done | `infra_83_order_extend_linear` | infra | Order saturation extends any strictly monotone partial map from ANY linear order of size < κ (not only well-orders): the paper's extension of partial matches to J_H → J, W_H → W (OrderSat83.extend_strictMono_linear / extend_orderEmbedding_linear) |  |
| done | `infra_83_order_sat_extension` | infra | Lemma 8.3 proof: κ-order saturation and the extension lemma (partial embeddings of a well-order of size < κ extend into a κ-saturated order) |  |
| done | `infra_83_order_sat_lex` | infra | Lemma 8.3 proof: I ×lex J0 is κ-order-saturated for a well-order I with top and κ-saturated J0 (saturated orders of the level size from a small saturated J0) |  |
| done | `infra_83_order_sat_pilex` | infra | Lemma 8.3 proof: lex power Lex(ι → V) is κ-order-saturated (ι well-order with small sets strictly bounded; V without endpoints separating small S ≤ U) |  |
| done | `infra_83_padded_dense_exists` | infra | Lemma 8.3 proof: padded dense orders of every infinite size exist |  |
| done | `infra_83_pair2_samples` | infra | Lemma 8.3 proof: samples in the two-copy pair language (sublanguage τ+LS+ret+labels restricted to X keeps X and Y closed, restricted labels generate X from the J-skeleton; full label copy generates L from the J⁺-skeleton) |  |
| done | `infra_83_pair2_template` | infra | Lemma 8.3 proof: concrete three-sort template in pairLang2 (coherent colors of J/Z/W skeleton bundles; X_H, Y_H sublanguage hulls, L_H full hulls; strong natural X→Y→L; order presentation with values F_L(I)) |  |
| done | `infra_83_pair3_samples` | infra | Lemma 8.3 proof: three-copy pair samples (pairLang3: X-restricted labels, Y-labels transported along ι : F(J) ≅ Y via F, full labels); X, Y closed in their languages; Y-labels on the ι-skeleton realize F∘ι of support terms |  |
| done | `infra_83_pair3_template` | infra | Lemma 8.3 proof: three-language template (X_H in pairLang, Y_H in pairLang2, L_H in pairLang3): coherent colors of the J/Z/W skeleton bundles, strong natural X→Y→L, order presentation with values F_L(I) |  |
| done | `infra_83_pair3_template_strong` | infra | Lemma 8.3 proof: pair3 template strongness: sort maps X_H → Y_H → L_H strong (and their composite), maps induced by any order embedding (mixed sizes) strong on each sort and commuting with the sort maps |  |
| done | `infra_83_pairMS2_Y_F_pieces` | infra | F_Y ≅ F∘H: Y-pieces naturally iso to k ↦ F(H_k), e ↦ F(h_e); F_Y(I) ≅ (F∘H)(I) strong bijective |  |
| done | `infra_83_pairMS2_Y_chart_functor` | infra | Y-chart order embeddings h_e form a functor (h_id = id, h_(e≫f) = h_f ∘ h_e) |  |
| done | `infra_83_pairMS2_Y_chart_maps` | infra | Lemma 8.3 proof: transported Y-piece maps on F(H_k) (Z-charts) form a functor moving skeleton coordinates, as for X |  |
| done | `infra_83_pairMS2_Y_chart_natural` | infra | Y-chart pieces natural: ε_l ∘ F_Y(e) = E.map h_e ∘ ε_k for an order embedding h_e |  |
| done | `infra_83_pairMS2_Y_chart_pieces` | infra | Lemma 8.3 proof: Y-pieces naturally isomorphic (strong natural PiecesHom, bijective in each arity) to chart pieces k ↦ F(H_k) (Z-charts) |  |
| done | `infra_83_pairMS2_Y_charts_coherent` | infra | Lemma 8.3 proof: coherent coordinate charts of the Y-pieces (Z-coordinates), as for X |  |
| done | `infra_83_pairMS2_Y_coord_charts` | infra | Lemma 8.3 proof: Y-piece charts characterize skeleton points, chart order and labels |  |
| done | `infra_83_pairMS2_Y_hull_eq_FZ` | infra | F_Y(I) ≅ F(Z_I) (strong bijective) with Z_I the directed colimit of the Y-chart orders |  |
| done | `infra_83_pairMS2_Y_limit_of_cocone` | infra | F_Y(I) ≅ F(J) (strong bijective) from any covering cocone of the Y-chart orders |  |
| done | `infra_83_pairMS2_Y_marks` | infra | Lemma 8.3 proof: marks as designated terms of the Y-template: mark constants give b_I in F_Y(I), preserved by F_Y(f) and transported by F(Z_f) |  |
| done | `infra_83_pairMS2_Y_pieces_coord` | infra | Lemma 8.3 proof: Y_k ≅ F(Z_k) sends the a-th Z-coordinate of the piece to the skeleton point of z a, with z : Fin (k+1) → Z_k injective |  |
| done | `infra_83_pairMS2_c_parametric` | infra | Lemma 8.3 proof: X/Y chart chain parametric in the coherent colors c (chart_natural_c, chart_functor_c, F_pieces_c, hull_natural_c) |  |
| done | `infra_83_pairMS2_chart_limits` | infra | Lemma 8.3 proof: EM values of the X- and Y-pieces are strongly and bijectively mapped onto the EM values of the chart pieces (F_X(I) ≅ F_X^c(I), F_Y(I) ≅ F_Y^c(I)); generic PiecesHom.limMap_bijective |  |
| done | `infra_83_pairMS2_hull_natural` | infra | F_X(I) ≅ F(J_I) and F_Y(I) ≅ F(Z_I) naturally in I: m_I' ∘ F_X(f) = F(J_f) ∘ m_I |  |
| done | `infra_83_pairMS2_limit_local` | infra | Lemma 8.3 proof: local form of the limit pieces - every element of F_X(I), F_Y(I) comes from a finite piece, each finite piece ≅ F(J_k), F(Z_k) |  |
| done | `infra_83_pairMS2_template` | infra | Lemma 8.3 proof: pair template over X- and Y-sample-like structures with X_k ≅ F(J_k) and Y_k ≅ F(Z_k) (bijective τ-embeddings) for every finite piece |  |
| done | `infra_83_pairMS3_coherent_colors` | infra | coherent colors over ret-admitted samples (pairMAdmittedS3) |  |
| done | `infra_83_pairMS3_coherent_colors_demand` | infra | Lemma 8.3: coherent colors over ret-admitted samples with the saturation demand retSatS3 (J and the strip W kappa-saturated) |  |
| done | `infra_83_pairMS3_joint` | infra | Lemma 8.3: joint theorem for the pair template with X_H the X-sort part of Y_H |  |
| done | `infra_83_pairMS_template` | infra | Lemma 8.3 proof: marked template over sample-like structures: strong natural X→Y→L, presentation, order-embedding maps, and every X-piece τ-isomorphic to F of its chart |  |
| done | `infra_83_pairM_colors_demand` | infra | Lemma 8.3 proof: coherent colors of the marked expansion under the joint size / order-saturation demand |  |
| done | `infra_83_pairM_template` | infra | Lemma 8.3 proof: template with the mark as designated terms in the Y-language (pairLangM2/M3, chart relations): coherent colors, strong natural X→Y→L, presentation, strongness incl. order-embedding maps |  |
| done | `infra_83_pairR_samples` | infra | Lemma 8.3 proof: pair samples with representation positions in the X-language: X and Y closed in their languages, every set closed under the X-language meets X in F(J_S) (chart generation), Y-labels and full labels realize support terms |  |
| done | `infra_83_pairR_template` | infra | Lemma 8.3 proof: template with representation positions (X_H in pairLangR, Y_H in pairLangR2, L_H in pairLangR3): coherent colors, strong natural X→Y→L, order presentation, template strongness incl. order-embedding maps |  |
| done | `infra_83_pair_into_sample` | infra | The template pair (sub-bundle X ≤ bundle Y) of I maps strongly into a homogeneous sample, commuting with the inclusion |  |
| done | `infra_83_pair_into_sample_along` | infra | The template pair of I maps strongly into a homogeneous sample along any I ↪o S.α |  |
| done | `infra_83_pair_language` | infra | Lemma 8.3 proof: the pair language τ(K) + LS witnesses + ret + old template labels (HullStrong for LS-closed reducts, closed sorts, ≤ LS(K) function symbols) |  |
| done | `infra_83_pair_limit_desc` | infra | Compatible strong piece embeddings of a template pair into a sample pair extend to commuting strong embeddings of the EM values |  |
| done | `infra_83_pair_pieces` | infra | Lemma 8.3 proof: FinPieces functors for the X, Y, L components coded by the coherent pair colors, with natural strong maps X -> Y -> L |  |
| done | `infra_83_pair_sample_family` | infra | Lemma 8.3 proof: expanded pair samples as a thinning-closed ColorSample family (colors = iso types of displayed finite hulls in the fixed finitary expansion; set-sized palettes; arbitrarily large) |  |
| done | `infra_83_pair_samples_X` | infra | Lemma 8.3 proof: samples in the pair language (LS witnesses + ret + labels of F) with LS-closed reduct, X = range F(emb) closed under all symbols and generated by the J-skeleton |  |
| done | `infra_83_pair_sort_chain` | infra | Lemma 8.3 proof: generic sort chain X → Y → L of bundled hull pieces (nested sort selections σ∘τ ⊆ σ ⊆ all), strong natural PiecesHoms and composite template maps |  |
| done | `infra_83_pair_template_clauses` | infra | Lemma 8.3 clauses (1)-(2), unmarked, in Lemma83Conclusion format: TermTemplate F^b on the doubled shape, values iso to scheme objects X_I → Y_I carrying the edge, order embeddings give commuting system arrows equal to F^b(f) |  |
| done | `infra_83_pair_template_clauses_small` | infra | pair_template_clauses plus finite pieces FY of size <= ls K with Y_I ≅ FY.limit I at every eligible #I (feeds eligible_list_data for the template Y_I) |  |
| done | `infra_83_pair_term_template` | infra | Lemma 8.3 proof: the pair template F^b as a TermTemplate on the doubled shape (values F_X(I) → F_Y(I), maps F_X(f), F_Y(f)) |  |
| done | `infra_83_pair_values` | infra | Lemma 8.3 clauses (1)-(2) without the mark: values X_I ⊆ Y_I are scheme objects at level |I| (iso to F_X(I) → F_Y(I)), and order embeddings give strong commuting arrows equal to F_X(f), F_Y(f) |  |
| done | `infra_83_pair_values_small` | infra | infra_83_pair_values plus the uniform piece bound #(FY.obj k) <= ls K for the template's finite pieces (subLangPieces_card + pairLangM2_functions_le); with ls K < mu this is the lam < mu of template_list_data for Y_I ≅ FY.limit I |  |
| done | `infra_83_piece_XH_of_chart` | infra | X-sort reading of a piece from its chart: if gY[Y_u] meets the X-copy W exactly in the chart copy C and C lies in gY[X'], then every point of gY[Y_u] in W comes from X' (hXH of piece_meet) |  |
| done | `infra_83_piece_for_list` | infra | Piece, preimage and mark positions for one bounded list: for incl' : X' -> Y', a mark b indexed by Fin n and a bounded c, a piece X' <= Y_u <= Y', a preimage d of (b, c) and mark positions m with d (inl a) = <*, m a> (hj, hjd, hdm of the piece data) |  |
| done | `infra_83_piece_into_sample` | infra | Lemma 8.3 proof: template pieces embed in every homogeneous bundled sample at the enumerated bundles (representation equalities hold in actual samples) |  |
| done | `infra_83_piece_mark_reading` | infra | Mark reading of a piece from mark constants: if template marks are constants of the piece, mN embeds the piece into the sample, the sample reads the constants through g as F(markY M k), and gY = g o mN, then gY (m k) = F(markY M k) |  |
| done | `infra_83_piece_matches` | infra | Compatible partial matches of the template pieces into a homogeneous bundled sample |  |
| done | `infra_83_piece_matches_bounded` | infra | bounded-arity compatible matches of template pieces into a sample homogeneous through n |  |
| done | `infra_83_piece_matches_bounded_along` | infra | Bounded-width pieces along an arbitrary order map e : D -> S.alpha into a sample homogeneous only through arity n: pieces on supports of size <= n embed compatibly, generators to moved bundles (with infra_83_sample_tp_orderMap_bounded) |  |
| done | `infra_83_piece_matches_tp` | infra | Compatible matches of template pieces from bundle families with the template colors, indexed by supports of I |  |
| done | `infra_83_piece_object` | infra | Template piece between X' and Y' holding a small set: for incl' : X' -> Y' at level nu and at most nu points s of Y', a scheme object Y_u at level nu with inclu : X' -> Y_u, j : Y_u -> Y', inclu ; j = incl', j[Y_u] containing every s i (LS at exact cardinality, coherence) |  |
| done | `infra_83_piece_of_suborder` | infra | A piece Y_u = F(Z_u) from a sub-order: if Y' is identified with F(Z) by a tau-iso phi, sZ : Z0 <-o Z with |F(Z0)| = nu, and phi o incl' lands in F(sZ)[F(Z0)], then there is a piece X' <= Y_u <= Y' with a strong psiY : Y_u -> F(Z0) and phi o j = F(sZ) o psiY |  |
| done | `infra_83_piece_of_support` | infra | A piece Y_u = F(S) on a support set holding given points: for Y' identified with F(Z), S in Z with #S = nu, phi o incl' landing in F(S), and points w with phi-images in F(S), a piece X' <= Y_u <= Y' with strong psiY : Y_u -> F(S), phi o j = F(S -> Z) o psiY, holding every w i (piece_of_suborder now also gives psiY onto) |  |
| done | `infra_83_piece_with_tuple` | infra | Template piece holding a preimage of a small tuple: for incl' : X' -> Y' and at most nu occurrences w of Y' (e.g. seqJoint b c), a piece X' <= Y_u <= Y' and a tuple d of Y_u with j(d) = w |  |
| done | `infra_83_pieces_coord_natural` | infra | Lemma 8.3 proof: template piece maps send the hull element of coordinate (a, σ i) to that of (e a, σ i) |  |
| done | `infra_83_pieces_hom_comp` | infra | Lemma 8.3 proof: composition of piece transformations and of the induced template maps (sort chain X -> Y -> L) |  |
| done | `infra_83_pieces_rel_natural` | infra | Lemma 8.3 proof: template piece maps preserve and reflect every full-language relation of hull elements (in the witness samples) |  |
| done | `infra_83_pieces_transport` | infra | Monotone strong covering pieces of size <= lam on M transport to any N ≃ M (images under the iso); moves FY.limit I pieces to Y_I along eY |  |
| done | `infra_83_pilex_params` | infra | Lemma 8.3 proof: parameters for the lex power: ι = κ⁺.ord.ToType (small sets bounded) and V = Lex(ιᵒᵈ × ι) (endpoint-free, separates small S ≤ U) |  |
| done | `infra_83_preclosure_general` | infra | 8.3 remaining pre-closure properties (general) |  |
| done | `infra_83_ra_exhaust_general` | infra | Lemma 8.3 (scheme): nested bounded lists exhausting Y_H with uniform finite horizontal arity per step and the vertex witness models |  |
| done | `infra_83_ra_pullback_general` | infra | Lemma 8.3 (scheme): isolation pulls back along Y_H → V, so Y_H is all-dominated |  |
| done | `infra_83_ra_step_general` | infra | Lemma 8.3 (scheme): Prop 7.5's constructive primeness along the lists |  |
| done | `infra_83_ra_target_general` | infra | Lemma 8.3 (scheme): the target V all-dominated over X_H + b', b' of the prescribed type |  |
| done | `infra_83_ra_union_general` | infra | Lemma 8.3 (scheme): the union map Y_H → V is an arrow over X_H taking b to b' |  |
| done | `infra_83_range_closed` | infra | images of L-embeddings (template matches) are closed under the function symbols |  |
| done | `infra_83_range_closed_binary` | infra | matched Y-images are closed under g(code, -) for codes in the image (hclosed of good_of_closure) |  |
| done | `infra_83_range_pieces` | infra | Strong embeddings e J : A J -> M from members of size <= lam, indexed by finite sets, with increasing ranges covering M give monotone strong covering pieces Piece J := range (e J) of size <= lam (the piece data of dominated_of_bounded_lists_at) |  |
| done | `infra_83_realization_of_tail` | infra | Lemma 8.3: the mark in Y_H realizes p_{X_H}, from the piece data of one nested list (match into the marked sample pair, Pr.along) |  |
| done | `infra_83_realizes_descend` | infra | Lemma 8.3 proof (P.scheme): the prescribed-type clause descends along arrows of pairs carrying the mark, also across eligible levels (restriction + stationarity Pr.along) |  |
| done | `infra_83_realizes_of_match` | infra | The mark realizes p_X from a match over the base only: b has the Galois type over X of the restriction along onX of a tuple b' realizing p_X' (Pr.along); no arrow of the upper objects |  |
| done | `infra_83_realizes_piece_iff` | infra | Prescribed-type clause is local to pieces: for a piece X <= Y0 <= Y holding a preimage b0 of the mark b, b realizes the prescribed type over X in Y iff b0 does in Y0 (realizes_push / realizes_pull) |  |
| done | `infra_83_realizes_reindex` | infra | If b' realizes p with identity index maps, b' o e realizes p through the bijection e (companion of dominated_reindex for feeding Theorem 7.9 existence into full_single_of_realization_target) |  |
| done | `infra_83_reindex` | infra | Lemma 8.3, 3g.13c.4: reindexing E(C) into E(A) along an order embedding whose range contains C |  |
| done | `infra_83_relIso_piece_iff` | infra | Relative isolation is local to pieces: for a piece X <= Y_u <= Y holding a preimage d of (b, c), tp(b, c/X) in Y is isolated relative to b iff tp(d/X) in Y_u is (relIso_push / relIso_pull) |  |
| provisional | `infra_83_remaining` | infra | infra_83_remaining: remaining hole upstream of infra_83_assemble | `infra_83_values_general` |
| done | `infra_83_remove_arity_general` | infra | 8.3 remove arity / all-domination (general) |  |
| done | `infra_83_rep_language` | infra | Lemma 8.3 proof: representation-position functions (repLang, repStr; X and every superset of X closed; closed sets contain the chosen positions) and the pair languages with them (pairLangR ⊆ pairLangR2 ⊆ pairLangR3: hulls strong, ≤ LS(K) symbols) |  |
| done | `infra_83_retSampleLike_good` | infra | In a RetSampleLike structure, for every finite A ⊆ J exactly μ codes have ret(c_i,-) fixing F(A) and sending F(Y) into F(J) |  |
| done | `infra_83_retSample_Y_link` | infra | Sample F linked to its Y-copy: RetSampleLike strengthened (verified on the real samples, where the Y-copy F o iota has the range of F) so that F[M.Y], read through g, is closed under the Y-language (hT of piece_clauses_of_match) |  |
| done | `infra_83_ret_Xsort` | infra | Lemma 8.3, 3g.13c: a Y-piece element matched into the X-copy is matched like an X-piece element |  |
| done | `infra_83_ret_admission` | infra | Lemma 8.3 (P.scheme): admission records that ret evaluates the Cor 6.16 retractions of the sample's marked pair (the Y∩X-sort half is tracked as infra_83_YX_meet) |  |
| done | `infra_83_ret_avoid` | infra | Lemma 8.3, 3g.14: fewer than #I finite supports leave #I free indices |  |
| done | `infra_83_ret_code` | infra | Lemma 8.3, 3g.13a: injective retraction codes i_a with E(emb)(code i_a) = g(base (e a) 0) |  |
| done | `infra_83_ret_core` | infra | Lemma 8.3, 3g.13 (open): the retained retractions i_a (a not in sigma) send u_* into gY[X_I] |  |
| done | `infra_83_ret_good_card_mu` | infra | For infinite μ and finite A ⊆ J, exactly μ codes fix F(A) pointwise and send F(Y) into F(J). |  |
| done | `infra_83_ret_good_in` | infra | For infinite T ⊆ J and finite A, at least #T codes lie in T, fix F(A) pointwise and send F(Y) into F(J) (code-cover half of #I ≤ #{good i}) |  |
| done | `infra_83_ret_hull_eq` | infra | Lemma 8.3, 3g.13b: ret(base(e a) 0, m_sigma(yHull x')) = m_tau(yHull w) for a Y-piece element w of tau = sigma + a |  |
| done | `infra_83_ret_image_into_X` | infra | Set form: ret(c_i, ·) '' F(Y) ⊆ F(J) for every code under the Cor 6.16 eval law. |  |
| done | `infra_83_ret_interpretation` | infra | Lemma 8.3 proof: interpret ret in the LS-expanded samples by the approximate retraction family r_i : Y → X (indices coded by elements of X; ret(x, y) = r_x(y) on Y, x otherwise), X and Y closed |  |
| done | `infra_83_ret_sample_tau` | infra | RetSampleLike strengthened: eX a strong (bijective) tau-embedding F(J) -> X and F a strong tau-embedding Y -> F(Jp); re-verified on the real samples (infra_83_pairMS3_coherent_colors); exposed by infra_83_ret_sample_tau |  |
| done | `infra_83_ret_symbol` | infra | Lemma 8.3 proof: retraction-evaluation symbol ret added to the LS language (hulls stay strong, closed sorts stay closed if ret preserves them, ≤ LS(K) symbols) |  |
| done | `infra_83_ret_template` | infra | Lemma 8.3 proof: X → Y → L template of the retraction-expanded samples (pair language τ + LS witnesses + ret; sorts J, Z, W), strong natural induced maps, presentation with values F_L(I) |  |
| done | `infra_83_ret_term_fix_card` | infra | With #index infinite, the codes c_i fixing F(x) for all x in a finite A ⊆ J have full cardinality #index (toward #I ≤ #{good i}). |  |
| done | `infra_83_ret_term_fix_card_mu` | infra | For a marked pair of infinite size μ, the codes fixing F(x) on a finite A ⊆ J number exactly μ. |  |
| done | `infra_83_ret_term_fix_finite` | infra | Under the eval law, for finite A ⊆ J only finitely many codes c_i move some F(x), x ∈ A (via infra_83_ret_term_almost_id from Cor 6.16 almost_id). |  |
| done | `infra_83_ret_term_into_X` | infra | Ret-terms ret(c_i, y), y ∈ F(Y), land in the X-copy F(J) under the Cor 6.16 eval law (paper's (7): ret over the J-skeleton lands in X). |  |
| done | `infra_83_retr_fix_small` | infra | For Z ⊆ X, all but at most |Z| + ℵ₀ Cor 6.16 retractions fix Z pointwise (paper's (7) majority setup) |  |
| done | `infra_83_retr_majority` | infra | Of κ retained retractions, exactly κ fix a set Z with |Z| + ℵ₀ < κ pointwise (majority setup of (7) with Lemma 6.11) |  |
| done | `infra_83_retraction_subfamily` | infra | Sub-families of exactly nu members of a Corollary 6.16 approximate retraction family, chosen from a set of >= nu indices, still almost fix the base |  |
| done | `infra_83_sample_X_embedding` | infra | In a sample-like structure (g : N = F(Jp), X = g^-1 F(emb)[F(J)]), every order embedding e : J0 -> J gives a tau-embedding F(J0) -> N with image in X (g o phi = F(emb) o F(e)); g is a tau-isomorphism (infra_83_sample_tauEquiv) |  |
| done | `infra_83_sample_X_hull_eq_FJ` | infra | Lemma 8.3 proof: in a sample, the X-language hull of J-skeleton points is exactly F(J_H) for its chart J_H |  |
| done | `infra_83_sample_Y_hull_eq_FZ` | infra | Lemma 8.3 proof: in a sample, the Y-language hull of Y-points (one a transported skeleton point) is exactly e(F(Z_H)) for its chart Z_H |  |
| done | `infra_83_sample_expansion_general` | infra | 8.3 sample expansion (general) |  |
| done | `infra_83_sample_mark_clause` | infra | Lemma 8.3, 3g.1: the sample is expanded by the mark (RetSampleLike/RetSampleLikeQ/SampleData83 carry g(mark constant i) = F(markY M i)) |  |
| done | `infra_83_sample_pair_square` | infra | Pair square into a sample-like structure along order maps: e0 : J0 -> J, e : Z0 -> Jp, i0 : J0 -> Z0 with e0;emb = i0;e give tau-embeddings phiX : F(J0) -> N (into X), phiY : F(Z0) -> N with phiY o F(i0) = phiX |  |
| done | `infra_83_sample_toA` | infra | Carrier map of toA: for e0 : J0 -> J, eX o F(e0) : F(J0) -> X of a ret-sample is a strong tau-embedding with F(incl(phi x)) = F(emb)(F(e0) x) |  |
| done | `infra_83_sample_tp_orderMap` | infra | Homogeneous samples restricted along I ↪o S.α have the template bundle colors |  |
| done | `infra_83_sample_transfer_general` | infra | 8.3 transfer of finitely many positions of H to a sample (general) |  |
| done | `infra_83_samples` | infra | Lemma 8.3 proof (P.scheme): samples X = F(J) <= Y ~ F(Z), Y all-dominated over X+b, Y over X into L = F(J+W) (Prop 6.15 presentation-invariant), padded dense orders |  |
| done | `infra_83_samples_core` | infra | Lemma 8.3 proof (P.scheme): sample marked pair with base P.E(J), Y ~ P.E(Z), Y strongly into L = P.E(J +lex W) over the base |  |
| done | `infra_83_samples_high_general` | infra | 8.3 high samples (general) |  |
| done | `infra_83_samples_language_general` | infra | 8.3 samples & language (general) |  |
| done | `infra_83_samples_order_exists` | infra | Lemma 8.3 proof (P.scheme): some W gives P.E(J +lex W) a categorical size >= t(mu) |  |
| done | `infra_83_samples_retractions` | infra | Lemma 8.3 proof (P.scheme): every marked pair at a 6.15-closed level carries a Cor 6.16 retraction family Y -> X |  |
| done | `infra_83_samples_saturated_strip` | infra | Lemma 8.3 proof (P.scheme): sample marked pair over a kappa-saturated J with Y strongly into P.E(A + W + A^c) with (A, A^c) a genuine gap of J (infra_83_exists_gap) over the base, W the saturated padded strip (Proposition 6.15 in its presentation-invariant form), the enlargement kappa-order-saturated |  |
| done | `infra_83_samples_strip` | infra | Lemma 8.3 proof (P.scheme): for any J of the level size (dense padded allowed), sample marked pair with base P.E(J), Y ~ P.E(Z), Y strongly into L = P.E(J+) over the base, J+ with fresh strip of disjoint convex level-size fibers (Prop 6.15) |  |
| done | `infra_83_saturated_orders_exist` | infra | Lemma 8.3 proof: for every κ, κ-order-saturated padded dense orders at every eligible level above κ |  |
| done | `infra_83_saturated_strip` | infra | Lemma 8.3 proof: padded dense kappa-saturated strip W of the level size, with countably many disjoint convex level-size substrips and a copy of N x lvlOrder mu inside them (W = Lex(WithTop(N x lvl mu) x J0)) |  |
| done | `infra_83_saturation_demand` | infra | Lemma 8.3 proof: coherent colors under the joint size / order-saturation demand (TpSampleD), saturation read from the X-chart relations (chartSat) |  |
| done | `infra_83_sgt_of_piece_cospan` | infra | Lemma 8.3, cospan refactor 2: Galois-type match of a piece from a cospan Y_u -> top <- U (replaces the arrow h : Y_u -> N.Y of sgt_of_piece_arrow) |  |
| done | `infra_83_single_parts` | infra | Lemma 8.3 for P.scheme: template, values, same-size arrows, pairs are values |  |
| done | `infra_83_small_saturated_order` | infra | Lemma 8.3 proof: for every κ, some κ-order-saturated linear order J0 : Type u exists (lex power, size 2^κ⁺) |  |
| done | `infra_83_sort_pieces_hom` | infra | Lemma 8.3 proof: sublanguage pieces as FinPieces K with a strong natural PiecesHom into the full pieces (sort maps of the template) |  |
| done | `infra_83_square_extension` | infra | Order maps for the pair square by saturation: a strictly increasing partial map on matched positions D (containing i0[J0], agreeing with emb o e0) extends to e : Z0 -> Jp with e0;emb = i0;e when Jp is kappa-order-saturated and #Z0 < kappa |  |
| done | `infra_83_stage0_sample` | infra | Lemma 8.3, stage 0 of bounded_list_match: for every arity q and lam, a homogeneous sample of size above lam with its ret-sample-like data (SampleData83) exposed, J and the strip W lam-order-saturated, level closed |  |
| done | `infra_83_stage1_piece` | infra | Lemma 8.3, stage 1 of bounded_list_match: the template piece X_I <= Y_u <= Y_I holding the mark and the n-th nested list, mark part at positions m (Stage1Data83) |  |
| done | `infra_83_stage2_hull_match` | infra | Lemma 8.3, stage 2 of bounded_list_match: an order copy e : I -> S.alpha in the sample and compatible embeddings of the template hull pieces of all supports of <= q indices into the sample, generators to the moved bundles (Stage2Data83) |  |
| done | `infra_83_stage3_G` | infra | Lemma 8.3, stage 3, sub-plan 3f: the gY data (psi, gY = F(e_L) o psiY, strongness, the square gY o inclu = F(emb) o F(e0) o psi, the range clause) |  |
| done | `infra_83_stage3_U` | infra | Lemma 8.3, stage 3, sub-plan 3g: the actual tuple u_* read by gY (mark, read), and the retained retractions whose images of u_* lie in the embedded X_H |  |
| done | `infra_83_stage3_d_support` | infra | Lemma 8.3, 3g.11: every tested entry d s has a support of at most n+2 indices |  |
| done | `infra_83_stage3_entry_support` | infra | Lemma 8.3, 3g.7: every nested-list entry has a support of at most n+2 indices (PieceSupport83) |  |
| done | `infra_83_stage3_gY_hull` | infra | Lemma 8.3, 3g.6: gY on an element of bounded support is the hull match: gY y = g(m_s(yHull x')) when j y = eY(canon_s x'), |s| <= n+2 |  |
| done | `infra_83_stage3_mark_read` | infra | Lemma 8.3, 3g.10: gY reads the mark part of d as the sample mark: gY(m a) = F(markY a) |  |
| done | `infra_83_stage3_mark_support` | infra | Lemma 8.3, 3g.8: the mark part of d is the template mark = eY(canon_s mark-constant class) (Template83Data.hmk) |  |
| done | `infra_83_stage3_matched_piece` | infra | Lemma 8.3, stage 3 of bounded_list_match: J0, psi, e0, gY with the square gY o inclu = F(emb) o F(e0) o psi, the actual tuple u* read by gY, and #I retractions sending u* into the embedded X_H (Stage3Data83) |  |
| done | `infra_83_stage3_psi` | infra | Lemma 8.3, stage 3, sub-plan 3f.14: the strong identification psi : X_I -> F(J_H) from the X-colimit data (X_H = F(J_H)) |  |
| done | `infra_83_stage3_psiY` | infra | Lemma 8.3, stage 3, sub-plan 3f.15: psiY : Y_u -> F(J^L_I) strong, equal to F(iota) o psi on X_I (Y_H over X_H inside L_H = F(J_H + W_H)) |  |
| done | `infra_83_stage3_psiY_canon` | infra | Lemma 8.3, 3g.4: Stage3GData83 exposes psiY, gY = F(e_L) o psiY and the canonical reading psiY y = F(JLinj_s)(eps_s(yHull x')) when j y = eY(canon_s x') |  |
| done | `infra_83_stage3_ret_X` | infra | Lemma 8.3, 3g.15: the retained retractions of u_* land in X_I (assembled from 3g.11, 3g.13, 3g.14) |  |
| done | `infra_83_stage3e_Y_link` | infra | Lemma 8.3, stage 3, sub-plan 3e: the Y-chart of the sample lies in F[M.Y]; SampleData83 exposes Z, iota : F(Z) = M.Y and chart_Y/chart_ltY/Y_lab with the same J+, g and F as the X-side |  |
| done | `infra_83_stage3j_hposL` | infra | Lemma 8.3, 3g.3: Stage3jData83.hposL: e_L(JLinj_s p) = kappa^L_s p for supports of at most n+2 indices |  |
| done | `infra_83_stage3j_joint` | infra | Lemma 8.3, stage 3, sub-plan 3f.13: the joint extension with its X-part, e0 : J_H -> J with emb o e0 = e_L o iota matching the stage-2 hull match (Stage3jData83; supersedes the X-only extension) |  |
| done | `infra_83_stage4_hcnt` | infra | Lemma 8.3, stage 4 of bounded_list_match: the retraction count hcnt (#I codes whose G-translates of the tested entries lie in gY[X_I]) from stage 3 and the evaluation law |  |
| done | `infra_83_stage5_mark_reading` | infra | Lemma 8.3, stage 5 of bounded_list_match: the mark reading gY o m = F o markY from stage 3 (the mark is the first part of u*) and stage 1 (hdm) |  |
| done | `infra_83_stripSum_of_saturated` | infra | Lemma 8.3 proof: J<=c + W + J>c is kappa-order-saturated when J and the strip W are |  |
| done | `infra_83_stripSum_saturated` | infra | Lemma 8.3 proof: the sum X + W + Y is kappa-order-saturated when W is and X, Y realize the cuts with a nonempty upper (resp. lower) side |  |
| done | `infra_83_subLangPieces_card` | infra | Every piece of the sublanguage hull pieces subLangPieces (finite pieces of the template X/Y values) has at most max aleph0 #(Σ L0.Functions) elements: the uniform lam for template_list_data |  |
| done | `infra_83_subLang_limit_into_sample` | infra | The sublanguage (subLangPieces) template value of I embeds strongly into the L0-reduct of a homogeneous sample |  |
| done | `infra_83_subbundle_hom` | infra | Lemma 8.3 proof: hulls of selected sort coordinates (X_H from the J-coordinates) with strong natural inclusion into the bundled pieces |  |
| done | `infra_83_sublang_bundle_chain` | infra | Lemma 8.3 proof: bundled hull pieces in a sublanguage L₀ ⊆ L; nested σ∘τ ⊆ σ maps in L₀ (X_H → Y_H) and L₀-to-L inclusion composed with subBundleHom (Y_H → L_H), all strong and natural |  |
| done | `infra_83_sublang_mix_hom` | infra | Lemma 8.3 proof: sort map between hulls in two nested sublanguages L₁ ⊆ L₂ ⊆ L (X_H in the X-language into Y_H in the Y-language), bundled: strong natural PiecesHom |  |
| done | `infra_83_sublanguage_hulls` | infra | Lemma 8.3 proof: sort hulls in nested sublanguages and their strong inclusions |  |
| done | `infra_83_support_set` | infra | Support set of size nu for a base set and at most nu points: for T in Z with #T = nu >= aleph0 and at most nu elements x i of F(Z), some S containing T has #S = nu and every x i in F(S) |  |
| done | `infra_83_tau_embedding_of_reading` | infra | tau-embedding gY of a piece from its pair-language match: if the piece's L-structure reducts along phi to its L'-structure and g carries the phi-reduct of the sample to B, then g o mN is an L'-embedding |  |
| done | `infra_83_template_arrow_of_chain` | infra | Template arrow (hypothesis of full_single_of_template_arrows) from nested-list chain data: first piece A0 over X holding the mark (all-dominated, < mu), chain exhausting Y with steps all-dominated and realized in V; then for every (V,f,b') with tp(b'/X)=tp(m/X), Y maps over X into V sending mk to b' (Prop 7.5(1) first step + dominated chain) |  |
| done | `infra_83_template_arrow_of_chain_inv` | infra | Template arrow (full_single_of_template_arrows hypothesis) from nested-list chain data where step realizations are needed only along an invariant Inv that holds for every first-step arrow over X carrying m to b' and is re-established by each Prop 7.5(1) step |  |
| done | `infra_83_template_arrow_of_dominated` | infra | Converse for full_single_of_template_arrows: an all-dominated mark realizing p gives arrows over X carrying it into every realization (V,b') of p (Theorem 7.9 same-level primeness); so the template-arrow hypothesis is exactly all-domination of the template mark |  |
| done | `infra_83_template_list_data` | infra | If N ≃ F.limit I for finite pieces of size <= lam, #I = mu >= aleph0, cf mu = aleph0, then N carries an exhaustion D n of I (|D n| < mu) and monotone strong covering finite-support pieces of size <= lam: all data of dominated_of_bounded_lists_at except list isolation |  |
| done | `infra_83_template_mark_hmk` | infra | Lemma 8.3, 3g.2: the template mark mk is the eY-value of the mark-constant class at every support (Template83Data.hmk) |  |
| done | `infra_83_template_presents_pair` | infra | Lemma 8.3 audit: F^b(I) must present the marked pair val I itself |  |
| done | `infra_83_template_strong` | infra | Lemma 8.3 proof (P.scheme): X_H -> Y_H -> L_H componentwise strong, also for maps induced by order embeddings of H incl. mixed sizes (vertex LS witnesses, directed unions) |  |
| done | `infra_83_tied_from_marked_retractions` | infra | (7) in a marked sample pair: nu distinguished Cor 6.16 retraction indices whose images of a tuple d of N.Y lie in toA[A'] give tp(d/N.X) tied free over its restriction to A' |  |
| done | `infra_83_tied_from_retractions_tuple` | infra | (7) for one tuple: if every retraction image r_i(d) of a tuple d of U lies in toA[A'], tp(d/A) is tied free over its restriction to A' (Lemma 6.11 mixed; no whole-object arrow) |  |
| done | `infra_83_toA_arrow` | infra | toA as a scheme arrow: a template-side base X' identified with F(J0) by a strong tau-embedding psi and an order map e0 : J0 -> J into a ret-sample give SystemArrow toA : X' -> M.X with F(incl(toA x)) = F(emb)(F(e0)(psi x)) |  |
| done | `infra_83_top_of_order` | infra | Lemma 8.3, cospan refactor 1: a scheme object at an eligible level above any presentation F(Jp), with a strong embedding F(Jp) -> top (pad the order Jp by lvlOrder rho) |  |
| done | `infra_83_tuple_match_of_piece_arrow` | infra | For one tuple c (#c < nu), piece-arrow data into a marked sample pair N (piece Y_u over X' with preimage d of (b,c), h : Y_u -> N.Y over toA, marks to N.b∘tau, >= nu good Cor 6.16 indices) give the matched-tuple datum of isolation_of_matched_tuple: retained retractions, images in toA[X'], Galois type along toA, sample isolation |  |
| done | `infra_83_type_colors` | infra | Lemma 8.3 proof: type colors of samples in an expanded language (thinning-closed, sub-tuple restriction, coherent extraction) |  |
| done | `infra_83_type_hull_pieces` | infra | Lemma 8.3 proof: term hulls of tuples and the L-level template pieces read off coherent types |  |
| done | `infra_83_value_arrow` | infra | Lemma 8.3 proof: template maps F_X(f), F_Y(f) transport to strong commuting arrows of the value pairs (clause (2) without marks) |  |
| done | `infra_83_value_iso` | infra | Lem 8.3 same-level values isomorphic |  |
| done | `infra_83_value_object` | infra | Lemma 8.3 proof: template values F_X(I) ≅ F(J_I), F_Y(I) ≅ F(Z_I) are scheme objects (SMObject) at the level |I| |  |
| done | `infra_83_value_pair` | infra | Lemma 8.3 proof: template inclusion F_X(I) → F_Y(I) as a strong inclusion of scheme objects X ⊆ Y at level |I| |  |
| blocked | `infra_83_values_general` | infra | Lem 8.3 values on a well-order | `infra_83_bounded_arity_isolation_general` |
| done | `infra_83_values_realize_down` | infra | Lemma 8.3 proof (P.scheme): for the pair template, realizing p propagates from the value at J to the value at every I embedding into J (across levels) |  |
| done | `infra_83_values_realize_of_cofinal` | infra | Lemma 8.3 proof (P.scheme): template values realize p on all eligible well-orders once they do on all well-orders of a cofinal class of eligible levels |  |
| done | `infra_83_vertex_ls_expansion` | infra | Lemma 8.3 proof: LS witness expansion — expand sample structures by <= ls K functions so every closed substructure is strong (Shelah presentation-style, finite-subset directed LS system) |  |
| done | `infra_83_vertex_ls_general` | infra | 8.3 vertex LS witnesses (general) |  |
| done | `infra_83_wellOrder_into_saturated` | infra | Well-orders of size < kappa embed into kappa-order-saturated orders |  |
| done | `infra_83_witness_strong` | infra | List-based tower, strongness: a Galois match (b,s) ~ (b',s') over X gives one strong amalgam (galois_common); hence for a strong witness submodel W of Y inside the list s, a -> s'(phi a) is a strong embedding W -> N (factor through the amalgam + coherence) |  |
| done | `infra_83_yHullSet_chart` | infra | Lemma 8.3, 3g.13c.3: a chart-X point of the hull set is a matched position e0(JHinj_tau p) |  |
| done | `infra_83_yHullSet_chart_ne` | infra | Lemma 8.3, 3g.13c.2: the hull set meets the X-chart |  |
| done | `infra_83_yHullSet_closed` | infra | Lemma 8.3, 3g.13c.1: g[m_tau[Y-piece hull]] is closed under the X-language |  |
| done | `infra_84_C_tests_single` | infra | Lemma 8.4 for P.scheme: tests from C alone, uniform k(sigma) |  |
| done | `infra_84_U_tests_single` | infra | Lemma 8.4 (P.scheme): tests from U alone, uniform bound g(sigma)+LS (C-free part) |  |
| done | `infra_84_U_tests_single'` | infra | Lemma 8.4 (P.scheme): U-only tests, chart discharged (PUnit +lex nu.ord.ToType) |  |
| done | `infra_84_agreeOn_of_generator_tests` | infra | Lemma 8.4 (P.scheme): bounded generator tests (parameters from E(X+i0)) give placed agreement on X |  |
| done | `infra_84_agree_of_amalgam` | infra | Lemma 8.4 (P.scheme): a common amalgam over E(I) gives placed agreement on every small position set |  |
| provisional | `infra_84_assemble` | infra | lemma_8_4 assemble English steps | `infra_84_present_Fb_general`, `infra_84_remaining`, `lemma_8_3` |
| done | `infra_84_base_testing_single` | infra | Lemma 8.4 for P.scheme: one-base testing bound (tests from C) |  |
| done | `infra_84_closedLevel_single` | infra | Eligible levels of P are ClosedLevel K P.E P.D P.g |  |
| open | `infra_84_core` | infra | Lem 8.4 testing bound |  |
| done | `infra_84_diagonal_tail` | infra | Lemma 8.4 uniformity: diagonal recursion tail |  |
| done | `infra_84_generator_transfer_iff` | infra | Lemma 8.4 (P.scheme): tests with <= chi parameters from E(X+i0) iff all bounded tests from E(X+i0) (EM-style transfer) |  |
| done | `infra_84_joint_tests_single` | infra | 8.4 candidate placements and small host witnesses for a bounded layout reading |  |
| done | `infra_84_layout_agree_presented` | infra | Lemma 8.4 (P.scheme): the layout object is charted onto E(I1 +lex I2) and through the chart the Lemma 7.2 extensions have the same placed comparison |  |
| done | `infra_84_layout_agree_single` | infra | Lemma 8.4 (P.scheme): over a layout object charted onto E(I1 +lex I2), the Lemma 7.2 extensions have lifting placements with the same full comparison |  |
| done | `infra_84_layout_amalgam` | infra | Lemma 8.4 (P.scheme): bounded joint diagrams of layout (8), T' side |  |
| done | `infra_84_layout_amalgam_T` | infra | 8.4 layout (8), T side |  |
| done | `infra_84_layout_arrow` | infra | 8.4 arrow into T' fixing the strip and a bounded U' list (L6) |  |
| done | `infra_84_layout_arrow_T` | infra | 8.4 arrow into T fixing the strip and a bounded U list (L6) |  |
| done | `infra_84_layout_chart` | infra | 8.4 two-segment chart (L5) |  |
| done | `infra_84_layout_diagrams_general` | infra | 8.4 layout diagrams via Lem 7.2 (general) |  |
| done | `infra_84_layout_diagrams_of_type` | infra | Layout (8), diagram level: equal types over C give equal bounded joint diagrams with C (overlaps recorded) |  |
| done | `infra_84_layout_diagrams_single` | infra | Layout (8) for Lemma 8.4 (P.scheme): bounded joint diagrams of U (with mark) and C agree in T and T' (Lemma 7.2 step) |  |
| done | `infra_84_layout_exists` | infra | 8.4 layouts exist on a tail |  |
| done | `infra_84_layout_free_amalgam` | infra | 8.4 free amalgam of the layout over the strip (L4) |  |
| done | `infra_84_layout_one_ambient` | infra | Layout (8): equal bounded layout diagrams give T ~= T' moving L to L'; T/T' comparisons become comparisons in one ambient |  |
| done | `infra_84_layout_testing_presented` | infra | Layout (8) testing over the presented two-segment layout: agreement on parameter sets <= g(sigma)+LS gives agreement on all bounded layout parameters |  |
| done | `infra_84_layout_testing_single_presented` | infra | Layout (8) testing for P over the presented two-segment layout (SameD form): agreement at g(sigma)+LS gives agreement for all params < nu |  |
| done | `infra_84_layout_tests_determined` | infra | Lemma 8.4 (P.scheme): Lemma 7.2 determines the layout tests (equal diagrams with every bounded parameter list of B, incl. mixed terms) |  |
| done | `infra_84_layout_type_determined` | infra | Layout (8): Lemma 7.2 determines the joint type of (U-tuple, b) over A_{H'} or C (mixed level) |  |
| done | `infra_84_local_realization_sameD` | infra | Layout (8): a bounded test in T as a D-diagram in a level-nu model over A |  |
| done | `infra_84_local_realization_single` | infra | Layout (8): bounded tests realized locally in a level-nu object over A inside T (same diagram) |  |
| done | `infra_84_marked_tuple_isolated` | infra | 8.4 isolation of bounded U-tuples with the mark |  |
| done | `infra_84_mixed_tests_of_amalgam` | infra | Lemma 8.4 (P.scheme): a common amalgam over E(I) identifying the candidates gives all bounded tests, incl. mixed-term parameters |  |
| done | `infra_84_object_testing_single` | infra | Layout (8) testing over a level-nu base object via a two-segment chart: agreement at g(sigma)+LS gives agreement for all base parameters < nu (P.scheme) |  |
| done | `infra_84_object_witness_single` | infra | Layout (8): a disagreement on a bounded base test has a witness of size <= g(sigma)+LS |  |
| done | `infra_84_one_small_leg` | infra | 8.4: designated joint testing with either leg of bounded arity |  |
| done | `infra_84_pair_bounded_generation` | infra | Lemma 8.4 (P.scheme): bounded lists of E(I1 +lex I2) lie in the sub-presentation generated by <= theta positions in each segment |  |
| done | `infra_84_pair_generator_tests_agree` | infra | Lemma 8.4 (P.scheme): generator tests on bounded segment parts (X1,X2 <= g sigma) give full placed agreement over the pair |  |
| done | `infra_84_placed_comparison_general` | infra | 8.4 placed comparison / Prop 6.3 (general) |  |
| provisional | `infra_84_present_Fb_general` | infra | 8.4 present as F^b(H) (general) | `lemma_8_3` |
| done | `infra_84_range_map_subset` | infra | Order presentations: E(A) via f lies in the sub-presentation E(X) when f lands in X |  |
| provisional | `infra_84_remaining` | infra | infra_84_remaining: remaining hole upstream of infra_84_assemble | `infra_84_core` |
| done | `infra_84_sameD_of_eq` | infra | Pointwise rewriting in D-diagram equality |  |
| done | `infra_84_same_relevel_single` | infra | Change of bound for D.same in two models of an eligible size |  |
| done | `infra_84_scheme_diagramEq_iff_sameD` | infra | Bridge: P.scheme DiagramEq = canonical-bound D-diagrams of values |  |
| done | `infra_84_segment_chart_of_diagramEq` | infra | Lemma 8.4 (P.scheme): segment-compatible chart of the layout object, given equal diagrams of the two copies of the U_H segment |  |
| done | `infra_84_single` | infra | 8.4 for P.scheme: host witnesses and designated tests with one bounded leg |  |
| done | `infra_84_strip_extension` | infra | 8.4 universal strip (L1) |  |
| done | `infra_84_strip_extension_general` | infra | 8.4 universal strip (general) |  |
| done | `infra_84_strip_into_C` | infra | 8.4 Cor 6.7 arrow form (L2) |  |
| done | `infra_84_strip_into_C_general` | infra | 8.4 strip into C (general) |  |
| done | `infra_84_strip_realize_single` | infra | Cor 6.7 strip step for Lemma 8.4 (P.scheme), diagram level: lists of a level-nu object over A (A_{H'}, all of it) realized inside C over A |  |
| done | `infra_84_term_generation_single` | infra | Lemma 8.4 (P.scheme): bounded lists of a level-nu object are term values over <= theta generator positions of its chart E(J) |  |
| done | `infra_84_tests_of_sameGaloisType` | infra | Lemma 8.4: equal Galois types over a base give equal diagrams with every bounded base parameter list (any working scheme, at a vertex) |  |
| done | `infra_84_thin_witness` | infra | 8.4 for P.scheme: designated witnesses under uniformly bounded relative rigidity |  |
| done | `infra_84_thin_witness_general` | infra | 8.4 thin witness + close ν (general) |  |
| done | `infra_84_transfer_of_agreeOn` | infra | Lemma 8.4 (P.scheme): placed agreement on generator positions X transfers to all bounded term parameters supported in X |  |
| done | `infra_84_transfer_of_agreeOn_values` | infra | Lemma 8.4 (P.scheme): placed agreement on S transfers to all bounded parameter lists with values in the generated E(S) |  |
| done | `infra_84_two_segment_generated` | infra | Lemma 8.4 (P.scheme): the U_H and A_{H'} segments' images lie in the sub-presentation generated by both segments' positions |  |
| done | `infra_84_two_segment_placed_comparison` | infra | Lemma 6.5 over the two-segment layout (8): lifted placements agree iff candidates agree on layout parameter sets <= g(sigma)+LS |  |
| done | `infra_84_two_segment_placement` | infra | Lemma 6.4 over the two-segment layout (8): compact placement in E(I1 +lex I2) |  |
| done | `infra_84_two_segment_tester` | infra | Prop 6.3 for the two-segment layout (8): one placed-testing bound g for every I1 +lex I2 |  |
| done | `infra_84_two_segment_witness` | infra | Layout (8): a disagreement of placed comparisons has a small witness split into first-part (U) and second-part (A_{H'}) parameters |  |
| provisional | `infra_85_assemble` | infra | lemma_8_5 assemble English steps | `infra_85_extend_via_84_general`, `infra_85_fix_level_general`, `infra_85_remaining`, `lemma_8_4` |
| open | `infra_85_core` | infra | Lem 8.5 chain unions above a threshold |  |
| provisional | `infra_85_extend_via_84_general` | infra | 8.5 extend maps via Lem 8.4 testing (general) | `lemma_8_4` |
| provisional | `infra_85_fix_level_general` | infra | 8.5 fix µ closed under 8.4 (general) | `lemma_8_4` |
| done | `infra_85_isolation_proper_general` | infra | 8.5 isolation at proper stages (general) |  |
| done | `infra_85_lemma_8_5_single` | infra | Lean lemma_8_5 statement for the Prop 5.6 scheme |  |
| done | `infra_85_limit_union_general` | infra | 8.5 limit stages and union/upper bound (general) |  |
| done | `infra_85_mark_continuity_general` | infra | 8.5 mark stationary continuity (general) |  |
| provisional | `infra_85_remaining` | infra | infra_85_remaining: remaining hole upstream of infra_85_assemble | `infra_85_core` |
| done | `infra_85_small_pair_system_general` | infra | 8.5 small-pair systems in the chain (general) |  |
| done | `infra_86_arrows` | infra | 8.6 arrows of C^b preserve its data |  |
| provisional | `infra_86_assemble` | infra | theorem_8_6 assemble English steps | `infra_86_from_lemma_8_3`, `infra_86_from_lemma_8_5`, `infra_86_remaining`, `lemma_8_5` |
| done | `infra_86_componentwise_coherence` | infra | 8.6 componentwise coherence / MarkedArrow |  |
| done | `infra_86_correspond` | infra | Thm 8.6 marked-pair correspondence |  |
| done | `infra_86_correspond_arrow` | infra | 8.6 permitted arrow is a marked arrow |  |
| done | `infra_86_correspond_obj` | infra | 8.6 doubled object is a marked pair |  |
| done | `infra_86_correspond_pair` | infra | 8.6 marked pair is a doubled object |  |
| done | `infra_86_eligible_subclass_retained` | infra | 8.6 eligible-subclass retained |  |
| done | `infra_86_from_lemma_8_2` | infra | 8.6 from Lemma 8.2 |  |
| provisional | `infra_86_from_lemma_8_3` | infra | 8.6 from Lemma 8.3 | `lemma_8_3` |
| provisional | `infra_86_from_lemma_8_5` | infra | 8.6 from Lemma 8.5 | `lemma_8_5` |
| provisional | `infra_86_remaining` | infra | infra_86_remaining: remaining hole upstream of infra_86_assemble | `infra_86_scheme` |
| open | `infra_86_scheme` | infra | Thm 8.6 doubled scheme |  |
| done | `lemma_8_2` | goal | Lem 8.2 |  |
| provisional | `lemma_8_3` | goal | Lem 8.3 | `infra_83_assemble` |
| provisional | `lemma_8_4` | goal | Lem 8.4 | `infra_84_assemble` |
| provisional | `lemma_8_5` | goal | Lem 8.5 | `infra_85_assemble` |
| provisional | `theorem_8_6` | goal | Thm 8.6 | `infra_86_assemble` |
| done | `tpB_coherent_colors_formula2_demand` | goal | Lemma 8.3: coherent colors with formulas on coordinates and increasing pairs, under the joint size/saturation demand |  |

### Section 9

| Status | Node | Kind | Label | Blocked by |
|---|---|---|---|---|
| provisional | `corollary_9_2` | goal | Cor 9.2 | `infra_9_2_assemble` |
| done | `fid_91_free_products` | fid | fid_91_free_products |  |
| done | `fid_93_def91_iterated` | fid | fid_93_def91_iterated |  |
| open | `infra_9_1_above` | infra | Prop 9.1 above a threshold |  |
| provisional | `infra_9_1_assemble` | infra | proposition_9_1 assemble | `infra_9_1_remaining`, `theorem_8_6` |
| done | `infra_9_1_closure` | infra | proposition_9_1: closure / packaging into the stated conclusion |  |
| done | `infra_9_1_coherence` | infra | proposition_9_1: coherence / arrows / diagrams |  |
| done | `infra_9_1_key_estimate` | infra | proposition_9_1: key estimate / bound / isolation step |  |
| done | `infra_9_1_main_construction` | infra | proposition_9_1: main construction or reduction from English |  |
| provisional | `infra_9_1_remaining` | infra | infra_9_1_remaining: remaining hole upstream of infra_9_1_assemble | `infra_9_1_above` |
| done | `infra_9_1_setup` | infra | proposition_9_1: setup / hypotheses / standing conventions |  |
| blocked | `infra_9_2_above` | infra | Cor 9.2 above a threshold | `proposition_9_1` |
| provisional | `infra_9_2_assemble` | infra | corollary_9_2 assemble | `infra_9_2_remaining`, `proposition_9_1` |
| done | `infra_9_2_closure` | infra | corollary_9_2: closure / packaging into the stated conclusion |  |
| done | `infra_9_2_coherence` | infra | corollary_9_2: coherence / arrows / diagrams |  |
| done | `infra_9_2_key_estimate` | infra | corollary_9_2: key estimate / bound / isolation step |  |
| done | `infra_9_2_main_construction` | infra | corollary_9_2: main construction or reduction from English |  |
| provisional | `infra_9_2_remaining` | infra | infra_9_2_remaining: remaining hole upstream of infra_9_2_assemble | `infra_9_2_above` |
| done | `infra_9_2_setup` | infra | corollary_9_2: setup / hypotheses / standing conventions |  |
| provisional | `infra_9_3_assemble` | infra | theorem_9_3 assemble | `corollary_9_2`, `infra_9_3_remaining` |
| done | `infra_9_3_closure` | infra | theorem_9_3: closure / packaging into the stated conclusion |  |
| done | `infra_9_3_coherence` | infra | theorem_9_3: coherence / arrows / diagrams |  |
| done | `infra_9_3_key_estimate` | infra | theorem_9_3: key estimate / bound / isolation step |  |
| done | `infra_9_3_main_construction` | infra | theorem_9_3: main construction or reduction from English |  |
| provisional | `infra_9_3_remaining` | infra | infra_9_3_remaining: remaining hole upstream of infra_9_3_assemble | `infra_9_3_succ` |
| done | `infra_9_3_setup` | infra | theorem_9_3: setup / hypotheses / standing conventions |  |
| blocked | `infra_9_3_succ` | infra | 9.3 successor marked increment | `theorem_8_6` |
| done | `infra_9_3_zero` | infra | 9.3 zero-axis marked scheme |  |
| open | `infra_9_6_above` | infra | Thm 9.6 above a threshold |  |
| provisional | `infra_9_6_assemble` | infra | theorem_9_6 assemble | `infra_9_6_remaining`, `theorem_9_3` |
| done | `infra_9_6_closure` | infra | theorem_9_6: closure / packaging into the stated conclusion |  |
| done | `infra_9_6_coherence` | infra | theorem_9_6: coherence / arrows / diagrams |  |
| done | `infra_9_6_key_estimate` | infra | theorem_9_6: key estimate / bound / isolation step |  |
| done | `infra_9_6_main_construction` | infra | theorem_9_6: main construction or reduction from English |  |
| provisional | `infra_9_6_remaining` | infra | infra_9_6_remaining: remaining hole upstream of infra_9_6_assemble | `infra_9_6_above` |
| done | `infra_9_6_setup` | infra | theorem_9_6: setup / hypotheses / standing conventions |  |
| open | `infra_9_7_above` | infra | Lem 9.7 above a threshold |  |
| provisional | `infra_9_7_assemble` | infra | lemma_9_7 assemble | `infra_9_7_remaining`, `theorem_9_6` |
| done | `infra_9_7_closure` | infra | lemma_9_7: closure / packaging into the stated conclusion |  |
| done | `infra_9_7_coherence` | infra | lemma_9_7: coherence / arrows / diagrams |  |
| done | `infra_9_7_key_estimate` | infra | lemma_9_7: key estimate / bound / isolation step |  |
| done | `infra_9_7_main_construction` | infra | lemma_9_7: main construction or reduction from English |  |
| provisional | `infra_9_7_remaining` | infra | infra_9_7_remaining: remaining hole upstream of infra_9_7_assemble | `infra_9_7_above` |
| done | `infra_9_7_setup` | infra | lemma_9_7: setup / hypotheses / standing conventions |  |
| open | `infra_9_8_above` | infra | Thm 9.8 above a threshold |  |
| provisional | `infra_9_8_assemble` | infra | theorem_9_8 assemble | `infra_9_8_remaining`, `lemma_9_7` |
| done | `infra_9_8_closure` | infra | theorem_9_8: closure / packaging into the stated conclusion |  |
| done | `infra_9_8_coherence` | infra | theorem_9_8: coherence / arrows / diagrams |  |
| done | `infra_9_8_key_estimate` | infra | theorem_9_8: key estimate / bound / isolation step |  |
| done | `infra_9_8_main_construction` | infra | theorem_9_8: main construction or reduction from English |  |
| provisional | `infra_9_8_remaining` | infra | infra_9_8_remaining: remaining hole upstream of infra_9_8_assemble | `infra_9_8_above` |
| done | `infra_9_8_setup` | infra | theorem_9_8: setup / hypotheses / standing conventions |  |
| done | `infra_9_cube_scheme` | infra | CubeScheme API |  |
| done | `infra_9_projection` | infra | Scheme projection API (Prop 9.1 hypotheses) |  |
| done | `lemma_9_5` | goal | Lem 9.5 |  |
| provisional | `lemma_9_7` | goal | Lem 9.7 | `infra_9_7_assemble` |
| provisional | `proposition_9_1` | goal | Prop 9.1 | `infra_9_1_assemble` |
| provisional | `theorem_9_3` | goal | Thm 9.3 | `infra_9_3_assemble` |
| provisional | `theorem_9_6` | goal | Thm 9.6 | `infra_9_6_assemble` |
| provisional | `theorem_9_8` | goal | Thm 9.8 | `infra_9_8_assemble` |

### Section 10

| Status | Node | Kind | Label | Blocked by |
|---|---|---|---|---|
| provisional | `corollary_10_10` | goal | Cor 10.10 | `infra_10_10_assemble` |
| done | `fid_105_clause2` | fid | fid_105_clause2 |  |
| done | `fid_106_freelift` | fid | fid_106_freelift |  |
| done | `fid_108_clause3` | fid | fid_108_clause3 |  |
| provisional | `infra_10_10_assemble` | infra | corollary_10_10 assemble | `infra_10_10_remaining`, `theorem_10_9` |
| done | `infra_10_10_chain` | infra | 10.10 Löwenheim–Skolem chain down to λ |  |
| done | `infra_10_10_closure` | infra | corollary_10_10: closure / packaging into the stated conclusion |  |
| done | `infra_10_10_coherence` | infra | corollary_10_10: coherence / arrows / diagrams |  |
| done | `infra_10_10_hull` | infra | 10.10 intermediate hull of a small point set |  |
| done | `infra_10_10_inPoint_down` | infra | 10.10 downward absoluteness of P |  |
| done | `infra_10_10_key_estimate` | infra | corollary_10_10: key estimate / bound / isolation step |  |
| done | `infra_10_10_main_construction` | infra | corollary_10_10: main construction or reduction from English |  |
| done | `infra_10_10_rank` | infra | Corollary 10.10 rank clause: |P(M)| = rk(P(M)) = ‖M‖ |  |
| provisional | `infra_10_10_remaining` | infra | infra_10_10_remaining: remaining hole upstream of infra_10_10_assemble | `infra_10_9_remaining` |
| done | `infra_10_10_setup` | infra | corollary_10_10: setup / hypotheses / standing conventions |  |
| done | `infra_10_1_assemble` | infra | lemma_10_1 assemble |  |
| done | `infra_10_1_closure` | infra | lemma_10_1: closure / packaging into the stated conclusion |  |
| done | `infra_10_1_coherence` | infra | lemma_10_1: coherence / arrows / diagrams |  |
| done | `infra_10_1_diag_eq_transfer` | infra | 10.1 equal diagrams agree on equalities of entries |  |
| done | `infra_10_1_key_estimate` | infra | lemma_10_1: key estimate / bound / isolation step |  |
| done | `infra_10_1_main_construction` | infra | lemma_10_1: main construction or reduction from English |  |
| done | `infra_10_1_move` | infra | 10.1 move a bounded query from B into A (any working scheme) |  |
| done | `infra_10_1_move_query` | infra | 10.1 sequence-move of a query over the approximation sequence |  |
| done | `infra_10_1_moved_realization` | infra | 10.1 move a realization of the free lift into A |  |
| done | `infra_10_1_remaining` | infra | infra_10_1_remaining: remaining hole upstream of infra_10_1_assemble |  |
| done | `infra_10_1_setup` | infra | lemma_10_1: setup / hypotheses / standing conventions |  |
| done | `infra_10_2_assemble` | infra | proposition_10_2 assemble |  |
| done | `infra_10_2_base` | infra | 10.2 closed level and model |  |
| done | `infra_10_2_chain` | infra | 10.2 continuous chain of fans |  |
| done | `infra_10_2_closure` | infra | proposition_10_2: closure / packaging into the stated conclusion |  |
| done | `infra_10_2_coherence` | infra | proposition_10_2: coherence / arrows / diagrams |  |
| done | `infra_10_2_count` | infra | 10.2 type bound contradiction |  |
| done | `infra_10_2_delta` | infra | 10.2 stabilized diagram of M₀ |  |
| done | `infra_10_2_free_ext` | infra | 10.2 nonalgebraic free extension |  |
| done | `infra_10_2_key_estimate` | infra | proposition_10_2: key estimate / bound / isolation step |  |
| done | `infra_10_2_level` | infra | 10.2 splitting level |  |
| done | `infra_10_2_main_construction` | infra | proposition_10_2: main construction or reduction from English |  |
| done | `infra_10_2_minimal` | infra | 10.2 a minimal type exists |  |
| done | `infra_10_2_nonalg` | infra | 10.2 a nonalgebraic type exists |  |
| done | `infra_10_2_product` | infra | 10.2 products of copies of p₀ |  |
| done | `infra_10_2_remaining` | infra | infra_10_2_remaining: remaining hole upstream of infra_10_2_assemble |  |
| done | `infra_10_2_seed_at` | infra | 10.2 mixed free extension at a closed level λ₀ |  |
| done | `infra_10_2_setup` | infra | proposition_10_2: setup / hypotheses / standing conventions |  |
| done | `infra_10_2_testing_at` | infra | 10.2 bounded testing at a closed level λ₀ |  |
| done | `infra_10_2_transport` | infra | 10.2 minimal type over M₀ |  |
| done | `infra_10_2_type` | infra | 10.2 minimal nonalgebraic type |  |
| done | `infra_10_2_union` | infra | 10.2 unions along branches |  |
| done | `infra_10_4_assemble` | infra | lemma_10_4 assemble |  |
| done | `infra_10_4_closure` | infra | lemma_10_4: closure / packaging into the stated conclusion |  |
| done | `infra_10_4_coherence` | infra | lemma_10_4: coherence / arrows / diagrams |  |
| done | `infra_10_4_indep_to_omit` | infra | 10.4 independence yields an omitting coupling |  |
| done | `infra_10_4_key_estimate` | infra | lemma_10_4: key estimate / bound / isolation step |  |
| done | `infra_10_4_main_construction` | infra | lemma_10_4: main construction or reduction from English |  |
| done | `infra_10_4_omit_to_indep` | infra | 10.4 omission yields independence |  |
| done | `infra_10_4_pair_product` | infra | 10.4 S, x is a product in a section holding them |  |
| done | `infra_10_4_remaining` | infra | infra_10_4_remaining: remaining hole upstream of infra_10_4_assemble |  |
| done | `infra_10_4_section` | infra | 10.4 one section of size λ₀ holds M₀ and a finite configuration |  |
| done | `infra_10_4_setup` | infra | lemma_10_4: setup / hypotheses / standing conventions |  |
| done | `infra_10_5_assemble` | infra | theorem_10_5 assemble |  |
| done | `infra_10_5_card` | infra | 10.5 closure bounds |  |
| done | `infra_10_5_closure` | infra | theorem_10_5: closure / packaging into the stated conclusion |  |
| done | `infra_10_5_coherence` | infra | theorem_10_5: coherence / arrows / diagrams |  |
| done | `infra_10_5_exch_finite` | infra | 10.5 finite exchange |  |
| done | `infra_10_5_forced_retained` | infra | 10.5 avoiding model retains the forced points |  |
| done | `infra_10_5_forces` | infra | 10.5 closure equals forcing |  |
| done | `infra_10_5_indep_subset` | infra | 10.5 subsets of independent sets are independent |  |
| done | `infra_10_5_key_estimate` | infra | theorem_10_5: key estimate / bound / isolation step |  |
| done | `infra_10_5_main_construction` | infra | theorem_10_5: main construction or reduction from English |  |
| done | `infra_10_5_maps` | infra | 10.5 preservation and relative closure |  |
| done | `infra_10_5_maximal_extend` | infra | 10.5 nonempty maximal extension is not forced |  |
| done | `infra_10_5_omit_union` | infra | 10.5 avoiding model of the independent list and the forced points |  |
| done | `infra_10_5_pregeom` | infra | 10.5 pregeometry axioms |  |
| done | `infra_10_5_pregeom_exch` | infra | 10.5 exchange |  |
| done | `infra_10_5_pregeom_ext` | infra | 10.5 extensivity |  |
| done | `infra_10_5_pregeom_idem` | infra | 10.5 idempotence |  |
| done | `infra_10_5_pres` | infra | 10.5 strong maps preserve and reflect closure |  |
| done | `infra_10_5_rel_closed` | infra | 10.5 relative closedness of the point set |  |
| done | `infra_10_5_remaining` | infra | infra_10_5_remaining: remaining hole upstream of infra_10_5_assemble |  |
| done | `infra_10_5_setup` | infra | theorem_10_5: setup / hypotheses / standing conventions |  |
| provisional | `infra_10_6_assemble` | infra | proposition_10_6 assemble | `infra_10_6_remaining` |
| done | `infra_10_6_closure` | infra | proposition_10_6: closure / packaging into the stated conclusion |  |
| done | `infra_10_6_coherence` | infra | proposition_10_6: coherence / arrows / diagrams |  |
| done | `infra_10_6_key_estimate` | infra | proposition_10_6: key estimate / bound / isolation step |  |
| done | `infra_10_6_main_construction` | infra | proposition_10_6: main construction or reduction from English |  |
| done | `infra_10_6_pB` | infra | 10.6 free lift p^B |  |
| done | `infra_10_6_pB_exist` | infra | 10.6: existence of p^B (mixed free extension + Lemma 10.1) |  |
| done | `infra_10_6_pB_lift` | infra | 10.6: p^B lifts freely along pointed arrows |  |
| done | `infra_10_6_pB_lift_section` | infra | 10.6: the restriction of p^{B'} to B (section at B's level) is p^B |  |
| done | `infra_10_6_pB_lift_tied` | infra | 10.6: p^{B'} is the tied free lift of p^B along a pointed arrow |  |
| done | `infra_10_6_pB_restrict` | infra | 10.6 uniqueness: restriction to a λ₀-section A ⊆ B, equal by Prop 10.2 |  |
| done | `infra_10_6_pB_seed` | infra | 10.6: a realization of p₀ outside a pointed base at its level |  |
| done | `infra_10_6_pB_seed_lift` | infra | 10.6: mixed free extension of tp(a/A), outside the base (Thm 6.10 + Lemma 10.1) |  |
| done | `infra_10_6_pB_testing` | infra | 10.6 uniqueness: bounded testing gives equality over B |  |
| provisional | `infra_10_6_remaining` | infra | infra_10_6_remaining: remaining hole upstream of infra_10_6_assemble | `infra_10_6_scheme` |
| open | `infra_10_6_scheme` | infra | 10.6 pointed working scheme |  |
| done | `infra_10_6_setup` | infra | proposition_10_6: setup / hypotheses / standing conventions |  |
| done | `infra_10_6_unique_amalg` | infra | 10.6: two nonalgebraic extensions of p₀ over B at B's level are identified in an amalgam |  |
| provisional | `infra_10_7_assemble` | infra | proposition_10_7 assemble | `infra_10_7_remaining`, `proposition_10_6` |
| done | `infra_10_7_closure` | infra | proposition_10_7: closure / packaging into the stated conclusion |  |
| done | `infra_10_7_coherence` | infra | proposition_10_7: coherence / arrows / diagrams |  |
| provisional | `infra_10_7_free` | infra | 10.7 successive freeness of a nonempty product | `infra_10_7_free_later` |
| done | `infra_10_7_free_head` | infra | 10.7 the first entry lies outside the base |  |
| provisional | `infra_10_7_free_later` | infra | 10.7 later entries lie outside the earlier points | `infra_10_7_free_later_long` |
| blocked | `infra_10_7_free_later_long` | infra | 10.7 later entries of a long list | `infra_10_7_same_type` |
| done | `infra_10_7_from_long` | infra | 10.7 a longer product is independent over the base |  |
| done | `infra_10_7_from_one` | infra | 10.7 a singleton product is independent over the base |  |
| done | `infra_10_7_from_pos` | infra | 10.7 nonempty product yields independence |  |
| done | `infra_10_7_from_product` | infra | 10.7 product yields independence |  |
| done | `infra_10_7_image` | infra | 10.7 strong images of independent lists |  |
| done | `infra_10_7_key_estimate` | infra | proposition_10_7: key estimate / bound / isolation step |  |
| done | `infra_10_7_known_product` | infra | 10.7 a known product of copies of p^B |  |
| done | `infra_10_7_main_construction` | infra | proposition_10_7: main construction or reduction from English |  |
| done | `infra_10_7_outside` | infra | 10.7 independent entries lie outside the base |  |
| blocked | `infra_10_7_prime_avoid` | infra | Prop 10.7 helper: primeness, avoiding form (model level; uses Thm 7.13(3)) | `infra_10_7_prime_hull` |
| open | `infra_10_7_prime_hull` | infra | Prop 10.7 helper: placed all-dominated hull over A + ys (uses Thm 7.13(3) primeness) |  |
| provisional | `infra_10_7_remaining` | infra | infra_10_7_remaining: remaining hole upstream of infra_10_7_assemble | `infra_10_7_to_product` |
| blocked | `infra_10_7_same_type` | infra | 10.7 converse: same type as a known product | `infra_10_7_st_chain`, `infra_10_7_st_local` |
| done | `infra_10_7_setup` | infra | proposition_10_7: setup / hypotheses / standing conventions |  |
| open | `infra_10_7_st_chain` | infra | 10.7 converse: Theorem 7.13 chain in a λ₀-section |  |
| done | `infra_10_7_st_copies` | infra | 10.7 converse: θ copies of x inside B by saturation |  |
| done | `infra_10_7_st_copies_step` | infra | 10.7: one successor choice by saturation (copy of x over bounded parameters inside B) |  |
| done | `infra_10_7_st_known` | infra | 10.7 converse: a known product has product with Z over M₀ |  |
| open | `infra_10_7_st_local` | infra | 10.7 converse: local character + Prop 6.12 base change |  |
| done | `infra_10_7_st_tail` | infra | 10.7 converse: the sufficiently closed levels T |  |
| done | `infra_10_7_st_testing_level` | infra | 10.7 converse: bounded testing at level μ (Thm 4.11(2)) |  |
| done | `infra_10_7_st_uniq` | infra | 10.7 converse: D^K(x_j, Z) determined by p₀ and tp(Z/M₀) |  |
| done | `infra_10_7_st_uniq_amalg` | infra | 10.7 converse: products over one λ₀-model amalgamate |  |
| done | `infra_10_7_st_uniq_fresh` | infra | 10.7 converse: a fresh product of n copies of p₀ over a λ₀-model |  |
| done | `infra_10_7_st_uniq_section` | infra | 10.7 converse: a product is a product in a λ₀-section |  |
| provisional | `infra_10_7_to_product` | infra | 10.7 independence yields a product | `infra_10_7_free` |
| provisional | `infra_10_8_assemble` | infra | lemma_10_8 assemble | `infra_10_8_remaining`, `proposition_10_7` |
| done | `infra_10_8_bounds` | infra | 10.8 approximation-length bound |  |
| done | `infra_10_8_closure` | infra | lemma_10_8: closure / packaging into the stated conclusion |  |
| done | `infra_10_8_coherence` | infra | lemma_10_8: coherence / arrows / diagrams |  |
| done | `infra_10_8_key_estimate` | infra | lemma_10_8: key estimate / bound / isolation step |  |
| done | `infra_10_8_main_construction` | infra | lemma_10_8: main construction or reduction from English |  |
| open | `infra_10_8_prescription` | infra | 10.8 anchored prescription |  |
| provisional | `infra_10_8_remaining` | infra | infra_10_8_remaining: remaining hole upstream of infra_10_8_assemble | `infra_10_8_prescription` |
| done | `infra_10_8_setup` | infra | lemma_10_8: setup / hypotheses / standing conventions |  |
| provisional | `infra_10_9_assemble` | infra | theorem_10_9 assemble | `infra_10_9_remaining`, `lemma_10_8` |
| open | `infra_10_9_bad_pair` | infra | 10.9 colimit versus many points |  |
| done | `infra_10_9_closure` | infra | theorem_10_9: closure / packaging into the stated conclusion |  |
| done | `infra_10_9_coherence` | infra | theorem_10_9: coherence / arrows / diagrams |  |
| done | `infra_10_9_iso_preserves_points` | infra | 10.9 isomorphisms preserve |P| |  |
| done | `infra_10_9_key_estimate` | infra | theorem_10_9: key estimate / bound / isolation step |  |
| done | `infra_10_9_main_construction` | infra | theorem_10_9: main construction or reduction from English |  |
| provisional | `infra_10_9_remaining` | infra | infra_10_9_remaining: remaining hole upstream of infra_10_9_assemble | `infra_10_9_bad_pair` |
| done | `infra_10_9_setup` | infra | theorem_10_9: setup / hypotheses / standing conventions |  |
| done | `infra_10_product_axioms` | infra | ProductCopies axioms |  |
| done | `infra_pm_augment` | infra | Thm 10.5 augmentation (Steinitz) |  |
| done | `infra_pm_closure` | infra | Thm 10.5 matroid closure = point closure |  |
| done | `infra_pm_closure_map` | infra | Thm 10.5(2) closure along strong maps |  |
| done | `infra_pm_cube_assemble` | infra | Lem 11.4 bases over relative spans assemble |  |
| done | `infra_pm_indep_insert` | infra | Thm 10.5 exchange for one new point |  |
| done | `infra_pm_indep_map` | infra | Def 10.3 independence along strong maps |  |
| done | `infra_pm_skew` | infra | Lem 11.4 skew transfer (matroid) |  |
| done | `lemma_10_1` | goal | Lem 10.1 |  |
| done | `lemma_10_4` | goal | Lem 10.4 |  |
| provisional | `lemma_10_8` | goal | Lem 10.8 | `infra_10_8_assemble` |
| done | `proposition_10_2` | goal | Prop 10.2 |  |
| provisional | `proposition_10_6` | goal | Prop 10.6 | `infra_10_6_assemble` |
| provisional | `proposition_10_7` | goal | Prop 10.7 | `infra_10_7_assemble` |
| done | `theorem_10_5` | goal | Thm 10.5 |  |
| provisional | `theorem_10_9` | goal | Thm 10.9 | `infra_10_9_assemble` |

### Section 11

| Status | Node | Kind | Label | Blocked by |
|---|---|---|---|---|
| provisional | `claim_11_10` | goal | Clm 11.10 | `infra_11_10_assemble` |
| provisional | `claim_11_11` | goal | Clm 11.11 | `infra_11_11_assemble` |
| provisional | `claim_11_12` | goal | Clm 11.12 | `infra_11_12_assemble` |
| provisional | `claim_11_13` | goal | Clm 11.13 | `infra_11_13_assemble` |
| provisional | `infra_11_10_assemble` | infra | claim_11_10 assemble | `infra_11_10_remaining`, `proposition_11_7` |
| done | `infra_11_10_closure` | infra | claim_11_10: closure / packaging into the stated conclusion |  |
| done | `infra_11_10_coherence` | infra | claim_11_10: coherence / arrows / diagrams |  |
| done | `infra_11_10_key_estimate` | infra | claim_11_10: key estimate / bound / isolation step |  |
| done | `infra_11_10_li_match` | infra | infra_11_10_li_match |  |
| done | `infra_11_10_li_root` | infra | infra_11_10_li_root |  |
| done | `infra_11_10_main_construction` | infra | claim_11_10: main construction or reduction from English |  |
| done | `infra_11_10_orbit_bound` | infra | Claim 11.10 orbit bound |  |
| provisional | `infra_11_10_remaining` | infra | infra_11_10_remaining: remaining hole upstream of infra_11_10_assemble | `infra_11_10_tbc_rich`, `infra_11_10_tree`, `infra_11_10_zero` |
| done | `infra_11_10_sep_bridge` | infra | Claim 11.10: a level-μ amalgam is a G_L type |  |
| done | `infra_11_10_separating` | infra | Claim 11.10 bounded testing |  |
| done | `infra_11_10_setup` | infra | claim_11_10: setup / hypotheses / standing conventions |  |
| done | `infra_11_10_strong_part` | infra | Claim 11.10: strong limits of an eligible subclass |  |
| open | `infra_11_10_tb_build` | infra | Claim 11.10: tree of extensions and rich leaves |  |
| done | `infra_11_10_tb_common` | infra | Claim 11.10: common system U with reserved coordinates |  |
| done | `infra_11_10_tb_leaf_iso` | infra | Claim 11.10: leaf isomorphism W ≃ U |  |
| blocked | `infra_11_10_tbc_rich` | infra | Claim 11.10: rich extensions at categorical levels | `proposition_11_6` |
| blocked | `infra_11_10_tree` | infra | Claim 11.10 extension tree | `infra_11_10_tree_leaves` |
| blocked | `infra_11_10_tree_leaves` | infra | Claim 11.10: tree, rich leaves, leaf isomorphisms onto U | `infra_11_10_tb_build` |
| blocked | `infra_11_10_zero` | infra | Claim 11.10 at zero axes | `infra_11_10_zero_card`, `infra_11_10_zero_ktype` |
| blocked | `infra_11_10_zero_card` | infra | Claim 11.10 zero axes: vertex size is the level | `corollary_10_10` |
| blocked | `infra_11_10_zero_ktype` | infra | Claim 11.10 at zero axes: fresh tuples have one K-type over X_∅ (Prop 10.7 base change) | `corollary_10_10`, `infra_10_7_same_type`, `infra_11_10_zero_card`, `proposition_10_7` |
| done | `infra_11_10_zero_lift` | infra | Claim 11.10 at zero axes: a K-amalgam over X_∅ is a pointed-scheme type identification |  |
| done | `infra_11_10_zero_shrink` | infra | Claim 11.10 zero axes: K-amalgam cut down to the level |  |
| done | `infra_11_10_zk_fresh_indep` | infra | 11.10 (zero axes): a jointly fresh tuple is points independent over the image of X_∅ |  |
| done | `infra_11_10_zk_glue` | infra | 11.10 (zero axes): glue the two amalgams over the known product at the closed level |  |
| done | `infra_11_10_zk_transport` | infra | 11.10 (zero axes): finite independence transports along a copy-preserving isomorphism |  |
| provisional | `infra_11_11_assemble` | infra | claim_11_11 assemble | `claim_11_10`, `infra_11_11_remaining` |
| done | `infra_11_11_closure` | infra | claim_11_11: closure / packaging into the stated conclusion |  |
| done | `infra_11_11_coherence` | infra | claim_11_11: coherence / arrows / diagrams |  |
| done | `infra_11_11_dominated` | infra | Claim 11.11 dominated hull |  |
| open | `infra_11_11_free_lift` | infra | Claim 11.11 free lift |  |
| done | `infra_11_11_fresh_one` | infra | Claim 11.11 fresh singleton type unique |  |
| done | `infra_11_11_fresh_pi` | infra | Claim 11.11 fresh list product-independent |  |
| done | `infra_11_11_key_estimate` | infra | claim_11_11: key estimate / bound / isolation step |  |
| done | `infra_11_11_main_construction` | infra | claim_11_11: main construction or reduction from English |  |
| provisional | `infra_11_11_product` | infra | Claim 11.11 finite product | `infra_11_11_product_pos` |
| blocked | `infra_11_11_product_pos` | infra | 11.11 a nonempty fresh tuple is a product | `claim_11_10` |
| done | `infra_11_11_product_zero` | infra | 11.11 the empty fresh tuple is the empty product |  |
| provisional | `infra_11_11_remaining` | infra | infra_11_11_remaining: remaining hole upstream of infra_11_11_assemble | `infra_11_11_free_lift`, `infra_11_11_product` |
| done | `infra_11_11_setup` | infra | claim_11_11: setup / hypotheses / standing conventions |  |
| done | `infra_11_11_type_bridge` | infra | Claim 11.11 pointed types are G_L Galois types |  |
| provisional | `infra_11_12_assemble` | infra | claim_11_12 assemble | `claim_11_11`, `infra_11_12_remaining` |
| done | `infra_11_12_bd_limit` | infra | Claim 11.12 bounded: limit step (unions of stages) |  |
| done | `infra_11_12_bd_recursion` | infra | Claim 11.12 bounded: transfinite recursion and counting |  |
| done | `infra_11_12_bd_succ` | infra | Claim 11.12 bounded: successor step |  |
| done | `infra_11_12_bounded` | infra | Claim 11.12 bounded cost |  |
| done | `infra_11_12_ch_include` | infra | Claim 11.12 chosen: include the requested coordinates |  |
| done | `infra_11_12_ch_support` | infra | Claim 11.12 chosen: finite target supports of one round |  |
| blocked | `infra_11_12_ch_union` | infra | Claim 11.12 chosen: the union and its pieces | `infra_11_12_cu_indep`, `infra_11_12_cu_reflect`, `infra_11_12_cu_span` |
| blocked | `infra_11_12_chosen` | infra | Claim 11.12 chosen pieces | `infra_11_12_ch_union` |
| done | `infra_11_12_closure` | infra | claim_11_12: closure / packaging into the stated conclusion |  |
| done | `infra_11_12_coherence` | infra | claim_11_12: coherence / arrows / diagrams |  |
| open | `infra_11_12_cu_indep` | infra | Claim 11.12 chosen: the new pieces are independent |  |
| open | `infra_11_12_cu_reflect` | infra | Claim 11.12 chosen: spans reflect along the union map |  |
| open | `infra_11_12_cu_span` | infra | Claim 11.12 chosen: span identities in both directions |  |
| done | `infra_11_12_fb_contra` | infra | 11.12 Claim 11.11 forbids tp(a_n/U) free from X (G_L) |  |
| open | `infra_11_12_fb_dominated` | infra | 11.12 domination makes tp(a_n/U) free from X (G_L) |  |
| open | `infra_11_12_fb_product` | infra | 11.12 some a_n and d have product over X (G_L) |  |
| open | `infra_11_12_fh_image` | infra | 11.12 the image U is a G_L subextension |  |
| open | `infra_11_12_fh_scheme` | infra | 11.12 all-dominated hull over X + d embedded into Y (scheme) |  |
| provisional | `infra_11_12_finite` | infra | Claim 11.12 finite cost | `infra_11_12_finite_bound`, `infra_11_12_finite_hull` |
| blocked | `infra_11_12_finite_bound` | infra | Claim 11.12 complements are finite | `infra_11_12_fb_dominated`, `infra_11_12_fb_product` |
| done | `infra_11_12_finite_chain` | infra | Claim 11.12 witnessing chain |  |
| blocked | `infra_11_12_finite_hull` | infra | Claim 11.12 finite hull | `infra_11_12_fh_image`, `infra_11_12_fh_scheme` |
| done | `infra_11_12_key_estimate` | infra | claim_11_12: key estimate / bound / isolation step |  |
| done | `infra_11_12_main_construction` | infra | claim_11_12: main construction or reduction from English |  |
| provisional | `infra_11_12_remaining` | infra | infra_11_12_remaining: remaining hole upstream of infra_11_12_assemble | `infra_11_12_chosen`, `infra_11_12_finite` |
| done | `infra_11_12_setup` | infra | claim_11_12: setup / hypotheses / standing conventions |  |
| provisional | `infra_11_13_assemble` | infra | claim_11_13 assemble | `claim_11_12`, `infra_11_13_remaining` |
| done | `infra_11_13_closure` | infra | claim_11_13: closure / packaging into the stated conclusion |  |
| done | `infra_11_13_coherence` | infra | claim_11_13: coherence / arrows / diagrams |  |
| done | `infra_11_13_dom_hull_embed` | infra | Claim 11.13: all-dominated hull over X + b embeds into U |  |
| blocked | `infra_11_13_dom_onto` | infra | Claim 11.13: the image of the hull is all of U | `corollary_10_10` |
| done | `infra_11_13_dom_transport` | infra | Claim 11.13: all-domination carried along an onto arrow |  |
| blocked | `infra_11_13_dominated` | infra | Claim 11.13 all-dominated | `claim_11_11`, `infra_11_13_dom_onto` |
| blocked | `infra_11_13_embed` | infra | Claim 11.13 prime embedding | `claim_11_11`, `infra_11_13_dominated` |
| done | `infra_11_13_enum_fresh` | infra | Claim 11.13: an enumeration of the complementary pieces is jointly fresh |  |
| done | `infra_11_13_key_estimate` | infra | claim_11_13: key estimate / bound / isolation step |  |
| done | `infra_11_13_main_construction` | infra | claim_11_13: main construction or reduction from English |  |
| provisional | `infra_11_13_remaining` | infra | infra_11_13_remaining: remaining hole upstream of infra_11_13_assemble | `infra_11_13_dominated`, `infra_11_13_embed` |
| done | `infra_11_13_setup` | infra | claim_11_13: setup / hypotheses / standing conventions |  |
| done | `infra_11_4_assemble` | infra | Lemma 11.4 first assertion: relative bases form a witnessing partition |  |
| done | `infra_11_4_criterion_fwd` | infra | Lemma 11.4: arrows preserve relative independence |  |
| done | `infra_11_4_extend_of_preserves` | infra | Lemma 11.4: partitions extend along preserving embeddings |  |
| done | `infra_11_4_extend_relbasis` | infra | Lemma 11.4: extend a relatively independent set to a relative basis |  |
| done | `infra_11_4_lower_span` | infra | Lemma 11.4: the lower span D_s(X) is spanned by the lower pieces |  |
| done | `infra_11_4_piece_relbasis` | infra | Lemma 11.4: pieces of a witnessing partition are relative bases |  |
| done | `infra_11_4_replace_one` | infra | Lemma 11.4: replacing one piece by a relative basis |  |
| done | `infra_11_4_replace_root` | infra | Lemma 11.4: replacing the root basis by its image under a root isomorphism |  |
| done | `infra_11_5_coherence` | infra | Lemma 11.5: coherence |  |
| done | `infra_11_5_comp` | infra | Lemma 11.5: arrows compose |  |
| blocked | `infra_11_5_glue` | infra | Lemma 11.5: last axis, arrow to system | `infra_11_5_glue_pointed` |
| open | `infra_11_5_glue_pointed` | infra | Lemma 11.5: last axis, glued system pointed |  |
| done | `infra_11_5_glue_system` | infra | Lemma 11.5: last axis, glued system |  |
| done | `infra_11_5_maps` | infra | Lemma 11.5: last axis on maps |  |
| done | `infra_11_5_restrict` | infra | Lemma 11.5: restriction to a subset of axes |  |
| done | `infra_11_5_restrict_admissible` | infra | Lemma 11.2: restriction of an admissible family is admissible |  |
| done | `infra_11_5_restrict_systems` | infra | Lemma 11.5: restriction of systems and arrows |  |
| done | `infra_11_5_split` | infra | Lemma 11.5: last axis, system to arrow |  |
| done | `infra_11_5_union` | infra | Lemma 11.5: chain unions and common upper bound |  |
| done | `infra_11_5_union_pieces` | infra | Lemma 11.5: compatible witnessing partitions along a chain |  |
| done | `infra_11_5_union_system` | infra | Lemma 11.5: the componentwise union with union pieces |  |
| done | `infra_11_5_union_upper` | infra | Lemma 11.5: the union maps by an arrow into a common upper bound |  |
| open | `infra_11_6_arrows` | infra | infra_11_6_arrows |  |
| provisional | `infra_11_6_assemble` | infra | proposition_11_6 assemble | `infra_11_6_arrows`, `infra_11_6_presents`, `infra_11_6_rank`, `infra_11_6_rich`, `infra_11_6_template` |
| open | `infra_11_6_presents` | infra | infra_11_6_presents |  |
| blocked | `infra_11_6_rank` | infra | infra_11_6_rank | `corollary_10_10` |
| blocked | `infra_11_6_rich` | infra | infra_11_6_rich | `infra_11_6_arrows` |
| done | `infra_11_6_strips` | infra | infra_11_6_strips |  |
| open | `infra_11_6_template` | infra | infra_11_6_template |  |
| provisional | `infra_11_7_assemble` | infra | proposition_11_7 assemble | `infra_11_7_remaining`, `proposition_11_6` |
| done | `infra_11_7_closure` | infra | proposition_11_7: closure / packaging into the stated conclusion |  |
| done | `infra_11_7_coherence` | infra | proposition_11_7: coherence / arrows / diagrams |  |
| done | `infra_11_7_key_estimate` | infra | proposition_11_7: key estimate / bound / isolation step |  |
| done | `infra_11_7_main_construction` | infra | proposition_11_7: main construction or reduction from English |  |
| blocked | `infra_11_7_objects` | infra | 11.7 scheme objects | `proposition_11_6` |
| provisional | `infra_11_7_remaining` | infra | infra_11_7_remaining: remaining hole upstream of infra_11_7_assemble | `infra_11_7_objects` |
| done | `infra_11_7_setup` | infra | proposition_11_7: setup / hypotheses / standing conventions |  |
| provisional | `infra_11_9_assemble` | infra | theorem_11_9 assemble | `claim_11_13`, `infra_11_9_remaining`, `lemma_11_5` |
| done | `infra_11_9_closure` | infra | theorem_11_9: closure / packaging into the stated conclusion |  |
| done | `infra_11_9_coherence` | infra | theorem_11_9: coherence / arrows / diagrams |  |
| done | `infra_11_9_first_step` | infra | Theorem 11.9 first assertion at the next axis |  |
| done | `infra_11_9_first_zero` | infra | Theorem 11.9 first assertion, no axes |  |
| done | `infra_11_9_key_estimate` | infra | theorem_11_9: key estimate / bound / isolation step |  |
| done | `infra_11_9_main_construction` | infra | theorem_11_9: main construction or reduction from English |  |
| provisional | `infra_11_9_remaining` | infra | infra_11_9_remaining: remaining hole upstream of infra_11_9_assemble | `infra_11_9_second` |
| blocked | `infra_11_9_second` | infra | Theorem 11.9 second assertion from the first | `claim_11_10`, `claim_11_12`, `claim_11_13`, `proposition_11_7` |
| done | `infra_11_9_setup` | infra | theorem_11_9: setup / hypotheses / standing conventions |  |
| done | `infra_11_pointed_system` | infra | Pointed geometric systems |  |
| done | `lemma_11_2` | goal | Lem 11.2 |  |
| done | `lemma_11_4` | goal | Thm 11.4 |  |
| provisional | `lemma_11_5` | goal | Thm 11.5 | `infra_11_5_glue` |
| provisional | `proposition_11_6` | goal | Prop 11.6 | `infra_11_6_assemble` |
| provisional | `proposition_11_7` | goal | Prop 11.7 | `infra_11_7_assemble` |
| provisional | `theorem_11_9` | goal | Thm 11.9 | `infra_11_9_assemble` |

### Section 12

| Status | Node | Kind | Label | Blocked by |
|---|---|---|---|---|
| provisional | `infra_12_2_assemble` | infra | theorem_12_2 assemble | `infra_12_2_remaining`, `theorem_11_9` |
| done | `infra_12_2_closure` | infra | theorem_12_2: closure / packaging into the stated conclusion |  |
| done | `infra_12_2_coherence` | infra | theorem_12_2: coherence / arrows / diagrams |  |
| done | `infra_12_2_key_estimate` | infra | theorem_12_2: key estimate / bound / isolation step |  |
| done | `infra_12_2_main_construction` | infra | theorem_12_2: main construction or reduction from English |  |
| provisional | `infra_12_2_remaining` | infra | infra_12_2_remaining: remaining hole upstream of infra_12_2_assemble | `infra_12_2_step` |
| done | `infra_12_2_setup` | infra | theorem_12_2: setup / hypotheses / standing conventions |  |
| open | `infra_12_2_step` | infra | Thm 12.2 one shape |  |
| open | `infra_12_3_above` | infra | Lem 12.3 above a threshold |  |
| provisional | `infra_12_3_assemble` | infra | lemma_12_3 assemble | `infra_12_3_remaining`, `theorem_12_2` |
| done | `infra_12_3_closure` | infra | lemma_12_3: closure / packaging into the stated conclusion |  |
| done | `infra_12_3_coherence` | infra | lemma_12_3: coherence / arrows / diagrams |  |
| done | `infra_12_3_key_estimate` | infra | lemma_12_3: key estimate / bound / isolation step |  |
| done | `infra_12_3_main_construction` | infra | lemma_12_3: main construction or reduction from English |  |
| provisional | `infra_12_3_remaining` | infra | infra_12_3_remaining: remaining hole upstream of infra_12_3_assemble | `infra_12_3_above` |
| done | `infra_12_3_setup` | infra | lemma_12_3: setup / hypotheses / standing conventions |  |
| provisional | `infra_12_5_assemble` | infra | lemma_12_5 assemble | `infra_12_5_remaining`, `lemma_12_3` |
| done | `infra_12_5_closure` | infra | lemma_12_5: closure / packaging into the stated conclusion |  |
| done | `infra_12_5_coherence` | infra | lemma_12_5: coherence / arrows / diagrams |  |
| done | `infra_12_5_key_estimate` | infra | lemma_12_5: key estimate / bound / isolation step |  |
| done | `infra_12_5_main_construction` | infra | lemma_12_5: main construction or reduction from English |  |
| open | `infra_12_5_raw` | infra | Lem 12.5 testing bound |  |
| provisional | `infra_12_5_remaining` | infra | infra_12_5_remaining: remaining hole upstream of infra_12_5_assemble | `infra_12_5_raw` |
| done | `infra_12_5_setup` | infra | lemma_12_5: setup / hypotheses / standing conventions |  |
| open | `infra_12_6_above` | infra | Lem 12.6 above a threshold |  |
| provisional | `infra_12_6_assemble` | infra | lemma_12_6 assemble | `infra_12_6_remaining`, `lemma_12_5` |
| done | `infra_12_6_closure` | infra | lemma_12_6: closure / packaging into the stated conclusion |  |
| done | `infra_12_6_coherence` | infra | lemma_12_6: coherence / arrows / diagrams |  |
| done | `infra_12_6_key_estimate` | infra | lemma_12_6: key estimate / bound / isolation step |  |
| done | `infra_12_6_main_construction` | infra | lemma_12_6: main construction or reduction from English |  |
| provisional | `infra_12_6_remaining` | infra | infra_12_6_remaining: remaining hole upstream of infra_12_6_assemble | `infra_12_6_above` |
| done | `infra_12_6_setup` | infra | lemma_12_6: setup / hypotheses / standing conventions |  |
| provisional | `lemma_12_3` | goal | Lem 12.3 | `infra_12_3_assemble` |
| provisional | `lemma_12_5` | goal | Lem 12.5 | `infra_12_5_assemble` |
| provisional | `lemma_12_6` | goal | Lem 12.6 | `infra_12_6_assemble` |
| provisional | `theorem_12_2` | goal | Thm 12.2 | `infra_12_2_assemble` |

### Section 13

| Status | Node | Kind | Label | Blocked by |
|---|---|---|---|---|
| done | `lemma_13_2` | goal | Thm 13.2 |  |
| done | `lemma_13_3` | goal | Thm 13.3 |  |
| done | `lemma_13_4` | goal | Thm 13.4 |  |
| done | `proposition_13_1` | goal | Thm 13.1 |  |
| done | `theorem_13_5` | goal | Thm 13.5 |  |

### Section 14

| Status | Node | Kind | Label | Blocked by |
|---|---|---|---|---|
| provisional | `corollary_14_4` | goal | Cor 14.4 | `infra_14_4_assemble` |
| done | `infra_14_2_assemble` | infra | lemma_14_2 assemble |  |
| done | `infra_14_2_closure` | infra | lemma_14_2: closure / packaging into the stated conclusion |  |
| done | `infra_14_2_coherence` | infra | lemma_14_2: coherence / arrows / diagrams |  |
| done | `infra_14_2_key_estimate` | infra | lemma_14_2: key estimate / bound / isolation step |  |
| done | `infra_14_2_main_construction` | infra | lemma_14_2: main construction or reduction from English |  |
| done | `infra_14_2_minus` | infra | Lem 14.2 pieces on the minus side |  |
| done | `infra_14_2_partitions` | infra | Lem 14.2 matched basis partitions |  |
| done | `infra_14_2_plus` | infra | Lem 14.2 assemble the plus side |  |
| done | `infra_14_2_remaining` | infra | infra_14_2_remaining: remaining hole upstream of infra_14_2_assemble |  |
| done | `infra_14_2_setup` | infra | lemma_14_2: setup / hypotheses / standing conventions |  |
| done | `infra_14_2_su_ls_closure` | infra | Lem 14.2 subcubes: countable LS closure |  |
| done | `infra_14_2_su_small` | infra | Lem 14.2 subcubes: retained vertices fit in χ |  |
| done | `infra_14_2_su_system` | infra | Lem 14.2 subcubes: closed submodels form a subsystem |  |
| done | `infra_14_2_su_union` | infra | Lem 14.2 subcubes: strong ω-union |  |
| done | `infra_14_2_subcubes` | infra | Lem 14.2 subcubes |  |
| provisional | `infra_14_3_assemble` | infra | theorem_14_3 assemble | `infra_14_3_remaining` |
| provisional | `infra_14_3_base` | infra | Thm 14.3 uniform base |  |
| done | `infra_14_3_closure` | infra | theorem_14_3: closure / packaging into the stated conclusion |  |
| done | `infra_14_3_coherence` | infra | theorem_14_3: coherence / arrows / diagrams |  |
| done | `infra_14_3_key_estimate` | infra | theorem_14_3: key estimate / bound / isolation step |  |
| done | `infra_14_3_main_construction` | infra | theorem_14_3: main construction or reduction from English |  |
| provisional | `infra_14_3_remaining` | infra | infra_14_3_remaining: remaining hole upstream of infra_14_3_assemble | `infra_14_3_base`, `infra_14_3_step` |
| done | `infra_14_3_setup` | infra | theorem_14_3: setup / hypotheses / standing conventions |  |
| blocked | `infra_14_3_step` | infra | Thm 14.3 cardinal step | `theorem_12_2` |
| provisional | `infra_14_4_assemble` | infra | corollary_14_4 assemble | `infra_14_4_remaining`, `theorem_14_3` |
| done | `infra_14_4_basis` | infra | 14.4 a basis of the point geometry of a pointed model |  |
| done | `infra_14_4_closure` | infra | corollary_14_4: closure / packaging into the stated conclusion |  |
| done | `infra_14_4_coherence` | infra | corollary_14_4: coherence / arrows / diagrams |  |
| done | `infra_14_4_key_estimate` | infra | corollary_14_4: key estimate / bound / isolation step |  |
| done | `infra_14_4_main_construction` | infra | corollary_14_4: main construction or reduction from English |  |
| provisional | `infra_14_4_remaining` | infra | infra_14_4_remaining: remaining hole upstream of infra_14_4_assemble | `infra_14_3_remaining`, `infra_14_4_zero` |
| done | `infra_14_4_setup` | infra | corollary_14_4: setup / hypotheses / standing conventions |  |
| blocked | `infra_14_4_zero` | infra | Cor 14.4 zero-axis system | `corollary_10_10` |
| done | `infra_14_4_zero_system` | infra | 14.4 a pointed model with a basis is a zero-axis pointed system |  |
| provisional | `infra_14_5_assemble` | infra | theorem_14_5 assemble | `corollary_14_4`, `infra_14_5_remaining` |
| done | `infra_14_5_closure` | infra | theorem_14_5: closure / packaging into the stated conclusion |  |
| done | `infra_14_5_coherence` | infra | theorem_14_5: coherence / arrows / diagrams |  |
| done | `infra_14_5_key_estimate` | infra | theorem_14_5: key estimate / bound / isolation step |  |
| done | `infra_14_5_main_construction` | infra | theorem_14_5: main construction or reduction from English |  |
| blocked | `infra_14_5_point` | infra | Thm 14.5 point pattern | `corollary_10_10`, `corollary_14_4`, `proposition_10_6` |
| provisional | `infra_14_5_remaining` | infra | infra_14_5_remaining: remaining hole upstream of infra_14_5_assemble | `infra_14_4_remaining`, `infra_14_5_point` |
| done | `infra_14_5_setup` | infra | theorem_14_5: setup / hypotheses / standing conventions |  |
| done | `lemma_14_2` | goal | Lem 14.2 |  |
| provisional | `theorem_14_3` | goal | Thm 14.3 | `infra_14_3_assemble` |
| provisional | `theorem_14_5` | goal | Thm 14.5 | `infra_14_5_assemble` |

