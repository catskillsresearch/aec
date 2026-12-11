module

public import AEC.Section8.infra_84_questioned_small_test_support_general

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: aec.tex:3414–3416
- step: Extract a bounded separating test from the questioned disagreement.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- First extract one bounded test in the two layout segments. The shared record
keeps the selected lists fixed for the subsequent transport and assembly steps.

Fidelity note (Dec 11 audit): the paper's `k(σ)` is the Proposition 6.3 function for the fixed
two-segment layout (8) with designated term parts ("Close ν under the testing and placement
costs for this fixed layout"; Proposition 6.3 is stated per fixed natural layout, and designated
parts are covered by its ordinal-vector argument). Here the bound is `TT.g (max σ ℵ₀)`, the
whole-model testing function of `Infra72TestingTail` (`infra_84_layout_bound_general` identifies
the two). That identification is an interpretation, not in the paper, and may be stronger than
the paper's claim; a faithful form would carry its own layout-testing function with closure of
`ν` under it. The `AH`, `jAH` witnesses are also existential, which is weaker than "A_{H'},
already embedded into C".
-/
theorem infra_84_questioned_small_test_general
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] (W : WorkingScheme K S)
    {P : StationaryPrescription K S W}
    (TT : Infra72TestingTail W W.eligible) (F : Infra84Frame W P)
    (hνT : F.ν ∈ TT.T) (σ : Cardinal.{u}) (hσ : σ < F.ν)
    {α : Type u} (v : α → Occurrence K S (W.asSystem F.hμ F.Tt))
    (v' : α → Occurrence K S (W.asSystem F.hμ F.Tt')) (hα : #α ≤ σ)
    (B : Infra84Built F)
    (zC : F.questC → Occurrence K S (W.asSystem B.base.hμ B.AH))
    (hzC : ∀ i, F.ZC i = B.jAH.mapOcc (zC i))
    (localRealizations : Infra84QuestionedLocalRealizations F B zC v v')
    (hdis : ¬ W.DiagramEq (X := F.Tt) (Y := F.Tt')
      (F.candT v F.ZU F.ZC) (F.candT' v' F.ZU F.ZC)) :
    Nonempty (Infra84QuestionedSmallTest TT F σ v v') := by
  obtain ⟨β, c, hc, hsep⟩ := infra84_questioned_small_base_query_general
    W TT F hνT σ hσ v v' hα B zC hzC localRealizations hdis
  /- Proof notes for a later attempt:
     * Re-examined from scratch (Dec 11); conclusions, in order of usefulness:
     * (a) `AH`/`jAH` in `Infra84QuestionedSmallTest` are existential fields, so the goal is
       just a test `(ZU', ZC')` with `ZU'` in `U`, `ZC'` anywhere in `C`, of total size at most
       `TT.g (max σ ℵ₀)`, that still separates `candT`/`candT'`; any small `ZC'` lies in a
       level-`ν` hull (cf. `infra_72_level_hull` in the single-model case). The built layout `B` matters only through the
       separating tuple `c`.
     * (b) What `infra84_questioned_small_base_query_general` gives is a separating `c` anywhere
       in `U_{H'}`. `leftRealizes`/`rightRealizes` match the two hosts with `Tt`/`Tt'` only on the
       layout list and the candidate, so `c` can be pulled back to `Tt`/`Tt'` only when it lies in
       `layU[U] ∪ layA[A_{H'}]`. A mixed term over `H ⊕ RetFiber` does not.
     * (c) The same obstruction is open in the single-model development:
       `lemma84Conclusion_iff_thin_witness` (Layout84Assembly.lean) shows Lemma 8.4 is *equivalent*
       to `infra_84_thin_witness_unrestricted` (one leg of a separating test uniformly small), which
       is proved only under rigidity or relative-generator hypotheses
       (`infra_84_thin_witness_of_relative_generators`, `..._of_base_marks`). Those generator
       hypotheses fail for a large `U` over `A`, so the general case cannot be easier.
     * (d) `infra_84_one_small_leg` shows each leg bounds the other (`ZU'` in terms of `|ZC|`, and
       `ZC'` in terms of `|ZU|`), so bounding the *joint* size needs the paper's designated-part
       placed comparison (Proposition 6.3 for the two-segment layout (8)), not one-object testing.
     * (e) `Lemma83Data.template` presents `U_{H'}` by the doubled template `F^b`, while `TT.N`,
       `TestingBoundAt` and the term support machinery live on `W.template`. No field says the base
       presentation of `F^b` is the natural presentation of `W` (Lemma 8.4 proof: "the base
       presentation of the pair template is a natural term presentation into the already working
       scheme C"). Without that link `U_H` and `A_{H'}` cannot be read as sets of positions in
       `N.pres`, so the one-segment `TT.bound` cannot be restricted to designated parts.
     * (f) The bound `TT.g (max σ ℵ₀)` is the one-segment tester bound. The paper's `k(σ)` comes from
       the two-segment layout ("Close ν under the testing and placement costs for this fixed
       layout"); `TT.T` is closed only under `TT.g`. If the designated-part bound is larger, the
       conclusion should carry its own bound and `Infra72TestingTail` its closure.
     * Plan for a real attempt: (1) add to `Lemma83Data` (or `Infra84Built`) the link of (e);
       (2) prove a designated-part tester for `Lex (I₁ ⊕ I₂)` (the frozen-data and bad-vector
       argument of Prop. 4.8 restricted to terms in one part; the same gap as `infra_12_5_raw`);
       (3) transport `hsep` through the iso `θ : N.pres I ≅ UH` aligned with the two parts.
     * The bounded-query helper gives `c` in `B.UH` and `hsep`; the missing step
       is a bounded test from `F.M.Y` and `B.AH` that still separates.
     * Splitting the support of `c` between the `H` and `RetFiber` segments only
       splits positions. It does not show the disagreement survives when the
       query is moved to either component.
     * `general_615_shift_to_substrip` preserves comparison over its chosen
       base, but that alone does not preserve this local disagreement after a
       shift or retraction.
     * The single-model generator-test argument needs actual language
       generators. Support labels by themselves do not establish that the
       arbitrary `W`-layout is generated by the images of `B.layU` and
       `B.layA`.
     * A successful transfer likely needs the source template's representation
       and retraction provenance, together with `B.layU`, `B.layA`, and
       `B.hglue`, to transport `hsep` and retain the cardinal bound `hc`.
  -/
  sorry

end
end AEC
