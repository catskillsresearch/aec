module

public import AEC.Section8.infra_84_questioned_C_factor_general
public import AEC.Section7.infra_72_testing_tail

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: aec.tex:3414–3416
- step: Extract a bounded separating test from the questioned disagreement.

This is the outstanding bridge in the proof. The preceding local-realization
lemma supplies the shared layout and realizations of both candidates; this
lemma must use Lemma 6.4 and the Proposition 6.3 testing bound to shrink the
disagreement to parameters from `U` and `A_{H'}`. The result is consumed
directly by `infra_84_small_witness_general`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The paper's bounded-separation step for Lemma 8.4 (aec.tex:3414–3416).
Given local realizations over the common layout, extract a separating test
whose first segment lies in `U` and whose second segment factors through
`A_{H'} → C`. -/
structure Infra84QuestionedSmallTest {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} {W : WorkingScheme K S}
    {P : StationaryPrescription K S W}
    (TT : Infra72TestingTail W W.eligible) (F : Infra84Frame W P)
    (σ : Cardinal.{u}) {α : Type u}
    (v : α → Occurrence K S (W.asSystem F.hμ F.Tt))
    (v' : α → Occurrence K S (W.asSystem F.hμ F.Tt')) where
  AH : W.Object F.M.μ F.M.hμ
  jAH : SystemArrow K S (W.asSystem F.M.hμ AH) (W.asSystem F.hμ F.C)
  hjAH : W.permitted (X := AH) (Y := F.C) jAH
  ιU' : Type u
  ιAH' : Type u
  ZU' : ιU' → Occurrence K S (W.asSystem F.M.hμ F.M.Y)
  ZAH' : ιAH' → Occurrence K S (W.asSystem F.M.hμ AH)
  hbound : #ιU' + #ιAH' ≤ TT.g (max σ ℵ₀)
  hdis : ¬ W.DiagramEq (X := F.Tt) (Y := F.Tt')
    (F.candT v ZU' (fun i => jAH.mapOcc (ZAH' i)))
    (F.candT' v' ZU' (fun i => jAH.mapOcc (ZAH' i)))

/-- First extract one bounded test in the two layout segments. The shared record
keeps the selected lists fixed for the subsequent transport and assembly steps. -/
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
  sorry

/-- Turn the second segment of the bounded test into actual `C`-parameters.
The map is the layout's existing `A_{H'} → C` arrow, so the factorization is
recorded explicitly rather than inferred from the final disagreement. -/
theorem infra_84_questioned_small_test_C_image_general
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    (TT : Infra72TestingTail W W.eligible) (F : Infra84Frame W P)
    (σ : Cardinal.{u}) {α : Type u}
    (v : α → Occurrence K S (W.asSystem F.hμ F.Tt))
    (v' : α → Occurrence K S (W.asSystem F.hμ F.Tt'))
    (test : Infra84QuestionedSmallTest TT F σ v v') :
    ∃ ZC' : test.ιAH' → Occurrence K S (W.asSystem F.hμ F.C),
      (∃ z : test.ιAH' → Occurrence K S (W.asSystem F.M.hμ test.AH),
        ∀ i, ZC' i = test.jAH.mapOcc (z i)) ∧
      ¬ W.DiagramEq (X := F.Tt) (Y := F.Tt')
        (F.candT v test.ZU' ZC') (F.candT' v' test.ZU' ZC') := by
  let ZC' := fun i => test.jAH.mapOcc (test.ZAH' i)
  refine ⟨ZC', ⟨test.ZAH', fun _ => rfl⟩, ?_⟩
  simpa [ZC'] using test.hdis

/-- Assemble the bounded test, its `A_{H'} → C` image, and the permitted layout
arrow into the exact witness required by Lemma 8.4. -/
theorem infra_84_questioned_bounded_separation_general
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
    ∃ (ιU' ιC' : Type u)
      (ZU' : ιU' → Occurrence K S (W.asSystem F.M.hμ F.M.Y))
      (ZC' : ιC' → Occurrence K S (W.asSystem F.hμ F.C))
      (AH : W.Object F.M.μ F.M.hμ)
      (jAH : SystemArrow K S (W.asSystem F.M.hμ AH) (W.asSystem F.hμ F.C)),
      W.permitted (X := AH) (Y := F.C) jAH ∧
      #ιU' + #ιC' ≤ TT.g (max σ ℵ₀) ∧
      (∃ z : ιC' → Occurrence K S (W.asSystem F.M.hμ AH),
        ∀ i, ZC' i = jAH.mapOcc (z i)) ∧
      ¬ W.DiagramEq (X := F.Tt) (Y := F.Tt')
        (F.candT v ZU' ZC') (F.candT' v' ZU' ZC') := by
  obtain ⟨test⟩ := infra_84_questioned_small_test_general W TT F hνT σ hσ
    v v' hα B zC hzC localRealizations hdis
  obtain ⟨ZC', hfactor, hdis'⟩ :=
    infra_84_questioned_small_test_C_image_general TT F σ v v' test
  refine ⟨test.ιU', test.ιAH', test.ZU', ZC', test.AH, test.jAH, test.hjAH,
    test.hbound, hfactor, hdis'⟩

end
end AEC
