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
  obtain ⟨β, c, hc, hsep⟩ := infra84_questioned_small_base_query_general
    W TT F hνT σ hσ v v' hα B zC hzC localRealizations hdis
  -- The tester gives a small tuple in `UH`. It remains to transfer this tuple
  -- to the two layout components without changing the disagreement.
  sorry

end
end AEC
