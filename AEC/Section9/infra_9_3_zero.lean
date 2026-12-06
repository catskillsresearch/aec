module

public import AEC.Section9.ResultsSupport

/-!
# Hole tip `infra_9_3_zero`

Theorem 9.3 at zero axes: the given single-model scheme and stationary prescription.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_9_3_zero (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (B : SingleModelData K) (r : StationaryPrescription K _ B.scheme) (hr : r.CommutesWithIso) :
    ∃ (C : CubeScheme K 0) (p : StationaryPrescription K _ C.W),
      C.IsMarked ∧ CubeScheme.IteratedIncrement B.scheme r 0 C p ∧
      (r.AddsNewEntry → ∀ μ (hμ : μ ∈ C.W.eligible) (X : C.W.Object μ hμ)
        (s t : Set (Fin 0)) (h : s ⊂ t), ¬ Function.Surjective ((C.faces hμ X).incl h.subset)) := by
  sorry

end
end AEC
