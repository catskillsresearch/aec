module

public import AEC.Section9.ResultsSupport

/-!
Suppose the assertion is known for Cₙ. By the exact type correspondence for the root projection, r determines a unique type over every Cₙ-object. Projection commutes with free lifting, so this prescription is stationary, including under mixed arrows. Theorem 8.6 therefore supplies the working scheme Cₙ₊₁ = (Cₙ)ᵇ.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_9_3_succ (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] (n : ℕ)
    (B : SingleModelData K) (r : StationaryPrescription K _ B.scheme) (hr : r.CommutesWithIso)
    (ih : ∃ (C : CubeScheme K n) (p : StationaryPrescription K _ C.W),
      C.IsMarked ∧ CubeScheme.IteratedIncrement B.scheme r n C p ∧
      (r.AddsNewEntry → ∀ μ (hμ : μ ∈ C.W.eligible) (X : C.W.Object μ hμ)
        (s t : Set (Fin n)) (h : s ⊂ t), ¬ Function.Surjective ((C.faces hμ X).incl h.subset))) :
    ∃ (C : CubeScheme K (n + 1)) (p : StationaryPrescription K _ C.W),
      C.IsMarked ∧ CubeScheme.IteratedIncrement B.scheme r (n + 1) C p ∧
      (r.AddsNewEntry → ∀ μ (hμ : μ ∈ C.W.eligible) (X : C.W.Object μ hμ)
        (s t : Set (Fin (n + 1))) (h : s ⊂ t),
          ¬ Function.Surjective ((C.faces hμ X).incl h.subset)) := by
  sorry

end
end AEC
