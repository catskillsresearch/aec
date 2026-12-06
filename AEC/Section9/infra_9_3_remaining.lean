module

public import AEC.Section9.ResultsSupport
public import AEC.Section9.infra_9_3_zero
public import AEC.Section9.infra_9_3_succ

/-!
# Theorem 9.3

Induction on the number of axes. Zero axes is the given scheme. The successor is one marked
increment.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Remaining hole extracted from `infra_9_3_assemble`. -/
theorem infra_9_3_remaining (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] (n : ℕ)
    (B : SingleModelData K) (r : StationaryPrescription K _ B.scheme) (hr : r.CommutesWithIso) :
    ∃ (C : CubeScheme K n) (p : StationaryPrescription K _ C.W),
      C.IsMarked ∧ CubeScheme.IteratedIncrement B.scheme r n C p ∧
      (r.AddsNewEntry → ∀ μ (hμ : μ ∈ C.W.eligible) (X : C.W.Object μ hμ)
        (s t : Set (Fin n)) (h : s ⊂ t), ¬ Function.Surjective ((C.faces hμ X).incl h.subset)) := by
  induction n with
  | zero => exact infra_9_3_zero K B r hr
  | succ n ih => exact infra_9_3_succ K n B r hr ih

end
end AEC
