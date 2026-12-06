module

public import AEC.Section11.ResultsSupport

/-!
# Hole tip `infra_11_6_remaining`

Single open tip: this module ends with the hole theorem.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Remaining hole extracted from `infra_11_6_assemble`: tip-only `sorry` upstream of assemble. -/
theorem infra_11_6_remaining (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ μ0 : Cardinal.{u}, ∀ μ, μ0 ≤ μ → aleph0 ≤ μ →
      ∃ (X : GeometricSystem K n L) (PX : X.IsPointed D), X.UniformAt μ ∧
        ∀ s (hs : s ∈ L), #(X.piece s hs) = μ := by
  sorry

end
end AEC
