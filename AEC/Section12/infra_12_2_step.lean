module

public import AEC.Section12.ResultsSupport

/-!
# Hole tip `infra_12_2_step`

One shape in the induction for Theorem 12.2. Exact lifting on fewer axes gives, above a
threshold, exact lifting for this shape: the boundary diagrams, the tiled testing bound, and
realization along an unoccupied strip produce the top isomorphism.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_2_step (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (n : ℕ)
    (ih : ∀ m, m < n → ∀ {L : Set (Finset (Fin m))}, Admissible m L →
      ∃ T : Set Cardinal.{u}, (∀ κ, ∃ μ, κ ≤ μ ∧ μ ∈ T) ∧
        ∀ μ ∈ T, ExactBoundaryLiftingAt D m L μ)
    {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ θ : Cardinal.{u}, ∀ μ, θ ≤ μ → ExactBoundaryLiftingAt D n L μ := by
  sorry

end
end AEC
