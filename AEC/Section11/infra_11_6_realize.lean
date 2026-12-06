module

public import AEC.Section11.ResultsSupport

/-!
# Hole tip `infra_11_6_realize`

Proposition 11.6: Theorem 2.6 realizes the tiled orders as a uniform pointed geometric system
whose active pieces all have size `μ`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_6_realize (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ μ0 : Cardinal.{u}, ∀ μ, μ0 ≤ μ → aleph0 ≤ μ →
      ∃ (X : GeometricSystem K n L), X.UniformAt μ ∧
        ∀ s (hs : s ∈ L), #(X.piece s hs) = μ := by
  sorry

end
end AEC
