module

public import AEC.Section11.ResultsSupport

/-!
# Hole tip `infra_11_6_pointed`

Proposition 11.6: the initial segment of the order template carries one and the same strong
copy of `M₀` into every vertex.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_6_pointed (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L)
    {μ : Cardinal.{u}} (X : GeometricSystem K n L) (hU : X.UniformAt μ)
    (hpiece : ∀ s (hs : s ∈ L), #(X.piece s hs) = μ) :
    ∃ PX : X.IsPointed D, True := by
  sorry

end
end AEC
