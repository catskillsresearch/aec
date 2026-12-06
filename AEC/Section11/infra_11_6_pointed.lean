module

public import AEC.Section11.ResultsSupport

/-!
# Hole tip `infra_11_6_pointed`

Proposition 11.6, honest form: some uniform geometric system is pointed for `D`.
Every vertex carries one strong copy of `M₀` with diagram `Δ`, `P` and independence
are Definition 10.3, and the active pieces are pairwise disjoint and independent of size `μ`.
An arbitrary uniform system need not be pointed (`indep` and the pieces are unconstrained).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Existence of a pointed uniform system of level `μ`. The order template, tiles, and
buffers are not part of this statement. -/
theorem infra_11_6_pointed (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ μ0 : Cardinal.{u}, ∀ μ, μ0 ≤ μ → aleph0 ≤ μ →
      ∃ (X : GeometricSystem K n L) (PX : X.IsPointed D), X.UniformAt μ ∧
        ∀ s (hs : s ∈ L), #(X.piece s hs) = μ := by
  sorry

end
end AEC
