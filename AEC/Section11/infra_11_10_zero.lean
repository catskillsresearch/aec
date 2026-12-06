module

public import AEC.Section11.Claim1110

/-!
# Hole tip `infra_11_10_zero`

Claim 11.10 at zero axes. The paper reduces this to the base-change calculation of
Proposition 10.7: over a whole pointed base, a type in the pointed scheme is the underlying
`K`-type, so an amalgam identifying the tuples already fixes the point.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_10_zero (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ} {L : Set (Finset (Fin n))}
    (hL : Admissible n L) :
    ∃ μ0 : Cardinal.{u}, ∀ μ, μ0 ≤ μ → μ.IsStrongLimit → GLCategoricalAt D n L μ →
      n = 0 → FreshUniqueness K D (n := n) (L := L) μ := by
  sorry

end
end AEC
