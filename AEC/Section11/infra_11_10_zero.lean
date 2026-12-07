module

public import AEC.Section11.Claim1110

/-!
- result: Claim 11.10 (Uniqueness of finite fresh types)
- source: AEC/Section11/text.md:166
- step: At zero axes this is the base-change calculation of Proposition 10.7.
- excerpt: Proof. At zero axes this is the base-change calculation of Proposition 10.7. Types in the pointed scheme over a whole pointed base are the underlying K-types: an amalgam or type identification over that base already fixes the point. All objects at the level have full P-rank by Corollary 10.10.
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
