module

public import AEC.Section11.Claim1110

/-!
# Hole tip `infra_11_10_orbit_bound`

The parameter-orbit bound of Lemma 6.1, applied inside `G_L`. At a strong-limit level where
`G_L` is categorical, the marks of a fixed finite length over a parameter tuple of size at most
`χ` fall into at most `χ` orbits.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_10_orbit_bound (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ} {L : Set (Finset (Fin n))}
    (hL : Admissible n L) {μ : Cardinal.{u}} (hSL : μ.IsStrongLimit)
    (hcat : GLCategoricalAt D n L μ) {sc : TreeScale μ}
    (F : OrbitFamily (K := K) (n := n) (L := L) D μ sc) :
    ∃ reps : Set F.Branch, #reps ≤ sc.χ ∧ ∀ b, ∃ r, r ∈ reps ∧
      SameOrbit F.PU F.param sc.arity F.label (F.image b) (F.image r) := by
  sorry

end
end AEC
