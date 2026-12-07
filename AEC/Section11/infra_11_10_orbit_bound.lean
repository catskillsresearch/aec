module

public import AEC.Section11.Claim1110

/-!
- result: Claim 11.10 (Uniqueness of finite fresh types)
- source: AEC/Section11/text.md:182
- step: The parameter-orbit bound of Lemma 6.1, applied to the working scheme, is χ at these arities, a contradiction.
- excerpt: The parameter-orbit bound of Lemma 6.1, applied to the working scheme, is χ at these arities, a contradiction.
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
