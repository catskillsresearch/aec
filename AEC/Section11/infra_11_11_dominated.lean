module

public import AEC.Section11.Claim1111

/-!
# Hole tip `infra_11_11_dominated`

A bounded jointly fresh list is product-independent, so Theorem 7.13 supplies its unique
type and an all-dominated hull.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_11_dominated (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) {n : ℕ}
    {L : Set (Finset (Fin n))} (T : Set Cardinal.{u}) (hT : Tail W.eligible T)
    (hprod : FiniteFreshProduct K S W (n := n) (L := L) T hT) :
    BoundedFreshHull K S W (n := n) (L := L) T hT := by
  sorry

end
end AEC
