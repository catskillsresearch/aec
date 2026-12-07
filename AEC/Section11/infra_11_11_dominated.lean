module

public import AEC.Section11.Claim1111

/-!
- result: Claim 11.11 (Free lifts preserve freshness)
- source: AEC/Section11/text.md:200
- step: A bounded jointly fresh list is consequently product-independent in the sense of Theorem 7.13.
- excerpt: A bounded jointly fresh list is consequently product-independent in the sense of Theorem 7.13. That theorem gives its unique whole type and its witnessing free chains; its all-dominated-hull conclusion gives existence over the list.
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
