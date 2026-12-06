module

public import AEC.Section11.Claim1111

/-!
Let a realize the free lift in an extension Y of V. If a is not fresh, finite character gives a finite tuple c ⊆ P(Vₛ) with a ∈ cl(c ∪ Dₛ(Y)). This contradiction proves that the free lift is fresh.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_11_free_lift (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) {n : ℕ}
    {L : Set (Finset (Fin n))} :
    ∃ T, ∃ hT : Tail W.eligible T, FreeLiftFresh K S W (n := n) (L := L) T hT := by
  sorry

end
end AEC
