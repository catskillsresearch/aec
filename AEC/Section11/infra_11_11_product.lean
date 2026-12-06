module

public import AEC.Section11.Claim1111

/-!
# Hole tip `infra_11_11_product`

Realizing a finite product by successive free lifts puts the tuple in complementary pieces.
Claim 11.10 then says every jointly fresh tuple of those labels has that product type.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_11_product (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) {n : ℕ}
    {L : Set (Finset (Fin n))} (T : Set Cardinal.{u}) (hT : Tail W.eligible T)
    (hfree : FreeLiftFresh K S W (n := n) (L := L) T hT) :
    FiniteFreshProduct K S W (n := n) (L := L) T hT := by
  sorry

end
end AEC
