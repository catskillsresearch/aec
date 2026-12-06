module

public import AEC.Section11.Claim1111

/-!
# Hole tip `infra_11_11_free_lift`

The free lift of a fresh singleton stays in a complementary piece. The paper argument is the
rank contradiction: a dependence on `c` would give `m > |c|` independent points in a flat of
relative rank `|c|`.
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
