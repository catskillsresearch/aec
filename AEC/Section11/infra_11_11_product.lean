module

public import AEC.Section11.infra_11_11_product_zero
public import AEC.Section11.infra_11_11_product_pos

/-!
Realize a finite product successively by free lifts along a chain of extensions. The empty
tuple is the empty product. A nonempty tuple is a separate tip.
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
  intro μ hμ X Y sf hsf GX GY geo FX FY k labs hlabs b hX hY hface hfr
  by_cases hk : k = 0
  · exact infra_11_11_product_zero K S W T hT μ hμ X Y sf hsf GX GY geo FX FY k hk
      labs hlabs b hX hY hface hfr
  · exact infra_11_11_product_pos K S W hpack T hT hfree μ hμ X Y sf hsf GX GY geo FX FY
      k hk labs hlabs b hX hY hface hfr

end
end AEC
