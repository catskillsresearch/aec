module

public import AEC.Section11.infra_11_11_free_lift
public import AEC.Section11.infra_11_11_product
public import AEC.Section11.infra_11_11_dominated

/-!
# Hole tip `infra_11_11_remaining`

Claim 11.11. One tail carries the free-lift clause; the product clause uses that freshness;
the bounded clause uses the product.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Remaining hole extracted from `infra_11_11_assemble`. -/
theorem infra_11_11_remaining (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) {n : ℕ}
    {L : Set (Finset (Fin n))} :
    ∃ T, ∃ hT : Tail W.eligible T,
      FreeLiftFresh K S W (n := n) (L := L) T hT ∧
      FiniteFreshProduct K S W (n := n) (L := L) T hT ∧
      BoundedFreshHull K S W (n := n) (L := L) T hT := by
  obtain ⟨T, hT, hfree⟩ := infra_11_11_free_lift K S W hpack (n := n) (L := L)
  have hprod := infra_11_11_product K S W hpack (n := n) (L := L) T hT hfree
  have hdom := infra_11_11_dominated K S W hpack (n := n) (L := L) T hT hprod
  exact ⟨T, hT, hfree, hprod, hdom⟩

end
end AEC
