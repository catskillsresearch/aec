module

public import AEC.Section11.infra_11_11_free_lift
public import AEC.Section11.infra_11_11_product
public import AEC.Section11.infra_11_11_dominated

/-!
# Hole tip `infra_11_11_remaining`

Claim 11.11. One tail carries the free-lift clause; the product clause uses that freshness;
the bounded clause uses the product,
on the sufficiently closed levels of Theorem 7.13 (aec.tex 3270), a subclass of the tail.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Remaining hole extracted from `infra_11_11_assemble`. -/
theorem infra_11_11_remaining (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) :
    ∃ T, EligibleSubclass W.eligible T ∧ ∃ hT : Tail W.eligible T,
      FreeLiftFresh K S W Gd T hT ∧
      FiniteFreshProduct K S W Gd T hT ∧
      BoundedFreshHull K S W Gd T hT := by
  obtain ⟨T, hTe, hT, hfree⟩ := infra_11_11_free_lift K S W hpack Gd hD hls0
  have hprod := infra_11_11_product K S W hpack Gd T hT hfree
  obtain ⟨T', hsub, hT', hdom⟩ :=
    infra_11_11_dominated K S W hpack Gd T hTe hT hprod
  exact ⟨T', EligibleSubclass.trans hsub hTe, hT', hfree.mono hsub.1, hprod.mono hsub.1,
    hdom⟩

end
end AEC
