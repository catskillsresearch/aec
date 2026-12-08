module

public import AEC.Section7.GeneralPackage

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: restriction of tied freeness along X → A → B ("Its restrictions at every later successor are then free from their preceding base")
- excerpt: aec.tex 2983 "Local character makes its type free from some X_j. Its restrictions at every later successor are then free from their preceding base"
- note: piece of `infra_78s_st_free`; general-scheme port of `infra_78_tiedFree_restrict` (TiedLocalCharacter.lean). Stub (Dec 8).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Restriction of tied freeness (any scheme).** If `q` over `B` is tied free along `X → A → B`
from its restriction to `X`, then `q ↾ A` is tied free along `X → A` from the same restriction. -/
theorem infra_78s_tied_restrict {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X A B : W.Object μ hμ}
    (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ A))
    (hg : W.permitted (X := X) (Y := A) g)
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f)
    (q : TupleOver K S W hμ B)
    (h : General.IsTiedFree (SystemArrow.comp g f)
      (q.restrict (SystemArrow.comp g f) (W.comp g f hg hf)) q (Equiv.refl _)) :
    General.IsTiedFree g ((q.restrict f hf).restrict g hg) (q.restrict f hf) (Equiv.refl _) := by
  sorry

end
end AEC
