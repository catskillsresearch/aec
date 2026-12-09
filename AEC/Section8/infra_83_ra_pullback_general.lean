module

public import AEC.Section8.RemoveArity83


/-!
- result: Lemma 8.3 (The marked-pair template)
- source: AEC/Section8/text.md:42
- step: Removing the arity restriction: isolation pulls back.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Isolation pulls back along the union map** (proof of Lemma 8.3, aec.tex 3392-3393): "Every
bounded tuple of its image in V has isolated joint type with the mark. Consequently every bounded
tuple of Y_H, with no arity restriction, has this property. Thus Y_H is all-dominated." An arrow
`h : Y → V` over `X` sending `b` to `b'` carries `tp(b, c/X)` to `tp(b', h c/X)`; isolation
relative to the mark is a property of the type (transitivity at the level, `GaloisTransAt83`).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): fifth piece of
`infra_83_remove_arity_general`. -/
theorem infra_83_ra_pullback_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) (htr : GaloisTransAt83 W μ hμ) (X Y V : W.Object μ hμ)
    (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y)) (hf : W.permitted (X := X) (Y := Y) f)
    (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ V)) (hg : W.permitted (X := X) (Y := V) g)
    {bIdx : Type u} (b : bIdx → Occurrence K S (W.asSystem hμ Y))
    (b' : bIdx → Occurrence K S (W.asSystem hμ V))
    (h : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hμ V)) (hh : W.permitted (X := Y) (Y := V) h)
    (hcomp : SystemArrow.comp f h = g) (hbm : ∀ i, h.mapOcc (b i) = b' i)
    (hAll : AllDominated g hg bIdx b') : AllDominated f hf bIdx b := by
  sorry

end
end AEC
