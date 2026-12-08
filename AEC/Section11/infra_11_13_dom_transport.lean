module

public import AEC.Section7.AllDominated
public import AEC.Section5.NamedWorkingScheme

/-!
- result: Claim 11.13 (Primeness over bounded complementary pieces), first clause
- step: all-domination passes along an onto arrow over `X` matching the tuples.
- excerpt: aec.tex 4546 "Thus V = U, proving the domination assertion."
- reading: Definition 7.4 is a condition on the types `tp(b, c/X)` of bounded tuples; an arrow
  `Z → U` over `X`, onto at every vertex and carrying `c` to `b`, carries every bounded tuple of
  `U` back to one of `Z` with the same type.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_13_dom_transport {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X Z U : W.Object μ hμ}
    (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Z))
    (hincl : W.permitted (X := X) (Y := Z) incl)
    (sf : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ U))
    (hsf : W.permitted (X := X) (Y := U) sf)
    (emb : SystemArrow K S (W.asSystem hμ Z) (W.asSystem hμ U))
    (hemb : W.permitted (X := Z) (Y := U) emb) (hcomp : SystemArrow.comp incl emb = sf)
    (hsurj : ∀ v, Function.Surjective (emb.onVertex v)) {ι : Type u} (hι : #ι < μ)
    (c : ι → Occurrence K S (W.asSystem hμ Z)) (b : ι → Occurrence K S (W.asSystem hμ U))
    (hcb : ∀ i, emb.mapOcc (c i) = b i) (hdom : AllDominated incl hincl ι c) :
    AllDominated sf hsf ι b := by
  sorry

end
end AEC
