module

public import AEC.Section6.General615
public import AEC.Section5.NamedPresentation

/-!
`NaturalPresentationT` is defined in `AEC/Section6/General615.lean` (with `NaturalPresentation` as
its `Tm := W.template` specialization). This file provides `toNaturalPresentation`.
-/

@[expose] public section

namespace AEC.General

noncomputable section

open Cardinal FirstOrder

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- View an arbitrary-template presentation as a scheme whose fixed template is `Tm`.
The package core is unchanged by `WorkingScheme.withTemplate`; the presentation clause itself is
provided separately by `N`. -/
def NaturalPresentationT.toNaturalPresentation {W : WorkingScheme K S} {Tm : TermTemplate K S}
    {fs : Tm.FiniteSupport} {Adm : ∀ (J : Type u) [LinearOrder J], Prop}
    (N : NaturalPresentationT W Tm fs Adm) :
    NaturalPresentation (W.withTemplate Tm) fs Adm where
  adm_mono := N.adm_mono
  adm_padded := N.adm_padded
  pres := N.pres
  e := N.e
  e_edge := N.e_edge
  arrow := N.arrow
  natural := N.natural

end
end AEC.General
