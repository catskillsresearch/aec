module

public import AEC.Section8.Lemma83GeneralStages
public import AEC.Section8.TiedAlongGeneral

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: AEC/Section8/text.md:42
- step: The vertex LS witnesses prove X_H → Y_H → L_H componentwise strong.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, 3368-3370): "The vertex LS witnesses prove X_H → Y_H → L_H
componentwise strong over X_H → L_H. They also prove this for maps induced by order embeddings of H,
including mixed sizes." REPAIR OF STUB DECOMPOSITION (Dec 8 night; not of the paper): new stage stub
of the general `Template83G`. -/
theorem infra_83_vertex_ls_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalUnbounded K] (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hiso : P.CommutesWithIso)
    (hTA : P.TiedAlongGeneral) (hord : IsOrdinaryScheme W)
    (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R)
    {SL : SampleLang83G W P R} {Hc : Hulls83G SL} (D : Template83G W P R DD SL Hc) :
    D.VertexLS := by
  sorry

end
end AEC
