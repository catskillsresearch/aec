module

public import AEC.Section8.Lemma83GeneralChartsObj

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: AEC/Section8/text.md:42
- step: the vertex LS witness covers of the evaluated maps.
-/

@[expose] public section

namespace AEC
namespace Charts83G

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof): 3368 "The vertex LS witnesses prove X_H → Y_H → L_H componentwise strong over X_H → L_H. They also prove this for maps induced by order embeddings of H, including mixed sizes. Each witness model is an isomorphic copy of its sample model, and the full component map is a directed union of these strong maps"; 3352-3354.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): leaf of `infra_83_eval_template_general`
(a field group of `Template83G` for the evaluation `X_I = N.pres J_I`, `Y_I = N.pres Z_I`). -/
theorem infra_83_eval_wit_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} (Hc : Hulls83G SL) (A : EvalCol83G SL Hc)
    {fs : W.template.FiniteSupport} (N : General.NaturalPresentation W fs (fun J _ => IsPadded J))
     :
    (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T), ∀ v, StrongCover83 ((inclo Hc A N I hI).onVertex v)) ∧
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T), ∀ v, StrongCover83 ((toLo Hc A N I hI).onVertex v)) ∧
      (∀ (I J : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] [LinearOrder J] [WellFoundedLT J] [Nonempty J] (f : I ↪o J) (hI : #I ∈ A.T) (hJ : #J ∈ A.T), ∀ v,
        StrongCover83 (((eYo Hc A N J hJ v).toEmbedding.comp (((FbT Hc).onOrder f).onVertex (Sum.inr v))).comp
          (eYo Hc A N I hI v).symm.toEmbedding)) := by
  sorry

end Charts83G
end AEC
