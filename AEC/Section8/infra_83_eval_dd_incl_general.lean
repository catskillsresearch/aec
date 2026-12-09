module

public import AEC.Section8.Lemma83GeneralChartsObj

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: AEC/Section8/text.md:42
- step: the inclusion and Y_H → L_H carry the distinguished data.
-/

@[expose] public section

namespace AEC
namespace Charts83G

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof): 3301 "C is a working scheme whose arrows are precisely the componentwise strong embeddings preserving its specified maps and distinguished data"; Definition 5.2(2) "Fixed distinguished data are included in this request". The inclusion `X_H → Y_H` and `Y_H → L_H` carry the distinguished data.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): piece of `infra_83_eval_dd_general` (the
inclusion clauses).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): takes the standing assumption 3301 "C is a
working scheme whose arrows are precisely the componentwise strong embeddings preserving its
specified maps and distinguished data" (`Section8Arrows W DD`, already a hypothesis of
`infra_83_eval_template_general`); without it `DD` is unrelated to the arrows and the clauses are
false in general. -/
theorem infra_83_eval_dd_incl_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} (Hc : Hulls83G SL) (A : EvalCol83G SL Hc)
    {fs : W.template.FiniteSupport} (N : General.NaturalPresentation W fs (fun J _ => IsPadded J))
    (harr : Section8Arrows W DD) :
    (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T), DD.Preserves (inclo Hc A N I hI)) ∧
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T), DD.Preserves (toLo Hc A N I hI)) := by
  sorry

end Charts83G
end AEC
