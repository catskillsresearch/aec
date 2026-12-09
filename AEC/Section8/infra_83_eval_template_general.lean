module

public import AEC.Section8.Lemma83GeneralStages
public import AEC.Section8.TiedAlongGeneral

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: AEC/Section8/text.md:42
- step: Evaluate the extracted term data on H: the objects, charts and expansion data.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3362-3370): "Write the resulting chart orders as J_H, W_H,
Z_H, and the underlying objects as X_H, Y_H, L_H. The evaluation and representation functions give
both directions of generation: X_H = F(J_H), Y_H ≃ F(Z_H), L_H = F(J_H + W_H). Representation
equalities concern fixed finite tuples of terms and therefore hold in actual homogeneous samples.
... The vertex LS witnesses prove X_H → Y_H → L_H componentwise strong over X_H → L_H." From an
evaluation of the colours on `H` (on a possibly smaller tail of levels) the general template whose
expanded structure is that evaluation.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): second piece of
`infra_83_evaluate_on_H_general` (the template fields other than `EvalCol83G`). It is not split
further yet: the later field groups (`hpres`/`hmark`, reducts and witness covers, distinguished
data, retractions and supports) hold only for the canonical construction of `F^b`, `eX`, `eY`
from the charts of `EH`, so they become lemmas once that construction is written as definitions. -/
theorem infra_83_eval_template_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalUnbounded K] (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hiso : P.CommutesWithIso)
    (hTA : P.TiedAlongGeneral) (hord : IsOrdinaryScheme W)
    (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R)
    (SL : SampleLang83G W P R) (Hc : Hulls83G SL) (A : EvalCol83G SL Hc) :
    ∃ (T' : Set Cardinal.{u}) (hT' : Tail W.eligible T') (h : T' ⊆ A.T)
      (D : Template83G W P R DD SL Hc), D.toEvalCol83G = A.restrict T' hT' h := by
  sorry

end
end AEC
