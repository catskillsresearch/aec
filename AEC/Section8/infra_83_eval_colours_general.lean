module

public import AEC.Section8.Lemma83GeneralStages
public import AEC.Section8.TiedAlongGeneral

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: AEC/Section8/text.md:42
- step: Evaluate the extracted term data on H: the homogeneous colours on H.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3360-3363): "The finite-arity extraction used in Theorem 2.6
chooses compatible colors at all finite arities while retaining arbitrarily large homogeneous
samples. ... Let H be a well-order of a sufficiently closed input size λ, and evaluate the extracted
term data on H." The coherent colours of `Hc` are realized along every well-order `H` at a tail of
levels of `R` (Ehrenfeucht-Mostowski: every finite part is realized in an actual homogeneous
sample). REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): first piece of
`infra_83_evaluate_on_H_general`. -/
theorem infra_83_eval_colours_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalUnbounded K] (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hiso : P.CommutesWithIso)
    (hTA : P.TiedAlongGeneral) (hord : IsOrdinaryScheme W)
    (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R)
    (SL : SampleLang83G W P R) (Hc : Hulls83G SL) :
    Nonempty (EvalCol83G SL Hc) := by
  sorry

end
end AEC
