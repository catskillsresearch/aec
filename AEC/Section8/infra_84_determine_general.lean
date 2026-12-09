module

public import AEC.Section8.Lemma84Route

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: aec.tex:3416
- step: Disagreement of the two candidates yields a witness within the bound.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.4 proof, aec.tex 3411–3416): the joint diagrams of the layout are the type
given by Lemma 7.2; mixed diagram saturation and Lemma 6.4 place a comparison; "If the two
candidates disagree on the questioned test, their placed comparisons disagree and yield a
witness within that bound." Tests in `U'` are read by the specified map. -/
theorem infra_84_determine_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD)
    (_hfix : DDFixedPres W DD) (_hiso : P.CommutesWithIso) (_hTA : P.TiedAlongGeneral)
    (_hord : IsOrdinaryScheme W) (_hElig : EligibleSubclass W.eligible W.eligible)
    (_hpres : Lemma83Conclusion W P) (_hsub : Infra84Subobject W) (_hstrip : Infra84Strip)
    (_hembed : Infra84Embed W) (_h67 : Infra84Cor67 W) (_hbound : Infra84Bound W) :
    Lemma84Conclusion W P := by
  sorry

end
end AEC
