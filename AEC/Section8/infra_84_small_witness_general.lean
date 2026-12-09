module

public import AEC.Section8.Lemma84Route
public import AEC.Section8.infra_84_layout_type_general
public import AEC.Section8.infra_84_local_sat_general
public import AEC.Section8.infra_84_placed_general
public import AEC.Section8.infra_84_bound_step_general

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: aec.tex:3416
- step: Disagreement on the questioned test yields a witness within the bound.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.4 proof, aec.tex 3416): "If the two candidates disagree on the questioned
test, their placed comparisons disagree and yield a witness within that bound. Its second-part
parameters lie in A_{H'}, already embedded into C; its first-part parameters lie in the original
U." The single-model proof is `infra_84_thin_witness` and does not apply to a general shape. -/
theorem infra_84_small_witness_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD)
    (_hfix : DDFixedPres W DD) (_hiso : P.CommutesWithIso) (_hTA : P.TiedAlongGeneral)
    (_hord : IsOrdinaryScheme W) (_hElig : EligibleSubclass W.eligible W.eligible)
    (_hpres : Lemma83Conclusion W P) (_hsub : Infra84Subobject W) (_hstrip : Infra84Strip)
    (_hembed : Infra84Embed W) (_h67 : Infra84Cor67 W)
    (_hlayout : type_of% (general_lemma_7_2 (K := K) (S := S))) (_hsat : IsSaturated W)
    (_hplaced : type_of% AEC.General.general_lemma_6_4) (_hbound : Infra84Bound W) :
    Lemma84Conclusion W P := by
  sorry

end
end AEC
