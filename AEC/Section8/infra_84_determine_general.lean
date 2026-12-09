module

public import AEC.Section8.Lemma84Route
public import AEC.Section8.infra_84_thin_scheme_general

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
    (hpres : Lemma83Conclusion W P) (hsub : Infra84Subobject W) (hstrip : Infra84Strip)
    (hembed : Infra84Embed W) (h67 : Infra84Cor67 W) (hbound : Infra84Bound W) :
    Lemma84Conclusion W P :=
  infra_84_thin_scheme_general
    (infra_84_small_witness_general W P _hpack _harr _hfix _hiso _hTA _hord _hElig
      hpres hsub hstrip hembed h67
      (infra_84_layout_type_general K S)
      (infra_84_local_sat_general W _hpack)
      infra_84_placed_general.{u, u}
      (infra_84_bound_step_general W _hpack))

end
end AEC
