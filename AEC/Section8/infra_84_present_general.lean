module

public import AEC.Section8.infra_83_remaining

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: aec.tex:3407
- step: Present (A, U, b) as F^b(H) on a well-order of size ν.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.4 proof, aec.tex 3407): "Present (A, U, b) as F^b(H) on a well-order of
size ν." That presentation is Lemma 8.3. -/
theorem infra_84_present_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hfix : DDFixedPres W DD) (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (hord : IsOrdinaryScheme W) (hElig : EligibleSubclass W.eligible W.eligible) :
    Lemma83Conclusion W P :=
  infra_83_remaining W P hpack harr hfix hiso hTA hord hElig

end
end AEC
