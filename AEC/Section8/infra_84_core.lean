module

public import AEC.Section8.ResultsSupport

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: AEC/Section8/text.md:108
- step: For each σ < ν there is a bound k(σ) < ν, uniform in these objects, with the following property.
- excerpt: For each σ < ν there is a bound k(σ) < ν, uniform in these objects, with the following property. If v ∈ T and v' ∈ T' have length at most σ, their comparisons on joint tests from U and C of total size at most k(σ) determine their comparisons on all such tests of total size < ν. Tests in U' are read by the specified map.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_84_core {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD) (_hiso : P.CommutesWithIso) :
    Lemma84Conclusion W P := by
  sorry

end
end AEC
