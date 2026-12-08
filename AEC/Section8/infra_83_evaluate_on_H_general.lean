module

public import AEC.Section8.infra_83_values_general

/-!
# Hole tip `infra_83_evaluate_on_H_general`

The doubled template is the sample expansion of the scheme template. Its values on
well-orders are the marked pairs of that cardinality.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_83_evaluate_on_H_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso) :
    ∃ F : TermTemplate K S.doubled, ∃ T, ∃ _hT : Tail W.eligible T,
      ∃ val : (I : Type u) → [LinearOrder I] → [WellFoundedLT I] → [Nonempty I] →
          #I ∈ T → MarkedPair K S W P,
        ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T),
          (val I hI).μ = #I := by
  obtain ⟨_, F, _⟩ := infra_83_samples_language_general W P hpack harr hiso
  obtain ⟨T, hT, val, hcard⟩ := infra_83_values_general W P hpack harr hiso F
  exact ⟨F, T, hT, val, hcard⟩

end
end AEC
