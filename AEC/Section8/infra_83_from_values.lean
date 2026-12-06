module

public import AEC.Section8.ResultsSupport
public import AEC.Section8.infra_83_evaluate_on_H_general

/-!
# Hole tip `infra_83_from_values`

The evaluated marked pairs present the doubled template: the edge and the specified maps
are carried across, order embeddings act as marked arrows, and every marked pair is a value.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_83_from_values {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) (harr : Section8Arrows W) (hiso : P.CommutesWithIso)
    (F : TermTemplate K S.doubled) (T : Set Cardinal.{u}) (hT : Tail W.eligible T)
    (val : (I : Type u) → [LinearOrder I] → [WellFoundedLT I] → [Nonempty I] →
      #I ∈ T → MarkedPair K S W P)
    (_hcard : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T),
      (val I hI).μ = #I) :
    Lemma83Conclusion W P := by
  sorry

end
end AEC
