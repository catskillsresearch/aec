module

public import AEC.Section8.Lemma83StepsSupport

/-!
# Hole tip `infra_83_values_general`

On a tail of eligible levels, the doubled template evaluates on a well-order to a marked
pair of that cardinality.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_83_values_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) (_harr : Section8Arrows W) (_hiso : P.CommutesWithIso)
    (F : TermTemplate K S.doubled) :
    ∃ T, ∃ hT : Tail W.eligible T,
      ∃ val : (I : Type u) → [LinearOrder I] → [WellFoundedLT I] → [Nonempty I] →
          #I ∈ T → MarkedPair K S W P,
        ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T),
          (val I hI).μ = #I := by
  sorry

end
end AEC
