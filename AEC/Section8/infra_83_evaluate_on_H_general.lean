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

/-- Lemma 8.3, first sentence (aec.tex 3339). The doubled template is the sample expansion of the
scheme template (3351 "Expand a sample by sorts for the orders and charts"); its values are the
marked pairs (`Lemma83Values`). REPAIR OF STUB DECOMPOSITION (Dec 8 night): restated with
`infra_83_values_general`, which now constructs the template. -/
theorem infra_83_evaluate_on_H_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalUnbounded K] (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hiso : P.CommutesWithIso)
    (hTA : P.TiedAlongGeneral) (hord : IsOrdinaryScheme W)
    (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ F : TermTemplate K S.doubled, ∃ T, ∃ _hT : Tail W.eligible T, T ⊆ R ∧
      ∃ val : (I : Type u) → [LinearOrder I] → [WellFoundedLT I] → [Nonempty I] →
          #I ∈ T → MarkedPair K S W P,
      ∃ eX : (I : Type u) → [LinearOrder I] → [WellFoundedLT I] → [Nonempty I] →
          (hI : #I ∈ T) → ∀ v, ((F.present I).obj (Sum.inl v)).carrier ≃[K.τ]
            ((W.asSystem (val I hI).hμ (val I hI).X).obj v).carrier,
      ∃ eY : (I : Type u) → [LinearOrder I] → [WellFoundedLT I] → [Nonempty I] →
          (hI : #I ∈ T) → ∀ v, ((F.present I).obj (Sum.inr v)).carrier ≃[K.τ]
            ((W.asSystem (val I hI).hμ (val I hI).Y).obj v).carrier,
        Lemma83Values W P F T val eX eY := by
  have _ := infra_83_samples_language_general W P hpack harr hiso
  exact infra_83_values_general W P hpack harr hiso hTA hord hElig R hR

end
end AEC
