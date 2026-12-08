module

public import AEC.Section8.ResultsSupport

/-!
- result: Lemma 8.5 (Chain closure)
- source: AEC/Section8/text.md:126
- step: At further sufficiently closed levels, $ C^{b} $ has unions of increasing chains of total size equal to the level.
- excerpt: At further sufficiently closed levels, $ C^{b} $ has unions of increasing chains of total size equal to the level. The union is a marked pair. The common-upper-bound clause holds as well, including into an eligible larger level.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_85_core {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD) (_hiso : P.CommutesWithIso) :
    ∃ θ : Cardinal.{u}, ∀ μ (hμ : μ ∈ W.eligible), θ ≤ μ →
      ∀ (index : Type u) [LinearOrder index] [Nonempty index]
        (M : index → MarkedPair K S W P),
        (∀ i, (M i).μ = μ) →
        ∀ (le : ∀ i j, i ≤ j → MarkedArrow K S W P (M i) (M j)),
        (∀ i j k (hij : i ≤ j) (hjk : j ≤ k),
          SystemArrow.comp (le i j hij).onX (le j k hjk).onX = (le i k (hij.trans hjk)).onX ∧
          SystemArrow.comp (le i j hij).onY (le j k hjk).onY = (le i k (hij.trans hjk)).onY) →
        #index ≤ μ →
        ∃ U : MarkedPair K S W P, U.μ = μ ∧
          ∃ incl : ∀ i, MarkedArrow K S W P (M i) U,
            (∀ i j (hij : i ≤ j),
              SystemArrow.comp (le i j hij).onX (incl j).onX = (incl i).onX ∧
              SystemArrow.comp (le i j hij).onY (incl j).onY = (incl i).onY) ∧
            ∀ (Z : MarkedPair K S W P), Z.μ ∈ W.eligible → θ ≤ Z.μ → μ ≤ Z.μ →
              ∀ (toZ : ∀ i, MarkedArrow K S W P (M i) Z),
              (∀ i j (hij : i ≤ j),
                SystemArrow.comp (le i j hij).onX (toZ j).onX = (toZ i).onX ∧
                SystemArrow.comp (le i j hij).onY (toZ j).onY = (toZ i).onY) →
              ∃ toU : MarkedArrow K S W P U Z, ∀ i,
                SystemArrow.comp (incl i).onX toU.onX = (toZ i).onX ∧
                SystemArrow.comp (incl i).onY toU.onY = (toZ i).onY := by
  sorry

end
end AEC
