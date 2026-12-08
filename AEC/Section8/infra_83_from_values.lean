module

public import AEC.Section8.ResultsSupport
public import AEC.Section8.infra_83_evaluate_on_H_general

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: AEC/Section8/text.md:42
- step: Order embeddings give the componentwise arrows of Definition 8.1, also between such levels.
- excerpt: Order embeddings give the componentwise arrows of Definition 8.1, also between such levels. Every marked pair at a level is isomorphic to a value of this template of that size.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_83_from_values {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso)
    (F : TermTemplate K S.doubled) (T : Set Cardinal.{u}) (hT : Tail W.eligible T)
    (val : (I : Type u) → [LinearOrder I] → [WellFoundedLT I] → [Nonempty I] →
      #I ∈ T → MarkedPair K S W P)
    (_hcard : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T),
      (val I hI).μ = #I) :
    Lemma83Conclusion W P := by
  sorry

end
end AEC
