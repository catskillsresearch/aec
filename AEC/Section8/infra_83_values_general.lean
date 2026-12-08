module

public import AEC.Section8.Lemma83StepsSupport

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: AEC/Section8/text.md:42
- step: There is a fixed set-sized finitary term template $ F^{b} $ such that, on a further class of sufficiently closed eligible levels, its values on well-orders are objects of $ C^{b}. $
- excerpt: There is a fixed set-sized finitary term template $ F^{b} $ such that, on a further class of sufficiently closed eligible levels, its values on well-orders are objects of $ C^{b}. $ Order embeddings give the componentwise arrows of Definition 8.1, also between such levels. Every marked pair at a level is isomorphic to a value of this template of that size.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_83_values_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD) (_hiso : P.CommutesWithIso)
    (F : TermTemplate K S.doubled) :
    ∃ T, ∃ hT : Tail W.eligible T,
      ∃ val : (I : Type u) → [LinearOrder I] → [WellFoundedLT I] → [Nonempty I] →
          #I ∈ T → MarkedPair K S W P,
        ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T),
          (val I hI).μ = #I := by
  sorry

end
end AEC
