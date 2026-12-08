module

public import AEC.Section8.ResultsSupport

/-!
- result: Theorem 8.6 (The marked-increment working package)
- source: AEC/Section8/text.md:214
- step: Let C be a working scheme with componentwise arrows and a stationary finite prescription as in Definition 8.1.
- excerpt: Let C be a working scheme with componentwise arrows and a stationary finite prescription as in Definition 8.1. Assume the eligible-subclass hypothesis of Convention 5.3. On an unbounded further class of sufficiently closed eligible levels, $ C^{b} $ is again a working scheme, with componentwise arrows, fixed template $ F^{b}, $ and mixed arrows between these levels.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_86_scheme {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (_hne : ∀ μ (hμ : μ ∈ W.eligible), Nonempty (W.Object μ hμ))
    (P : StationaryPrescription K S W)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ W' : MarkedPairScheme W P,
      IsWorkingPackage W'.scheme ∧ EligibleSubclass R W'.scheme.eligible ∧
      Section8Arrows W'.scheme (W'.data DD) ∧
      ∀ μ (hμ : μ ∈ W'.scheme.eligible), Nonempty (W'.scheme.Object μ hμ) := by
  sorry

end
end AEC
