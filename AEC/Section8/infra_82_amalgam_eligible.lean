module

public import AEC.Section8.Lemma82StepsSupport

/-!
- result: Theorem 8.6 (The marked-increment working package)
- source: AEC/Section8/text.md:214
- step: The output class retains the eligible-subclass hypothesis.
- excerpt: On an unbounded further class of sufficiently closed eligible levels, $ C^{b} $ is again a working scheme, with componentwise arrows, fixed template $ F^{b}, $ and mixed arrows between these levels. The output class retains the eligible-subclass hypothesis.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_82_amalgam_eligible {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] (W : WorkingScheme K S) (hpack : IsWorkingPackage W)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, ∃ hE : EligibleSubclass W.eligible T, T ⊆ T5 ∧
      ∀ μ (hμ : μ ∈ T), General.AmalgamationAt W (hE.1 hμ) := by
  sorry

end
end AEC
