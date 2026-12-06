module

public import AEC.Section8.Lemma82StepsSupport

/-!
# Hole tip `infra_82_amalgam_eligible`

The amalgamation tail inside an eligible subclass is itself an eligible subclass.
`retAmalgamationTail` only records an unbounded subclass.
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
