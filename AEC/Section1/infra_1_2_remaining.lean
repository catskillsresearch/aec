module

public import AEC.Section1.ResultsSupport

/-!
# Hole tip `infra_1_2_remaining`

Single open tip: this module ends with the hole theorem.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open Cardinal

/-- Remaining hole extracted from `infra_1_2_assemble`: tip-only `sorry` upstream of assemble. -/
theorem infra_1_2_remaining : ∃ μ : Cardinal.{u} → Cardinal.{u}, IsUniformThreshold μ := by
  sorry

end
end AEC
