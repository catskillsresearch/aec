module

public import AEC.Section14.ResultsSupport

/-!
# Hole tip `infra_14_5_remaining`

Single open tip: this module ends with the hole theorem.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Remaining hole extracted from `infra_14_5_assemble`: tip-only `sorry` upstream of assemble. -/
theorem infra_14_5_remaining (K : AbstractElementaryClass.{u}) :
    CategoricalUnbounded K → CategoricalOnTail K := by
  sorry

end
end AEC
