module

public import AEC.Section10.ResultsSupport

/-!
# Hole tip `infra_10_2_remaining`

Single open tip: this module ends with the hole theorem.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Remaining hole extracted from `infra_10_2_assemble`: tip-only `sorry` upstream of assemble. -/
theorem infra_10_2_remaining (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] :
    ∃ D : MinimalData K, aleph0 ≤ D.lam0 := by
  sorry

end
end AEC
