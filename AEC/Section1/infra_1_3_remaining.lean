module

public import AEC.Section14.Results

/-!
# Hole tip `infra_1_3_remaining`

Theorem 1.3 is Theorem 14.5. Forgetting the pointed base at the end of Section 14 is the
qualitative tail.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open Cardinal

/-- Remaining hole extracted from `infra_1_3_assemble`. -/
theorem infra_1_3_remaining (K : AbstractElementaryClass.{u}) :
    CategoricalUnbounded K → CategoricalOnTail K :=
  theorem_14_5 K

end
end AEC
