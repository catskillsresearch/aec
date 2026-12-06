module

public import AEC.Section1.infra_1_3_remaining
public import AEC.Section2.Results

/-!
# Hole tip `infra_1_2_remaining`

Theorem 1.2 is the right-to-left direction of Proposition 2.3: the uniform threshold is built
from the qualitative statement that unbounded categoricity yields a categorical tail.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open Cardinal

/-- Remaining hole extracted from `infra_1_2_assemble`. -/
theorem infra_1_2_remaining : ∃ μ : Cardinal.{u} → Cardinal.{u}, IsUniformThreshold μ :=
  proposition_2_3.mpr fun K => infra_1_3_remaining K

end
end AEC
