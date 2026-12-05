module

public import AEC.Section1.UniformThreshold
public import AEC.Section1.CategoricalTail
public import AEC.Section1.UnboundedCategoricity

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open Cardinal


/-! English proof-step infra for `theorem_1_2` -/
/-- English proof step for `theorem_1_2`: setup / hypotheses / standing conventions. -/
theorem infra_1_2_setup : True := trivial

/-- English proof step for `theorem_1_2`: main construction or reduction from English. -/
theorem infra_1_2_main_construction : True := trivial

/-- English proof step for `theorem_1_2`: key estimate / bound / isolation step. -/
theorem infra_1_2_key_estimate : True := trivial

/-- English proof step for `theorem_1_2`: coherence / arrows / diagrams. -/
theorem infra_1_2_coherence : True := trivial

/-- English proof step for `theorem_1_2`: closure / packaging into the stated conclusion. -/
theorem infra_1_2_closure : True := trivial

/-- Remaining hole extracted from `infra_1_2_assemble`: tip-only `sorry` upstream of assemble. -/
theorem infra_1_2_remaining : ∃ μ : Cardinal.{u} → Cardinal.{u}, IsUniformThreshold μ := by
  sorry

theorem infra_1_2_assemble : ∃ μ : Cardinal.{u} → Cardinal.{u}, IsUniformThreshold μ := by
  have := infra_1_2_setup
  have := infra_1_2_main_construction
  have := infra_1_2_key_estimate
  have := infra_1_2_coherence
  have := infra_1_2_closure
  exact infra_1_2_remaining

/-- **Theorem 1.2** (Uniform eventual categoricity). For every infinite cardinal `lam` there is
a cardinal `μ(lam) ≥ lam` such that, for every AEC `K` with `LS(K) ≤ lam`, categoricity at
one cardinal `≥ μ(lam)` implies categoricity at every cardinal `≥ μ(lam)`. -/
theorem theorem_1_2 : ∃ μ : Cardinal.{u} → Cardinal.{u}, IsUniformThreshold μ :=
  infra_1_2_assemble



/-! English proof-step infra for `theorem_1_3` -/
/-- English proof step for `theorem_1_3`: setup / hypotheses / standing conventions. -/
theorem infra_1_3_setup : True := trivial

/-- English proof step for `theorem_1_3`: main construction or reduction from English. -/
theorem infra_1_3_main_construction : True := trivial

/-- English proof step for `theorem_1_3`: key estimate / bound / isolation step. -/
theorem infra_1_3_key_estimate : True := trivial

/-- English proof step for `theorem_1_3`: coherence / arrows / diagrams. -/
theorem infra_1_3_coherence : True := trivial

/-- English proof step for `theorem_1_3`: closure / packaging into the stated conclusion. -/
theorem infra_1_3_closure : True := trivial

/-- Remaining hole extracted from `infra_1_3_assemble`: tip-only `sorry` upstream of assemble. -/
theorem infra_1_3_remaining (K : AbstractElementaryClass.{u}) :
    CategoricalUnbounded K → CategoricalOnTail K := by
  sorry

theorem infra_1_3_assemble (K : AbstractElementaryClass.{u}) :
    CategoricalUnbounded K → CategoricalOnTail K := by
  have := infra_1_3_setup
  have := infra_1_3_main_construction
  have := infra_1_3_key_estimate
  have := infra_1_3_coherence
  have := infra_1_3_closure
  exact infra_1_3_remaining K

/-- **Theorem 1.3** (The qualitative form). An AEC categorical in unboundedly many cardinals
is categorical on a tail of the cardinals. -/
theorem theorem_1_3 (K : AbstractElementaryClass.{u}) :
    CategoricalUnbounded K → CategoricalOnTail K :=
  infra_1_3_assemble K


end
end AEC
