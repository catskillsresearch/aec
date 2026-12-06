module

public import AEC.Section1.ResultsSupport
public import AEC.Section1.infra_1_2_remaining
public import AEC.Section1.infra_1_3_remaining

/-!
# Parent module (assemble + paper goals)

Hole tips are in separate `infra_*.lean` modules. Shared defs/setup live in
`ResultsSupport.lean`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open Cardinal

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
