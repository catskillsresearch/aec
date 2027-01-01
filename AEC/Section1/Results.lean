module

public import AEC.Section1.UniformThreshold
public import AEC.Section1.CategoricalTail
public import AEC.Section1.UnboundedCategoricity
public import AEC.Section2.Results
public import AEC.Section14.Results

/-!
# Section 1 main results (Theorems 1.2 and 1.3)
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open Cardinal

/-- **Theorem 1.3** (The qualitative form). An AEC categorical in unboundedly many cardinals
is categorical on a tail of the cardinals. -/
theorem theorem_1_3 (K : AbstractElementaryClass.{u}) :
    CategoricalUnbounded K → CategoricalOnTail K :=
  theorem_14_5 K

/-- **Theorem 1.2** (Uniform eventual categoricity). For every infinite cardinal `lam` there is
a cardinal `μ(lam) ≥ lam` such that, for every AEC `K` with `LS(K) ≤ lam`, categoricity at
one cardinal `≥ μ(lam)` implies categoricity at every cardinal `≥ μ(lam)`. -/
theorem theorem_1_2 : ∃ μ : Cardinal.{u} → Cardinal.{u}, IsUniformThreshold μ :=
  proposition_2_3.mpr theorem_1_3

end
end AEC
