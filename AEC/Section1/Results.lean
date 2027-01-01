module

public import AEC.Section1.EventualCategoricityThreshold
public import AEC.Section1.EventuallyCategorical
public import AEC.Section1.CategoricalInUnboundedlyMany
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

/-- **Theorem 1.3** (Qualitative eventual categoricity). An abstract elementary class `K`
that is categorical in unboundedly many cardinals is eventually categorical. -/
theorem eventually_categorical_of_unbounded (K : AbstractElementaryClass.{u}) :
    CategoricalInUnboundedlyMany K → EventuallyCategorical K :=
  theorem_14_5 K

/-- **Theorem 1.2** (Uniform eventual categoricity). For every infinite cardinal `lam` there is
a cardinal `μ(lam) ≥ lam` such that, for every AEC `K` with `LS(K) ≤ lam`, categoricity at
one cardinal `≥ μ(lam)` implies categoricity at every cardinal `≥ μ(lam)`. -/
theorem shelah_eventual_categoricity_uniform : ∃ μ : Cardinal.{u} → Cardinal.{u}, IsEventualCategoricityThreshold μ :=
  proposition_2_3.mpr eventually_categorical_of_unbounded

end
end AEC
