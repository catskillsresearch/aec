module

public import AEC.Section10.MinimalTypeDefs

/-!
- result: Proposition 10.2 (A minimal type)
- source: aec.tex:3994
- step: There is a nonalgebraic singleton type at this level.
- excerpt: There is a nonalgebraic singleton type at this level. For example, extend an order presentation by a fresh skeleton point. That point is outside the old model: if it were a labeled term on finitely many old indices, adding a second distinct skeleton point with the same order pattern over those indices would make both equal that term, contrary to the distinctness of the skeleton.
- note: realized here by a strong extension of size above λ₀ (K is categorical in unboundedly many
  cardinals) cut to a λ₀-section containing the model and one new element.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Every model of size λ₀ carries a nonalgebraic singleton type. -/
theorem infra_10_2_nonalg (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {lam0 : Cardinal.{u}} (hL : LamClosedLevel K lam0) (A : Model K.τ) (hA : K.Mem A)
    (hAc : Model.card A = lam0) : Nonempty (LamType K lam0 A) := by
  sorry

end
end AEC
