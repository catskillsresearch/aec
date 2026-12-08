module

public import AEC.Section10.MinimalTypeDefs

/-!
- result: Proposition 10.2 (A minimal type)
- source: aec.tex:4004 (Theorem 4.11(3), aec.tex 3992)
- step: This gives more than λ₀ singleton types over A_ϵ, contrary to the type bound.
- excerpt: At the final stage distinct branches have different types over $ A_{ϵ},$ witnessed at their first splitting stage. This gives more than \(λ_{0}\) singleton types over $ A_{ϵ},$ contrary to the type bound.
- note: the branches are `ℕ → λ₀.ord.ToType`; there are λ₀^ℵ₀ > λ₀ of them because λ₀ has countable
  cofinality (a closure point, Convention 5.3), while Theorem 4.11(3) codes the types over a λ₀-model
  by λ₀ codes.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- More than λ₀ pairwise different λ₀-types over a λ₀-model contradict the type bound. -/
theorem infra_10_2_count (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {lam0 : Cardinal.{u}} (hL : LamClosedLevel K lam0) {B : Model K.τ} (hB : K.Mem B)
    (hBc : Model.card B = lam0) (r : (ℕ → TCar lam0) → LamType K lam0 B)
    (hr : ∀ b b', b ≠ b' → ¬ (r b).Same (r b')) : False := by
  sorry

end
end AEC
