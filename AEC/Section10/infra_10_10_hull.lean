module

public import AEC.Section10.ResultsSupport

/-!
# Hole tip `infra_10_10_hull`

Intermediate hull of a small point set for Corollary 10.10.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Intermediate hull. If `|P(M)| < ‖M‖` and `‖M‖ > λ`, some strong pointed submodel `N ≤ M`
satisfies `λ ≤ ‖N‖ < ‖M‖` and already contains every point of `M`. -/
theorem infra_10_10_hull {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    {lam : Cardinal.{u}} (hlam : D.lam0 < lam) (M : PointedModel K D)
    (hM : lam < Model.card M.M)
    (hSmall : #{x | InPointSet D M.M M.copy x} < Model.card M.M) :
    ∃ (N : PointedModel K D) (f : Language.Embedding K.τ N.M.carrier M.M.carrier),
      K.Strong f ∧ f.comp N.copy = M.copy ∧ lam ≤ Model.card N.M ∧
        Model.card N.M < Model.card M.M ∧
          ∀ y, InPointSet D M.M M.copy y → ∃ x, f x = y := by
  sorry

end
end AEC
