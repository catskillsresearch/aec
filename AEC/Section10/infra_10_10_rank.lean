module

public import AEC.Section10.infra_10_5_card
public import AEC.Section10.ProductAxioms
public import AEC.Section10.GeomClosure

/-!
- result: Corollary 10.10 (No-growth and rank on the entire tail), rank clause
- source: aec.tex:4146, 4164-4168
- step: If H is a basis of P (M), the closure bound gives κ = |P (M)| = |cl_M (H)| ≤ |H| + λ₀. Since κ > λ ≥ λ₀, it follows that |H| = κ.
- excerpt: Moreover, for every pointed model M with ‖M‖ > λ, |P (M)| = rk(P (M)) = ‖M‖. ... Hence |P (M)| = κ. If H is a basis of P (M), the closure bound gives κ = |P (M)| = |cl_M(H)| ≤ |H| + λ₀. Since κ > λ ≥ λ₀, it follows that |H| = κ.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Corollary 10.10**, rank clause: above the threshold, every basis of `P(M)` (an independent
set whose closure is `P(M)`) has size `‖M‖`, given `|P(M)| = ‖M‖` there. -/
theorem infra_10_10_rank (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    {lam : Cardinal.{u}} (hlam : D.lam0 < lam)
    (hP : ∀ M : PointedModel K D, lam < Model.card M.M →
      #{x | InPointSet D M.M M.copy x} = Model.card M.M) :
    ∀ M : PointedModel K D, K.Mem M.M → lam < Model.card M.M → ∀ Q : Set M.M.carrier,
      (∀ F : Set M.M.carrier, F.Finite → F ⊆ Q → pointIndep D M.M M.copy F) →
      {x | InPointSet D M.M M.copy x} = PointClosureOf (pointIndep D M.M M.copy) Q →
      #Q = Model.card M.M := by
  sorry

end
end AEC
