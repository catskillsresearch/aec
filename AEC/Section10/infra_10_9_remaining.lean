module

public import AEC.Section10.ResultsSupport
public import AEC.Section10.infra_10_9_bad_pair
public import AEC.Section10.infra_10_9_iso_preserves_points

/-!
# Theorem 10.9

A bad pair produces two pointed models of equal size whose point-set cardinals disagree, while
any isomorphism over `M₀` preserves that cardinal.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Remaining hole extracted from `infra_10_9_assemble`. -/
theorem infra_10_9_remaining (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) :
    ∃ lam : Cardinal.{u}, D.lam0 < lam ∧ ls K ≤ lam ∧
      ∀ (A B : PointedModel K D) (f : Language.Embedding K.τ A.M.carrier B.M.carrier),
        K.Strong f → f.comp A.copy = B.copy →
        Model.card A.M = lam → Model.card B.M = lam →
        (∀ y, InPointSet D B.M B.copy y ↔ ∃ x, InPointSet D A.M A.copy x ∧ f x = y) →
        Function.Surjective f := by
  obtain ⟨lam, hlam, hls, hbad⟩ := infra_10_9_bad_pair K D hD hD0
  refine ⟨lam, hlam, hls, fun A B f hf hcopy hA hB hP => ?_⟩
  by_contra hsurj
  obtain ⟨N, M, e, hS, hcopy', hle, hgt⟩ := hbad A B f hf hcopy hA hB hP hsurj
  have heq := infra_10_9_iso_preserves_points K D N M e hS hcopy'
  exact (not_lt_of_ge (heq ▸ hle)) hgt

end
end AEC
