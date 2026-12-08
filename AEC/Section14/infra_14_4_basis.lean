module

public import AEC.Section14.ResultsSupport
public import AEC.Section10.PointMatroid

/-!
# Hole tip `infra_14_4_basis`

Theorem 10.5 (aec.tex 4026): "In particular bases exist". A pointed model of size at least `λ₀`
has a basis of its point geometry: a set of points all of whose finite subsets are independent
and whose closure is `P(M)`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_4_basis (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (M : PointedModel K D) (hcard : D.lam0 ≤ Model.card M.M) :
    ∃ Q : Set M.M.carrier,
      (∀ F : Set M.M.carrier, F.Finite → F ⊆ Q → pointIndep D M.M M.copy F) ∧
      {x | InPointSet D M.M M.copy x} = PointClosureOf (pointIndep D M.M M.copy) Q := by
  sorry

end
end AEC
