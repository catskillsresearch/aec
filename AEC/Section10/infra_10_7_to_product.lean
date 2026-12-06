module

public import AEC.Section10.ResultsSupport

/-!
# Hole tip `infra_10_7_to_product`

Proposition 10.7, one direction, at a sufficiently closed level: geometric independence over
`P(B)` yields a product of copies of `pᴮ`. The level is part of the conclusion so the converse
is stated at the same cardinal.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_7_to_product (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) :
    ∃ lam : Cardinal.{u}, D.lam0 < lam ∧
      ∀ (B : PointedModel K D) (N : Model K.τ)
        (g : Language.Embedding K.τ B.M.carrier N.carrier),
        K.Mem B.M → K.Mem N → K.Strong g → lam ≤ Model.card B.M →
        ∀ xs : List N.carrier, (∀ x ∈ xs, InPointSet D N (g.comp B.copy) x) →
          (∀ F : List B.M.carrier, FiniteIndependent D B.M B.copy F →
              FiniteIndependent D N (g.comp B.copy) (F.map g ++ xs)) →
            IsProductOverBase D B N g xs := by
  sorry

end
end AEC
