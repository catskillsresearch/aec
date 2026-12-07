module

public import AEC.Section10.ResultsSupport

/-!
A product of length at least two over a pointed base is geometrically independent over `P(B)`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_7_from_long (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {lam : Cardinal.{u}} (hlam : D.lam0 < lam)
    (hls0 : ls K ≤ D.lam0)
    (hfwd : ∀ (B : PointedModel K D) (N : Model K.τ)
        (g : Language.Embedding K.τ B.M.carrier N.carrier),
        K.Mem B.M → K.Mem N → K.Strong g → lam ≤ Model.card B.M →
        ∀ xs : List N.carrier, (∀ x ∈ xs, InPointSet D N (g.comp B.copy) x) →
          (∀ F : List B.M.carrier, FiniteIndependent D B.M B.copy F →
              FiniteIndependent D N (g.comp B.copy) (F.map g ++ xs)) →
            IsProductOverBase D B N g xs) :
    ∀ (B : PointedModel K D) (N : Model K.τ)
      (g : Language.Embedding K.τ B.M.carrier N.carrier),
      K.Mem B.M → K.Mem N → K.Strong g → lam ≤ Model.card B.M →
      ∀ xs : List N.carrier, xs ≠ [] → xs.length ≠ 1 →
        (∀ x ∈ xs, InPointSet D N (g.comp B.copy) x) →
        IsProductOverBase D B N g xs →
          ∀ F : List B.M.carrier, FiniteIndependent D B.M B.copy F →
            FiniteIndependent D N (g.comp B.copy) (F.map g ++ xs) := by
  sorry

end
end AEC
