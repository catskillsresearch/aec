module

public import AEC.Section10.ResultsSupport

/-!
A later entry of a list of length at least two lies outside a strong extension of a model that
already contains the pointed base and the earlier entries.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_7_free_later_long (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) :
    ∃ lam : Cardinal.{u}, D.lam0 < lam ∧
      ∀ (B : PointedModel K D) (N : Model K.τ)
        (g : Language.Embedding K.τ B.M.carrier N.carrier),
        K.Mem B.M → K.Mem N → K.Strong g → lam ≤ Model.card B.M →
        ∀ xs : List N.carrier, 2 ≤ xs.length → (∀ x ∈ xs, InPointSet D N (g.comp B.copy) x) →
          (∀ F : List B.M.carrier, FiniteIndependent D B.M B.copy F →
              FiniteIndependent D N (g.comp B.copy) (F.map g ++ xs)) →
            ∀ i : Fin xs.length, i.val ≠ 0 →
              ∃ (N' : Model K.τ) (h : Language.Embedding K.τ N.carrier N'.carrier)
                (M' : Model K.τ) (k : Language.Embedding K.τ M'.carrier N'.carrier)
                (b : Language.Embedding K.τ B.M.carrier M'.carrier),
                K.Mem N' ∧ K.Mem M' ∧ K.Strong h ∧ K.Strong k ∧ K.Strong b ∧
                (∀ x, k (b x) = h (g x)) ∧
                (∀ j : Fin xs.length, j < i → ∃ y, k y = h (xs.get j)) ∧
                ∀ y, k y ≠ h (xs.get i) := by
  sorry

end
end AEC
