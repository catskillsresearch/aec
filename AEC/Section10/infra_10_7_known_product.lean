module

public import AEC.Section10.ResultsSupport

/-!
- result: Proposition 10.7 (Change of base for the geometry)
- source: aec.tex:4078 (proof of Proposition 10.7)
- step: A product can be witnessed by successive free realizations in models containing all preceding entries.
- excerpt: Proof. A product can be witnessed by successive free realizations in models containing all preceding entries. Each realization is outside that model by Lemma 10.1. ... A known product of the $ p^{B} $ has this same joint diagram with Z: products of free lifts are free lifts of products, and one may restrict the resulting type to $ M_{0} $ together with Z.

A known product of `n` copies of `p^B` over a large pointed `B`: successive free realizations
`ys_0, …, ys_{n-1}` in one extension `N₀`, each realizing `p₀` and outside a strong submodel of
`N₀` containing `B` and the preceding entries (Proposition 10.6: `p^B` exists, as the mixed free
extension of `p₀`; Lemma 10.1 keeps it nonalgebraic).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_7_known_product (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (W : WorkingScheme K oneVertexShape.{u}) (hW : IsWorkingPackage W)
    (hlev : ∀ μ ∈ W.eligible, D.lam0 < μ)
    (hne : ∀ μ (hμ : μ ∈ W.eligible), Nonempty (W.Object μ hμ))
    (C : PointedCopies D W) :
    ∃ lam : Cardinal.{u}, D.lam0 < lam ∧
      ∀ (B : PointedModel K D), C.IsLargeObject lam B → K.Mem B.M → ∀ n : ℕ,
        ∃ (N₀ : Model K.τ) (g₀ : Language.Embedding K.τ B.M.carrier N₀.carrier)
          (ys : List N₀.carrier),
          K.Mem N₀ ∧ K.Strong g₀ ∧ ys.length = n ∧
          (∀ y ∈ ys, D.realizes N₀ (g₀.comp B.copy) y) ∧
          ∀ i : Fin ys.length,
            ∃ (M' : Model K.τ) (k : Language.Embedding K.τ M'.carrier N₀.carrier)
              (b : Language.Embedding K.τ B.M.carrier M'.carrier),
              K.Mem M' ∧ K.Strong k ∧ K.Strong b ∧ (∀ x, k (b x) = g₀ x) ∧
              (∀ j : Fin ys.length, j < i → ∃ y, k y = ys.get j) ∧
              ∀ y, k y ≠ ys.get i := by
  sorry

end
end AEC
