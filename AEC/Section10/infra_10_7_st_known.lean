module

public import AEC.Section10.infra_10_7_st_defs

/-!
- result: Proposition 10.7 (Change of base for the geometry), converse
- source: aec.tex:4088
- step: A known product of the p^B has this same joint diagram with Z: products of free lifts are free lifts of products, and one may restrict the resulting type to M₀ together with Z.
- excerpt: A known product of the $ p^{B}$ has this same joint diagram with Z: products of free lifts are free lifts of products, and one may restrict the resulting type to $ M_{0}$ together with Z.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- A known product of the `p^B` (successive free realizations over models containing `B` and the
preceding entries) has product with any test `Z ⊆ B` of size at most `λ₀` over `M₀`: restrict to
a λ₀-section of `B` containing `M₀` and `Z`. -/
theorem infra_10_7_st_known (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    (B : PointedModel K D) (hB : K.Mem B.M) (N₀ : Model K.τ)
    (g₀ : Language.Embedding K.τ B.M.carrier N₀.carrier) (ys : List N₀.carrier)
    (hN₀ : K.Mem N₀) (hg₀ : K.Strong g₀)
    (hreal : ∀ y ∈ ys, D.realizes N₀ (g₀.comp B.copy) y)
    (hwit : ∀ i : Fin ys.length,
      ∃ (M' : Model K.τ) (k : Language.Embedding K.τ M'.carrier N₀.carrier)
        (b : Language.Embedding K.τ B.M.carrier M'.carrier),
        K.Mem M' ∧ K.Strong k ∧ K.Strong b ∧ (∀ x, k (b x) = g₀ x) ∧
        (∀ j : Fin ys.length, j < i → ∃ y, k y = ys.get j) ∧
        ∀ y, k y ≠ ys.get i)
    (β : Type u) (Z : β → B.M.carrier) (hZ : #β ≤ D.lam0) :
    HasProductWithOverM0 D B g₀ ys Z := by
  sorry

end
end AEC
