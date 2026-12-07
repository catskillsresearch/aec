module

public import AEC.Section11.ResultsSupport

/-!
- result: Claim 11.12 (Bounded rank cost and chosen coordinates)
- source: AEC/Section11/text.md:208
- step: For finite d, take an all-dominated object over X + d and embed it into Y by Proposition 7.5.
- excerpt: Proof. For finite d, take an all-dominated object over X + d and embed it into Y by Proposition 7.5. Call its image U. Suppose one complementary piece of U is infinite. Choose a sequence $ (a_{i}: i < $ ω) from that piece. It is jointly fresh and hence product-independent over X.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_12_finite_hull (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ} {L : Set (Finset (Fin n))}
    (hL : Admissible n L) :
    ∃ μ0 : Cardinal.{u}, ∀ μ, μ0 ≤ μ → aleph0 ≤ μ → GLCategoricalAt D n L μ →
      ∀ (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
        X.UniformAt μ → Y.UniformAt μ →
        ∀ f : GeometricArrow K X Y, f.IsPointed PX PY →
          ∀ {ι : Type u} (d : ι → Σ t : Finset (Fin n), (Y.vertex t).carrier),
            #ι < aleph0 →
            ∃ (U : GeometricSystem K n L) (g : GeometricArrow K X U)
              (h : GeometricArrow K U Y)
              (extra : ∀ s, s ∈ L → Set (U.vertex s).carrier),
              U.UniformAt μ ∧ IsPointedSubextension D PX PY f g h extra ∧
              CoordinatesInImage h d := by
  sorry

end
end AEC
