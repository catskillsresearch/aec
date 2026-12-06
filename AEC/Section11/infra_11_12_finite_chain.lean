module

public import AEC.Section11.ResultsSupport

/-!
Suppose one complementary piece of U is infinite. Choose a sequence (aᵢ : i < ω) from that piece. It is jointly fresh and hence product-independent over X. The witnessing-chain assertion of Theorem 7.13 retains this configuration in a chain X = V₀ → V₁ → ⋯ → V_ω, where aᵢ is free over Vᵢ from X and belongs to Vᵢ₊₁. We may construct this chain inside the actual U.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_12_finite_chain (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ} {L : Set (Finset (Fin n))}
    (hL : Admissible n L) :
    ∃ μ0 : Cardinal.{u}, ∀ μ, μ0 ≤ μ → aleph0 ≤ μ → GLCategoricalAt D n L μ →
      ∀ (X Y U : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
        (f : GeometricArrow K X Y) (g : GeometricArrow K X U) (h : GeometricArrow K U Y)
        (extra : ∀ s, s ∈ L → Set (U.vertex s).carrier),
        X.UniformAt μ → Y.UniformAt μ → U.UniformAt μ →
        f.IsPointed PX PY →
        IsPointedSubextension D PX PY f g h extra →
        ∀ s hs, aleph0 ≤ #(↥(extra s hs)) →
          ∃ b : ℕ → (U.vertex s).carrier,
            (∀ i, b i ∈ extra s hs) ∧
            JointlyFreshIndexed g (fun _ : ℕ => s) (fun _ => hs) b := by
  sorry

end
end AEC
