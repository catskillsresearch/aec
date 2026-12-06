module

public import AEC.Section11.ResultsSupport

/-!
The tuple d is finite, so Proposition 6.13 at the limit of cofinality ω makes the actual type tp(d/V_ω; U) free from some Vₙ. Hence d and aₙ have product over Vₙ. The base-change rule of Proposition 6.12, together with the freeness of aₙ over Vₙ from X, gives that aₙ and d have product over X. Domination of U over X + d now makes tp(aₙ/U) free from X. This is impossible by Claim 11.11: the free lift of its fresh singleton marginal must be fresh over U, whereas aₙ ∈ P(Uₛ). Therefore every complementary piece of U is finite.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_12_finite_bound (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ} {L : Set (Finset (Fin n))}
    (hL : Admissible n L) :
    ∃ μ0 : Cardinal.{u}, ∀ μ, μ0 ≤ μ → aleph0 ≤ μ → GLCategoricalAt D n L μ →
      ∀ (X Y U : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
        (f : GeometricArrow K X Y) (g : GeometricArrow K X U) (h : GeometricArrow K U Y)
        (extra : ∀ s, s ∈ L → Set (U.vertex s).carrier),
        X.UniformAt μ → Y.UniformAt μ → U.UniformAt μ →
        f.IsPointed PX PY →
        IsPointedSubextension D PX PY f g h extra →
        (∀ s hs, aleph0 ≤ #(↥(extra s hs)) →
          ∃ b : ℕ → (U.vertex s).carrier,
            (∀ i, b i ∈ extra s hs) ∧
            JointlyFreshIndexed g (fun _ : ℕ => s) (fun _ => hs) b) →
        ∀ s hs, #(↥(extra s hs)) < aleph0 := by
  sorry

end
end AEC
