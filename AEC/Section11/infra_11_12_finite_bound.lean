module

public import AEC.Section11.ResultsSupport

/-!
- result: Claim 11.12 (Bounded rank cost and chosen coordinates)
- source: AEC/Section11/text.md:214
- step: The tuple d is finite, so Proposition 6.13 at the limit of cofinality ω makes the actual type $ tp(d/V_{ω}; $ U) free from some $ V_{n}. $
- excerpt: The tuple d is finite, so Proposition 6.13 at the limit of cofinality ω makes the actual type $ tp(d/V_{ω}; $ U) free from some $ V_{n}. $ Hence d and $ a_{n} $ have product over $ V_{n}. $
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
