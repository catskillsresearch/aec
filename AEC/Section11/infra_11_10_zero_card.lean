module

public import AEC.Section11.Claim1110
public import AEC.Section10.Results

/-!
- result: Claim 11.10 (Uniqueness of finite fresh types), zero axes
- source: aec.tex:4316, 4146
- step: on zero axes a pointed system uniform at a level above the threshold of Corollary 10.10
  has its vertex of size the level.
- excerpt: aec.tex 4316 "All model sizes exceed the threshold of Corollary 10.10. ... At an
  eligible uniform level µ, all vertices have size µ."; 4146 "for every pointed model M with
  ‖M‖ > λ, |P(M)| = rk(P(M)) = ‖M‖".
- reading: the single piece is a basis of the point set of the root (Definition 11.1, zero axes),
  of size `µ`, so the rank clause of Corollary 10.10 gives `‖X_∅‖ = µ`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_10_zero_card (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) :
    ∃ lam : Cardinal.{u}, D.lam0 < lam ∧
      ∀ {n : ℕ} {L : Set (Finset (Fin n))} (μ : Cardinal.{u}), lam < μ →
        ∀ (Y : GeometricSystem K n L) (PY : Y.IsPointed D), Y.UniformAt μ → n = 0 →
          ∀ t, Model.card (Y.vertex t) = μ := by
  sorry

end
end AEC
