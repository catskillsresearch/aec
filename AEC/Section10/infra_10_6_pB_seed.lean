module

public import AEC.Section10.infra_10_6_pB_seed_lift
public import AEC.Section10.infra_10_7_st_testing_level

/-!
- result: Proposition 10.6 (Pointed working levels)
- source: aec.tex:4070
- step: Existence of p^B is mixed free extension of p₀, and Lemma 10.1 gives nonalgebraicity.
- note: over a model `Bm` at a sufficiently closed level µ > λ₀ with a strong copy of `M₀`, a
  realization of `p₀` outside `Bm` in an extension at level µ. Restrict to a λ₀-section `A ⊆ Bm`
  containing the copy, take the nonalgebraic extension of `p₀` over `A` (Proposition 10.2), lift it
  freely to `Bm` (`infra_10_6_pB_seed_lift`); its restriction to `A` agrees with the original on
  every test below λ₀, so the bounded testing theorem at the closed level λ₀ (Theorem 4.11(2))
  identifies the two over `A` and the lift realizes `p₀` (Definition 10.3: "a ∈ P(M) means that in
  a strong section N ≤_K M of size λ₀ containing M₀ ∪ {a}, the type tp(a/M₀) is p₀").
- excerpt: Existence of $ p^{B}$ is mixed free extension of $ p_{0},$ and Lemma 10.1 gives nonalgebraicity.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_6_pB_seed (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed)
    (μ : Cardinal.{u}) (hμ : LamClosedLevel K μ) (hlμ : D.lam0 < μ)
    (Bm : Model K.τ) (c : Language.Embedding K.τ D.M0.carrier Bm.carrier) (hBm : K.Mem Bm)
    (hc : K.Strong c) (hBc : Model.card Bm = μ) :
    ∃ (H : Model K.τ) (g : Language.Embedding K.τ Bm.carrier H.carrier) (b : H.carrier),
      K.Mem H ∧ K.Strong g ∧ Model.card H = μ ∧ (∀ y, g y ≠ b) ∧ D.realizes H (g.comp c) b := by
  sorry

end
end AEC
