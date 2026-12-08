module

public import AEC.Section10.infra_10_7_st_uniq_support

/-!
- result: Proposition 10.6 (Pointed working levels)
- source: aec.tex:4070 (with Lemma 10.1, aec.tex 3986, and Theorem 6.10's mixed free extension)
- step: Existence of p^B is mixed free extension of p₀, and Lemma 10.1 gives nonalgebraicity.
- note: the mixed free extension of a nonalgebraic singleton type `tp(a/A)` over a λ₀-model `A`
  strong in a model `Bm` at a sufficiently closed level µ > λ₀ (Theorem 6.10, mixed levels, in the
  single-model scheme: "Throughout this Section, a level is eligible for the single-model working
  scheme", aec.tex 3984). Its realization `b` lies in an extension of `Bm` at level µ (aec.tex 2802
  "A type over an object at a smaller eligible level is computed in a section of that level"),
  outside `Bm` (Lemma 10.1, mixed case: "The mixed-level construction uses the same rule with the
  bounds taken below the input level"), and its joint diagrams with parameters from `A` of size
  below λ₀ are those of `a` (the restriction of the free lift to `A` is the type it lifts).
- excerpt: Existence of $ p^{B}$ is mixed free extension of $ p_{0},$ and Lemma 10.1 gives nonalgebraicity.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_6_pB_seed_lift (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD0 : D.LamClosed)
    (μ : Cardinal.{u}) (hμ : LamClosedLevel K μ) (hlμ : D.lam0 < μ)
    (Bm : Model K.τ) (hBm : K.Mem Bm) (hBc : Model.card Bm = μ)
    (A : Model K.τ) (sA : Language.Embedding K.τ A.carrier Bm.carrier) (hA : K.Mem A)
    (hsA : K.Strong sA) (hAc : Model.card A = D.lam0)
    (N₀ : Model K.τ) (gN : Language.Embedding K.τ A.carrier N₀.carrier) (a : N₀.carrier)
    (hN₀ : K.Mem N₀) (hgN : K.Strong gN) (hN₀c : Model.card N₀ = D.lam0)
    (ha : ∀ y, gN y ≠ a) :
    ∃ (H : Model K.τ) (g : Language.Embedding K.τ Bm.carrier H.carrier) (b : H.carrier),
      K.Mem H ∧ K.Strong g ∧ Model.card H = μ ∧ (∀ y, g y ≠ b) ∧
      ∀ (β : Type u), #β < D.lam0 → ∀ Z : β → A.carrier,
        JointAgree (singleModelData_of_categorical K).D D.lam0
          (fun _ : Fin 1 => b) (fun _ : Fin 1 => a) (g ∘ sA ∘ Z) (gN ∘ Z) := by
  sorry

end
end AEC
