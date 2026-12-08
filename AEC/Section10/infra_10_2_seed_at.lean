module

public import AEC.Section10.infra_10_6_pB_seed_lift

/-!
- result: Proposition 10.2 (A minimal type)
- source: aec.tex:4002 (with Lemma 10.1, aec.tex 3986, and Theorem 6.10's mixed free extension)
- step: Freely extend each of the two split types to that base. Their restrictions to the splitting model are different, so they remain different, and Lemma 10.1 keeps them nonalgebraic.
- note: `infra_10_6_pB_seed_lift` stated for any sufficiently closed single-model level λ₀ in place of the
  level of a `MinimalData` (its proof uses only `D.lam0` and `D.LamClosed`). The mixed free extension
  of a nonalgebraic singleton `tp(a/A)` over a λ₀-model `A` strong in `Bm` at a larger sufficiently
  closed level µ, realized outside `Bm`, with the joint diagrams of `a` over `A` below λ₀.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_2_seed_at (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (lam0 : Cardinal.{u}) (hD0 : LamClosedLevel K lam0)
    (μ : Cardinal.{u}) (hμ : LamClosedLevel K μ) (hlμ : lam0 < μ)
    (Bm : Model K.τ) (hBm : K.Mem Bm) (hBc : Model.card Bm = μ)
    (A : Model K.τ) (sA : Language.Embedding K.τ A.carrier Bm.carrier) (hA : K.Mem A)
    (hsA : K.Strong sA) (hAc : Model.card A = lam0)
    (N₀ : Model K.τ) (gN : Language.Embedding K.τ A.carrier N₀.carrier) (a : N₀.carrier)
    (hN₀ : K.Mem N₀) (hgN : K.Strong gN) (hN₀c : Model.card N₀ = lam0)
    (ha : ∀ y, gN y ≠ a) :
    ∃ (H : Model K.τ) (g : Language.Embedding K.τ Bm.carrier H.carrier) (b : H.carrier),
      K.Mem H ∧ K.Strong g ∧ Model.card H = μ ∧ (∀ y, g y ≠ b) ∧
      ∀ (β : Type u), #β < lam0 → ∀ Z : β → A.carrier,
        JointAgree (singleModelData_of_categorical K).D lam0
          (fun _ : Fin 1 => b) (fun _ : Fin 1 => a) (g ∘ sA ∘ Z) (gN ∘ Z) := by
  sorry

end
end AEC
