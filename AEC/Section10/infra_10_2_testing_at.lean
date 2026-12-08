module

public import AEC.Section10.infra_10_7_st_defs
public import AEC.Section4.BoundedDiagramLift
public import AEC.Section4.ClosedLevelTypes

/-!
- result: Proposition 10.2 (A minimal type)
- source: aec.tex:3992 ("the singleton type bound of Theorem 4.11(3)"; Theorem 4.11(2) bounded testing)
- step: Choose λ₀ with the single-model working package, the stationary calculus, the all-dominated hull construction, and the singleton type bound of Theorem 4.11(3).
- note: `infra_10_7_st_testing_level` stated for any sufficiently closed single-model level λ₀ (its proof
  uses only `D.lam0` and `D.LamClosed`): agreement of joint diagrams below λ₀ with every test of the
  uniform comparison size gives an amalgam at a closed level µ identifying the lists.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_2_testing_at (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (lam0 : Cardinal.{u}) (hD0 : LamClosedLevel K lam0) :
    ∀ (μ : Cardinal.{u}), ClosedLevel K (singleModelData_of_categorical K).E (singleModelData_of_categorical K).D (singleModelData_of_categorical K).g μ →
    ∀ (B N N₀ : Model K.τ), Model.card B = μ → Model.card N = μ → Model.card N₀ = μ →
    K.Mem B → ∀ (g : Language.Embedding K.τ B.carrier N.carrier)
      (g₀ : Language.Embedding K.τ B.carrier N₀.carrier),
      K.Mem N → K.Mem N₀ → K.Strong g → K.Strong g₀ →
      ∀ (n : ℕ) (xs : Fin n → N.carrier) (ys : Fin n → N₀.carrier),
        (∀ (β : Type u), #β ≤ (singleModelData_of_categorical K).g aleph0 + ls K → ∀ Z : β → B.carrier,
          JointAgree (singleModelData_of_categorical K).D lam0 xs ys (g ∘ Z) (g₀ ∘ Z)) →
        ∃ (N' : Model K.τ) (h : Language.Embedding K.τ N.carrier N'.carrier)
          (h₀ : Language.Embedding K.τ N₀.carrier N'.carrier),
          K.Mem N' ∧ K.Strong h ∧ K.Strong h₀ ∧ Model.card N' = μ ∧ (∀ x, h (g x) = h₀ (g₀ x)) ∧
          ∀ i, h (xs i) = h₀ (ys i) := by
  sorry

end
end AEC
