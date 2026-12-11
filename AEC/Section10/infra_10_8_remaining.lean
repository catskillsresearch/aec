module

public import AEC.Section10.ResultsSupport
public import AEC.Section10.infra_10_8_bounds
public import AEC.Section10.infra_10_8_prescription

/-!
# Lemma 10.8

The length bound is chosen first. The prescription, its freeness, and its recurrence are then
packaged at every sufficiently closed pointed model.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Remaining hole extracted from `infra_10_8_assemble`. -/
theorem infra_10_8_remaining (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (SD : StableDiagram K) :
    ∃ β : Cardinal.{u}, aleph0 ≤ β ∧ D.lam0 ≤ β ∧ ∃ lam : Cardinal.{u}, ∃ hlam : SD.t β ≤ lam, ∃ T : Set Cardinal.{u},
      (∀ κ : Cardinal.{u}, ∃ μ, κ ≤ μ ∧ μ ∈ T) ∧ CountablySupClosed T ∧ (∀ μ ∈ T, lam ≤ μ) ∧
      ∀ (A : PointedModel K D) (A' : Model K.τ)
        (gA : Language.Embedding K.τ A.M.carrier A'.carrier) (a : A'.carrier)
        (hA : K.Mem A.M) (hAcard : lam ≤ Model.card A.M) (hAT : Model.card A.M ∈ T),
        K.Mem A' → K.Strong gA → (∀ x, gA x ≠ a) →
        ∃ (ι : Type u) (c : ι → A.M.carrier) (hι : #(ι ⊕ D.M0.carrier) ≤ β)
          (R : (B : PointedModel K D) → (N : Model K.τ) →
            Language.Embedding K.τ B.M.carrier N.carrier → N.carrier → Prop),
          R A A' gA a ∧
          (∀ (B : PointedModel K D) (cB : ι → B.M.carrier) (hB : K.Mem B.M)
              (hBcard : lam ≤ Model.card B.M) (hBT : Model.card B.M ∈ T),
              SD.same hι hA hB (hlam.trans hAcard) (hlam.trans hBcard)
                (Sum.elim c A.copy) (Sum.elim cB B.copy) →
              (∃ (N : Model K.τ) (g : Language.Embedding K.τ B.M.carrier N.carrier) (b : N.carrier),
                K.Mem N ∧ Model.card N = Model.card B.M ∧ K.Strong g ∧ (∀ x, g x ≠ b) ∧ R B N g b) ∧
              ∀ (N1 N2 : Model K.τ) (g1 : Language.Embedding K.τ B.M.carrier N1.carrier)
                (g2 : Language.Embedding K.τ B.M.carrier N2.carrier) (b1 : N1.carrier)
                (b2 : N2.carrier),
                K.Mem N1 → K.Mem N2 → Model.card N1 = Model.card B.M → Model.card N2 = Model.card B.M →
                K.Strong g1 → K.Strong g2 →
                (∀ x, g1 x ≠ b1) → (∀ x, g2 x ≠ b2) → R B N1 g1 b1 → R B N2 g2 b2 →
                ∃ (N : Model K.τ) (h1 : Language.Embedding K.τ N1.carrier N.carrier)
                  (h2 : Language.Embedding K.τ N2.carrier N.carrier),
                  K.Mem N ∧ h1 b1 = h2 b2 ∧ ∀ x, h1 (g1 x) = h2 (g2 x)) ∧
          (∀ (B B' : PointedModel K D) (cB : ι → B.M.carrier) (cB' : ι → B'.M.carrier)
            (h : Language.Embedding K.τ B.M.carrier B'.M.carrier),
            Model.card B.M ∈ T → Model.card B'.M ∈ T →
            K.Strong h → h.comp B.copy = B'.copy → (∀ i, h (cB i) = cB' i) →
            ∀ (N : Model K.τ) (g : Language.Embedding K.τ B'.M.carrier N.carrier) (b : N.carrier),
              R B' N g b → R B N (g.comp h) b) ∧
          ∀ (κ : Cardinal.{u}), ∃ (B : PointedModel K D) (cB : ι → B.M.carrier)
            (hB : K.Mem B.M) (hBcard : lam ≤ Model.card B.M),
            Model.card B.M ∈ T ∧ κ ≤ Model.card B.M ∧
            SD.same hι hA hB (hlam.trans hAcard) (hlam.trans hBcard)
              (Sum.elim c A.copy) (Sum.elim cB B.copy) := by
  obtain ⟨β, hβ, hβ0, lam, hlam⟩ := infra_10_8_bounds K D hD SD
  exact ⟨β, hβ, hβ0, lam, hlam, infra_10_8_prescription K D hD hD0 SD hβ hβ0 hlam⟩

end
end AEC
