module

public import AEC.Section10.infra_10_7_st_defs
public import AEC.Section10.infra_10_7_st_testing_level

/-!
- result: Proposition 10.7 (Change of base for the geometry), converse
- source: aec.tex:4090
- step: Bounded testing makes their full types equal.
- excerpt: Since $ D^{K}$ (x, Z) \(= D^{K} (x_{j},\) Z), the two candidate types over B agree on every test of the uniform comparison size. Bounded testing makes their full types equal. This proves the converse.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Bounded testing over a base at a closed level (Theorem 6.6 / 4.11 for single models): two
equally long lists over `B` whose joint diagrams with every test `Z ⊆ B` of the uniform
comparison size `g(ℵ₀) + LS(K)` agree have the same type over `B`: an amalgam over `B` sends one
list to the other. -/
theorem infra_10_7_st_testing (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) :
    ∀ (μ : Cardinal.{u}), ClosedLevel K (singleModelData_of_categorical K).E (singleModelData_of_categorical K).D (singleModelData_of_categorical K).g μ →
    ∀ (B : PointedModel K D), Model.card B.M = μ → K.Mem B.M →
    ∀ (N N₀ : Model K.τ) (g : Language.Embedding K.τ B.M.carrier N.carrier)
      (g₀ : Language.Embedding K.τ B.M.carrier N₀.carrier),
      K.Mem N → K.Mem N₀ → K.Strong g → K.Strong g₀ →
      ∀ (n : ℕ) (xs : Fin n → N.carrier) (ys : Fin n → N₀.carrier),
        (∀ (β : Type u), #β ≤ (singleModelData_of_categorical K).g aleph0 + ls K → ∀ Z : β → B.M.carrier,
          JointAgree (singleModelData_of_categorical K).D D.lam0 xs ys (g ∘ Z) (g₀ ∘ Z)) →
        ∃ (N' : Model K.τ) (h : Language.Embedding K.τ N.carrier N'.carrier)
          (h₀ : Language.Embedding K.τ N₀.carrier N'.carrier),
          K.Mem N' ∧ K.Strong h ∧ K.Strong h₀ ∧ (∀ x, h (g x) = h₀ (g₀ x)) ∧
          ∀ i, h (xs i) = h₀ (ys i) := by
  sorry

end
end AEC
