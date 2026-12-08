module

public import AEC.Section10.MinimalTypeDefs

/-!
- result: Proposition 10.2 (A minimal type)
- source: aec.tex:3998–4004
- step: Construct a continuous chain (A_i : i ≤ ϵ) of models of size λ₀ and types p_η over A_i.
- excerpt: Construct a continuous chain $ (A_{i}: i ≤$ ϵ) of models of size \(λ_{0}\) and types $ p_{η}$ over $ A_{i},$ for η ∈ 2, as follows. At a successor step, split every current $ p_{η}$ over a model extending $ A_{i}.$ ... At a limit take the unions of the common bases and, separately on each branch, of its coherent witness models.
- note: a continuous chain of length δ ≤ λ₀ of fans (a λ₀-base with a family of witnessed types over
  it, on the fixed carrier of size λ₀), coherent maps, any successor rule `step` at successor
  stages, unions at limit stages.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Transfinite construction of a continuous coherent chain of fans of length `δ ≤ λ₀`. -/
theorem infra_10_2_chain (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {lam0 : Cardinal.{u}} (hL : LamClosedLevel K lam0) {Λ : Type u}
    (δ : Ordinal.{u}) (hδ : δ ≤ lam0.ord) (F0 : TFan K lam0 Λ) (h0 : F0.Valid)
    (Good : Ordinal.{u} → TFan K lam0 Λ → TFan K lam0 Λ → (TCar lam0 → TCar lam0) →
      (Λ → TCar lam0 → TCar lam0) → Prop)
    (step : ∀ j, j < δ → ∀ F : TFan K lam0 Λ, F.Valid →
      ∃ (F' : TFan K lam0 Λ) (e : TCar lam0 → TCar lam0) (m : Λ → TCar lam0 → TCar lam0),
        F'.Valid ∧ F.Map F' e m ∧ Good j F F' e m) :
    ∃ (F : Ordinal.{u} → TFan K lam0 Λ) (e : Ordinal.{u} → Ordinal.{u} → TCar lam0 → TCar lam0)
      (m : Ordinal.{u} → Ordinal.{u} → Λ → TCar lam0 → TCar lam0),
      F 0 = F0 ∧ (∀ j, j ≤ δ → (F j).Valid) ∧
      (∀ j k, j < k → k ≤ δ → (F j).Map (F k) (e j k) (m j k)) ∧
      (∀ j k l, j < k → k < l → l ≤ δ →
        (∀ x, e k l (e j k x) = e j l x) ∧ ∀ η x, m k l η (m j k η x) = m j l η x) ∧
      ∀ j, j < δ → Good j (F j) (F (j + 1)) (e j (j + 1)) (m j (j + 1)) := by
  sorry

end
end AEC
