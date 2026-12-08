module

public import AEC.Section10.MinimalTypeDefs

/-!
- result: Proposition 10.2 (A minimal type)
- source: aec.tex:4004 (Theorem 4.11(3), aec.tex 3992)
- step: This gives more than λ₀ singleton types over A_ϵ, contrary to the type bound.
- excerpt: At the final stage distinct branches have different types over $ A_{ϵ},$ witnessed at their first splitting stage. This gives more than \(λ_{0}\) singleton types over $ A_{ϵ},$ contrary to the type bound.
- note: the branches are `ℕ → λ₀.ord.ToType`; there are λ₀^ℵ₀ > λ₀ of them because λ₀ has countable
  cofinality (a closure point, Convention 5.3), while Theorem 4.11(3) codes the types over a λ₀-model
  by λ₀ codes.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- More than λ₀ pairwise different λ₀-types over a λ₀-model contradict the type bound. -/
theorem infra_10_2_count (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {lam0 : Cardinal.{u}} (hL : LamClosedLevel K lam0) {B : Model K.τ} (hB : K.Mem B)
    (hBc : Model.card B = lam0) (r : (ℕ → TCar lam0) → LamType K lam0 B)
    (hr : ∀ b b', b ≠ b' → ¬ (r b).Same (r b')) : False := by
  classical
  have hCL := hL.closedLevel
  have hinf : aleph0 ≤ lam0 := hL.1.le
  obtain ⟨code, hcode⟩ := hCL.singleton_types B hB hBc
  let f : (ℕ → TCar lam0) → TCar lam0 := fun b => code (r b).N (r b).g (r b).c
  have hf : Function.Injective f := by
    intro b b' hbb
    by_contra hne
    obtain ⟨P, g₀, g₁, hP, hg₀, hg₁, -, hcomm, hc⟩ :=
      (hcode _ _ _ _ (r b).mem (r b').mem (r b).strong (r b').strong (r b).card (r b').card
        (r b).c (r b').c).1 hbb
    exact hr b b' hne ⟨P, g₀, g₁, hP, hg₀, hg₁, fun x => hcomm x, hc⟩
  have hle := Cardinal.mk_le_of_injective hf
  have h1 : #(ℕ → TCar lam0) = #(ULift.{u} ℕ → TCar lam0) :=
    Cardinal.mk_congr (Equiv.arrowCongr Equiv.ulift.symm (Equiv.refl _))
  have h2 : #(ULift.{u} ℕ) = aleph0 := by simp
  rw [h1, ← Cardinal.power_def, Cardinal.mk_toType, Cardinal.card_ord, h2] at hle
  have hpow := Cardinal.lt_power_cof_ord hinf
  rw [hCL.closure.working.countableCof] at hpow
  exact absurd hle (not_le.2 hpow)

end
end AEC
