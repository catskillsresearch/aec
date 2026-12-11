module

public import AEC.Section14.infra_14_4_remaining
public import AEC.Section14.infra_14_5_point
public import AEC.Section4.StableDiagramConstruction
public import AEC.Section1.CategoricalTail
public import AEC.Section1.LoewenheimSkolem

/-!
# Hole tip `infra_14_5_remaining`

Categoricity on a tail. Existence is the order presentation of Theorem 2.6. Uniqueness puts
the fixed point pattern on both models and applies Corollary 14.4.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_5_remaining (K : AbstractElementaryClass.{u}) :
    CategoricalUnbounded K → CategoricalOnTail K := by
  intro hUnb
  haveI : CategoricalUnbounded K := hUnb
  obtain ⟨D, hD, hD0, θ0, hls0, hθ0inf, hθ0ls, hpoint⟩ := infra_14_5_point K
  obtain ⟨γ, h14⟩ := infra_14_4_remaining K D hD hD0 hls0
  let θ := max θ0 (max γ (max (ls K) ℵ₀))
  have hθ0 : θ0 ≤ θ := le_max_left _ _
  have hγ : γ ≤ θ := (le_max_left _ _).trans (le_max_right _ _)
  have hls : ls K ≤ θ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hinf : ℵ₀ ≤ θ := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨θ, fun κ hθκ => ?_⟩
  refine ⟨exists_model_of_card_categoricalUnbounded K κ (hinf.trans hθκ) (hls.trans hθκ), ?_⟩
  intro M N hM hN hcM hcN
  obtain ⟨P, hP⟩ := hpoint κ (hθ0.trans hθκ) M hM hcM
  obtain ⟨Q, hQ⟩ := hpoint κ (hθ0.trans hθκ) N hN hcN
  have hcP : Model.card P.M = κ := by rw [hP]; exact hcM
  have hcQ : Model.card Q.M = κ := by rw [hQ]; exact hcN
  obtain ⟨e, _, _⟩ := h14 κ (hγ.trans hθκ) P Q hcP hcQ
  have transport (V W : Model K.τ) (hV : V = M) (hW : W = N)
      (e' : V.carrier ≃[K.τ] W.carrier) : Nonempty (M.carrier ≃[K.τ] N.carrier) := by
    cases hV
    cases hW
    exact ⟨e'⟩
  exact transport P.M Q.M hP hQ e

end
end AEC
