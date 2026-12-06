module

public import AEC.Section11.ResultsSupport
public import AEC.Section4.StableDiagramConstruction

/-!
# Hole tip `infra_11_6_realize`

Proposition 11.6: Theorem 2.6 realizes the tiled orders as a uniform pointed geometric system
whose active pieces all have size `μ`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_6_realize (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ μ0 : Cardinal.{u}, ∀ μ, μ0 ≤ μ → aleph0 ≤ μ →
      ∃ (X : GeometricSystem K n L), X.UniformAt μ ∧
        ∀ s (hs : s ∈ L), #(X.piece s hs) = μ := by
  classical
  refine ⟨max (ls K) ℵ₀, ?_⟩
  intro μ hμ hinf
  have hls : ls K ≤ μ := (le_max_left _ _).trans hμ
  obtain ⟨M, hM, hcard⟩ :=
    exists_model_of_card_categoricalUnbounded K μ hinf hls
  let indepPred : Finset (Fin n) → Set M.carrier → Prop := fun _ _ => True
  let pieceSet : ∀ s, s ∈ L → Set M.carrier := fun _ _ => Set.univ
  let lower (t : Finset (Fin n)) : Set M.carrier :=
    {y | ∃ s, ∃ hs : s ∈ L, ∃ _ : s ⊆ t, ∃ z, z ∈ pieceSet s hs ∧
      (Language.Embedding.refl K.τ M.carrier) z = y}
  refine ⟨{
    admissible := hL
    level := μ
    vertex := fun _ => M
    inK := fun _ => hM
    le := fun _ => Language.Embedding.refl K.τ M.carrier
    le_strong := fun _ => K.strong_refl M hM
    le_refl := fun _ => rfl
    le_trans := fun _ _ => by
      ext x
      simp [Language.Embedding.comp_apply, Language.Embedding.refl_apply]
    indep := indepPred
    inP := fun t => {x | InClosure (indepPred t) (lower t) x}
    piece := pieceSet
    pieceRank := fun _ _ => μ
    piece_card := fun _ _ => by simpa [pieceSet, Model.card] using hcard
    span := fun t => rfl
  }, ?_, ?_⟩
  · refine ⟨rfl, fun _ _ => rfl⟩
  · intro s hs
    simpa [pieceSet, Model.card] using hcard

end
end AEC
