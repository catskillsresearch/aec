module

public import AEC.Section11.infra_11_12_finite
public import AEC.Section11.infra_11_12_bounded
public import AEC.Section11.infra_11_12_chosen

/-!
# Hole tip `infra_11_12_remaining`

Claim 11.12: finite cost, bounded cost, and cost inside a chosen piece extension.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_12_remaining (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ} {L : Set (Finset (Fin n))}
    (hL : Admissible n L) :
    ∃ μ0 : Cardinal.{u}, ∀ μ, μ0 ≤ μ → aleph0 ≤ μ → GLCategoricalAt D n L μ →
      ∀ (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
        X.UniformAt μ → Y.UniformAt μ →
        ∀ f : GeometricArrow K X Y, f.IsPointed PX PY →
          (∀ {ι : Type u} (d : ι → Σ t : Finset (Fin n), (Y.vertex t).carrier),
            #ι < aleph0 →
            ∃ (U : GeometricSystem K n L) (g : GeometricArrow K X U)
              (h : GeometricArrow K U Y)
              (extra : ∀ s, s ∈ L → Set (U.vertex s).carrier),
              U.UniformAt μ ∧ IsPointedSubextension D PX PY f g h extra ∧
              CoordinatesInImage h d ∧ ∀ s hs, #(↥(extra s hs)) < aleph0) ∧
          (∀ {ι : Type u} (d : ι → Σ t : Finset (Fin n), (Y.vertex t).carrier),
            #ι < μ →
            ∃ (U : GeometricSystem K n L) (g : GeometricArrow K X U)
              (h : GeometricArrow K U Y)
              (extra : ∀ s, s ∈ L → Set (U.vertex s).carrier),
              U.UniformAt μ ∧ IsPointedSubextension D PX PY f g h extra ∧
              CoordinatesInImage h d ∧ complementTotal extra ≤ max (#ι) aleph0) ∧
          (∀ (C : ∀ s, s ∈ L → Set (Y.vertex s).carrier), IsPieceExtension f C →
            ∀ {ι : Type u} (d : ι → Σ t : Finset (Fin n), (Y.vertex t).carrier),
              #ι < μ →
              ∃ (U : GeometricSystem K n L) (g : GeometricArrow K X U)
                (h : GeometricArrow K U Y)
                (extra : ∀ s, s ∈ L → Set (U.vertex s).carrier),
                U.UniformAt μ ∧ IsPointedSubextension D PX PY f g h extra ∧
                CoordinatesInImage h d ∧ complementTotal extra ≤ max (#ι) aleph0 ∧
                ∀ s hs, h.onVertex s '' extra s hs ⊆ C s hs) := by
  obtain ⟨μF, hF⟩ := infra_11_12_finite K D hD hL
  obtain ⟨μB, hB⟩ := infra_11_12_bounded K D hD hL
  obtain ⟨μC, hC⟩ := infra_11_12_chosen K D hD hL
  refine ⟨μF ⊔ μB ⊔ μC, ?_⟩
  intro μ hμ hinf hcat X Y PX PY hX hY f hf
  have hFμ : μF ≤ μ := (le_sup_left.trans le_sup_left).trans hμ
  have hBμ : μB ≤ μ := (le_sup_right.trans le_sup_left).trans hμ
  have hCμ : μC ≤ μ := le_sup_right.trans hμ
  exact ⟨fun d hfin => hF μ hFμ hinf hcat X Y PX PY hX hY f hf d hfin,
    fun d hcard => hB μ hBμ hinf hcat X Y PX PY hX hY f hf d hcard,
    fun C hExt {ι} d hcard => hC μ hCμ hinf hcat X Y PX PY hX hY f hf C hExt d hcard⟩

end
end AEC
