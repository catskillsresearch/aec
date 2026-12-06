module

public import AEC.Section12.infra_12_3_above

/-!
# Hole tip `infra_12_3_remaining`

The cardinals above the joint-comparison threshold are an unbounded class.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal Set

theorem infra_12_3_remaining (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (SD : StableDiagram K) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ T : Set Cardinal.{u}, (∀ κ, ∃ μ, κ ≤ μ ∧ μ ∈ T) ∧
      ∀ μ ∈ T, (∀ m < n, ∀ L' : Set (Finset (Fin m)), Admissible m L' →
          ExactBoundaryLiftingAt D m L' μ) →
      ∀ (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
        X.UniformAt μ → Y.UniformAt μ →
        ∀ h : PrescribedBoundaryIso K X Y, h.IsPointed PX PY →
        ∀ {α : Type u} (occ : α → Σ s : {s : Finset (Fin n) // s ≠ Finset.univ},
            (X.vertex s.1).carrier),
          #α < μ →
          ∀ (σ : Cardinal.{u}) (hσ : #α ≤ σ)
            (hX : SD.t σ ≤ Model.card (X.vertex Finset.univ))
            (hY : SD.t σ ≤ Model.card (Y.vertex Finset.univ)),
            SD.same hσ (X.inK Finset.univ) (Y.inK Finset.univ) hX hY
              (fun i => X.le (Finset.subset_univ _) (occ i).2)
              (fun i => Y.le (Finset.subset_univ _) (h.onFace (occ i).1.1 (occ i).1.2 (occ i).2)) := by
  obtain ⟨θ, hθ⟩ := infra_12_3_above K D hD SD hL
  refine ⟨Ici θ, ?_, ?_⟩
  · intro κ
    refine ⟨κ ⊔ θ, ?_, ?_⟩
    · exact le_sup_left (a := κ) (b := θ)
    · rw [Set.mem_Ici]
      exact le_sup_right (a := κ) (b := θ)
  · intro μ hμ
    exact hθ μ hμ

end
end AEC
