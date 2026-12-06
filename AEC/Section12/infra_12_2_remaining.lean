module

public import AEC.Section12.infra_12_2_step

/-!
# Hole tip `infra_12_2_remaining`

Theorem 12.2 by induction on the number of axes. Each shape lifts above its own threshold.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal Set

theorem infra_12_2_remaining (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ T : Set Cardinal.{u}, (∀ κ, ∃ μ, κ ≤ μ ∧ μ ∈ T) ∧
      ∀ μ ∈ T, ExactBoundaryLiftingAt D n L μ := by
  have full : ∀ k, ∀ {L' : Set (Finset (Fin k))}, Admissible k L' →
      ∃ T : Set Cardinal.{u}, (∀ κ, ∃ μ, κ ≤ μ ∧ μ ∈ T) ∧
        ∀ μ ∈ T, ExactBoundaryLiftingAt D k L' μ := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k IH =>
      intro L' hL'
      obtain ⟨θ, hθ⟩ :=
        infra_12_2_step K D hD k (fun m hm L'' hL'' => IH m hm hL'') hL'
      refine ⟨Ici θ, ?_, ?_⟩
      · intro κ
        refine ⟨κ ⊔ θ, ?_, ?_⟩
        · exact le_sup_left (a := κ) (b := θ)
        · rw [Set.mem_Ici]
          exact le_sup_right (a := κ) (b := θ)
      · intro μ hμ
        exact hθ μ hμ
  exact full n hL

end
end AEC
