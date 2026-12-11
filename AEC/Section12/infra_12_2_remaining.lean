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
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, ExactBoundaryLiftingAt D n L μ := by
  have full : ∀ k, ∀ {L' : Set (Finset (Fin k))}, Admissible k L' →
      ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
        ∀ μ ∈ T, ExactBoundaryLiftingAt D k L' μ := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k IH =>
      intro L' hL'
      exact infra_12_2_step K D hD hD0 hls0 k (fun m hm L'' hL'' => IH m hm hL'') hL'
  exact full n hL

end
end AEC
