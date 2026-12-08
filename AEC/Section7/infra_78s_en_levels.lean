module

public import AEC.Section7.infra_78s_matrix

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the levels ρ and κ
- excerpt: aec.tex 2940-2942 "Choose a much larger eligible level κ and a cardinal ρ such that λ < ρ = ρ^λ, ρ^+ < κ. ... Such choices exist: first choose a sufficiently large power 2^ξ with ξ ≥ λ for ρ, and then choose an eligible κ above ρ^+ and all remaining bounds."
- note: piece of `infra_78s_engine`. Stub (Dec 8).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **The levels.** In any unbounded class `T'` there is `κ` with `λ < ρ = ρ^λ`, `ρ⁺ < κ`. -/
theorem infra_78s_en_levels (T' : Set Cardinal.{u})
    (hT' : ∀ c : Cardinal.{u}, ∃ κ, c ≤ κ ∧ κ ∈ T') (μ : Cardinal.{u}) (hμ0 : ℵ₀ ≤ μ) :
    ∃ ρ κ : Cardinal.{u}, κ ∈ T' ∧ μ < ρ ∧ ρ ^ μ = ρ ∧ Order.succ ρ < κ := by
  sorry

end
end AEC
