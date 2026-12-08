module

public import AEC.Section7.infra_78s_matrix

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: regularity of θ⁺
- excerpt: aec.tex 2994 "Let c have length at most θ in U. Regularity of θ^+ puts (b, c) inside some U_α."
- note: piece of `infra_78s_sb_chain`: at most θ stages below θ⁺ are bounded by a stage. Stub (Dec 8).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open Cardinal

/-- **Regularity of θ⁺.** -/
theorem infra_78s_sb_regular {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) {J : Type u}
    (f : J → (Order.succ θ).ord.ToType) (hJ : #J ≤ θ) : ∃ α, ∀ a, f a < α := by
  sorry

end
end AEC
