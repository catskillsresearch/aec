module

public import AEC.Section7.infra_78s_matrix

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: a bounded subsequence of the copies
- excerpt: aec.tex 2995 "For any fixed sufficient testing arity below λ, select a bounded subsequence longer than that arity's exception bound."
- note: piece of `infra_78s_sh_build`. Pure cardinal arithmetic: below a limit cardinal `λ`, a subset of size `(τ + |L| + ℵ₀)⁺ < λ` of a family of at least `λ` copies. Stub (Dec 8).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open Cardinal

/-- **A bounded subsequence.** -/
theorem infra_78s_sb_select {μ τ : Cardinal.{u}} {L κI : Type u}
    (hlim : ∀ x, x < μ → Order.succ x < μ) (hμ0 : ℵ₀ ≤ μ) (hτ : τ < μ) (hL : #L < μ)
    (hI : μ ≤ #κI) :
    ∃ s : Set κI, τ + ℵ₀ < #s ∧ #(s × L) < μ := by
  sorry

end
end AEC
