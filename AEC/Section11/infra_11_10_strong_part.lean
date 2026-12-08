module

public import AEC.Section5.EligibleSubclass

/-!
- result: Claim 11.10 (Uniqueness of finite fresh types)
- step: the strong-limit levels of an eligible subclass form an eligible subclass of it.
- excerpt: aec.tex 4466 "at all sufficiently closed uniform levels µ"; 4490 "2^ϵ ≤ 2^χ < µ"; 2130 Convention 5.3 "closed under suprema of strictly increasing countable sequences".
- note: the tree needs `2^χ < µ` for `χ < µ`, i.e. a strong limit level; a countable supremum of a sequence climbing past `2^{μ_n}` is a strong limit, so the strong limits of an eligible subclass are cofinal in it.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The strong limits of an eligible subclass are an eligible subclass of it. -/
theorem infra_11_10_strong_part {E T : Set Cardinal.{u}} (h : EligibleSubclass E T) :
    EligibleSubclass T {μ | μ ∈ T ∧ μ.IsStrongLimit} := by
  sorry

end
end AEC
