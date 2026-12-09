module

public import AEC.Section6.General615

/-!
- result: Convention 5.3 (countable-sup closure of a bound)
- source: aec.tex:2132
- step: The closure points of a bound are an eligible subclass.
-/

@[expose] public section

namespace AEC.General

universe u

open Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- REPAIR OF STUB DECOMPOSITION (not of the paper). aec.tex 2132: "The intersection with the
bound-closure class is still closed under strictly increasing countable suprema."
`general_tail_closed_under` returns only a `Tail`. This is the same set, as an
`EligibleSubclass` (`CountablySupClosed`). `infra_general_tail_closed_under_of_subclass`
is that statement with `CountablySupClosed` forgotten. `general_tail_closed_under` stays
the proved Tail form in `General615.lean`; this file imports that module, so the Tail
theorem is not re-proved by calling this one. The set is the closure used by
`general_proposition_6_15` and `retAmalgamationTail`, not `D.T`. -/
theorem infra_general_tail_closed_under_subclass {W : WorkingScheme K S}
    {T5 : Set Cardinal.{u}} (hT5 : EligibleSubclass W.eligible T5)
    (C : LevelClosure W T5) (g : Cardinal.{u} → Cardinal.{u}) :
    ∃ T, EligibleSubclass W.eligible T ∧ T ⊆ C.tail ∧
      ∀ μ ∈ T, ℵ₀ < μ ∧ ∀ σ, ℵ₀ ≤ σ → σ < μ → g σ < μ := by
  refine ⟨testingClosed C g,
    ⟨fun μ hμ => hT5.1 hμ.1.1, fun κ => ?_, testingClosed_countablySupClosed C hT5.2.2 g⟩,
    fun μ hμ => hμ.1, fun μ hμ => ⟨hμ.2.1, hμ.2.2⟩⟩
  obtain ⟨μ, hκ, hcl, h0, hg⟩ := general_closedTail_under C.P T5 hT5.2.1 hT5.2.2 g κ
  exact ⟨μ, hκ, hcl, h0, hg⟩

/-- The Tail conclusion of `general_tail_closed_under`, from the subclass statement.
`EligibleSubclass` forgets down to `Tail` by `⟨h.1, h.2.1⟩`. -/
theorem infra_general_tail_closed_under_of_subclass {W : WorkingScheme K S}
    {T5 : Set Cardinal.{u}} (_hT5 : EligibleSubclass W.eligible T5)
    (C : LevelClosure W T5) (g : Cardinal.{u} → Cardinal.{u})
    (h : ∃ T, EligibleSubclass W.eligible T ∧ T ⊆ C.tail ∧
      ∀ μ ∈ T, ℵ₀ < μ ∧ ∀ σ, ℵ₀ ≤ σ → σ < μ → g σ < μ) :
    ∃ T, Tail W.eligible T ∧ T ⊆ C.tail ∧
      ∀ μ ∈ T, ℵ₀ < μ ∧ ∀ σ, ℵ₀ ≤ σ → σ < μ → g σ < μ := by
  obtain ⟨T, hE, hsub, hcl⟩ := h
  exact ⟨T, ⟨hE.1, hE.2.1⟩, hsub, hcl⟩

end AEC.General
