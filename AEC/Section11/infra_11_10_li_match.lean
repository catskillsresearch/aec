module

public import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
- result: Claim 11.10 (Uniqueness of finite fresh types)
- source: aec.tex 4500
- step: extend a prescribed match of fewer than µ coordinates to a bijection of sets of size µ.
- excerpt: aec.tex 4500 "Both full root complements have size µ, and the prescribed match uses fewer than µ coordinates. Extend that match to a bijection of root complements. ... At nonroot labels extend the prescribed matches of marked coordinates to bijections of the full pieces, whose sizes are µ."
- note: pre-decomposition of `infra_11_10_tb_leaf_iso` (Dec 8).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open Cardinal

/-- A match `a i ↦ b i` of fewer than `µ` points extends to a bijection `A ≃ B` of sets of size
`µ` (aec.tex 4500). -/
theorem infra_11_10_li_match {α β : Type u} {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (A : Set α)
    (B : Set β) (hA : #A = μ) (hB : #B = μ) {ι : Type u} (hι : #ι < μ) (a : ι → α) (b : ι → β)
    (ha : ∀ i, a i ∈ A) (hb : ∀ i, b i ∈ B) (hai : Function.Injective a)
    (hbi : Function.Injective b) :
    ∃ e : A ≃ B, ∀ i, (e ⟨a i, ha i⟩ : β) = b i := by
  sorry

end
end AEC
