module

public import AEC.Section6.General615

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: aec.tex:3414–3416
- step: Split finite term supports across the two layout segments.

This is the working-scheme analogue of the support split used by the single-model
two-segment argument. It records the actual term representatives and splits their
support positions; the layout-specific work must still show that its chosen
presentation has these two segments.
-/

@[expose] public section

universe u

open Cardinal FirstOrder

namespace AEC.General

/-- Every bounded tuple in a presentation on a two-segment order has term representatives
whose horizontal positions split into bounded subsets of the two segments. -/
theorem infra_84_split_term_supports
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {fs : W.template.FiniteSupport}
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {Adm : ∀ (J : Type u) [LinearOrder J], Prop}
    (G : PresentationData W fs μ hμ Adm)
    {I₁ I₂ β : Type u} [LinearOrder I₁] [LinearOrder I₂]
    [Nonempty I₁] [Nonempty I₂] [Fact (Adm (Lex (I₁ ⊕ I₂)))]
    (hI : #(Lex (I₁ ⊕ I₂)) = μ)
    (z : β → Occurrence K S (W.asSystem hμ (G.pres (Lex (I₁ ⊕ I₂)) hI)))
    {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) (hβ : #β ≤ θ) :
    ∃ (X₁ : Set I₁) (X₂ : Set I₂)
      (t : ∀ i, SupportTerm (fs.Lab (z i).1) (fs.arity (z i).1) (Lex (I₁ ⊕ I₂))),
      #X₁ ≤ θ ∧ #X₂ ≤ θ ∧
      (∀ i a, (t i).pos a ∈
        (fun i => toLex (Sum.inl i)) '' X₁ ∪
        (fun i => toLex (Sum.inr i)) '' X₂) ∧
      (∀ i, G.e (Lex (I₁ ⊕ I₂)) hI (z i).1
        (fs.realize (z i).1 (t i)) = (z i).2) := by
  classical
  obtain ⟨T, t, hT, hTpos, hTreal⟩ := general_615_supports G hI z
  let X₁ : Set I₁ := {i | toLex (Sum.inl i) ∈ T}
  let X₂ : Set I₂ := {i | toLex (Sum.inr i) ∈ T}
  have hX₁ : #X₁ ≤ #T := Cardinal.mk_le_of_injective
      (f := fun i : X₁ => (⟨toLex (Sum.inl i.1), i.2⟩ : T)) (by
    intro a b hab
    apply Subtype.ext
    have h := congrArg (fun x : T => ofLex x.1) hab
    simpa using h)
  have hX₂ : #X₂ ≤ #T := Cardinal.mk_le_of_injective
      (f := fun i : X₂ => (⟨toLex (Sum.inr i.1), i.2⟩ : T)) (by
    intro a b hab
    apply Subtype.ext
    have h := congrArg (fun x : T => ofLex x.1) hab
    simpa using h)
  have hθT : #T ≤ θ := hT.trans (max_le hβ hθ)
  have hsplit : T ⊆
      (fun i => toLex (Sum.inl i)) '' X₁ ∪
        (fun i => toLex (Sum.inr i)) '' X₂ := by
    intro x hx
    rcases hxs : ofLex x with i | i
    · left
      exact ⟨i, by simp [X₁, ← hxs, hx], by simp [← hxs]⟩
    · right
      exact ⟨i, by simp [X₂, ← hxs, hx], by simp [← hxs]⟩
  refine ⟨X₁, X₂, t, hX₁.trans hθT, hX₂.trans hθT, ?_, hTreal⟩
  intro i a
  exact hsplit (hTpos i a)

end AEC.General
