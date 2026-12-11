module

public import AEC.Section6.General615
public import AEC.Section8.Lemma84Layout

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: aec.tex:3414–3416
- step: Split finite term supports across the two layout segments.

This is the working-scheme analogue of the support split used by the single-model
two-segment argument. It records the actual term representatives and splits their
support positions. `infra_84_built_split_support` exposes the two order segments
of the constructed layout; relating a testing query's presentation to them remains
part of the bounded-separation proof.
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

/-- Split a bounded set of layout positions across the original order and the
appended retraction strip recorded by `Infra84Built`. -/
theorem infra_84_built_split_support
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {F : Infra84Frame W P} (B : Infra84Built F) (T : Set B.H') :
    ∃ (T₁ : Set B.H) (T₂ : Set (RetFiber F.M.μ)),
      #T₁ ≤ #T ∧ #T₂ ≤ #T ∧
      ∀ x ∈ T,
        (∃ i ∈ T₁, x = B.stripEmb i) ∨
        (∃ j ∈ T₂, x = B.stripFiber j) := by
  classical
  letI : LinearOrder B.H := B.linH
  letI : WellFoundedLT B.H := B.wfH
  letI : Nonempty B.H := B.neH
  letI : LinearOrder B.H' := B.linH'
  letI : WellFoundedLT B.H' := B.wfH'
  letI : Nonempty B.H' := B.neH'
  let T₁ : Set B.H := {i | B.stripEmb i ∈ T}
  let T₂ : Set (RetFiber F.M.μ) := {j | B.stripFiber j ∈ T}
  have hT₁ : #T₁ ≤ #T := Cardinal.mk_le_of_injective
      (f := fun i : T₁ => (⟨B.stripEmb i.1, i.2⟩ : T))
      (by
        intro a b hab
        apply Subtype.ext
        exact B.stripEmb.injective (congrArg Subtype.val hab))
  have hT₂ : #T₂ ≤ #T := Cardinal.mk_le_of_injective
      (f := fun j : T₂ => (⟨B.stripFiber j.1, j.2⟩ : T))
      (by
        intro a b hab
        apply Subtype.ext
        exact B.stripFiber.injective (congrArg Subtype.val hab))
  refine ⟨T₁, T₂, hT₁, hT₂, ?_⟩
  intro x hx
  rcases hsum : ofLex (B.stripDecomp x) with i | j
  · left
    have hpos : B.stripDecomp x = stripInl B.H (RetFiber F.M.μ) i := by
      calc
        _ = toLex (ofLex (B.stripDecomp x)) := (toLex_ofLex _).symm
        _ = toLex (Sum.inl i) := congrArg toLex hsum
        _ = _ := rfl
    have hxEq : x = B.stripEmb i :=
      B.stripDecomp.injective (hpos.trans (B.stripEmb_decomp i).symm)
    have hi : i ∈ T₁ := by
      change B.stripEmb i ∈ T
      rw [← hxEq]
      exact hx
    exact ⟨i, hi, hxEq⟩
  · right
    have hpos : B.stripDecomp x = stripInr B.H (RetFiber F.M.μ) j := by
      calc
        _ = toLex (ofLex (B.stripDecomp x)) := (toLex_ofLex _).symm
        _ = toLex (Sum.inr j) := congrArg toLex hsum
        _ = _ := rfl
    have hxEq : x = B.stripFiber j :=
      B.stripDecomp.injective (hpos.trans (B.stripFiber_decomp j).symm)
    have hj : j ∈ T₂ := by
      change B.stripFiber j ∈ T
      rw [← hxEq]
      exact hx
    exact ⟨j, hj, hxEq⟩

end AEC.General
