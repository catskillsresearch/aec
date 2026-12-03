module

public import AEC.Section7.GeneralPlacedTesting
public import AEC.Section4.BlockInterchange

@[expose] public section

/-!
# Compact placement for an abstract natural diagram relation (Lemma 6.4, well-ordered case)

Lemma 6.4 of `aec.tex` (line 2630) is Proposition 4.9 for a scheme; its proof (3642: "the same
new-hit or new-separation argument as in Lemma 6.4") is the argument of
`Section4/CompactPlacement.lean`: support profiles over `S_X`, continuations with no new event, the
no-event comparison (Lemma 4.6 on the slots and the order pattern), local placements, and the
`σ⁺`-stage obstruction. That argument uses only the following properties of the natural diagram
relation, collected in `PlacementRel`: it is an equivalence across orders, compatible with order
embeddings and reindexing (`NatRel`), it depends only on the order pattern (`pattern`), and it is
unchanged by disjoint block transpositions (`block`, Lemma 4.6). The parameters are elements of a
type `A` with fixed term representations `rep` over the base `I` ("one fixed term representation for
each parameter", 2630); the prescriptions are joint term lists `q p`, each of which has a placement
(`hloc`: "each individual prescription has a placement").
-/

namespace AEC
section

universe u

open Cardinal

/-- **A natural diagram relation with the properties used by compact placement.** -/
structure PlacementRel (lab : Type u) (arity : lab → ℕ) extends NatRel lab arity where
  refl : ∀ {I : Type u} [LinearOrder I] {γ : Type u} (t : γ → SupportTerm lab arity I), R t t
  symm : ∀ {I I' : Type u} [LinearOrder I] [LinearOrder I'] {γ : Type u}
    (t : γ → SupportTerm lab arity I) (s : γ → SupportTerm lab arity I'), R t s → R s t
  trans : ∀ {I I' I'' : Type u} [LinearOrder I] [LinearOrder I'] [LinearOrder I''] {γ : Type u}
    (t : γ → SupportTerm lab arity I) (s : γ → SupportTerm lab arity I')
    (r : γ → SupportTerm lab arity I''), R t s → R s r → R t r
  /-- Natural diagrams depend only on the labels and the order pattern of the positions. -/
  pattern : ∀ {I₁ I₂ : Type u} [LinearOrder I₁] [LinearOrder I₂] {γ : Type u}
    (t : γ → SupportTerm lab arity I₁) (t' : γ → SupportTerm lab arity I₂)
    (_hlab : ∀ c, (t c).label = (t' c).label)
    (_hpat : ∀ c d k l (hk : k < arity (t c).label) (hl : l < arity (t d).label)
      (hk' : k < arity (t' c).label) (hl' : l < arity (t' d).label),
      (t c).pos ⟨k, hk⟩ < (t d).pos ⟨l, hl⟩ ↔ (t' c).pos ⟨k, hk'⟩ < (t' d).pos ⟨l, hl'⟩),
    R t t'
  /-- **Lemma 4.6** (disjoint block transpositions, aec.tex 1818). -/
  block : ∀ {I : Type u} [LinearOrder I] {α β : Type u}
    (t : α → SupportTerm lab arity I) (s : β → SupportTerm lab arity I) (Rg : BlockRegions I)
    (ht : ∀ a k, (t a).pos k ∉ Rg.second) (hs : ∀ b k, (s b).pos k ∉ Rg.first),
    R (Sum.elim t s)
      (Sum.elim (fun a => Rg.interchange.move (t a) (Or.inl (ht a)))
        (fun b => Rg.interchange.move (s b) (Or.inr (hs b))))

namespace PlacementRel

variable {lab : Type u} {arity : lab → ℕ} (N : PlacementRel lab arity)

theorem of_along_eq {I₁ I₂ : Type u} [LinearOrder I₁] [LinearOrder I₂] {γ : Type u}
    (e : I₂ ↪o I₁) (t : γ → SupportTerm lab arity I₁) (t' : γ → SupportTerm lab arity I₂)
    (h : ∀ c, SupportTerm.along e (t' c) = t c) : N.R t t' := by
  refine N.of_along t t' (OrderIso.refl I₁).toOrderEmbedding e ?_
  have e1 : (fun c => SupportTerm.along (OrderIso.refl I₁).toOrderEmbedding (t c)) = t :=
    funext fun c => SupportTerm.along_refl _
  have e2 : (fun c => SupportTerm.along e (t' c)) = t := funext h
  rw [e1, e2]
  exact N.refl t

/-! ## The no-event comparison -/

section NoEvent

variable {I : Type u} [LinearOrder I] {α β : Type u}

/-- **Lemma 4.6 on the slots.** -/
theorem normalForm (P : Placement lab arity I α) {S S' : Set I}
    (hP : P.NoEvent S S') (par : β → SupportTerm lab arity I)
    (hpar : ∀ b, termSupport (par b) ⊆ S') :
    N.R (P.joint par) (P.normalForm hP par hpar) := by
  have step1 : N.R (P.joint par)
      (Sum.elim (fun a => (P.z a).restrict (P.joinSet S') (P.termSupport_z_subset S' a))
        (fun b => (SupportTerm.along P.f (par b)).restrict (P.joinSet S')
          (P.termSupport_par_subset hpar b))) :=
    N.of_along_eq (OrderEmbedding.subtype (· ∈ P.joinSet S')) _ _ (by rintro (a | b) <;> rfl)
  have step2 := N.block
    (fun a => (P.z a).restrict (P.joinSet S') (P.termSupport_z_subset S' a))
    (fun b => (SupportTerm.along P.f (par b)).restrict (P.joinSet S')
      (P.termSupport_par_subset hpar b))
    (P.regions S S' hP.2) (P.z_notMem_second hP) (P.par_notMem_first hP hpar)
  exact N.trans _ _ _ step1 step2

/-- **No-event comparison** (aec.tex 1854). -/
theorem noEvent (P P' : Placement lab arity I α) {S S' : Set I}
    (hSS' : S ⊆ S') (hprof : SameProfile S P P')
    (hP : P.NoEvent S S') (hP' : P'.NoEvent S S')
    (par : β → SupportTerm lab arity I) (hpar : ∀ b, termSupport (par b) ⊆ S') :
    N.R (P.joint par) (P'.joint par) := by
  have n1 := N.normalForm P hP par hpar
  have n2 := N.normalForm P' hP' par hpar
  have mid : N.R (P.normalForm hP par hpar) (P'.normalForm hP' par hpar) := by
    refine N.pattern _ _ ?_ ?_
    · rintro (a | b)
      · exact hprof.1 a
      · rfl
    · rintro (a | b) (a' | b') k l hk hl hk' hl'
      · exact (P.interchange_lt_iff hP.2 ⟨_, P.pos_mem_joinSet S' a ⟨k, hk⟩⟩
            ⟨_, P.pos_mem_joinSet S' a' ⟨l, hl⟩⟩).trans
          ((Placement.normLt_congr (hprof.slot_eq a k hk hk') (hprof.slot_eq a' l hl hl')
            (hprof.mem_old_iff hSS' hP.1 hP'.1 a k hk hk')
            (hprof.mem_old_iff hSS' hP.1 hP'.1 a' l hl hl')
            (fun _ => hprof.2.1 a a' k l hk hl hk' hl')).trans
          (P'.interchange_lt_iff hP'.2 ⟨_, P'.pos_mem_joinSet S' a ⟨k, hk'⟩⟩
            ⟨_, P'.pos_mem_joinSet S' a' ⟨l, hl'⟩⟩).symm)
      · have hi : (par b').pos ⟨l, hl⟩ ∈ S' := hpar b' (Set.mem_range_self _)
        exact (P.interchange_lt_iff hP.2 ⟨_, P.pos_mem_joinSet S' a ⟨k, hk⟩⟩
            ⟨_, P.old_mem_joinSet hi⟩).trans
          ((Placement.normLt_congr (hprof.slot_eq a k hk hk') (P.slot_old_eq P' S _)
            (hprof.mem_old_iff hSS' hP.1 hP'.1 a k hk hk')
            (iff_of_true ⟨_, hi, rfl⟩ ⟨_, hi, rfl⟩)
            (fun hiff => (hprof.lt_old_iff hP.1 a k hk hk' (hiff.mpr ⟨_, hi, rfl⟩) _).1)).trans
          (P'.interchange_lt_iff hP'.2 ⟨_, P'.pos_mem_joinSet S' a ⟨k, hk'⟩⟩
            ⟨_, P'.old_mem_joinSet hi⟩).symm)
      · have hi : (par b).pos ⟨k, hk⟩ ∈ S' := hpar b (Set.mem_range_self _)
        exact (P.interchange_lt_iff hP.2 ⟨_, P.old_mem_joinSet hi⟩
            ⟨_, P.pos_mem_joinSet S' a' ⟨l, hl⟩⟩).trans
          ((Placement.normLt_congr (P.slot_old_eq P' S _) (hprof.slot_eq a' l hl hl')
            (iff_of_true ⟨_, hi, rfl⟩ ⟨_, hi, rfl⟩)
            (hprof.mem_old_iff hSS' hP.1 hP'.1 a' l hl hl')
            (fun hiff => (hprof.lt_old_iff hP.1 a' l hl hl' (hiff.mp ⟨_, hi, rfl⟩) _).2)).trans
          (P'.interchange_lt_iff hP'.2 ⟨_, P'.old_mem_joinSet hi⟩
            ⟨_, P'.pos_mem_joinSet S' a' ⟨l, hl'⟩⟩).symm)
      · have hi : (par b).pos ⟨k, hk⟩ ∈ S' := hpar b (Set.mem_range_self _)
        have hi' : (par b').pos ⟨l, hl⟩ ∈ S' := hpar b' (Set.mem_range_self _)
        exact (P.interchange_lt_iff hP.2 ⟨_, P.old_mem_joinSet hi⟩
            ⟨_, P.old_mem_joinSet hi'⟩).trans
          ((Placement.normLt_congr (P.slot_old_eq P' S _) (P.slot_old_eq P' S _)
            (iff_of_true ⟨_, hi, rfl⟩ ⟨_, hi, rfl⟩) (iff_of_true ⟨_, hi', rfl⟩ ⟨_, hi', rfl⟩)
            (fun _ => by rw [P.f.lt_iff_lt, P'.f.lt_iff_lt])).trans
          (P'.interchange_lt_iff hP'.2 ⟨_, P'.old_mem_joinSet hi⟩
            ⟨_, P'.old_mem_joinSet hi'⟩).symm)
  exact N.trans _ _ _ (N.trans _ _ _ n1 mid) (N.symm _ _ n2)

end NoEvent

/-! ## Compact placement -/

section Compact

variable {I : Type u} [LinearOrder I] [Nonempty I] {A : Type u}
  (rep : A → SupportTerm lab arity I) {α : Type u}

/-- The supports `S_X ⊆ I` of a parameter set `X ⊆ A` (with one extra point). -/
noncomputable def paramSupport (X : Set A) : Set I :=
  {Classical.arbitrary I} ∪ tupleSupport (fun x : ↥X => rep x.1)

theorem termSupport_subset_paramSupport {X : Set A} {x : A} (hx : x ∈ X) :
    termSupport (rep x) ⊆ paramSupport rep X :=
  fun _ hi => Or.inr (termSupport_subset_tupleSupport (fun x : ↥X => rep x.1) ⟨x, hx⟩ hi)

theorem paramSupport_mono {X Y : Set A} (h : X ⊆ Y) : paramSupport rep X ⊆ paramSupport rep Y := by
  rintro i (hi | hi)
  · exact Or.inl hi
  · obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hi
    exact termSupport_subset_paramSupport rep (h x.2) hx

theorem mk_paramSupport_le {χ : Cardinal.{u}} (hχ : aleph0 ≤ χ) {X : Set A} (hX : #X ≤ χ) :
    #(paramSupport rep X) ≤ χ := by
  refine (mk_union_le _ _).trans (add_le_of_le hχ ?_ ?_)
  · rw [mk_singleton]; exact one_le_aleph0.trans hχ
  · exact (mk_tupleSupport_le hX _).trans (max_le hχ le_rfl)

/-- **Proposition 4.9 / Lemma 6.4 (Compact placement) for `N`**, over a well-ordered base. -/
theorem compact_placement [WellFoundedLT I] {L : Type u} [LinearOrder L]
    (σ χ : Cardinal.{u}) (hσinf : aleph0 ≤ σ) (hσ : #α ≤ σ) (hσχ : σ < χ)
    (hlab : #lab ≤ χ) (hpow : χ ^ σ = χ)
    (q : ∀ {β : Type u}, #β ≤ χ → (β → A) → α ⊕ β → SupportTerm lab arity L)
    (hcoh : ∀ {β β' : Type u} (hβ : #β ≤ χ) (hβ' : #β' ≤ χ) (p : β → A) (ι : β' → β),
      N.R (fun i => q hβ p (Sum.map id ι i)) (q hβ' (fun b => p (ι b))))
    (hloc : ∀ {β : Type u} (hβ : #β ≤ χ) (p : β → A),
      ∃ P : Placement lab arity I α, N.R (P.joint (fun b => rep (p b))) (q hβ p)) :
    ∃ P : Placement lab arity I α,
      ∀ {β : Type u} (hβ : #β ≤ χ) (p : β → A), N.R (P.joint (fun b => rep (p b))) (q hβ p) := by
  sorry

end Compact

end PlacementRel

end
end AEC
