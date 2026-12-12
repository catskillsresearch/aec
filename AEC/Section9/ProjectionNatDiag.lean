module

public import AEC.Section9.Projection
public import AEC.Section6.General615

@[expose] public section

namespace AEC

universe u

open FirstOrder Cardinal General

variable {K : AbstractElementaryClass.{u}} {S S' : SystemShape.{u}}
  {C : WorkingScheme K S} {D : WorkingScheme K S'}

namespace General

/-- Labels in the sublanguage consisting only of vertices retained by `P`. -/
abbrev RetainedLabel (P : SchemeProjection C D) (fs : C.template.FiniteSupport) :=
  Σ v : S'.Vertex, fs.Lab (P.vmap v)

/-- Regard a retained-language term as a term in the full C-language. -/
def retainedTermMap {fs : C.template.FiniteSupport} (P : SchemeProjection C D)
    {I : Type u} [LinearOrder I] (t : SupportTerm (RetainedLabel P fs)
      (fun l => fs.arity (P.vmap l.1) l.2) I) :
    SupportTerm (SigLab fs) (sigArity fs) I where
  label := ⟨P.vmap t.label.1, t.label.2⟩
  pos := t.pos
  increasing := t.increasing

@[simp]
theorem retainedTermMap_along {fs : C.template.FiniteSupport} (P : SchemeProjection C D)
    {I J : Type u} [LinearOrder I] [LinearOrder J] (e : I ↪o J)
    (t : SupportTerm (RetainedLabel P fs) (fun l => fs.arity (P.vmap l.1) l.2) I) :
    retainedTermMap P (SupportTerm.along e t) =
      SupportTerm.along e (retainedTermMap P t) := rfl

/-- The natural-diagram relation of `C`, restricted to terms labelled only in retained vertices. -/
def retainedPlacementRel {fs : C.template.FiniteSupport}
    {Adm : ∀ (J : Type u) [LinearOrder J], Prop}
    (N : NaturalPresentation C fs Adm) (P : SchemeProjection C D) :
    PlacementRel (RetainedLabel P fs) (fun l => fs.arity (P.vmap l.1) l.2) where
  toNatRel :=
    { R := fun t s => N.placementRel.R
        (fun a => retainedTermMap (fs := fs) P (t a))
        (fun a => retainedTermMap (fs := fs) P (s a))
      of_along := by
        intro X X' I I' _ _ _ _ γ t s e e' h
        exact N.placementRel.of_along _ _ e e' h
      along := by
        intro X X' I I' _ _ _ _ γ t s e e' h
        exact N.placementRel.along _ _ e e' h
      reindex := by
        intro I I' _ _ γ γ' t s ι h
        exact N.placementRel.reindex _ _ ι h }
  refl := fun t => N.placementRel.refl (fun a => retainedTermMap (fs := fs) P (t a))
  symm := fun t s h => N.placementRel.symm
    (fun a => retainedTermMap (fs := fs) P (t a))
    (fun a => retainedTermMap (fs := fs) P (s a)) h
  trans := fun t s r h₁ h₂ => N.placementRel.trans
    (fun a => retainedTermMap (fs := fs) P (t a))
    (fun a => retainedTermMap (fs := fs) P (s a))
    (fun a => retainedTermMap (fs := fs) P (r a)) h₁ h₂
  pattern := by
    intro I₁ I₂ _ _ γ t t' hlab hpat
    apply N.placementRel.pattern
      (fun a => retainedTermMap (fs := fs) P (t a))
      (fun a => retainedTermMap (fs := fs) P (t' a))
    · intro c
      exact congrArg (fun l : RetainedLabel P fs => (⟨P.vmap l.1, l.2⟩ : SigLab fs)) (hlab c)
    · exact hpat
  block := by
    intro I _ α β t s Rg ht hs κ κ' hκ hκ' M M' _ _ _ _ _ _ hM hM' hα hβ e e'
    have hleft :
        (fun a => retainedTermMap (fs := fs) P (Sum.elim t s a)) =
          Sum.elim (fun a => retainedTermMap (fs := fs) P (t a))
            (fun b => retainedTermMap (fs := fs) P (s b)) := by
      funext x
      cases x <;> rfl
    have hright :
        (fun a => retainedTermMap (fs := fs) P
          (Sum.elim (fun a => Rg.interchange.move (t a) (Or.inl (ht a)))
            (fun b => Rg.interchange.move (s b) (Or.inr (hs b))) a)) =
          Sum.elim
            (fun a => Rg.interchange.move
              (retainedTermMap (fs := fs) P (t a)) (Or.inl (ht a)))
            (fun b => Rg.interchange.move
              (retainedTermMap (fs := fs) P (s b)) (Or.inr (hs b))) := by
      funext x
      cases x <;> rfl
    rw [hleft, hright]
    exact (N.natDiag_block
      (fun a => retainedTermMap (fs := fs) P (t a))
      (fun b => retainedTermMap (fs := fs) P (s b)) Rg ht hs)
      hκ hκ' M M' hM hM' hα hβ e e'

/-- Convert a list of terms whose vertex labels are retained by a scheme projection
to a retained tuple in the corresponding natural presentation. -/
noncomputable def NaturalPresentation.termRetained
    {fs : C.template.FiniteSupport} {Adm : ∀ (J : Type u) [LinearOrder J], Prop}
    (N : NaturalPresentation C fs Adm) (P : SchemeProjection C D)
    {κ : Cardinal.{u}} (hκ : κ ∈ C.eligible) (M : Type u) [LinearOrder M]
    [Nonempty M] [Fact (Adm M)] (hM : #M = κ) {γ : Type u}
    (t : γ → SupportTerm (SigLab fs) (sigArity fs) M)
    (ht : ∀ a, ∃ v : S'.Vertex, (t a).label.1 = P.vmap v) :
    P.Retained (N.pres hκ M hM) γ :=
  fun a =>
    let v := Classical.choose (ht a)
    ⟨v, Classical.choose_spec (ht a) ▸
      N.e hκ M hM (t a).label.1 (fs.realize (t a).label.1 (sigTerm (t a)))⟩

private theorem full_termRetained
    {fs : C.template.FiniteSupport} {Adm : ∀ (J : Type u) [LinearOrder J], Prop}
    (N : NaturalPresentation C fs Adm) (P : SchemeProjection C D)
    {κ : Cardinal.{u}} (hκ : κ ∈ C.eligible) (M : Type u) [LinearOrder M]
    [Nonempty M] [Fact (Adm M)] (hM : #M = κ) {γ : Type u}
    (t : γ → SupportTerm (SigLab fs) (sigArity fs) M)
    (ht : ∀ a, ∃ v : S'.Vertex, (t a).label.1 = P.vmap v) :
    P.full (N.termRetained P hκ M hM t ht) =
      fun a => N.occ hκ M hM (t a) := by
  funext a
  let v := Classical.choose (ht a)
  have hv := Classical.choose_spec (ht a)
  let x := N.e hκ M hM (t a).label.1
    (fs.realize (t a).label.1 (sigTerm (t a)))
  simp only [SchemeProjection.full, NaturalPresentation.termRetained]
  change (⟨P.vmap v, hv ▸ x⟩ :
    Σ w : S.Vertex, ((C.asSystem hκ (N.pres hκ M hM)).obj w).carrier) =
      ⟨(t a).label.1, x⟩
  apply Sigma.ext
  · exact hv.symm
  · exact eqRec_heq
      (φ := fun w => ((C.asSystem hκ (N.pres hκ M hM)).obj w).carrier) hv x

/-- Natural diagram equality for retained C-terms implies diagram equality of their
projected occurrences. Apply this to terms embedded into presentations of sufficiently
large eligible sizes; `P.Comparison` then transfers the C-diagram equality verbatim. -/
theorem NaturalPresentation.natDiag_projected
    {fs : C.template.FiniteSupport} {Adm : ∀ (J : Type u) [LinearOrder J], Prop}
    (N : NaturalPresentation C fs Adm) (P : SchemeProjection C D) (hP : P.Comparison)
    {I I' : Type u} [LinearOrder I] [LinearOrder I'] {γ : Type u}
    (t : γ → SupportTerm (SigLab fs) (sigArity fs) I)
    (s : γ → SupportTerm (SigLab fs) (sigArity fs) I')
    (ht : ∀ a, ∃ v : S'.Vertex, (t a).label.1 = P.vmap v)
    (hs : ∀ a, ∃ v : S'.Vertex, (s a).label.1 = P.vmap v)
    {κ κ' : Cardinal.{u}} (hκ : κ ∈ C.eligible) (hκ' : κ' ∈ C.eligible)
    (M M' : Type u) [LinearOrder M] [LinearOrder M'] [Nonempty M] [Nonempty M']
    [Fact (Adm M)] [Fact (Adm M')] (hM : #M = κ) (hM' : #M' = κ')
    (hγκ : #γ < κ) (hγκ' : #γ < κ')
    (e : I ↪o M) (e' : I' ↪o M')
    (hNat : N.NatDiag t s) :
    D.DiagramEq
      (X := P.obj (N.pres hκ M hM)) (Y := P.obj (N.pres hκ' M' hM'))
      (P.proj (N.termRetained P hκ M hM (fun a => SupportTerm.along e (t a))
        (fun a => by simpa using ht a)))
      (P.proj (N.termRetained P hκ' M' hM' (fun a => SupportTerm.along e' (s a))
        (fun a => by simpa using hs a))) := by
  let tx := fun a => SupportTerm.along e (t a)
  let sy := fun a => SupportTerm.along e' (s a)
  have hC := hNat hκ hκ' M M' hM hM' hγκ hγκ' e e'
  have hComp := hP (N.pres hκ M hM) (N.pres hκ' M' hM')
    (N.termRetained P hκ M hM tx (fun a => by simpa [tx] using ht a))
    (N.termRetained P hκ' M' hM' sy (fun a => by simpa [sy] using hs a))
    hγκ hγκ'
  rw [← full_termRetained N P hκ M hM tx (fun a => by simpa [tx] using ht a),
    ← full_termRetained N P hκ' M' hM' sy (fun a => by simpa [sy] using hs a)] at hC
  exact hComp.mp hC

/-- The projected-diagram formulation of natural-diagram equality for retained terms. -/
def NaturalPresentation.ProjectedNatDiag
    {fs : C.template.FiniteSupport} {Adm : ∀ (J : Type u) [LinearOrder J], Prop}
    (N : NaturalPresentation C fs Adm) (P : SchemeProjection C D)
    {I I' : Type u} [LinearOrder I] [LinearOrder I'] {γ : Type u}
    (t : γ → SupportTerm (SigLab fs) (sigArity fs) I)
    (s : γ → SupportTerm (SigLab fs) (sigArity fs) I')
    (ht : ∀ a, ∃ v : S'.Vertex, (t a).label.1 = P.vmap v)
    (hs : ∀ a, ∃ v : S'.Vertex, (s a).label.1 = P.vmap v) : Prop :=
  ∀ {κ κ' : Cardinal.{u}} (hκ : κ ∈ C.eligible) (hκ' : κ' ∈ C.eligible)
    (M M' : Type u) [LinearOrder M] [LinearOrder M'] [Nonempty M] [Nonempty M']
    [Fact (Adm M)] [Fact (Adm M')] (hM : #M = κ) (hM' : #M' = κ')
    (hγκ : #γ < κ) (hγκ' : #γ < κ') (e : I ↪o M) (e' : I' ↪o M'),
    D.DiagramEq
      (X := P.obj (N.pres hκ M hM)) (Y := P.obj (N.pres hκ' M' hM'))
      (P.proj (N.termRetained P hκ M hM (fun a => SupportTerm.along e (t a))
        (fun a => by simpa using ht a)))
      (P.proj (N.termRetained P hκ' M' hM' (fun a => SupportTerm.along e' (s a))
        (fun a => by simpa using hs a)))

/-- Conversely, `P.Comparison` reflects all projected natural-diagram tests on retained terms. -/
theorem NaturalPresentation.natDiag_of_projected
    {fs : C.template.FiniteSupport} {Adm : ∀ (J : Type u) [LinearOrder J], Prop}
    (N : NaturalPresentation C fs Adm) (P : SchemeProjection C D) (hP : P.Comparison)
    {I I' : Type u} [LinearOrder I] [LinearOrder I'] {γ : Type u}
    (t : γ → SupportTerm (SigLab fs) (sigArity fs) I)
    (s : γ → SupportTerm (SigLab fs) (sigArity fs) I')
    (ht : ∀ a, ∃ v : S'.Vertex, (t a).label.1 = P.vmap v)
    (hs : ∀ a, ∃ v : S'.Vertex, (s a).label.1 = P.vmap v)
    (hProj : N.ProjectedNatDiag P t s ht hs) :
    N.NatDiag t s := by
  intro κ κ' hκ hκ' M M' _ _ _ _ _ _ hM hM' hγκ hγκ' e e'
  let tx := fun a => SupportTerm.along e (t a)
  let sy := fun a => SupportTerm.along e' (s a)
  have hD := hProj hκ hκ' M M' hM hM' hγκ hγκ' e e'
  have hComp := hP (N.pres hκ M hM) (N.pres hκ' M' hM')
    (N.termRetained P hκ M hM tx (fun a => by simpa [tx] using ht a))
    (N.termRetained P hκ' M' hM' sy (fun a => by simpa [sy] using hs a))
    hγκ hγκ'
  have hC := hComp.mpr hD
  have hfull := full_termRetained N P hκ M hM tx (fun a => by simpa [tx] using ht a)
  have hfull' := full_termRetained N P hκ' M' hM' sy (fun a => by simpa [sy] using hs a)
  simpa only [hfull, hfull'] using hC

/-- The restricted placement relation is exactly equality of the corresponding projected
diagrams, tested over all eligible presentations. -/
theorem NaturalPresentation.retainedPlacementRel_iff_projected
    {fs : C.template.FiniteSupport} {Adm : ∀ (J : Type u) [LinearOrder J], Prop}
    (N : NaturalPresentation C fs Adm) (P : SchemeProjection C D) (hP : P.Comparison)
    {I I' : Type u} [LinearOrder I] [LinearOrder I'] {γ : Type u}
    (t : γ → SupportTerm (RetainedLabel P fs) (fun l => fs.arity (P.vmap l.1) l.2) I)
    (s : γ → SupportTerm (RetainedLabel P fs) (fun l => fs.arity (P.vmap l.1) l.2) I') :
    (retainedPlacementRel N P).R t s ↔
      N.ProjectedNatDiag P
        (fun a => retainedTermMap P (t a)) (fun a => retainedTermMap P (s a))
        (fun a => ⟨(t a).label.1, rfl⟩) (fun a => ⟨(s a).label.1, rfl⟩) := by
  change N.NatDiag
    (fun a => retainedTermMap P (t a)) (fun a => retainedTermMap P (s a)) ↔ _
  exact ⟨
    fun h κ κ' hκ hκ' M M' _ _ _ _ _ _ hM hM' hγκ hγκ' e e' =>
      N.natDiag_projected P hP
        (fun a => retainedTermMap P (t a))
        (fun a => retainedTermMap P (s a))
        (fun a => ⟨(t a).label.1, rfl⟩)
        (fun a => ⟨(s a).label.1, rfl⟩)
        hκ hκ' M M' hM hM' hγκ hγκ' e e' h,
    fun h => N.natDiag_of_projected (P := P) (hP := hP)
      (t := fun a => retainedTermMap P (t a))
      (s := fun a => retainedTermMap P (s a))
      (ht := fun a => ⟨(t a).label.1, rfl⟩)
      (hs := fun a => ⟨(s a).label.1, rfl⟩) h⟩

end General

end AEC

end
