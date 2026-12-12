module

public import AEC.Section8.infra_84_tail
public import AEC.Section8.Lemma83GeneralChartsT
public import AEC.Section7.GeneralDesignatedTesting

@[expose] public section

namespace AEC

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
  {W : WorkingScheme K S} {P : StationaryPrescription K S W}

namespace Lemma83Data

variable (D : Lemma83Data W P) (fs : D.template.FiniteSupport)

abbrev StripLabel := Σ v, fs.Lab v
abbrev stripArity (l : D.StripLabel fs) := fs.arity l.1 l.2

/-- Evaluate both sorts in the *same* upper object. An X label is read across
the specified inclusion; it is not an unrelated choice of a Y representative. -/
def stripOcc {I : Type u} [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ D.T) (t : SupportTerm (D.StripLabel fs) (D.stripArity fs) I) :
    Occurrence K S (W.asSystem (D.val I hI).hμ (D.val I hI).Y) := by
  obtain ⟨⟨v, l⟩, pos, inc⟩ := t
  cases v with
  | inl v =>
    exact (D.val I hI).incl.mapOcc ⟨v, D.eX I hI v (fs.realize _ ⟨l, pos, inc⟩)⟩
  | inr v => exact ⟨v, D.eY I hI v (fs.realize _ ⟨l, pos, inc⟩)⟩

theorem stripOcc_surjective {I : Type u} [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ D.T) : Function.Surjective (D.stripOcc fs hI) := by
  rintro ⟨v, x⟩
  obtain ⟨t, ht⟩ := fs.realize_surjective (Sum.inr v) ((D.eY I hI v).symm x)
  refine ⟨⟨⟨Sum.inr v, t.label⟩, t.pos, t.increasing⟩, ?_⟩
  exact Sigma.ext rfl (heq_of_eq ((congrArg (D.eY I hI v) ht).trans
    ((D.eY I hI v).apply_symm_apply x)))

/-- Reading a strip term commutes with the marked-pair arrow induced by an
order embedding, including X labels read through the inclusion. -/
theorem stripOcc_along {I J : Type u} [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    [LinearOrder J] [WellFoundedLT J] [Nonempty J] (hI : #I ∈ D.T) (hJ : #J ∈ D.T)
    (f : I ↪o J) (a : MarkedArrow K S W P (D.val I hI) (D.val J hJ))
    (hX : ∀ v x, a.onX.onVertex v (D.eX I hI v x) =
      D.eX J hJ v ((D.template.onOrder f).onVertex (Sum.inl v) x))
    (hY : ∀ v x, a.onY.onVertex v (D.eY I hI v x) =
      D.eY J hJ v ((D.template.onOrder f).onVertex (Sum.inr v) x))
    (t : SupportTerm (D.StripLabel fs) (D.stripArity fs) I) :
    a.onY.mapOcc (D.stripOcc fs hI t) =
      D.stripOcc fs hJ (SupportTerm.along f t) := by
  obtain ⟨⟨v, l⟩, pos, inc⟩ := t
  cases v with
  | inl v =>
    change (SystemArrow.comp (D.val I hI).incl a.onY).mapOcc
        ⟨v, D.eX I hI v (fs.realize _ ⟨l, pos, inc⟩)⟩ = _
    rw [a.comm]
    change (D.val J hJ).incl.mapOcc
        ⟨v, a.onX.onVertex v (D.eX I hI v (fs.realize _ ⟨l, pos, inc⟩))⟩ =
      (D.val J hJ).incl.mapOcc
        ⟨v, D.eX J hJ v (fs.realize _ ⟨l, f ∘ pos, f.strictMono.comp inc⟩)⟩
    apply congrArg (D.val J hJ).incl.mapOcc
    apply congrArg (fun x => (⟨v, x⟩ :
      Occurrence K S (W.asSystem (D.val J hJ).hμ (D.val J hJ).X)))
    rw [hX]
    exact congrArg (D.eX J hJ v) (fs.realize_map f (Sum.inl v) ⟨l, pos, inc⟩)
  | inr v =>
    change (⟨v, a.onY.onVertex v (D.eY I hI v (fs.realize _ ⟨l, pos, inc⟩))⟩ :
      Occurrence K S (W.asSystem (D.val J hJ).hμ (D.val J hJ).Y)) =
      ⟨v, D.eY J hJ v (fs.realize _ ⟨l, f ∘ pos, f.strictMono.comp inc⟩)⟩
    apply congrArg (fun x => (⟨v, x⟩ :
      Occurrence K S (W.asSystem (D.val J hJ).hμ (D.val J hJ).Y)))
    rw [hY]
    exact congrArg (D.eY J hJ v) (fs.realize_map f (Sum.inr v) ⟨l, pos, inc⟩)

/-- A bounded joint list is preserved when all its positions move along an
order embedding between eligible well-orders. -/
theorem stripDiagram_along {I J : Type u} [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    [LinearOrder J] [WellFoundedLT J] [Nonempty J] (hI : #I ∈ D.T) (hJ : #J ∈ D.T)
    (f : I ↪o J) {γ : Type u} (t : γ → SupportTerm (D.StripLabel fs) (D.stripArity fs) I)
    (hγI : #γ < #I) (hγJ : #γ < #J) :
    W.DiagramEq (X := (D.val I hI).Y) (Y := (D.val J hJ).Y)
      (D.stripOcc fs hI ∘ t) (D.stripOcc fs hJ ∘ fun i => SupportTerm.along f (t i)) := by
  obtain ⟨a, hX, hY⟩ := D.arrows I J f hI hJ
  have h := W.diagram_preserved (D.val I hI).Y (D.val J hJ).Y a.onY a.onY_arrow
    (D.stripOcc fs hI ∘ t) (by simpa [(D.values I hI).1] using hγI)
    (by simpa [(D.values J hJ).1] using hγJ)
  convert h using 1
  funext i
  exact (D.stripOcc_along fs hI hJ f a hX hY (t i)).symm

/-- Y labels use only the old segment. X labels may use all of `H'`,
since the second parameter object is the entire `A_{H'}`. -/
def stripParts : Set (Set (D.StripLabel fs) × Set (Fin 2)) :=
  {({l | l.1.isRight}, {0}), ({l | l.1.isLeft}, Set.univ)}

/-- The reusable Lemma 8.3 certificate. It mentions neither a layout nor a candidate:
bounded lists of doubled-template terms compute actual upper-object diagrams. -/
structure StripLanguage (D : Lemma83Data W P) where
  fs : D.template.FiniteSupport
  rel : NatRel (D.StripLabel fs) (D.stripArity fs)
  diagram : ∀ {I J : Type u} [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    [LinearOrder J] [WellFoundedLT J] [Nonempty J] (hI : #I ∈ D.T) (hJ : #J ∈ D.T)
    {γ : Type u} (t : γ → SupportTerm _ (D.stripArity fs) I)
    (s : γ → SupportTerm _ (D.stripArity fs) J), #γ < #I → #γ < #J →
      (rel.R t s ↔ W.DiagramEq (X := (D.val I hI).Y) (Y := (D.val J hJ).Y)
        (D.stripOcc fs hI ∘ t) (D.stripOcc fs hJ ∘ s))

end Lemma83Data

/-- The retained doubled template has positive-arity finite support on arbitrary linear orders.
The constructor uses `FbT`, but the retained provenance currently identifies
only its X chart on eligible well-orders; well-orders do not cover arbitrary
linear orders. Positive arity allows translation even over the empty order. -/
theorem infra_84_source_strip_finite_support [CategoricalUnbounded K]
    {DD : DistinguishedData W} (source : Infra84TailData W P DD)
    (hpack : IsWorkingPackage W) (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso) :
    ∃ fs : (source.toLemma83Data hpack harr hiso).template.FiniteSupport,
      ∀ v l, 0 < fs.arity v l := by
  sorry

/-- The Y chart's natural presentation, restricted to the source tail. -/
noncomputable def infra_84_source_strip_y_presentation {DD : DistinguishedData W}
    (source : Infra84TailData W P DD) :=
  (Charts83G.chPullNaturalPresentationT source.source.hulls 1 source.source.samples.fs
    source.source.samples.pres source.source.data.T source.source.data.hT
    (fun μ hμ => (source.source.data.hTL μ hμ).2.1)).toNaturalPresentation

/-- Translate doubled-template labels to Y-chart terms, naturally in the
horizontal order. The X case must include the template's X-to-Y edge. -/
structure Infra84StripTranslation (D : Lemma83Data W P) (fs : D.template.FiniteSupport)
    {Tm : TermTemplate K S} (ys : Tm.FiniteSupport) where
  term : ∀ {I : Type u} [LinearOrder I],
    SupportTerm (D.StripLabel fs) (D.stripArity fs) I →
      SupportTerm (General.SigLab (W := W.withTemplate Tm) ys)
        (General.sigArity (W := W.withTemplate Tm) ys) I
  along : ∀ {I J : Type u} [LinearOrder I] [LinearOrder J] (f : I ↪o J)
    (t : SupportTerm (D.StripLabel fs) (D.stripArity fs) I),
    term (SupportTerm.along f t) = SupportTerm.along f (term t)

/-- Pull a natural relation back along a natural translation of individual terms. -/
def Infra84StripTranslation.pullRel {D : Lemma83Data W P} {fs : D.template.FiniteSupport}
    {Tm : TermTemplate K S} {ys : Tm.FiniteSupport} (tr : Infra84StripTranslation D fs ys)
    (rel : NatRel (General.SigLab (W := W.withTemplate Tm) ys)
      (General.sigArity (W := W.withTemplate Tm) ys)) :
    NatRel (D.StripLabel fs) (D.stripArity fs) where
  R t s := rel.R (fun i => tr.term (t i)) (fun i => tr.term (s i))
  of_along t s e e' h := by
    apply rel.of_along (fun i => tr.term (t i)) (fun i => tr.term (s i)) e e'
    simpa only [tr.along] using h
  along t s e e' h := by
    have h' := rel.along (fun i => tr.term (t i)) (fun i => tr.term (s i)) e e' h
    simpa only [tr.along] using h'
  reindex t s ι h := rel.reindex (fun i => tr.term (t i)) (fun i => tr.term (s i)) ι h

/-- Every well-order is padded by its entire underlying set. -/
theorem infra_84_wellOrder_padded (I : Type u) [LinearOrder I] [WellFoundedLT I] :
    IsPadded I :=
  ⟨⟨Set.univ, Cardinal.mk_univ, subtype_wf_of_isWF (Set.isWF_univ_iff.2 wellFounded_lt)⟩⟩

/-- On each eligible well-order the translation is realized by a permitted
arrow from the actual upper object to the Y-chart presentation. -/
def Infra84StripRealizes [CategoricalUnbounded K]
    {DD : DistinguishedData W} (source : Infra84TailData W P DD)
    (hpack : IsWorkingPackage W) (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso)
    (fs : (source.toLemma83Data hpack harr hiso).template.FiniteSupport)
    (tr : Infra84StripTranslation (source.toLemma83Data hpack harr hiso) fs
      (Charts83G.chPullFST source.source.hulls 1 source.source.samples.fs)) : Prop :=
  ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ (source.toLemma83Data hpack harr hiso).T),
    let D := source.toLemma83Data hpack harr hiso
    let N := infra_84_source_strip_y_presentation source
    letI : Fact (IsPadded I) := ⟨infra_84_wellOrder_padded I⟩
    ∃ a : SystemArrow K S (W.asSystem (D.val I hI).hμ (D.val I hI).Y)
        (W.asSystem (D.hT.1 hI) (N.pres hI I rfl)),
      W.permitted (X := (D.val I hI).Y) (Y := N.pres hI I rfl) a ∧
      ∀ t, a.mapOcc (D.stripOcc fs hI t) = N.occ hI I rfl (tr.term t)

/-- Retain both the natural term translation and its realization in the actual
Y objects. The construction currently exports only X-side chart provenance.
The X-to-Y term representation lemmas apply to the concrete charts, but the
retained template and its Y reading still need to be connected to those charts. -/
theorem infra_84_source_strip_translation [CategoricalUnbounded K]
    {DD : DistinguishedData W} (source : Infra84TailData W P DD)
    (hpack : IsWorkingPackage W) (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso)
    (fs : (source.toLemma83Data hpack harr hiso).template.FiniteSupport)
    (hpositive : ∀ v l, 0 < fs.arity v l) :
    ∃ tr : Infra84StripTranslation (source.toLemma83Data hpack harr hiso) fs
      (Charts83G.chPullFST source.source.hulls 1 source.source.samples.fs),
      Infra84StripRealizes source hpack harr hiso fs tr := by
  sorry

/-- Calibrate a bounded joint list in the actual upper object against the
translated list in the concrete Y-chart presentation. This is a joint diagram
statement, including X terms read through the inclusion. -/
theorem infra_84_source_strip_reading [CategoricalUnbounded K]
    {DD : DistinguishedData W} (source : Infra84TailData W P DD)
    (hpack : IsWorkingPackage W) (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso)
    (fs : (source.toLemma83Data hpack harr hiso).template.FiniteSupport)
    (tr : Infra84StripTranslation (source.toLemma83Data hpack harr hiso) fs
      (Charts83G.chPullFST source.source.hulls 1 source.source.samples.fs))
    (htr : Infra84StripRealizes source hpack harr hiso fs tr)
    {I : Type u} [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ (source.toLemma83Data hpack harr hiso).T)
    {γ : Type u} (t : γ → SupportTerm _ ((source.toLemma83Data hpack harr hiso).stripArity fs) I)
    (hγ : #γ < #I) :
    let D := source.toLemma83Data hpack harr hiso
    let N := infra_84_source_strip_y_presentation source
    letI : Fact (IsPadded I) := ⟨infra_84_wellOrder_padded I⟩
    W.DiagramEq (X := (D.val I hI).Y) (Y := N.pres hI I rfl)
      (D.stripOcc fs hI ∘ t) (fun i => N.occ hI I rfl (tr.term (t i))) := by
  let _ : Fact (IsPadded I) := ⟨infra_84_wellOrder_padded I⟩
  obtain ⟨a, ha, hterm⟩ := htr I hI
  have hd := W.diagram_preserved _ _ a ha
    ((source.toLemma83Data hpack harr hiso).stripOcc fs hI ∘ t)
    (by simpa [((source.toLemma83Data hpack harr hiso).values I hI).1] using hγ) hγ
  have heq : (fun i => a.mapOcc ((source.toLemma83Data hpack harr hiso).stripOcc fs hI (t i))) =
      (fun i => (infra_84_source_strip_y_presentation source).occ hI I rfl (tr.term (t i))) :=
    funext fun i => hterm (t i)
  change W.DiagramEq _ _ _ (fun i => a.mapOcc
    ((source.toLemma83Data hpack harr hiso).stripOcc fs hI (t i))) at hd
  rw [heq] at hd
  exact hd

/-- Calibration may be performed after moving the whole joint list along an
order embedding, without changing its diagram in the actual upper object. -/
theorem infra_84_source_strip_reading_along [CategoricalUnbounded K]
    {DD : DistinguishedData W} (source : Infra84TailData W P DD)
    (hpack : IsWorkingPackage W) (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso)
    (fs : (source.toLemma83Data hpack harr hiso).template.FiniteSupport)
    (tr : Infra84StripTranslation (source.toLemma83Data hpack harr hiso) fs
      (Charts83G.chPullFST source.source.hulls 1 source.source.samples.fs))
    (htr : Infra84StripRealizes source hpack harr hiso fs tr)
    {I J : Type u} [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    [LinearOrder J] [WellFoundedLT J] [Nonempty J]
    (hI : #I ∈ (source.toLemma83Data hpack harr hiso).T)
    (hJ : #J ∈ (source.toLemma83Data hpack harr hiso).T) (f : I ↪o J)
    {γ : Type u} (t : γ → SupportTerm _ ((source.toLemma83Data hpack harr hiso).stripArity fs) I)
    (hγI : #γ < #I) (hγJ : #γ < #J) :
    let D := source.toLemma83Data hpack harr hiso
    let N := infra_84_source_strip_y_presentation source
    letI : Fact (IsPadded J) := ⟨infra_84_wellOrder_padded J⟩
    W.DiagramEq (X := (D.val I hI).Y) (Y := N.pres hJ J rfl)
      (D.stripOcc fs hI ∘ t)
      (fun i => N.occ hJ J rfl (SupportTerm.along f (tr.term (t i)))) := by
  have hmove := (source.toLemma83Data hpack harr hiso).stripDiagram_along fs hI hJ f t hγI hγJ
  have hread := infra_84_source_strip_reading source hpack harr hiso fs tr htr hJ
    (fun i => SupportTerm.along f (t i)) hγJ
  simp only [tr.along] at hread
  exact W.diagram_trans _ _ _ _ _ _ hmove hread

/-- Assemble the strip language from the source's finite support, natural
translation into the Y chart, and bounded joint-diagram calibration. -/
theorem infra_84_source_strip_language [CategoricalUnbounded K]
    {DD : DistinguishedData W} (source : Infra84TailData W P DD)
    (hpack : IsWorkingPackage W) (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso) :
    Nonempty (source.toLemma83Data hpack harr hiso).StripLanguage := by
  obtain ⟨fs, hpositive⟩ := infra_84_source_strip_finite_support source hpack harr hiso
  obtain ⟨tr, htr⟩ := infra_84_source_strip_translation source hpack harr hiso fs hpositive
  let D := source.toLemma83Data hpack harr hiso
  let N := infra_84_source_strip_y_presentation source
  refine ⟨⟨fs, tr.pullRel N.natRel, ?_⟩⟩
  intro I J _ _ _ _ _ _ hI hJ γ t s hγI hγJ
  let _ : Fact (IsPadded I) := ⟨infra_84_wellOrder_padded I⟩
  let _ : Fact (IsPadded J) := ⟨infra_84_wellOrder_padded J⟩
  have hreadI := infra_84_source_strip_reading_along source hpack harr hiso fs tr htr
    hI hI (OrderIso.refl I).toOrderEmbedding t hγI hγI
  have hreadJ := infra_84_source_strip_reading_along source hpack harr hiso fs tr htr
    hJ hJ (OrderIso.refl J).toOrderEmbedding s hγJ hγJ
  simp only [SupportTerm.along_refl] at hreadI hreadJ
  change N.NatDiag (fun i => tr.term (t i)) (fun i => tr.term (s i)) ↔ _
  constructor
  · intro hn
    have hn' := hn hI hJ I J rfl rfl hγI hγJ
      (OrderIso.refl I).toOrderEmbedding (OrderIso.refl J).toOrderEmbedding
    simp only [SupportTerm.along_refl] at hn'
    exact W.diagram_trans _ _ _ _ _ _ hreadI
      (W.diagram_trans _ _ _ _ _ _ hn' (W.diagram_symm _ _ _ _ hreadJ))
  · intro hd
    have hn' := W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ hreadI)
      (W.diagram_trans _ _ _ _ _ _ hd hreadJ)
    apply N.natDiag_of_diagramEq (fun i => tr.term (t i)) (fun i => tr.term (s i))
      hI hJ I J rfl rfl hγI hγJ
      (OrderIso.refl I).toOrderEmbedding (OrderIso.refl J).toOrderEmbedding
    simp only [SupportTerm.along_refl]
    change W.DiagramEq (X := N.pres hI I rfl) (Y := N.pres hJ J rfl)
      (fun i => N.occ hI I rfl (tr.term (t i)))
      (fun i => N.occ hJ J rfl (tr.term (s i)))
    exact hn'

end AEC
