module

public import AEC.Section8.Infra_84_Part1
public import AEC.Section8.Lemma84Layout
public import AEC.Section7.Infra_72
public import AEC.Section5.PackageClauses
public import AEC.Section5.NamedWorkingScheme
public import AEC.Section6.General615
public import AEC.Section8.Lemma84Route

@[expose] public section
/-! ### From infra_84_raw_question_chart -/
section
namespace AEC

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
  {W : WorkingScheme K S} {P : StationaryPrescription K S W} {F : Infra84Frame W P}

namespace Infra84Built

variable (B : Infra84Built F)

abbrev Tag := Occurrence K S (W.asSystem F.M.hμ F.M.Y) ⊕ Occurrence K S (W.asSystem B.base.hμ B.AH)
abbrev readRaw : B.Tag → Occurrence K S (W.asSystem B.base.hμ B.base.Y) :=
  Sum.elim (B.presIso.onY.comp B.step.onY).mapOcc B.base.incl.mapOcc
abbrev readT : B.Tag → Occurrence K S (W.asSystem F.hμ F.Tt) :=
  Sum.elim F.uT.mapOcc (F.cT.mapOcc ∘ B.jAH.mapOcc)
abbrev readT' : B.Tag → Occurrence K S (W.asSystem F.hμ F.Tt') :=
  Sum.elim (F.uT'.mapOcc ∘ F.iso.onY.mapOcc) (F.cT'.mapOcc ∘ B.jAH.mapOcc)

end Infra84Built

/-- Split the indices, not the range: equal occurrences and repetitions are retained. -/
theorem infra84_split_tags {U A β : Type u} (r : β → U ⊕ A) :
    ∃ (L R : Type u) (u : L → U) (z : R → A) (e : β ≃ L ⊕ R),
      ∀ i, r i = Sum.map u z (e i) := by
  classical
  let p := fun i => (r i).isLeft = true
  let e := Equiv.sumCompl p
  let u := fun i : Subtype p => (r i.val).getLeft i.property
  let z := fun i : {i // ¬p i} => (r i.val).getRight (by
    have h := i.property
    change ¬ (r i.val).isLeft = true at h
    generalize r i.val = s at h ⊢
    cases s <;> simp_all)
  refine ⟨_, _, u, z, e.symm, ?_⟩
  intro i
  obtain ⟨j, rfl⟩ := e.surjective i
  rw [e.symm_apply_apply]
  cases j with
  | inl j => exact (Sum.inl_getLeft _ _).symm
  | inr j => exact (Sum.inr_getRight _ _).symm

/-- Bounded parameter readings agree with the raw host in both ambients. Strip
the mark only after comparing the joint lists; no pointwise equality of layout maps is needed. -/
theorem Infra84Built.tagged_raw_diagrams [CategoricalUnbounded K] (B : Infra84Built F)
    (hpack : IsWorkingPackage W) (hTA : P.TiedAlongGeneral) (hc : B.Compares)
    {β : Type u} (r : β → B.Tag) (hβ : #β < F.ν) :
    W.DiagramEq (X := F.Tt) (Y := B.base.Y) (B.readT ∘ r) (B.readRaw ∘ r) ∧
    W.DiagramEq (X := F.Tt') (Y := B.base.Y) (B.readT' ∘ r) (B.readRaw ∘ r) := by
  obtain ⟨L, R, u, z, e, he⟩ := infra84_split_tags r
  have hsum : #L + #R < F.ν := by simpa using (mk_congr e ▸ hβ : #(L ⊕ R) < F.ν)
  have hL := (self_le_add_right _ _).trans_lt hsum
  have hR := (self_le_add_left _ _).trans_lt hsum
  have hraw := infra_84_bounded_raw_layout_transfer hpack hTA B u hL z hR
  have hback := W.diagram_symm _ _ _ _ hraw
  have hd := hc u hL z hR
  let f : β → (L ⊕ F.M.bIdx) ⊕ R := Sum.map Sum.inl id ∘ e
  have hinj : Function.Injective f :=
    (Sum.map_injective.mpr ⟨Sum.inl_injective, Function.injective_id⟩).comp e.injective
  constructor
  · have h := W.diagramEq_precomp _ _ _ _ f hinj (W.diagram_trans _ _ _ _ _ _ hd.2.2.1 hback)
    apply infra_613s_diagramEq_of_eq h <;> intro i <;> simp only [Function.comp_apply, he i, f]
      <;> cases e i <;> rfl
  · have h := W.diagramEq_precomp _ _ _ _ f hinj (W.diagram_trans _ _ _ _ _ _ hd.2.2.2 hback)
    apply infra_613s_diagramEq_of_eq h <;> intro i <;> simp only [Function.comp_apply, he i, f]
      <;> cases e i <;> rfl

private theorem strip_colour (B : Infra84Built F) :
    let _ := B.linH'; let _ := B.linH
    ∃ c : B.H' → Fin 2, Monotone c ∧ ∀ x, c x = 0 ↔ x ∈ Set.range B.stripEmb := by
  let _ := B.linH'; let _ := B.linH
  let side : stripAppend B.H (RetFiber F.M.μ) → Fin 2 :=
    fun x => (ofLex x).elim (fun _ => 0) (fun _ => 1)
  have hm : Monotone side := by
    intro x y
    change toLex (ofLex x) ≤ toLex (ofLex y) →
      (ofLex x).elim (fun _ => (0 : Fin 2)) (fun _ => 1) ≤
      (ofLex y).elim (fun _ => (0 : Fin 2)) (fun _ => 1)
    generalize ofLex x = a; generalize ofLex y = b
    cases a <;> cases b <;> intro h <;> simp only [Sum.elim_inl, Sum.elim_inr]
      <;> first | decide | exact (Sum.Lex.not_inr_le_inl h).elim
  refine ⟨side ∘ B.stripDecomp, hm.comp B.stripDecomp.monotone, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    change (ofLex (B.stripDecomp x)).elim _ _ = 0 at hx
    cases he : ofLex (B.stripDecomp x) with
    | inl i =>
      refine ⟨i, B.stripDecomp.injective ?_⟩
      rw [B.stripEmb_decomp]
      exact congrArg toLex he.symm
    | inr i => simp [he] at hx
  · rintro ⟨i, rfl⟩
    simp only [Function.comp_apply, B.stripEmb_decomp]; rfl

private theorem tag_ext (B : Infra84Built F) {x y : B.Tag}
    (hk : x.isLeft = y.isLeft) (he : B.readRaw x = B.readRaw y) : x = y := by
  cases x <;> cases y
  · exact congrArg Sum.inl ((B.presIso.onY.comp B.step.onY).mapOcc_injective he)
  · contradiction
  · contradiction
  · exact congrArg Sum.inr (B.base.incl.mapOcc_injective he)

/-- In the full raw chart, designated terms have tagged readings and every tagged
entry has a designated representative. The sort of the label fixes the tag even
when the two raw arrows have overlapping images. -/
private theorem full_raw_readings (B : Infra84Built F) (C : B.D.StripLanguage)
    (hs : B.HasTemplateStep) (c : B.H' → Fin 2)
    (hcol : ∀ x, c x = 0 ↔ x ∈ Set.range B.stripEmb) :
    let _ := B.linH'; let _ := B.wfH'; let _ := B.neH'
    let term := SupportTerm _ (B.D.stripArity C.fs) B.H'
    let ok := fun (x : B.Tag) (t : term) =>
      x.isLeft = t.label.1.isRight ∧ B.readRaw x = B.D.stripOcc C.fs B.hH' t
    (∀ t : term, Designated (B.D.stripParts C.fs) c t → ∃ x, ok x t) ∧
      ∀ x, ∃ t : term, Designated (B.D.stripParts C.fs) c t ∧ ok x t := by
  let _ := B.linH; let _ := B.wfH; let _ := B.neH
  let _ := B.linH'; let _ := B.wfH'; let _ := B.neH'
  dsimp only
  have ranges := infra84_canonical_two_leg_ranges B.D B.hH B.hH' B.stripEmb
    B.presIso B.presY B.step hs.2
  constructor
  · rintro ⟨⟨v,l⟩, pos, inc⟩ ⟨part, hp, hl, hpos⟩
    cases v with
    | inl v =>
      exact ⟨.inr ⟨v, B.D.eX _ B.hH' v (C.fs.realize _ ⟨l,pos,inc⟩)⟩, rfl, rfl⟩
    | inr v =>
      rcases Set.mem_insert_iff.mp hp with rfl | hp
      · choose pre hpre using fun k => (hcol (pos k)).mp (hpos k)
        let s : SupportTerm (C.fs.Lab (Sum.inr v)) (C.fs.arity _) B.H := ⟨l, pre,
          fun i j hij => B.stripEmb.lt_iff_lt.mp (by rw [hpre, hpre]; exact inc hij)⟩
        obtain ⟨u, hu⟩ := ranges.2.1 v (C.fs.realize _ s)
        refine ⟨.inl ⟨v,u⟩, rfl, Sigma.ext rfl (heq_of_eq ?_)⟩
        change (B.presIso.onY.comp B.step.onY).onVertex v u =
          B.D.eY B.H' B.hH' v (C.fs.realize _ ⟨l,pos,inc⟩)
        apply hu.trans
        apply congrArg (B.D.eY _ B.hH' v)
        apply (C.fs.realize_map B.stripEmb _ s).trans
        exact congrArg (C.fs.realize _) (SupportTerm.ext_of_label_eq rfl hpre)
      · obtain rfl := Set.mem_singleton_iff.mp hp
        contradiction
  · rintro (⟨v,u⟩ | ⟨v,a⟩)
    · obtain ⟨y, hy⟩ := ranges.1 v u
      obtain ⟨s, rfl⟩ := C.fs.realize_surjective _ y
      refine ⟨⟨⟨Sum.inr v,s.label⟩, B.stripEmb ∘ s.pos, B.stripEmb.strictMono.comp s.increasing⟩,
        ⟨_, Set.mem_insert _ _, rfl, fun k => (hcol _).mpr ⟨s.pos k, rfl⟩⟩, rfl, ?_⟩
      exact Sigma.ext rfl (heq_of_eq (hy.trans
        (congrArg (B.D.eY _ B.hH' v) (C.fs.realize_map B.stripEmb _ s))))
    · obtain ⟨y, hy⟩ := B.exists_AH_templateTerm v a
      obtain ⟨s, rfl⟩ := C.fs.realize_surjective _ y
      refine ⟨⟨⟨Sum.inl v,s.label⟩, s.pos, s.increasing⟩,
        ⟨_, Set.mem_insert_of_mem _ (Set.mem_singleton _), rfl, fun _ => trivial⟩, rfl, ?_⟩
      exact congrArg (fun x => B.base.incl.mapOcc ⟨v,x⟩) hy.symm

/-- The local strip chart (aec.tex 3414–3415). Read *every* designated
term of one small support in the raw host, including representatives of the
given question. There are no candidates, ambient diagrams or testing bound here. -/
theorem infra_84_raw_question_readings (B : Infra84Built F) (C : B.D.StripLanguage)
    (hs : B.HasTemplateStep) (hlab : #(B.D.StripLabel C.fs) < F.ν) (h0 : ℵ₀ < F.ν)
    (z : F.questC → Occurrence K S (W.asSystem B.base.hμ B.AH)) :
    let _ := B.linH'; let _ := B.wfH'; let _ := B.neH'
    ∃ (I : Type u) (_ : LinearOrder I) (_ : WellFoundedLT I) (_ : Nonempty I)
      (slot : I ↪o B.H') (κ : I → Fin 2), Monotone κ ∧
      let E := {t : SupportTerm _ (B.D.stripArity C.fs) I // Designated (B.D.stripParts C.fs) κ t}
      #E < F.ν ∧ ∃ (r : E → B.Tag) (q : F.questU ⊕ F.questC → E),
        (∀ t, B.readRaw (r t) = B.D.stripOcc C.fs B.hH' (SupportTerm.along slot t.val)) ∧
        ∀ i, r (q i) = Sum.map F.ZU z i := by
  classical
  let _ := B.linH'; let _ := B.wfH'; let _ := B.neH'
  obtain ⟨c, hm, hc⟩ := strip_colour B
  obtain ⟨hread, hrep⟩ := full_raw_readings B C hs c hc
  choose s hdes hsval using fun i => hrep (Sum.map F.ZU z i)
  let I := PlacementRel.paramSupport s Set.univ
  let slot := OrderEmbedding.subtype (· ∈ I)
  let κ := c ∘ slot
  have hI : I.Nonempty := ⟨Classical.arbitrary _, Or.inl rfl⟩
  let _ : Nonempty I := hI.to_subtype
  have hlen : #(F.questU ⊕ F.questC) < F.ν := by simpa using F.hquest
  have hsize : #I < F.ν :=
    (PlacementRel.mk_paramSupport_le s (le_max_left ℵ₀ #(F.questU ⊕ F.questC))
      (by rw [mk_univ]; exact le_max_right _ _)).trans_lt (max_lt h0 hlen)
  let E := {t : SupportTerm _ (B.D.stripArity C.fs) I // Designated (B.D.stripParts C.fs) κ t}
  have hE : #E < F.ν := by
    let j (t : E) : {s : SupportTerm _ (B.D.stripArity C.fs) I // termSupport s ⊆ Set.univ} :=
      ⟨t.val, Set.subset_univ _⟩
    have hj : Function.Injective j := fun _ _ h =>
      Subtype.ext (congrArg (fun t : {s : SupportTerm _ (B.D.stripArity C.fs) I //
        termSupport s ⊆ Set.univ} => t.val) h)
    have h := (mk_le_of_injective hj).trans (mk_terms_le Set.univ)
    rw [mk_univ] at h
    exact h.trans_lt (max_lt (max_lt hsize hlab) h0)
  choose r hr using fun t : E => hread (SupportTerm.along slot t.val)
    (t.property.along slot (fun _ => rfl))
  have hpos i := PlacementRel.termSupport_subset_paramSupport s (Set.mem_univ i)
  let q (i : F.questU ⊕ F.questC) : E := ⟨(s i).restrict I (hpos i), by
    obtain ⟨p, hp, hl, hk⟩ := hdes i
    exact ⟨p, hp, hl, hk⟩⟩
  refine ⟨I, inferInstance, inferInstance, inferInstance, slot, κ, hm.comp slot.monotone,
    hE, r, q, fun t => (hr t).2, fun i => ?_⟩
  have h := hr (q i)
  have hq : SupportTerm.along slot (q i).val = s i := (s i).along_restrict I (hpos i)
  rw [hq] at h
  exact tag_ext B (h.1.trans (hsval i).1.symm) (h.2.trans (hsval i).2.symm)

end AEC
end

/-! ### From infra_84_questioned_small_test_general -/
section
/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:437-446
- step: Extract a bounded separating test from the questioned disagreement.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
  {W : WorkingScheme K S} {P : StationaryPrescription K S W}

private theorem match_at_level {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {X : W.Object μ hμ} {Y : W.Object ν hν} (hlev : ν = μ)
    {β : Type u} (x : β → Occurrence K S (W.asSystem hμ X))
    (y : β → Occurrence K S (W.asSystem hν Y)) (hβ : #β < μ)
    (hd : W.DiagramEq (X := X) (Y := Y) x y) :
    ∃ f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν Y),
      W.permitted (X := X) (Y := Y) f ∧ ∀ i, f.mapOcc (x i) = y i := by
  subst ν
  obtain ⟨f, hf, he⟩ := (W.diagram_iso X Y x y hβ).mp hd
  exact ⟨f, W.structural_iso _ _ _ hf, fun i => (he i).symm⟩

/-- In a chart already matching the whole designated parameter list, place a
candidate once. The same placement now interprets every bounded subquery. -/
private theorem place_candidate {D : Lemma83Data W P} (C : D.StripLanguage)
    {I J : Type u} [LinearOrder I] [LinearOrder J] [WellFoundedLT J] [Nonempty J]
    (slot : I ↪o J) (hJ : #J ∈ D.T) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X : W.Object μ hμ} (hlev : (D.val J hJ).μ = μ)
    {E α : Type u} (term : E → SupportTerm _ (D.stripArity C.fs) I)
    (x : E → Occurrence K S (W.asSystem hμ X)) (hx : #E < μ)
    (hd : W.DiagramEq (X := X) (Y := (D.val J hJ).Y) x
      (fun i => D.stripOcc C.fs hJ (SupportTerm.along slot (term i))))
    (v : α → Occurrence K S (W.asSystem hμ X)) :
    ∃ t : α → SupportTerm _ (D.stripArity C.fs) J,
      ∀ {β : Type u} (par : β → E), #(α ⊕ β) < μ →
        W.DiagramEq (X := X) (Y := (D.val J hJ).Y) (Sum.elim v (x ∘ par))
          (D.stripOcc C.fs hJ ∘ (⟨J, slot, t⟩ : Placement _ _ I α).joint (term ∘ par)) := by
  obtain ⟨f, hf, he⟩ := match_at_level hlev _ _ hx hd
  choose t ht using fun a => D.stripOcc_surjective C.fs hJ (f.mapOcc (v a))
  refine ⟨t, fun {β} par hlen => ?_⟩
  have h := W.diagram_preserved X _ f hf (Sum.elim v (x ∘ par)) hlen (hlev ▸ hlen)
  apply infra_613s_diagramEq_of_eq h (fun _ => rfl)
  rintro (a | b)
  · exact (ht a).symm
  · exact he (par b)

private theorem small_test_of_readings [CategoricalUnbounded K]
    (hpack : IsWorkingPackage W) (hTA : P.TiedAlongGeneral)
    (D : Lemma83Data W P) (C : D.StripLanguage) {g : Cardinal.{u} → Cardinal.{u}}
    (hg : C.rel.DesignatedTester (D.stripParts C.fs) g)
    (F : Infra84Frame W P) (B : Infra84Built F) (hD : B.D = D)
    (hs : B.HasTemplateStep) (hc : B.Compares) (hμ : F.μ ∈ D.T)
    (h0 : ℵ₀ < F.ν) (hlab : #(D.StripLabel C.fs) < F.ν)
    {σ : Cardinal.{u}} (hinf : ℵ₀ ≤ σ) (hσ : σ < F.ν) (hb : g σ < F.ν)
    {α : Type u} (v : α → Occurrence K S (W.asSystem F.hμ F.Tt))
    (v' : α → Occurrence K S (W.asSystem F.hμ F.Tt')) (hα : #α ≤ σ)
    (hdis : ¬ W.DiagramEq (X := F.Tt) (Y := F.Tt')
      (F.candT v F.ZU F.ZC) (F.candT' v' F.ZU F.ZC)) :
    Nonempty (Infra84QuestionedSmallTest (g σ) F B v v') := by
  classical
  subst D
  let _ := B.linH'; let _ := B.wfH'; let _ := B.neH'
  obtain ⟨z, hz⟩ := infra_84_questioned_C_factor_general B
  obtain ⟨I, linI, wfI, neI, slot, κ, hκ, hE, r, q, hr, hq⟩ :=
    infra_84_raw_question_readings B C hs hlab h0 z
  let E := {t : SupportTerm _ (B.D.stripArity C.fs) I // Designated (B.D.stripParts C.fs) κ t}
  let J := B.H' ⊕ₗ F.μ.ord.ToType
  let pad := sumLexEmbedLeftIncl B.H' F.μ.ord.ToType
  have hJ : #J = F.μ := by
    change #(B.H' ⊕ F.μ.ord.ToType) = _
    rw [mk_sum, lift_id, lift_id, mk_ord_toType, B.hcardH']
    exact add_eq_right (W.eligible_infinite _ F.hμ) F.hνμ.le
  have hm : #J ∈ B.D.T := hJ ▸ hμ
  have hlev := ((B.D.values J hm).1.trans hJ)
  let t := fun i : E => SupportTerm.along slot i.val
  have hνlen : #E < #B.H' := B.hcardH' ▸ hE
  have hμlen : #E < #J := hJ ▸ hE.trans F.hνμ
  have hrefl := (C.diagram B.hH' B.hH' t t hνlen hνlen).mpr (W.diagram_refl _ _)
  have halong := C.rel.along t t (OrderIso.refl B.H').toOrderEmbedding pad hrefl
  simp only [SupportTerm.along_refl] at halong
  have hpad := (C.diagram B.hH' hm _ _ hνlen hμlen).mp halong
  have hraw := infra_613s_diagramEq_of_eq hpad (fun i => (hr i).symm) (fun _ => rfl)
  have hboth := B.tagged_raw_diagrams hpack hTA hc r hE
  let f := slot.trans pad
  obtain ⟨tv, hv⟩ := place_candidate C f hm hlev (Subtype.val : E → _) (B.readT ∘ r)
    (hE.trans F.hνμ) (W.diagram_trans _ _ _ _ _ _ hboth.1 hraw) v
  obtain ⟨tv', hv'⟩ := place_candidate C f hm hlev (Subtype.val : E → _) (B.readT' ∘ r)
    (hE.trans F.hνμ) (W.diagram_trans _ _ _ _ _ _ hboth.2 hraw) v'
  let p : Placement _ _ I α := ⟨J, f, tv⟩
  let p' : Placement _ _ I α := ⟨J, f, tv'⟩
  have interpret {β : Type u} (par : β → E) (hlen : #(α ⊕ β) < F.μ) :
      C.rel.R (p.joint (Subtype.val ∘ par)) (p'.joint (Subtype.val ∘ par)) ↔
      W.DiagramEq (X := F.Tt) (Y := F.Tt')
        (Sum.elim v ((B.readT ∘ r) ∘ par)) (Sum.elim v' ((B.readT' ∘ r) ∘ par)) := by
    have hd := C.diagram hm hm (p.joint (Subtype.val ∘ par)) (p'.joint (Subtype.val ∘ par))
      (hJ ▸ hlen) (hJ ▸ hlen)
    have hl := hv par hlen
    have hh := hv' par hlen
    exact ⟨fun h => W.diagram_trans _ _ _ _ _ _ hl
      (W.diagram_trans _ _ _ _ _ _ (hd.mp h) (W.diagram_symm _ _ _ _ hh)),
      fun h => hd.mpr (W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ hl)
        (W.diagram_trans _ _ _ _ _ _ h hh))⟩
  have len {β : Type u} (hβ : #β < F.ν) : #(α ⊕ β) < F.μ := by
    simpa only [mk_sum, lift_id] using
      (add_lt_of_lt h0.le (hα.trans_lt hσ) hβ).trans F.hνμ
  by_contra hn
  apply hdis
  have hall : C.rel.AgreeOnTerms p p' {t | Designated (B.D.stripParts C.fs) κ t} := by
    apply hg κ hκ σ hinf hα p p'
    intro Y hY hcard β par hp
    let ys : Y → E := fun y => ⟨y.val, hY y.val y.property⟩
    obtain ⟨L, R, u, a, e, he⟩ := infra84_split_tags (r ∘ ys)
    have hbound : #L + #R ≤ g σ := by simpa using (mk_congr e ▸ hcard : #(L ⊕ R) ≤ g σ)
    have hag : W.DiagramEq (X := F.Tt) (Y := F.Tt')
        (F.candT v u (B.jAH.mapOcc ∘ a)) (F.candT' v' u (B.jAH.mapOcc ∘ a)) :=
      by_contra fun h => hn ⟨⟨L, R, u, a, hbound, h⟩⟩
    have hsub := W.diagramEq_precomp _ _ _ _ (Sum.map (id : α → α) e)
      (Sum.map_injective.mpr ⟨Function.injective_id, e.injective⟩) hag
    have hy := (interpret ys (len (hcard.trans_lt hb))).mpr (by
      apply infra_613s_diagramEq_of_eq hsub <;> rintro (i | j)
      · rfl
      · change _ = B.readT ((r ∘ ys) j)
        rw [he, Sum.map_inr]; cases e j <;> rfl
      · rfl
      · change _ = B.readT' ((r ∘ ys) j)
        rw [he, Sum.map_inr]; cases e j <;> rfl)
    have h := C.rel.reindex _ _ (Sum.map (id : α → α) (fun b => (⟨par b, hp b⟩ : Y))) hy
    convert h using 1 <;> (funext i; cases i <;> rfl)
  have hqcard : #(F.questU ⊕ F.questC) < F.ν := by simpa using F.hquest
  have h := (interpret q (len hqcard)).mp (hall (Subtype.val ∘ q) (fun i => (q i).property))
  apply infra_613s_diagramEq_of_eq h <;> rintro (i | (j | k))
  · rfl
  · change B.readT (r (q _)) = _
    rw [hq]; rfl
  · change B.readT (r (q _)) = _
    rw [hq]; exact congrArg F.cT.mapOcc (hz k).symm
  · rfl
  · change B.readT' (r (q _)) = _
    rw [hq]; rfl
  · change B.readT' (r (q _)) = _
    rw [hq]; exact congrArg F.cT'.mapOcc (hz k).symm

/-- First extract one bounded test in the two layout segments (aec.tex 3414–3416). The bound is
the paper's `k(σ)`: it is chosen on a tail before the frame, the built layout `B`, and the
candidates, so it does not depend on `H`, `H'`, `V` or the objects, and `ν` is closed under it
("Close ν under the testing and placement costs for this fixed layout"). The layout `B` is the one
of the paper's proof: it satisfies the comparison clauses `Infra84Built.Compares` (aec.tex
3411–3413, "Lemma 7.2 determines its joint type"), which is what relates the diagrams in `T`, `T'`
to the layout. If the candidates disagree on the questioned test, whose `C`-part is covered by the
layout (`B.hcover`), they disagree on a test with first part in `U` and second part in the built
`A_{H'}` (read in `C` through `B.jAH`), of size at most `k ν σ`. -/
theorem infra_84_questioned_small_test_general
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] (W : WorkingScheme K S)
    {P : StationaryPrescription K S W} {DD : DistinguishedData W}
    (hpack : IsWorkingPackage W) (hTA : P.TiedAlongGeneral)
    {source : Infra84TailData W P DD} (layout : Infra84LayoutTail W P source) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass W.eligible T ∧ T ⊆ layout.T ∧
      ∃ k : Cardinal.{u} → Cardinal.{u} → Cardinal.{u},
        ∀ ν, ν ∈ T → ∀ σ, σ < ν → k ν σ < ν ∧
          ∀ (F : Infra84Frame W P), F.ν = ν → F.μ ∈ T →
            ∀ {α : Type u} (v : α → Occurrence K S (W.asSystem F.hμ F.Tt))
              (v' : α → Occurrence K S (W.asSystem F.hμ F.Tt')), #α ≤ σ →
              ∀ (B : Infra84Built F), B.D = layout.D →
                Infra84Built.HasTemplateStep B → B.Compares →
                ¬ W.DiagramEq (X := F.Tt) (Y := F.Tt')
                  (F.candT v F.ZU F.ZC) (F.candT' v' F.ZU F.ZC) →
                Nonempty (Infra84QuestionedSmallTest (k ν σ) F B v v') := by
  obtain ⟨C⟩ := layout.language
  obtain ⟨g, -, -, hg⟩ := C.rel.exists_designatedTester (layout.D.stripParts C.fs)
  let R := eligibleTail layout.T (Order.succ #(layout.D.StripLabel C.fs))
  have hR := layout.eligible.tail (Order.succ #(layout.D.StripLabel C.fs))
  obtain ⟨Cl⟩ := general_levelClosure W hpack R hR
  obtain ⟨T, hT, hsub, hclosed⟩ := General.infra_general_tail_closed_under_subclass hR Cl g
  have hTR {μ} (hμ : μ ∈ T) : μ ∈ R := (hsub hμ).1
  refine ⟨T, hT, fun _ h => (hTR h).1, fun _ σ => g (max σ ℵ₀), ?_⟩
  intro ν hν σ hσ
  have hs := max_lt hσ (hclosed ν hν).1
  have hb := (hclosed ν hν).2 _ (le_max_right σ ℵ₀) hs
  refine ⟨hb, ?_⟩
  intro F hF hμ α v v' hα B hD hstep hc hdis
  subst ν
  exact small_test_of_readings hpack hTA layout.D C hg F B hD hstep hc
    (layout.template_subset (hTR hμ).1) (hclosed _ hν).1 ((Order.lt_succ _).trans_le (hTR hν).2)
    (le_max_right _ _) hs hb v v' (hα.trans (le_max_left _ _)) hdis

end
end AEC
end

/-! ### From infra_84_questioned_bounded_separation_general -/
section
/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:437-446
- step: Assemble the bounded separating test in `U` and `C`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Turn the second segment of the bounded test into actual `C`-parameters.
The map is the layout's existing `A_{H'} → C` arrow, so the factorization is
recorded explicitly rather than inferred from the final disagreement. -/
theorem infra_84_questioned_small_test_C_image_general
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {b : Cardinal.{u}} {F : Infra84Frame W P} {B : Infra84Built F} {α : Type u}
    {v : α → Occurrence K S (W.asSystem F.hμ F.Tt)}
    {v' : α → Occurrence K S (W.asSystem F.hμ F.Tt')}
    (test : Infra84QuestionedSmallTest b F B v v') :
    ∃ ZC' : test.ιAH' → Occurrence K S (W.asSystem F.hμ F.C),
      (∃ z : test.ιAH' → Occurrence K S (W.asSystem B.base.hμ B.AH),
        ∀ i, ZC' i = B.jAH.mapOcc (z i)) ∧
      ¬ W.DiagramEq (X := F.Tt) (Y := F.Tt')
        (F.candT v test.ZU' ZC') (F.candT' v' test.ZU' ZC') := by
  let ZC' := fun i => B.jAH.mapOcc (test.ZAH' i)
  refine ⟨ZC', ⟨test.ZAH', fun _ => rfl⟩, ?_⟩
  simpa [ZC'] using test.hdis

/-- Assemble the bounded test and its `A_{H'} → C` image into the exact witness required by
Lemma 8.4: a joint test from `U` and `C` whose `C`-part factors through the built `A_{H'}`. -/
theorem infra_84_questioned_bounded_separation_general
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {b : Cardinal.{u}} {F : Infra84Frame W P} {B : Infra84Built F} {α : Type u}
    {v : α → Occurrence K S (W.asSystem F.hμ F.Tt)}
    {v' : α → Occurrence K S (W.asSystem F.hμ F.Tt')}
    (test : Infra84QuestionedSmallTest b F B v v') :
    ∃ (ιU' ιC' : Type u)
      (ZU' : ιU' → Occurrence K S (W.asSystem F.M.hμ F.M.Y))
      (ZC' : ιC' → Occurrence K S (W.asSystem F.hμ F.C)),
      #ιU' + #ιC' ≤ b ∧
      (∃ z : ιC' → Occurrence K S (W.asSystem B.base.hμ B.AH),
        ∀ i, ZC' i = B.jAH.mapOcc (z i)) ∧
      ¬ W.DiagramEq (X := F.Tt) (Y := F.Tt')
        (F.candT v ZU' ZC') (F.candT' v' ZU' ZC') := by
  obtain ⟨ZC', hfactor, hdis'⟩ := infra_84_questioned_small_test_C_image_general test
  exact ⟨test.ιU', test.ιAH', test.ZU', ZC', test.hbound, hfactor, hdis'⟩

end
end AEC
end

/-! ### From infra_84_small_witness_general -/
section
/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:448-460
- step: Disagreement on the questioned test yields a small joint test from U and C.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.4 proof, aec.tex 3416): "If the two candidates disagree on the
questioned test, their placed comparisons disagree and yield a witness within that
bound. Its second-part parameters lie in A_{H'}, already embedded into C; its
first-part parameters lie in the original U. This is the required small witness."

The bound is the paper's `k(σ) < ν` (aec.tex 3417 "Close ν under the testing and placement
costs for this fixed layout"): it is chosen on a tail before the frame, the layout and the
candidates, so it is uniform in the objects. The witness is one joint test from `U` and `C`
of size at most `k ν σ` on which `v` and `v'` disagree; its `C`-part factors through the built
`A_{H'} → C`. Tests in `U'` are read by the specified map. This is not `Lemma84Conclusion`
(it concerns one questioned test of a frame, on a tail where the layout is built). -/
theorem infra_84_small_witness_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) (hTA : P.TiedAlongGeneral) {DD : DistinguishedData W}
    (source : Infra84TailData W P DD)
    (layout : Infra84LayoutTail W P source) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass W.eligible T ∧ T ⊆ layout.T ∧
      ∃ k : Cardinal.{u} → Cardinal.{u} → Cardinal.{u},
        ∀ ν, ν ∈ T → ∀ σ, σ < ν → k ν σ < ν ∧
          ∀ (F : Infra84Frame W P), F.ν = ν → F.μ ∈ T →
            ∀ {α : Type u} (v : α → Occurrence K S (W.asSystem F.hμ F.Tt))
              (v' : α → Occurrence K S (W.asSystem F.hμ F.Tt')), #α ≤ σ →
              ¬ W.DiagramEq (X := F.Tt) (Y := F.Tt')
                (F.candT v F.ZU F.ZC) (F.candT' v' F.ZU F.ZC) →
              ∃ (B : Infra84Built F) (ιU' ιC' : Type u)
                (ZU' : ιU' → Occurrence K S (W.asSystem F.M.hμ F.M.Y))
                (ZC' : ιC' → Occurrence K S (W.asSystem F.hμ F.C)),
                #ιU' + #ιC' ≤ k ν σ ∧
                (∃ z : ιC' → Occurrence K S (W.asSystem B.base.hμ B.AH),
                  ∀ i, ZC' i = B.jAH.mapOcc (z i)) ∧
                ¬ W.DiagramEq (X := F.Tt) (Y := F.Tt')
                  (F.candT v ZU' ZC') (F.candT' v' ZU' ZC') := by
  obtain ⟨T, hT, hTsub, k, hk⟩ := infra_84_questioned_small_test_general W hpack hTA layout
  refine ⟨T, hT, hTsub, k, fun ν hν σ hσ => ⟨(hk ν hν σ hσ).1, ?_⟩⟩
  intro F hFν hFμ α v v' hα hdis
  obtain ⟨B, hD, hstep, hB⟩ := layout.built F (hFν ▸ hTsub hν) (hTsub hFμ)
  obtain ⟨test⟩ := (hk ν hν σ hσ).2 F hFν hFμ v v' hα B
    hD hstep (fun u hu _ z hz => hB u hu z hz) hdis
  obtain ⟨ιU', ιC', ZU', ZC', hle, hfac, hdis'⟩ :=
    infra_84_questioned_bounded_separation_general test
  exact ⟨B, ιU', ιC', ZU', ZC', hle, hfac, hdis'⟩

end
end AEC
end

/-! ### From infra_84_determine_general -/
section
/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:401-419
- step: Agreement on tests of size at most k(σ) determines every joint test of size < ν.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.4, aec.tex 3399–3405): for each `σ < ν` there is a bound `k(σ) < ν`,
uniform in the objects, such that comparisons of `v, v'` on joint tests from `U` and `C`
of size at most `k(σ)` determine their comparisons on all such tests of size `< ν`.

Assembly of aec.tex 3415–3416. `k` is the bound of `infra_84_small_witness_general`, chosen on a
tail before the frame and not depending on `H`, `H'`, or `V`. For one questioned test, the
contrapositive of `infra_84_small_witness_general` supplies a disagreeing test of size at most
`k(σ)`; `infra_84_thin_scheme_general` records that this witness still has size `< ν`. -/
theorem infra_84_determine_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD)
    (_hfix : DDFixedPres W DD) (_hiso : P.CommutesWithIso) (_hTA : P.TiedAlongGeneral)
    (_hcompIso : ComponentwiseIso W) (_hElig : EligibleSubclass W.eligible W.eligible)
    (hsub : Infra84Subobject W) (hstrip : Infra84Strip)
    (hembed : Infra84Embed W) (h67 : Infra84Cor67 W) (_hbound : Infra84Bound W) :
    ∃ T, ∃ hE : EligibleSubclass W.eligible T, Lemma84TestingOn W P ⟨hE.1, hE.2.1⟩ := by
  obtain ⟨tail⟩ :=
    infra_84_tail W _hpack _harr _hfix _hiso _hTA _hcompIso _hElig
  obtain ⟨layout⟩ :=
    infra_84_layout_type_general W P _hpack _harr _hfix _hiso _hTA _hcompIso _hElig
      tail hsub hstrip hembed h67
  have hready := tail.ready
  obtain ⟨T, hE, hTsub, k, hk⟩ := infra_84_small_witness_general W P _hpack _hTA tail layout
  have hT : Tail W.eligible T := ⟨hE.1, hE.2.1⟩
  have hTsource : T ⊆ tail.source.data.T := fun _ hμ => layout.source_subset (hTsub hμ)
  have hreadyT := hready.restrict hTsource
  refine ⟨T, hE, k, ?_⟩
  intro ν hν σ hσ
  obtain ⟨hlt, hwitness⟩ := hk ν hν σ hσ
  refine ⟨hlt, ?_⟩
  intro μ hμ hνμ M M' hM hM' iso isoX isoY C Tt Tt' aC aC' cT cT' uT uT'
    haC haC' hcT hcT' huT huT' hfix hsq hsq' hb hb' htypes α v v' hα hAgree
    ιU ιC ZU ZC hbig
  by_contra hdis
  let F : Infra84Frame W P := {
    ν := ν, μ := μ, hν := Tail.mem hT hν, hμ := Tail.mem hT hμ, hνμ := hνμ
    M := M, M' := M', hM := hM, hM' := hM'
    iso := iso, isoX := isoX, isoY := isoY
    C := C, Tt := Tt, Tt' := Tt'
    aC := aC, aC' := aC', cT := cT, cT' := cT', uT := uT, uT' := uT'
    haC := haC, haC' := haC', hcT := hcT, hcT' := hcT', huT := huT, huT' := huT'
    hfix := hfix, hsq := hsq, hsq' := hsq'
    hb := hb, hb' := hb', htypes := htypes
    questU := ιU, questC := ιC, ZU := ZU, ZC := ZC, hquest := hbig
    T := T, hνT := hν, hμT := hμ, ready := hreadyT
  }
  obtain ⟨-, ιU', ιC', ZU', ZC', hle, -, hdis'⟩ :=
    hwitness F rfl hμ v v' hα hdis
  have hclose : #ιU' + #ιC' ≤ k ν σ ∧ #ιU' + #ιC' < ν :=
    ⟨hle, infra_84_thin_scheme_general hle hlt⟩
  exact hdis' (hAgree ZU' ZC' hclose.1)

end
end AEC
end

/-! ### From infra_84_core -/
section
/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:401-406
- step: For each σ < ν there is a bound k(σ) < ν, uniform in these objects, with the following property.
- excerpt: For each σ < ν there is a bound k(σ) < ν, uniform in these objects, with the following property. If v ∈ T and v' ∈ T' have length at most σ, their comparisons on joint tests from U and C of total size at most k(σ) determine their comparisons on all such tests of total size < ν. Tests in U' are read by the specified map.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): the standing hypotheses of Lemma 8.3
(`hfix`, `hTA`, `hcompIso`, `hElig`, `[CategoricalUnbounded K]`; aec.tex 3301, 3303), because the proof
presents the pair by Lemma 8.3 (aec.tex 3407 "Present (A, U, b) as F^b(H)"). -/
theorem infra_84_testing_subclass {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hfix : DDFixedPres W DD) (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (hcompIso : ComponentwiseIso W) (hElig : EligibleSubclass W.eligible W.eligible) :
    ∃ T, ∃ hE : EligibleSubclass W.eligible T, Lemma84TestingOn W P ⟨hE.1, hE.2.1⟩ := by
  exact infra_84_determine_general W P hpack harr hfix hiso hTA hcompIso hElig
    (infra_84_subobject_general W hpack)
    (infra_84_strip_general : Infra84Strip.{u})
    (infra_84_embed_general W hpack)
    (infra_84_cor67_general W hpack)
    (infra_84_bound_general W hpack)


end
end AEC
end
