module

public import AEC.Section8.infra_84_questioned_C_factor_general
public import AEC.Section8.infra_84_second_leg_terms_general
public import AEC.Section8.infra_84_constructor_chart_terms_general
public import AEC.Section7.infra_72_testing_tail
public import AEC.Section7.infra_79s_id_testing

/-!
- support for Lemma 8.4's questioned small-test extraction.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The comparison clauses of the layout (aec.tex 3411–3413): for bounded `u` from `U` and `z` from
`A_{H'}`, the joint `(u, b, z)` inside `T` and inside `T'` has the type, and the diagram, of the same
list in layout (8) inside `U_{H'}`. This is exactly what `Infra84LayoutTail.built` provides for the
layout `B`; it is the only link between `B` and the ambients `T`, `T'`. -/
def Infra84Built.Compares {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {F : Infra84Frame W P}
    (B : Infra84Built F) : Prop :=
  ∀ {ι : Type u} (u : ι → Occurrence K S (W.asSystem F.M.hμ F.M.Y)), #ι < F.ν →
    ∀ {β : Type u} (z : β → Occurrence K S (W.asSystem B.base.hμ B.AH)), #β < F.ν →
      SameGaloisType (B.jointT u z) (B.jointUH u z) (Equiv.refl _) (Equiv.refl _) ∧
      SameGaloisType (B.jointT' u z) (B.jointUH u z) (Equiv.refl _) (Equiv.refl _) ∧
      W.DiagramEq (X := F.Tt) (Y := B.UH) (B.jointT u z).val (B.jointUH u z).val ∧
      W.DiagramEq (X := F.Tt') (Y := B.UH) (B.jointT' u z).val (B.jointUH u z).val

/-- Once a bounded list in `U` has been chosen, one ambient isomorphism matches it
and *every* parameter in this layout's `AH`. Apply homogeneity at the larger level:
the whole `AH` is small there, although it is not small at the layout level. -/
theorem Infra84Built.exists_iso_over_AH {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {F : Infra84Frame W P}
    (B : Infra84Built F) {ι : Type u} (u : ι → Occurrence K S (W.asSystem F.M.hμ F.M.Y))
    (hu : #ι < F.ν) :
    ∃ f : SystemArrow K S (W.asSystem F.hμ F.Tt) (W.asSystem F.hμ F.Tt'),
      W.IsStructIso (X := F.Tt) (Y := F.Tt') f ∧
      (∀ i, f.mapOcc (F.uT.mapOcc (u i)) = F.uT'.mapOcc (F.iso.onY.mapOcc (u i))) ∧
      ∀ a, f.mapOcc (F.cT.mapOcc (B.jAH.mapOcc a)) = F.cT'.mapOcc (B.jAH.mapOcc a) := by
  have : Finite F.M.bIdx :=
    Finite.of_equiv (Fin P.n) (F.M.realEq.trans (P.arity F.M.hμ F.M.X)).symm
  have hinf := W.eligible_infinite _ F.hν
  have hAH := (General.cardOcc B.AH).trans_eq (B.hlev'.trans F.hM)
  have hlen : #((ι ⊕ F.M.bIdx) ⊕ Occurrence K S (W.asSystem B.base.hμ B.AH)) < F.μ := by
    simp only [mk_sum, lift_id]
    exact (add_le_of_le hinf
      (add_le_of_le hinf hu.le ((lt_aleph0_of_finite F.M.bIdx).le.trans hinf)) hAH).trans_lt F.hνμ
  have hd := infra_79s_diagramEq_of_sameGalois (F.htypes u hu) B.jAH.mapOcc hlen hlen
  obtain ⟨f, hf, he⟩ := (W.diagram_iso F.Tt F.Tt' _ _ hlen).mp hd
  exact ⟨f, hf, fun i => (he (.inl (.inl i))).symm, fun a => (he (.inr a)).symm⟩

/-- Put the caller's layout host in a chart over a prescribed copy of `U`. With an
initial-segment slot, *all* terms of the first segment, not just the questioned
representatives, have legal `U` readings. The other leg uses the same host embedding. -/
theorem Infra84Built.chart_over_U {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {F : Infra84Frame W P}
    (B : Infra84Built F) {R : Set Cardinal.{u}} {hR : Tail W.eligible R}
    {Tm : TermTemplate K S} {fs : Tm.FiniteSupport}
    (N : General.NaturalPresentationT (W.restrictEligible R hR.1 hR.2) Tm fs
      (fun I _ => IsPadded I)) (hν : F.M.μ ∈ R) (hμ : F.μ ∈ R)
    {H J : Type u} [LinearOrder H] [LinearOrder J] [Nonempty H] [Nonempty J]
    [Fact (IsPadded H)] [Fact (IsPadded J)] (slot : H ↪o J) (hH : #H = F.M.μ) (hJ : #J = F.μ) :
    ∃ e : SystemArrow K S (W.asSystem F.M.hμ B.UH) (W.asSystem F.hμ (N.pres hμ J hJ)),
      W.permitted (X := B.UH) (Y := N.pres hμ J hJ) e ∧
      Set.range (e.mapOcc ∘ B.layU.mapOcc) =
        Set.range (fun t => N.toNaturalPresentation.occ hμ J hJ (SupportTerm.along slot t)) := by
  have h0 : #PEmpty.{u + 1} < F.M.μ := by
    rw [mk_eq_zero]; exact aleph0_pos.trans_le (W.eligible_infinite _ F.M.hμ)
  obtain ⟨p, hp, -⟩ := (W.diagram_iso (N.pres hν H hH) F.M.Y _ _ h0).1 (W.diagram_empty _ _)
  obtain ⟨s, hs, hsv⟩ := N.arrow hν hμ H J slot hH hJ
  obtain ⟨e, he, hcomm⟩ := F.ready.h67 (F.hM.symm ▸ F.hνT) F.hμT F.M.hμ F.hμ
    (F.hM.symm ▸ F.hνμ) (N.pres hν H hH) B.UH (N.pres hμ J hJ) (p.comp B.layU) s
    (W.comp _ _ (W.structural_iso _ _ p hp) B.hlayU) hs
  have ht (t : SupportTerm (Σ v, fs.Lab v) (fun l => fs.arity l.1 l.2) H) :
      e.mapOcc (B.layU.mapOcc (p.mapOcc (N.toNaturalPresentation.occ hν H hH t))) =
        N.toNaturalPresentation.occ hμ J hJ (SupportTerm.along slot t) := by
    let x := N.toNaturalPresentation.occ hν H hH t
    refine (congrArg (fun f => SystemArrow.mapOcc f x) hcomm).trans ?_
    let tv : SupportTerm (fs.Lab t.label.1) (fs.arity t.label.1) H := ⟨t.label.2, t.pos, t.increasing⟩
    exact Sigma.ext rfl (heq_of_eq ((hsv t.label.1 (fs.realize _ tv)).trans
      (congrArg (N.e hμ J hJ t.label.1) (fs.realize_map slot t.label.1 tv))))
  refine ⟨e, he, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨⟨v, x⟩, rfl⟩
    obtain ⟨y, rfl⟩ := (W.isStructIso_bijective _ _ _ hp v).surjective x
    obtain ⟨t, hty⟩ := N.toNaturalPresentation.exists_termRep hν H hH ⟨v, y⟩
    exact ⟨t, (ht t).symm.trans (congrArg (fun a => e.mapOcc (B.layU.mapOcc (p.mapOcc a))) hty)⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨_, ht t⟩

/-- Put a mixed list on one small chart support, with both ambient diagrams and the
original `U`-terms on the first segment. The embeddings and readings are simultaneous;
only the selected `AH` representatives, not a designated class containing them, are certified. -/
theorem Infra84Built.supported_joint_chart {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {F : Infra84Frame W P}
    (B : Infra84Built F) (hcomp : B.Compares) {R : Set Cardinal.{u}} {hR : Tail W.eligible R}
    {Tm : TermTemplate K S} {fs : Tm.FiniteSupport}
    (N : General.NaturalPresentationT (W.restrictEligible R hR.1 hR.2) Tm fs
      (fun I _ => IsPadded I)) (hν : F.M.μ ∈ R) (hμ : F.μ ∈ R)
    {H J : Type u} [LinearOrder H] [LinearOrder J] [WellFoundedLT J] [Nonempty H] [Nonempty J]
    [Fact (IsPadded H)] [Fact (IsPadded J)] (slot : H ↪o J) (hH : #H = F.M.μ) (hJ : #J = F.μ)
    {ι β : Type u} (u : ι → Occurrence K S (W.asSystem F.M.hμ F.M.Y))
    (z : β → Occurrence K S (W.asSystem B.base.hμ B.AH)) (hlen : #ι + #β < F.ν) :
    ∃ e : SystemArrow K S (W.asSystem F.M.hμ B.UH) (W.asSystem F.hμ (N.pres hμ J hJ)),
      W.permitted (X := B.UH) (Y := N.pres hμ J hJ) e ∧
      Set.range (e.mapOcc ∘ B.layU.mapOcc) =
        Set.range (fun t => N.toNaturalPresentation.occ hμ J hJ (SupportTerm.along slot t)) ∧
      ∃ I : Set J, I.Nonempty ∧ #I < F.ν ∧
      ∃ t : ι ⊕ β → SupportTerm (Σ v, fs.Lab v) (fun l => fs.arity l.1 l.2) I,
        let large := fun i => SupportTerm.along (OrderEmbedding.subtype (· ∈ I)) (t i)
        let c := fun i => N.toNaturalPresentation.occ hμ J hJ (large i)
        (∀ i, ∃ s, large (.inl i) = SupportTerm.along slot s) ∧
        (∀ i, c i = e.mapOcc (Sum.elim (B.layU.mapOcc ∘ u) (B.layA.mapOcc ∘ z) i)) ∧
        W.DiagramEq (X := F.Tt) (Y := N.pres hμ J hJ)
          (Sum.elim (F.uT.mapOcc ∘ u) (F.cT.mapOcc ∘ B.jAH.mapOcc ∘ z)) c ∧
        W.DiagramEq (X := F.Tt') (Y := N.pres hμ J hJ)
          (Sum.elim (F.uT'.mapOcc ∘ F.iso.onY.mapOcc ∘ u) (F.cT'.mapOcc ∘ B.jAH.mapOcc ∘ z)) c := by
  classical
  obtain ⟨TT, hT⟩ := F.ready.hembed
  have hν0 : ℵ₀ < F.ν := (TT.mem (hT F.hνT)).2.1
  have hsum : #(ι ⊕ β) < F.ν := by simpa only [mk_sum, lift_id] using hlen
  have hμlen := hsum.trans F.hνμ
  obtain ⟨e, he, hr⟩ := B.chart_over_U (hR := hR) N hν hμ slot hH hJ
  have hu i : e.mapOcc (B.layU.mapOcc (u i)) ∈
      Set.range (fun t => N.toNaturalPresentation.occ hμ J hJ (SupportTerm.along slot t)) := by
    rw [← hr]
    exact ⟨u i, rfl⟩
  choose su hsu using hu
  choose sz hsz using fun i => N.toNaturalPresentation.exists_termRep hμ J hJ (e.mapOcc (B.layA.mapOcc (z i)))
  let s := Sum.elim (fun i => SupportTerm.along slot (su i)) sz
  let w := Sum.elim (B.layU.mapOcc ∘ u) (B.layA.mapOcc ∘ z)
  have hs : ∀ i, N.toNaturalPresentation.occ hμ J hJ (s i) = e.mapOcc (w i) := by
    rintro (i | j)
    · exact hsu i
    · exact hsz j
  let I := PlacementRel.paramSupport s Set.univ
  have hI : #I ≤ max ℵ₀ #(ι ⊕ β) :=
    PlacementRel.mk_paramSupport_le s (le_max_left _ _)
      (by rw [Cardinal.mk_univ]; exact le_max_right _ _)
  have hpos i : termSupport (s i) ⊆ I :=
    PlacementRel.termSupport_subset_paramSupport s (Set.mem_univ i)
  refine ⟨e, he, hr, I, ⟨Classical.arbitrary J, Or.inl rfl⟩, hI.trans_lt (max_lt hν0 hsum),
    fun i => (s i).restrict I (hpos i), ?_⟩
  dsimp only
  simp only [SupportTerm.along_restrict]
  refine ⟨fun i => ⟨su i, rfl⟩, hs, ?_⟩
  simp only [hs]
  let r : ι ⊕ β → (ι ⊕ F.M.bIdx) ⊕ β := Sum.map Sum.inl id
  have hrinj : Function.Injective r :=
    Sum.map_injective.mpr ⟨fun _ _ h => Sum.inl.inj h, Function.injective_id⟩
  have hc := hcomp u ((self_le_add_right _ _).trans_lt hlen) z ((self_le_add_left _ _).trans_lt hlen)
  have hd := W.diagram_preserved _ _ e he w (F.hM.symm ▸ hsum) hμlen
  have hl := W.diagramEq_precomp _ _ _ _ r hrinj hc.2.2.1
  have hright := W.diagramEq_precomp _ _ _ _ r hrinj hc.2.2.2
  have hw : (fun i => (B.jointUH u z).val (r i)) = w := by funext i; cases i <;> rfl
  have ht : (fun i => (B.jointT u z).val (r i)) =
      Sum.elim (F.uT.mapOcc ∘ u) (F.cT.mapOcc ∘ B.jAH.mapOcc ∘ z) := by funext i; cases i <;> rfl
  have ht' : (fun i => (B.jointT' u z).val (r i)) =
      Sum.elim (F.uT'.mapOcc ∘ F.iso.onY.mapOcc ∘ u) (F.cT'.mapOcc ∘ B.jAH.mapOcc ∘ z) := by
    funext i; cases i <;> rfl
  rw [ht, hw] at hl
  rw [ht', hw] at hright
  exact ⟨W.diagram_trans _ _ _ _ _ _ hl hd, W.diagram_trans _ _ _ _ _ _ hright hd⟩

/-- The paper's bounded-separation step for Lemma 8.4 (aec.tex:3414–3416): "its second-part
parameters lie in `A_{H'}`, already embedded into `C`; its first-part parameters lie in the
original `U`". A separating test whose first segment lies in `U` and whose second segment lies
in the built `A_{H'}` (read in `C` through `B.jAH`), of total size at most the bound `b`. -/
structure Infra84QuestionedSmallTest {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} {W : WorkingScheme K S}
    {P : StationaryPrescription K S W} (b : Cardinal.{u})
    (F : Infra84Frame W P) (B : Infra84Built F) {α : Type u}
    (v : α → Occurrence K S (W.asSystem F.hμ F.Tt))
    (v' : α → Occurrence K S (W.asSystem F.hμ F.Tt')) where
  ιU' : Type u
  ιAH' : Type u
  ZU' : ιU' → Occurrence K S (W.asSystem F.M.hμ F.M.Y)
  ZAH' : ιAH' → Occurrence K S (W.asSystem B.base.hμ B.AH)
  hbound : #ιU' + #ιAH' ≤ b
  hdis : ¬ W.DiagramEq (X := F.Tt) (Y := F.Tt')
    (F.candT v ZU' (fun i => B.jAH.mapOcc (ZAH' i)))
    (F.candT' v' ZU' (fun i => B.jAH.mapOcc (ZAH' i)))

/-- The local realizations still disagree after adjoining the marked tuple to both
layout tuples. If those larger tuples agreed, restricting away the mark would give
the questioned agreement. -/
theorem infra84_questioned_local_full_disagreement_general
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    (F : Infra84Frame W P) (B : Infra84Built F)
    {α : Type u} (v : α → Occurrence K S (W.asSystem F.hμ F.Tt))
    (v' : α → Occurrence K S (W.asSystem F.hμ F.Tt'))
    (zC : F.questC → Occurrence K S (W.asSystem B.base.hμ B.AH))
    (hzC : ∀ i, F.ZC i = B.jAH.mapOcc (zC i))
    (localization : Infra84QuestionedLocalRealizations F B zC v v')
    (hdis : ¬ W.DiagramEq (X := F.Tt) (Y := F.Tt')
      (F.candT v F.ZU F.ZC) (F.candT' v' F.ZU F.ZC)) :
    ¬ W.DiagramEq (X := localization.leftHost) (Y := localization.rightHost)
      localization.leftTuple localization.rightTuple := by
  intro hlocal
  let e : (((F.questU ⊕ F.M.bIdx) ⊕ F.questC) ⊕ α) ≃
      ((α ⊕ (F.questU ⊕ F.questC)) ⊕ F.M.bIdx) :=
    { toFun := fun x =>
        match x with
        | Sum.inl (Sum.inl (Sum.inl i)) => Sum.inl (Sum.inr (Sum.inl i))
        | Sum.inl (Sum.inl (Sum.inr i)) => Sum.inr i
        | Sum.inl (Sum.inr i) => Sum.inl (Sum.inr (Sum.inr i))
        | Sum.inr i => Sum.inl (Sum.inl i)
      invFun := fun x =>
        match x with
        | Sum.inl (Sum.inl i) => Sum.inr i
        | Sum.inl (Sum.inr (Sum.inl i)) => Sum.inl (Sum.inl (Sum.inl i))
        | Sum.inl (Sum.inr (Sum.inr i)) => Sum.inl (Sum.inr i)
        | Sum.inr i => Sum.inl (Sum.inl (Sum.inr i))
      left_inv := by
        intro x
        rcases x with (((i | i) | i) | i) <;> rfl
      right_inv := by
        intro x
        rcases x with ((i | (i | i)) | i) <;> rfl }
  have hfull : W.DiagramEq (X := F.Tt) (Y := F.Tt')
      (Sum.elim (B.jointT F.ZU zC).val v)
      (Sum.elim (B.jointT' F.ZU zC).val v') :=
    W.diagram_trans _ _ _ _ _ _
      (W.diagram_symm _ _ _ _ localization.leftRealizes)
      (W.diagram_trans _ _ _ _ _ _ hlocal localization.rightRealizes)
  have hindexed := (W.diagram_reindex F.Tt F.Tt' e
    (Sum.elim (B.jointT F.ZU zC).val v)
    (Sum.elim (B.jointT' F.ZU zC).val v')).mp hfull
  have hindexed' : W.DiagramEq (X := F.Tt) (Y := F.Tt')
      (Sum.elim
        (fun x => (Sum.elim (B.jointT F.ZU zC).val v) (e.symm (Sum.inl x)))
        (fun b => (Sum.elim (B.jointT F.ZU zC).val v) (e.symm (Sum.inr b))))
      (Sum.elim
        (fun x => (Sum.elim (B.jointT' F.ZU zC).val v') (e.symm (Sum.inl x)))
        (fun b => (Sum.elim (B.jointT' F.ZU zC).val v') (e.symm (Sum.inr b)))) := by
    convert hindexed using 1
    · funext x
      cases x <;> rfl
    · funext x
      cases x <;> rfl
  have hparts := W.diagram_restrict F.Tt F.Tt'
    (fun x => (Sum.elim (B.jointT F.ZU zC).val v) (e.symm (Sum.inl x)))
    (fun x => (Sum.elim (B.jointT' F.ZU zC).val v') (e.symm (Sum.inl x)))
    (fun b => (Sum.elim (B.jointT F.ZU zC).val v) (e.symm (Sum.inr b)))
    (fun b => (Sum.elim (B.jointT' F.ZU zC).val v') (e.symm (Sum.inr b)))
    hindexed'
  apply hdis
  have hleft : F.candT v F.ZU F.ZC =
      (fun x => (Sum.elim (B.jointT F.ZU zC).val v) (e.symm (Sum.inl x))) := by
    funext x
    rcases x with a | x
    · rfl
    · rcases x with i | i
      · rfl
      · simp [e, Infra84Built.jointT, Infra84Frame.candT, hzC]
  have hright : F.candT' v' F.ZU F.ZC =
      (fun x => (Sum.elim (B.jointT' F.ZU zC).val v') (e.symm (Sum.inl x))) := by
    funext x
    rcases x with a | x
    · rfl
    · rcases x with i | i
      · rfl
      · simp [e, Infra84Built.jointT', Infra84Frame.candT', hzC]
  rw [hleft, hright]
  exact hparts.1

/-- Lemma 6.5 shrinks the disagreement of the two local realizations to a
bounded tuple of parameters in the layout host. The remaining layout-specific
step is to move this tuple into the two designated submodels. -/
theorem infra84_questioned_small_base_query_general
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] (W : WorkingScheme K S)
    {P : StationaryPrescription K S W}
    (TT : Infra72TestingTail W W.eligible) (F : Infra84Frame W P)
    (hνT : F.ν ∈ TT.T) (σ : Cardinal.{u}) (hσ : σ < F.ν)
    {α : Type u} (v : α → Occurrence K S (W.asSystem F.hμ F.Tt))
    (v' : α → Occurrence K S (W.asSystem F.hμ F.Tt')) (hα : #α ≤ σ)
    (B : Infra84Built F)
    (zC : F.questC → Occurrence K S (W.asSystem B.base.hμ B.AH))
    (hzC : ∀ i, F.ZC i = B.jAH.mapOcc (zC i))
    (localization : Infra84QuestionedLocalRealizations F B zC v v')
    (hdis : ¬ W.DiagramEq (X := F.Tt) (Y := F.Tt')
      (F.candT v F.ZU F.ZC) (F.candT' v' F.ZU F.ZC)) :
    ∃ (β : Type u) (c : β → Occurrence K S (W.asSystem F.M.hμ B.UH)),
      #β ≤ TT.g (max σ ℵ₀) ∧
      ¬ W.DiagramEq (X := localization.leftHost) (Y := localization.rightHost)
        (Sum.elim (fun i => localization.leftArrow.mapOcc (c i))
          (fun i => localization.leftTuple (Sum.inr i)))
        (Sum.elim (fun i => localization.rightArrow.mapOcc (c i))
          (fun i => localization.rightTuple (Sum.inr i))) := by
  classical
  let θCard := F.M.μ
  let I := θCard.ord.ToType
  have hI : #I = θCard := Cardinal.mk_ord_toType θCard
  have hinf : ℵ₀ ≤ θCard := W.eligible_infinite θCard F.M.hμ
  haveI : Nonempty I := Cardinal.mk_ne_zero_iff.mp (by
    rw [hI]
    exact (aleph0_pos.trans_le hinf).ne')
  have hpad : IsPadded I := ⟨⟨Set.univ, by rw [Cardinal.mk_univ, hI],
    subtype_wf_of_isWF (Set.isWF_univ_iff.2 wellFounded_lt)⟩⟩
  haveI : Fact (IsPadded I) := ⟨TT.N.adm_padded I hpad⟩
  let base := TT.N.pres F.M.hμ I hI
  have h0 : #PEmpty.{u + 1} < θCard := by
    rw [mk_eq_zero]
    exact aleph0_pos.trans_le hinf
  obtain ⟨θ, hθ, -⟩ := (W.diagram_iso base B.UH _ _ h0).1
    (W.diagram_empty _ _)
  have hθp := W.structural_iso _ _ θ hθ
  have hθbij := W.isStructIso_bijective _ _ θ hθ
  let f₀ := SystemArrow.comp θ localization.leftArrow
  let f₁ := SystemArrow.comp θ localization.rightArrow
  have hf₀ := W.comp θ localization.leftArrow hθp localization.leftPermitted
  have hf₁ := W.comp θ localization.rightArrow hθp localization.rightPermitted
  let d₀ : α → Occurrence K S (W.asSystem F.M.hμ localization.leftHost) :=
    fun a => localization.leftTuple (Sum.inr a)
  let d₁ : α → Occurrence K S (W.asSystem F.M.hμ localization.rightHost) :=
    fun a => localization.rightTuple (Sum.inr a)
  have hclosed := TT.mem hνT
  have hμclosed : θCard ∈ TT.C.tail := by
    simpa [θCard, F.hM] using hclosed.1
  have hμinf : ℵ₀ < θCard := by
    simpa [θCard, F.hM] using hclosed.2.1
  have hbound : TT.g (max σ ℵ₀) < θCard := by
    simpa [θCard, F.hM] using
      hclosed.2.2 (max σ ℵ₀) (le_max_right _ _) (max_lt hσ hclosed.2.1)
  have hlab : ∀ w, #(TT.fs.Lab w) < θCard := by
    haveI := S.vertexFinite
    intro w
    have hle : #(TT.fs.Lab w) ≤ General.labelSup TT.fs :=
      le_ciSup (f := fun w => #(TT.fs.Lab w)) (Set.finite_range _).bddAbove w
    exact hle.trans_lt (by simpa [θCard, F.hM] using TT.lab hνT)
  rcases TT.bound F.M.hμ with ⟨_, _, htesting⟩
  have hclause := htesting hμclosed hμinf hlab hI f₀ f₁ hf₀ hf₁
    (le_max_right σ ℵ₀) hbound (hα.trans (le_max_left σ ℵ₀))
  have hclause := hclause d₀ d₁
  have hlocalDis := infra84_questioned_local_full_disagreement_general
    F B v v' zC hzC localization hdis
  let layout : ((F.questU ⊕ F.M.bIdx) ⊕ F.questC) →
      Occurrence K S (W.asSystem F.M.hμ B.UH) :=
    (B.jointUH F.ZU zC).val
  have hquestU : #F.questU < θCard :=
    (self_le_add_right (Cardinal.mk F.questU) (Cardinal.mk F.questC)).trans_lt
      (F.hquest.trans_le F.hM.symm.le)
  have hquestC : #F.questC < θCard :=
    (self_le_add_left (Cardinal.mk F.questC) (Cardinal.mk F.questU)).trans_lt
      (F.hquest.trans_le F.hM.symm.le)
  haveI : Finite F.M.bIdx :=
    Finite.of_equiv (Fin P.n) (F.M.realEq.trans (P.arity F.M.hμ F.M.X)).symm
  have hb : #F.M.bIdx < ℵ₀ := Cardinal.lt_aleph0_of_finite _
  have hquestUB : #(F.questU ⊕ F.M.bIdx) < θCard := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hinf hquestU (hb.trans_le hinf)
  have hlayout : #((F.questU ⊕ F.M.bIdx) ⊕ F.questC) < θCard := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hinf hquestUB hquestC
  have hex : ∀ i, ∃ x, θ.onVertex (layout i).1 x = (layout i).2 := by
    intro i
    exact (hθbij (layout i).1).2 (layout i).2
  choose x hx using hex
  let q : ((F.questU ⊕ F.M.bIdx) ⊕ F.questC) →
      Occurrence K S (W.asSystem F.M.hμ base) :=
    fun i => ⟨(layout i).1, x i⟩
  have hq : ∀ i, θ.mapOcc (q i) = layout i := by
    intro i
    refine Sigma.ext rfl (heq_of_eq ?_)
    exact hx i
  have hnotAll :
      ¬ (∀ {β : Type u} (c : β → Occurrence K S (W.asSystem F.M.hμ base)),
        #β < θCard →
        W.DiagramEq (X := localization.leftHost) (Y := localization.rightHost)
          (Sum.elim (fun i => f₀.mapOcc (c i)) d₀)
          (Sum.elim (fun i => f₁.mapOcc (c i)) d₁)) := by
    intro hall
    have hqeq := hall q hlayout
    have hleft :
        Sum.elim (fun i => f₀.mapOcc (q i)) d₀ = localization.leftTuple := by
      funext i
      cases i with
      | inl j =>
        calc
          f₀.mapOcc (q j) = localization.leftArrow.mapOcc (θ.mapOcc (q j)) := rfl
          _ = localization.leftArrow.mapOcc (layout j) := by rw [hq j]
          _ = localization.leftTuple (Sum.inl j) := (localization.leftLayout j).symm
      | inr a => rfl
    have hright :
        Sum.elim (fun i => f₁.mapOcc (q i)) d₁ = localization.rightTuple := by
      funext i
      cases i with
      | inl j =>
        calc
          f₁.mapOcc (q j) = localization.rightArrow.mapOcc (θ.mapOcc (q j)) := rfl
          _ = localization.rightArrow.mapOcc (layout j) := by rw [hq j]
          _ = localization.rightTuple (Sum.inl j) := (localization.rightLayout j).symm
      | inr a => rfl
    have hlocal : W.DiagramEq (X := localization.leftHost)
        (Y := localization.rightHost) localization.leftTuple localization.rightTuple := by
      simpa only [hleft, hright] using hqeq
    exact hlocalDis hlocal
  have hsmallFalse :
      ¬ (∀ {β : Type u} (c : β → Occurrence K S (W.asSystem F.M.hμ base)),
        #β ≤ TT.g (max σ ℵ₀) →
        W.DiagramEq (X := localization.leftHost) (Y := localization.rightHost)
          (Sum.elim (fun i => f₀.mapOcc (c i)) d₀)
          (Sum.elim (fun i => f₁.mapOcc (c i)) d₁)) := by
    intro hsmall
    exact hnotAll (hclause.mpr hsmall)
  have hex : ∃ (β : Type u) (c : β → Occurrence K S (W.asSystem F.M.hμ base)),
      #β ≤ TT.g (max σ ℵ₀) ∧
      ¬ W.DiagramEq (X := localization.leftHost) (Y := localization.rightHost)
        (Sum.elim (fun i => f₀.mapOcc (c i)) d₀)
        (Sum.elim (fun i => f₁.mapOcc (c i)) d₁) := by
    by_contra hnone
    apply hsmallFalse
    intro β c hc
    by_contra hbad
    exact hnone ⟨β, c, hc, hbad⟩
  obtain ⟨β, c, hc, hbad⟩ := hex
  have hleftMap :
      (Sum.elim (fun i => f₀.mapOcc (c i)) d₀) =
        (Sum.elim (fun i => localization.leftArrow.mapOcc (θ.mapOcc (c i))) d₀) := by
    funext x
    cases x with
    | inl i => exact SystemArrow.mapOcc_comp θ localization.leftArrow (c i)
    | inr a => rfl
  have hrightMap :
      (Sum.elim (fun i => f₁.mapOcc (c i)) d₁) =
        (Sum.elim (fun i => localization.rightArrow.mapOcc (θ.mapOcc (c i))) d₁) := by
    funext x
    cases x with
    | inl i => exact SystemArrow.mapOcc_comp θ localization.rightArrow (c i)
    | inr a => rfl
  have hbad' :
      ¬ W.DiagramEq (X := localization.leftHost) (Y := localization.rightHost)
        (Sum.elim (fun i => localization.leftArrow.mapOcc (θ.mapOcc (c i))) d₀)
        (Sum.elim (fun i => localization.rightArrow.mapOcc (θ.mapOcc (c i))) d₁) := by
    intro h
    apply hbad
    rw [hleftMap, hrightMap]
    exact h
  exact ⟨β, fun i => θ.mapOcc (c i), hc, hbad'⟩

end
end AEC
