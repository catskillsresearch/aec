module

public import AEC.Section8.infra_84_questioned_C_factor_general
public import AEC.Section7.infra_72_testing_tail

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: aec.tex:3414–3416
- step: Extract a bounded separating test from the questioned disagreement.

This is the outstanding bridge in the proof. The preceding local-realization
lemma supplies the shared layout and realizations of both candidates; this
lemma must use Lemma 6.4 and the Proposition 6.3 testing bound to shrink the
disagreement to parameters from `U` and `A_{H'}`. The result is consumed
directly by `infra_84_small_witness_general`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The paper's bounded-separation step for Lemma 8.4 (aec.tex:3414–3416).
Given local realizations over the common layout, extract a separating test
whose first segment lies in `U` and whose second segment factors through
`A_{H'} → C`. -/
structure Infra84QuestionedSmallTest {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} {W : WorkingScheme K S}
    {P : StationaryPrescription K S W}
    (TT : Infra72TestingTail W W.eligible) (F : Infra84Frame W P)
    (σ : Cardinal.{u}) {α : Type u}
    (v : α → Occurrence K S (W.asSystem F.hμ F.Tt))
    (v' : α → Occurrence K S (W.asSystem F.hμ F.Tt')) where
  AH : W.Object F.M.μ F.M.hμ
  jAH : SystemArrow K S (W.asSystem F.M.hμ AH) (W.asSystem F.hμ F.C)
  hjAH : W.permitted (X := AH) (Y := F.C) jAH
  ιU' : Type u
  ιAH' : Type u
  ZU' : ιU' → Occurrence K S (W.asSystem F.M.hμ F.M.Y)
  ZAH' : ιAH' → Occurrence K S (W.asSystem F.M.hμ AH)
  hbound : #ιU' + #ιAH' ≤ TT.g (max σ ℵ₀)
  hdis : ¬ W.DiagramEq (X := F.Tt) (Y := F.Tt')
    (F.candT v ZU' (fun i => jAH.mapOcc (ZAH' i)))
    (F.candT' v' ZU' (fun i => jAH.mapOcc (ZAH' i)))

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

/-- First extract one bounded test in the two layout segments. The shared record
keeps the selected lists fixed for the subsequent transport and assembly steps. -/
theorem infra_84_questioned_small_test_general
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
    (localRealizations : Infra84QuestionedLocalRealizations F B zC v v')
    (hdis : ¬ W.DiagramEq (X := F.Tt) (Y := F.Tt')
      (F.candT v F.ZU F.ZC) (F.candT' v' F.ZU F.ZC)) :
    Nonempty (Infra84QuestionedSmallTest TT F σ v v') := by
  obtain ⟨β, c, hc, hsep⟩ := infra84_questioned_small_base_query_general
    W TT F hνT σ hσ v v' hα B zC hzC localRealizations hdis
  -- The tester gives a small tuple in `UH`. It remains to transfer this tuple
  -- to the two layout components without changing the disagreement.
  sorry

/-- Turn the second segment of the bounded test into actual `C`-parameters.
The map is the layout's existing `A_{H'} → C` arrow, so the factorization is
recorded explicitly rather than inferred from the final disagreement. -/
theorem infra_84_questioned_small_test_C_image_general
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    (TT : Infra72TestingTail W W.eligible) (F : Infra84Frame W P)
    (σ : Cardinal.{u}) {α : Type u}
    (v : α → Occurrence K S (W.asSystem F.hμ F.Tt))
    (v' : α → Occurrence K S (W.asSystem F.hμ F.Tt'))
    (test : Infra84QuestionedSmallTest TT F σ v v') :
    ∃ ZC' : test.ιAH' → Occurrence K S (W.asSystem F.hμ F.C),
      (∃ z : test.ιAH' → Occurrence K S (W.asSystem F.M.hμ test.AH),
        ∀ i, ZC' i = test.jAH.mapOcc (z i)) ∧
      ¬ W.DiagramEq (X := F.Tt) (Y := F.Tt')
        (F.candT v test.ZU' ZC') (F.candT' v' test.ZU' ZC') := by
  let ZC' := fun i => test.jAH.mapOcc (test.ZAH' i)
  refine ⟨ZC', ⟨test.ZAH', fun _ => rfl⟩, ?_⟩
  simpa [ZC'] using test.hdis

/-- Assemble the bounded test, its `A_{H'} → C` image, and the permitted layout
arrow into the exact witness required by Lemma 8.4. -/
theorem infra_84_questioned_bounded_separation_general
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
    (localRealizations : Infra84QuestionedLocalRealizations F B zC v v')
    (hdis : ¬ W.DiagramEq (X := F.Tt) (Y := F.Tt')
      (F.candT v F.ZU F.ZC) (F.candT' v' F.ZU F.ZC)) :
    ∃ (ιU' ιC' : Type u)
      (ZU' : ιU' → Occurrence K S (W.asSystem F.M.hμ F.M.Y))
      (ZC' : ιC' → Occurrence K S (W.asSystem F.hμ F.C))
      (AH : W.Object F.M.μ F.M.hμ)
      (jAH : SystemArrow K S (W.asSystem F.M.hμ AH) (W.asSystem F.hμ F.C)),
      W.permitted (X := AH) (Y := F.C) jAH ∧
      #ιU' + #ιC' ≤ TT.g (max σ ℵ₀) ∧
      (∃ z : ιC' → Occurrence K S (W.asSystem F.M.hμ AH),
        ∀ i, ZC' i = jAH.mapOcc (z i)) ∧
      ¬ W.DiagramEq (X := F.Tt) (Y := F.Tt')
        (F.candT v ZU' ZC') (F.candT' v' ZU' ZC') := by
  obtain ⟨test⟩ := infra_84_questioned_small_test_general W TT F hνT σ hσ
    v v' hα B zC hzC localRealizations hdis
  obtain ⟨ZC', hfactor, hdis'⟩ :=
    infra_84_questioned_small_test_C_image_general TT F σ v v' test
  refine ⟨test.ιU', test.ιAH', test.ZU', ZC', test.AH, test.jAH, test.hjAH,
    test.hbound, hfactor, hdis'⟩

end
end AEC
