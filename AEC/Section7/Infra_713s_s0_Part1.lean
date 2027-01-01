module

public import AEC.Section7.GeneralPackage
public import AEC.Section6.infra_613s_trans
public import AEC.Section6.Infra_610s_b_b
public import AEC.Section6.infra_69s_exists_seq
public import AEC.Section7.Infra_72
public import AEC.Section7.Infra_79s_s0_a
public import AEC.Section6.ProductTiedScheme
public import AEC.Section6.Infra_612s_a
public import AEC.Section7.GeneralIsolation
public import AEC.Section6.Infra_613s_b
public import AEC.Section7.Infra_75s_b
public import AEC.Section7.Infra_78s_a
public import AEC.Section7.Infra_73s_s0
public import AEC.Section7.Infra_79s_s0_b
public import AEC.Section7.Lemma711Successor
public import AEC.Section6.Infra_612s_b

@[expose] public section
/-! ### From infra_713s_cf_project -/
section
/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: the actual free evaluations of a finite sublist: a selection of coordinates of a tied free lift is the tied free lift of the selected coordinates
- excerpt: aec.tex 3075 "The finite projections of a free lift are the free lifts of the finite projections, by Proposition 6.12."; aec.tex 3077 "Each finite sublist of the fixed mark is a finite tuple. Its actual free evaluations at the proper stages persist at the union by local character and transitivity."
- proof: let `r` be a tied free lift of the selection (`infra_610s_exist`, Theorem 6.10). If `r` and the selection of `qB` differed, a bounded test `Y ⊆ B` would separate them (`infra_72_differing_test`, Theorem 6.6). A long approximation sequence of the whole `p` (`infra_69s_exists_seq`, Lemma 6.9) with a move `Y₀` of `Y` (`infra_610s_ta_move`) restricts along the selection to an approximation sequence of the selection (`ApproximationSequence.subtuple_uniform`); both lifts answer `Y` as `p` on `Y₀`, a contradiction. Then the answers of `r` transfer (`infra_79s_diagramEq_of_sameGalois`).
- note: any-scheme port of `infra_713_tiedFree_reindex` (single model, `AEC/Section7/TiedFreeProject.lean`), at one level. Piece of `infra_713s_cont_finite` (the stage hypotheses of Definition 7.7, read on a finite sublist).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The restriction of an approximation sequence along an injective coordinate selection
(any scheme; the single-model form is `ApproximationSequence.project`). -/
def infra_713s_seqProject {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    {p : TupleOver K S W hμ A} (seq : ApproximationSequence p)
    {ι : Type u} (ρ : ι → p.idx) (hρ : Function.Injective ρ) :
    ApproximationSequence (p.reindex ρ) where
  τ := seq.τ
  κIndex := seq.κIndex
  family i j := seq.family i (ρ j)
  concat_bounded := by
    refine lt_of_le_of_lt ?_ seq.concat_bounded
    exact Cardinal.mk_le_of_injective
      (f := fun x : seq.κIndex × ι => (x.1, ρ x.2))
      (by
        intro a b h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 (hρ h.2))
  few_exceptions := fun Z hZ => seq.subtuple_uniform ρ hρ Z hZ

set_option maxHeartbeats 1600000 in
/-- **Finite projections of tied free lifts (any scheme, one level).** -/
theorem infra_713s_cf_project {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) {A B : W.Object μ hμ}
        (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
        (hf : W.permitted (X := A) (Y := B) f)
        (p : TupleOver K S W hμ A) (qB : TupleOver K S W hμ B) (eB : p.idx ≃ qB.idx),
        p.ν = μ → #p.idx < μ → qB.ν = μ →
        General.IsTiedFree f p qB eB →
        ∀ {ι : Type u} (ρ : ι → p.idx), Function.Injective ρ →
          General.IsTiedFree f (p.reindex ρ) (qB.reindex (fun j => eB (ρ j)))
            (Equiv.refl ι) := by
  classical
  obtain ⟨tail⟩ := infra_72_testing_tail W hW T5 hT5
  obtain ⟨T1, h1, Hseq⟩ := infra_69s_exists_seq W hW T5 hT5
  obtain ⟨T2, h2, Hex⟩ := infra_610s_exist W hW T5 hT5
  refine ⟨(tail.T ∩ T1) ∩ T2, (tail.subclass.inter h1).inter h2, ?_⟩
  rintro μ ⟨⟨hμT, hμ1⟩, hμ2⟩ hμ A B f hf p qB eB hpν hidx hqBν hT ι ρ hρ
  have hμ0 : ℵ₀ < μ := (tail.mem hμT).2.1
  have hιμ : #ι < μ := (Cardinal.mk_le_of_injective hρ).trans_lt hidx
  set q' := qB.reindex (fun j => eB (ρ j)) with hq'
  have hq'ν : q'.ν = μ := hqBν
  obtain ⟨r, er, hrν, -, hTrM⟩ := Hex μ μ hμ2 hμ2 hμ hμ le_rfl f hf (p.reindex ρ) hpν hιμ
  have hTr : General.IsTiedFree f (p.reindex ρ) r er := hTrM
  have hS : SameGaloisType r q' er.symm (Equiv.refl ι).symm := by
    by_contra hneq
    obtain ⟨β, Y, hβ, hnot⟩ := infra_72_differing_test hW tail hμT r q' er.symm
      (Equiv.refl ι).symm hrν hq'ν hιμ hneq
    apply hnot
    have hτ0 : tail.g (max (#ι) ℵ₀) < μ :=
      (tail.mem hμT).2.2 _ (le_max_right _ _) (max_lt hιμ hμ0)
    obtain ⟨seq, hlo, hlong, -, -⟩ := Hseq μ hμ1 hμ p hpν hidx _ hτ0
    have hβτ : #β ≤ seq.τ := hβ.trans hlo
    have hβμ : #β < μ := hβ.trans_lt hτ0
    obtain ⟨Y0, hmv⟩ := infra_610s_ta_move hW f hf le_rfl seq Y hβμ
    have d1 := hT seq Y Y0 hlong hβτ hβμ hmv
    have d1' : W.DiagramEq (X := p.host) (Y := qB.host)
        (typeJoint (p := p.reindex ρ) Y0)
        (General.infra_612_anchored (Equiv.refl ι) q'.incl q'.val Y) :=
      infra_613s_diagramEq_of_eq (WorkingScheme.diagramEq_precomp p.host qB.host _ _
        (jointReindex (β := β) ρ) (jointReindex_injective ρ hρ) d1)
        (fun t => by cases t <;> rfl) (fun t => by cases t <;> rfl)
    let seqR := infra_713s_seqProject seq ρ hρ
    have hmvR : General.infra_73_isMove f seqR Y Y0 := fun i =>
      infra_613s_diagramEq_of_eq (WorkingScheme.diagramEq_precomp A B _ _
        (jointReindex (β := β) ρ) (jointReindex_injective ρ hρ) (hmv i))
        (fun t => by cases t <;> rfl) (fun t => by cases t <;> rfl)
    have d2 := hTr seqR Y Y0 hlong hβτ hβμ hmvR
    have d := W.diagram_trans r.host p.host qB.host _ _ _
      (W.diagram_symm p.host r.host _ _ d2) d1'
    exact infra_613s_diagramEq_of_eq d (fun t => by cases t <;> rfl) (fun t => by cases t <;> rfl)
  intro seq' γ Z Z0 hlong hγ hγμ hmv
  have dL := hTr seq' Z Z0 hlong hγ hγμ hmv
  have hsum : #(ι ⊕ γ) < μ := by
    simp only [mk_sum, lift_id]
    exact add_lt_of_lt hμ0.le hιμ hγμ
  have hsr : #(ι ⊕ γ) < r.ν := by rw [hrν]; exact hsum
  have hsq : #(ι ⊕ γ) < q'.ν := by rw [hq'ν]; exact hsum
  have dS := infra_79s_diagramEq_of_sameGalois hS Z hsr hsq
  have dS' : W.DiagramEq (X := r.host) (Y := q'.host)
      (General.infra_612_anchored er r.incl r.val Z)
      (General.infra_612_anchored (Equiv.refl ι) q'.incl q'.val Z) :=
    infra_613s_diagramEq_of_eq dS (fun t => by cases t <;> rfl) (fun t => by cases t <;> rfl)
  exact W.diagram_trans _ r.host q'.host _ _ _ dL dS'

end
end AEC
end

/-! ### From infra_713s_finite_base_change -/
section
/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: base change of level finite products at one level: tied free lifts of the factors and of
  the joint form a level finite product over the receiving base
- excerpt: aec.tex 3075 "The finite projections of a free lift are the free lifts of the finite
  projections, by Proposition 6.12. They are therefore the required products of the lifted marginal
  types."; aec.tex 2733 "Furthermore (p ⊗ q)^B = p_B ⊗ q^B."
- note: piece of `infra_713s_lift_proj`; any-scheme port of `infra_713_finite_base_change` /
  `infra_713_productTied_base_change` (`AEC/Section7/Theorem713Products.lean`): induction on the
  number of factors, Theorem 6.10 (`infra_610s_exist`) for the lifts of the partial products and of
  the last factor over the lifted partial product, Proposition 6.12 base change
  (`infra_612s_base_change`) for the binary step. Label: interpretation (not a REPAIR OF ENGLISH PROOF, not a REPAIR OF STUB DECOMPOSITION).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Rewrite both identifications of a Galois equality. -/
theorem infra_713s_sg_congr {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    {t1 t2 : TupleOver K S W hμ A} {ι : Type u} {f f' : t1.idx ≃ ι} {g g' : t2.idx ≃ ι}
    (h : SameGaloisType t1 t2 f g) (hf : f = f') (hg : g = g') : SameGaloisType t1 t2 f' g' := by
  subst hf hg; exact h

/-- **Binary base change at one level (any scheme).** -/
theorem infra_713s_product_base_change {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) {X B : W.Object μ hμ}
        (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ B))
        (hf : W.permitted (X := X) (Y := B) f)
        (p q j : TupleOver K S W hμ X) (e : p.idx ⊕ q.idx ≃ j.idx),
        p.ν = μ → q.ν = μ → j.ν = μ → #p.idx < μ → #q.idx < μ →
        General.IsProductTied p q j e →
        ∀ (pB qB jB : TupleOver K S W hμ B) (eP : p.idx ≃ pB.idx) (eQ : q.idx ≃ qB.idx)
          (eJ : j.idx ≃ jB.idx),
          pB.ν = μ → qB.ν = μ → jB.ν = μ →
          General.IsTiedFree f p pB eP → General.IsTiedFree f q qB eQ →
          General.IsTiedFree f j jB eJ →
          General.IsProductTied pB qB jB ((Equiv.sumCongr eP eQ).symm.trans (e.trans eJ)) := by
  obtain ⟨T1, h1, Hex⟩ := infra_610s_exist W hW T5 hT5
  obtain ⟨T2, h2, Hbc⟩ := infra_612s_base_change W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  rintro μ ⟨m1, m2⟩ hμ X B f hf p q j e hp hq hj hpμ hqμ hP pB qB jB eP eQ eJ hpB hqB hjB
    hTP hTQ hTJ
  have hpBT : pB.ν ∈ T1 := by rw [hpB]; exact m1
  have hqBμ : #qB.idx < μ := (Cardinal.mk_congr eQ).symm.trans_lt hqμ
  obtain ⟨y, ey, hyν, -, hTy⟩ :=
    Hex μ pB.ν m1 hpBT hμ pB.hν hpB.ge pB.incl pB.incl_arrow qB hqB hqBμ
  have hyμ : y.ν = μ := hyν.trans hpB
  have hP' : General.IsProductTied pB qB (pB.join y) (Equiv.sumCongr (Equiv.refl pB.idx) ey) := by
    refine ⟨pB, Equiv.refl _, SameGaloisType.refl pB, y, ey, hTy, ?_⟩
    have h : (Equiv.sumCongr (Equiv.refl pB.idx) ey).symm.trans
        (Equiv.sumCongr (Equiv.refl pB.idx) ey) = Equiv.refl (pB.idx ⊕ y.idx) :=
      Equiv.symm_trans_self _
    exact h ▸ SameGaloisType.refl (pB.join y)
  have H := Hbc μ m2 hμ X p q hp hq hpμ hqμ μ m2 hμ le_rfl B f hf j e pB qB jB (pB.join y)
    eP eQ eJ (Equiv.sumCongr (Equiv.refl pB.idx) ey) hP hTP hTQ hTJ hP' hj hpB hqB
    jB (pB.join y) (Equiv.refl _) (Equiv.refl _) (SameGaloisType.refl _) (SameGaloisType.refl _)
    hjB hyμ
  have H2 := infra_612s_sameGalois_trans_equiv H
    ((Equiv.sumCongr eP eQ).trans (Equiv.sumCongr (Equiv.refl pB.idx) ey))
  refine ⟨pB, Equiv.refl _, SameGaloisType.refl pB, y, ey, hTy, ?_⟩
  refine infra_713s_sg_congr H2 (Equiv.ext fun k => rfl) (Equiv.ext fun k => ?_)
  · show _ = k
    rcases k with a | b
    · exact congrArg Sum.inl (eP.apply_symm_apply a)
    · show Sum.inr (ey (eQ (eQ.symm (ey.symm b)))) = Sum.inr b
      rw [eQ.apply_symm_apply, ey.apply_symm_apply]

/-- **Base change of level finite products at one level (any scheme).** -/
theorem infra_713s_finite_base_change {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) {X B : W.Object μ hμ}
        (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ B))
        (hf : W.permitted (X := X) (Y := B) f)
        (n : ℕ) (b : Fin n → TupleOver K S W hμ X), (∀ i, (b i).ν = μ ∧ Finite (b i).idx) →
        ∀ (j : TupleOver K S W hμ X) (E : (Σ i, (b i).idx) ≃ j.idx),
        j.ν = μ → General.IsFiniteProductTiedLevel n b j E →
        ∀ (bB : Fin n → TupleOver K S W hμ B) (eB : ∀ i, (b i).idx ≃ (bB i).idx),
          (∀ i, (bB i).ν = μ) → (∀ i, General.IsTiedFree f (b i) (bB i) (eB i)) →
          ∀ (jB : TupleOver K S W hμ B) (eJ : j.idx ≃ jB.idx),
          jB.ν = μ → General.IsTiedFree f j jB eJ →
          General.IsFiniteProductTiedLevel n bB jB
            ((Equiv.sigmaCongrRight eB).symm.trans (E.trans eJ)) := by
  obtain ⟨T1, h1, Hex⟩ := infra_610s_exist W hW T5 hT5
  obtain ⟨T2, h2, Hbin⟩ := infra_713s_product_base_change W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  rintro μ ⟨m1, m2⟩ hμ X B f hf n
  have hfinlt : ∀ (α : Type u), Finite α → #α < μ := fun α _ =>
    (Cardinal.lt_aleph0_of_finite α).trans_le (W.eligible_infinite _ hμ)
  induction n with
  | zero =>
    intro b hb j E hj h bB eB hbB hT jB eJ hjB hJ
    have : IsEmpty j.idx := h
    exact eJ.symm.isEmpty
  | succ n ih =>
    intro b hb j E hj h bB eB hbB hT jB eJ hjB hJ
    obtain ⟨left, El, hlν, hL, e, hP, h1, h2⟩ := h
    have hfinL : Finite left.idx := by
      have : Finite (Σ i : Fin n, (b i.castSucc).idx) := by
        have := fun i : Fin n => (hb i.castSucc).2
        exact inferInstance
      exact Finite.of_equiv _ El
    obtain ⟨leftB, eL, hLν, -, hTL⟩ :=
      Hex μ μ m1 m1 hμ hμ le_rfl f hf left hlν (hfinlt _ hfinL)
    have IH := ih (fun i => b i.castSucc) (fun i => hb _) left El hlν hL
      (fun i => bB i.castSucc) (fun i => eB i.castSucc) (fun i => hbB _) (fun i => hT _)
      leftB eL hLν hTL
    have hlast := hb (Fin.last n)
    have := hlast.2
    have hPB := Hbin μ m2 hμ f hf left (b (Fin.last n)) j e hlν hlast.1 hj (hfinlt _ hfinL)
      (hfinlt _ inferInstance) hP leftB (bB (Fin.last n)) jB eL (eB _) eJ hLν (hbB _) hjB
      hTL (hT _) hJ
    refine ⟨leftB, _, hLν, IH, _, hPB, fun i k => ?_, fun k => ?_⟩
    · show eJ (E ⟨i.castSucc, (eB i.castSucc).symm k⟩) =
        eJ (e (Sum.inl (eL.symm (eL (El ⟨i, (eB i.castSucc).symm k⟩)))))
      exact congrArg eJ ((h1 i _).trans (by rw [eL.symm_apply_apply]))
    · exact congrArg eJ (h2 ((eB (Fin.last n)).symm k))

end
end AEC
end

/-! ### From infra_713s_to_level -/
section
/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: a plain finite tied product of finite factors, read on a level-`μ` copy, is a level
  product (every partial product at the level of the base)
- excerpt: aec.tex 3075 "The finite projections of a free lift are the free lifts of the finite
  projections, by Proposition 6.12. They are therefore the required products of the lifted marginal
  types." (Proposition 6.12 applies to the level products; aec.tex 2664, Cor 6.7: "Types of tuples
  of length less than ν over A obtained in a larger object are actual ν-types".)
- note: piece of `infra_713s_lift_proj`; any-scheme port of `infra_712_finiteProduct_toLevel`
  (`AEC/Section7/Lemma712Products.lean`). Every partial product is replaced by a level-`μ` copy
  with an arrow back to its host (mixed downward closure, Definition 5.2(2)); Galois
  identifications pull back along that arrow inside the same amalgam, so no cross-level
  transitivity is used. Label: interpretation (not a REPAIR OF ENGLISH PROOF, not a REPAIR OF STUB DECOMPOSITION).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

namespace General

/-- `h` carries the host of `p₁` into the host of `p₂` over the base, matching the tuples
along `e` (any scheme; the single-model form is `infra_78_HostRel`). -/
def HostRel713 {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {B : W.Object μ hμ}
    (p₁ p₂ : TupleOver K S W hμ B)
    (h : SystemArrow K S (W.asSystem p₁.hν p₁.host) (W.asSystem p₂.hν p₂.host))
    (e : p₁.idx ≃ p₂.idx) : Prop :=
  (∀ v x, h.onVertex v (p₁.incl.onVertex v x) = p₂.incl.onVertex v x) ∧
  ∀ k, p₂.val (e k) = h.mapOcc (p₁.val k)

end General

/-- Galois identifications pull back along a host relation (one amalgam, no transitivity;
any scheme). -/
theorem infra_713s_sameGalois_pull {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    {t' t s : TupleOver K S W hμ A}
    {r : SystemArrow K S (W.asSystem t'.hν t'.host) (W.asSystem t.hν t.host)}
    (hr : W.permitted (X := t'.host) (Y := t.host) r)
    {e : t'.idx ≃ t.idx} (hR : General.HostRel713 t' t r e) {ι : Type u}
    {e1 : t.idx ≃ ι} {e2 : s.idx ≃ ι} (h : SameGaloisType t s e1 e2) :
    SameGaloisType t' s (e.trans e1) e2 := by
  obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, hv⟩ := h
  refine ⟨ρ, hρ, top, SystemArrow.comp r f1, f2, W.comp r f1 hr hf1, hf2, fun v => ?_,
    fun i => ?_⟩
  · rw [← hc v]
    ext x
    show f1.onVertex v (r.onVertex v (t'.incl.onVertex v x)) = _
    rw [hR.1 v x]; rfl
  · rw [← hv i]
    have hk := hR.2 (e.symm (e1.symm i))
    rw [Equiv.apply_symm_apply] at hk
    show (⟨(t'.val (e.symm (e1.symm i))).1, f1.onVertex _ (r.onVertex _
      (t'.val (e.symm (e1.symm i))).2)⟩ : Occurrence K S _) = _
    rw [hk]; rfl

/-- A level-`μ` copy with an arrow back to the host (mixed downward closure; any scheme). -/
theorem infra_713s_level_copy {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {A : W.Object μ hμ} (t : TupleOver K S W hμ A) (hidx : #t.idx ≤ μ) :
    ∃ (t' : TupleOver K S W hμ A) (e : t'.idx ≃ t.idx)
      (r : SystemArrow K S (W.asSystem t'.hν t'.host) (W.asSystem t.hν t.host)),
      t'.ν = μ ∧ W.permitted (X := t'.host) (Y := t.host) r ∧ General.HostRel713 t' t r e := by
  classical
  have hdown : HasMixedDownward W := hW.2.1
  by_cases hv : Nonempty S.Vertex
  · obtain ⟨v⟩ := hv
    have hle : μ ≤ t.ν := by
      have a := W.vertex_card hμ A v
      have b := W.vertex_card t.hν t.host v
      exact a.symm.le.trans
        ((Cardinal.mk_le_of_injective (t.incl.onVertex v).injective).trans b.le)
    have hb : #(Occurrence K S (W.asSystem hμ A) ⊕ t.idx) ≤ μ := by
      rw [mk_sum, lift_id, lift_id]
      exact (add_le_add (General.cardOcc A) hidx).trans
        (add_eq_self (W.eligible_infinite _ hμ)).le
    obtain ⟨Y, j, hj, hjr⟩ :=
      hdown.downward t.hν hμ t.host _ (Sum.elim t.incl.mapOcc t.val) hle hb
    obtain ⟨f, hf, hfj⟩ := General.factorImage t.incl j t.incl_arrow hj (fun a => hjr (.inl a))
    choose b hb using fun i => hjr (.inr i)
    refine ⟨⟨μ, hμ, Y, f, hf, t.idx, b⟩, Equiv.refl _, j, rfl, hj, fun w x => ?_, fun k => ?_⟩
    · rw [← hfj]; rfl
    · exact hb k
  · refine ⟨⟨μ, hμ, A, SystemArrow.refl _, W.structural_iso _ _ _ (W.isStructIso_refl _), t.idx,
      fun i => (hv ⟨(t.val i).1⟩).elim⟩, Equiv.refl _, t.incl, rfl, t.incl_arrow,
      fun w => (hv ⟨w⟩).elim, fun k => (hv ⟨(t.val k).1⟩).elim⟩

/-- Tied products pull back along a host relation of the joint (any scheme). -/
theorem infra_713s_productTied_pull_joint {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    {p q j j' : TupleOver K S W hμ A} {e : p.idx ⊕ q.idx ≃ j.idx}
    {r : SystemArrow K S (W.asSystem j'.hν j'.host) (W.asSystem j.hν j.host)}
    (hr : W.permitted (X := j'.host) (Y := j.host) r)
    {eJ : j'.idx ≃ j.idx} (hR : General.HostRel713 j' j r eJ) (h : General.IsProductTied p q j e) :
    General.IsProductTied p q j' (e.trans eJ.symm) := by
  obtain ⟨x, ex, hS, y, ey, hT, hJ⟩ := h
  refine ⟨x, ex, hS, y, ey, hT, ?_⟩
  exact infra_713s_sameGalois_pull hr hR hJ

/-- Tied products pull back along a host relation of the first factor (any scheme). -/
theorem infra_713s_productTied_pull_left {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    {p p' q j : TupleOver K S W hμ A} {e : p.idx ⊕ q.idx ≃ j.idx}
    {r : SystemArrow K S (W.asSystem p'.hν p'.host) (W.asSystem p.hν p.host)}
    (hr : W.permitted (X := p'.host) (Y := p.host) r)
    {ep : p'.idx ≃ p.idx} (hR : General.HostRel713 p' p r ep) (h : General.IsProductTied p q j e) :
    General.IsProductTied p' q j ((Equiv.sumCongr ep (Equiv.refl _)).trans e) := by
  obtain ⟨x, ex, hS, y, ey, hT, hJ⟩ := h
  refine ⟨x, ep.trans ex, infra_713s_sameGalois_pull hr hR hS, y, ey, hT, ?_⟩
  have heq : ((Equiv.sumCongr ep (Equiv.refl q.idx)).trans e).symm.trans
      (Equiv.sumCongr (ep.trans ex) ey) = e.symm.trans (Equiv.sumCongr ex ey) := by
    ext k
    rcases hk : e.symm k with a | b <;> simp [hk]
  rw [heq]
  exact hJ

/-- **Plain finite tied products of finite factors are level products on level copies (any
scheme).** -/
theorem infra_713s_finite_to_level {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {A : W.Object μ hμ} :
    ∀ (n : ℕ) (b : Fin n → TupleOver K S W hμ A),
      (∀ i, Finite (b i).idx) →
      ∀ (j : TupleOver K S W hμ A) (E : (Σ i, (b i).idx) ≃ j.idx),
      General.IsFiniteProductTied n b j E →
      ∀ (j' : TupleOver K S W hμ A) (eJ : j'.idx ≃ j.idx)
        (r : SystemArrow K S (W.asSystem j'.hν j'.host) (W.asSystem j.hν j.host)),
        W.permitted (X := j'.host) (Y := j.host) r → General.HostRel713 j' j r eJ →
        General.IsFiniteProductTiedLevel n b j' (E.trans eJ.symm)
  | 0, _, _, _, _, h, _, eJ, _, _, _ => ⟨fun k => h.false (eJ k)⟩
  | n + 1, b, hb, j, E, h, j', eJ, r, hr, hR => by
    obtain ⟨left, El, hL, e, hP, h1, h2⟩ := h
    have hfin : Finite left.idx := by
      have : Finite (Σ i : Fin n, (b i.castSucc).idx) := by
        have := fun i : Fin n => hb i.castSucc
        exact inferInstance
      exact Finite.of_equiv _ El
    obtain ⟨left', eL, rL, hν, hrL, hRL⟩ := infra_713s_level_copy hW left
      ((Cardinal.lt_aleph0_of_finite _).le.trans (W.eligible_infinite _ hμ))
    have hIH : General.IsFiniteProductTiedLevel n (fun i => b i.castSucc) left'
        (El.trans eL.symm) :=
      infra_713s_finite_to_level hW n (fun i => b i.castSucc) (fun i => hb _) left El hL left'
        eL rL hrL hRL
    have hP1 : General.IsProductTied left' (b (Fin.last n)) j
        ((Equiv.sumCongr eL (Equiv.refl _)).trans e) :=
      infra_713s_productTied_pull_left (p := left) (p' := left') (q := b (Fin.last n)) (j := j)
        (e := e) hrL hRL hP
    have hP2 : General.IsProductTied left' (b (Fin.last n)) j'
        (((Equiv.sumCongr eL (Equiv.refl _)).trans e).trans eJ.symm) :=
      infra_713s_productTied_pull_joint (p := left') (q := b (Fin.last n)) (j := j) (j' := j')
        (e := (Equiv.sumCongr eL (Equiv.refl _)).trans e) hr hR hP1
    refine ⟨left', El.trans eL.symm, hν, hIH,
      ((Equiv.sumCongr eL (Equiv.refl _)).trans e).trans eJ.symm, hP2, fun i k => ?_, fun k => ?_⟩
    · show eJ.symm (E ⟨i.castSucc, k⟩) = eJ.symm (e (Sum.inl (eL (eL.symm (El ⟨i, k⟩)))))
      rw [Equiv.apply_symm_apply, h1]
    · show eJ.symm (E ⟨Fin.last n, k⟩) = eJ.symm (e (Sum.inr k))
      rw [h2]

end
end AEC
end

/-! ### From infra_713s_wt_defs -/
section
/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: the pre-chain: a tied witnessing chain without its freeness field
- excerpt: aec.tex 3062 "For the first assertion, maintain a common ambient containing the original list and the already constructed witnessing chain. ... At limits take the coherent unions."
- note: piece of `infra_713s_witness` (Lemma 7.12(1), arbitrary scheme); general-scheme counterpart of `TiedListPreChain` (Lemma712Existence.lean). Definitions only.
-/


namespace AEC
noncomputable section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

namespace General

/-- A tied list witnessing chain without its freeness field (Definition 7.10 minus
`tp(bᵢ/Mᵢ) = tp(bᵢ/A)^fr`). -/
structure TiedListPreChain {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {A : W.Object μ hμ} (L : TupleList W hμ A) [LinearOrder L.δ] where
  stage : WithTop L.δ → W.Object μ hμ
  into : ∀ j, SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ (stage j))
  into_arrow : ∀ j, W.permitted (X := A) (Y := stage j) (into j)
  step : ∀ {i j : WithTop L.δ}, i ≤ j →
    SystemArrow K S (W.asSystem hμ (stage i)) (W.asSystem hμ (stage j))
  step_arrow : ∀ {i j : WithTop L.δ} (h : i ≤ j), W.permitted (X := stage i) (Y := stage j) (step h)
  step_comp : ∀ {i j k : WithTop L.δ} (hij : i ≤ j) (hjk : j ≤ k) (v : S.Vertex),
    ((step hjk).onVertex v).comp ((step hij).onVertex v) = (step (hij.trans hjk)).onVertex v
  into_step : ∀ {i j : WithTop L.δ} (h : i ≤ j) (v : S.Vertex),
    ((step h).onVertex v).comp ((into i).onVertex v) = (into j).onVertex v
  first : ∀ i, (∀ k, i ≤ k) → ∀ v, Function.Bijective ((into i).onVertex v)
  continuous : ∀ j, (∀ i, ¬ i ⋖ j) → (∃ i, i < j) →
    ∀ v (x : ((W.asSystem hμ (stage j)).obj v).carrier),
      ∃ i, ∃ h : i < j, ∃ y, (step h.le).onVertex v y = x
  top : W.Object μ hμ
  toTop : SystemArrow K S (W.asSystem hμ (stage ⊤)) (W.asSystem hμ top)
  toTop_arrow : W.permitted (X := stage ⊤) (Y := top) toTop
  listToTop : SystemArrow K S (W.asSystem hμ L.host) (W.asSystem hμ top)
  listToTop_arrow : W.permitted (X := L.host) (Y := top) listToTop
  comm_A : ∀ v, (toTop.onVertex v).comp ((into ⊤).onVertex v) =
    (listToTop.onVertex v).comp (L.incl.onVertex v)
  mark : ∀ (i : L.δ) (j : WithTop L.δ), (i : WithTop L.δ) < j →
    L.indexAt i → Occurrence K S (W.asSystem hμ (stage j))
  mark_step : ∀ (i : L.δ) {j k : WithTop L.δ} (hj : (i : WithTop L.δ) < j) (hjk : j ≤ k)
    (a : L.indexAt i), (step hjk).mapOcc (mark i j hj a) = mark i k (lt_of_lt_of_le hj hjk) a
  mark_spec : ∀ (i : L.δ) (a : L.indexAt i),
    toTop.mapOcc (mark i ⊤ (WithTop.coe_lt_top i) a) = listToTop.mapOcc (L.val i a)

namespace TiedListPreChain

variable {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
  {A : W.Object μ hμ} {L : TupleList W hμ A} [LinearOrder L.δ]

/-- All-dominated increments (Definition 7.10). -/
def AllDominatedIncrement (C : TiedListPreChain L) : Prop :=
  ∀ (i : L.δ) (j : WithTop L.δ) (h : (i : WithTop L.δ) ⋖ j),
    AllDominated (C.step h.le) (C.step_arrow h.le) (L.indexAt i) (C.mark i j h.lt)

/-- The freeness field of Definition 7.10 at `i`: `tp(bᵢ/Mᵢ) = tp(bᵢ/A)^fr_{Mᵢ}` (tied). -/
def FreeAt (C : TiedListPreChain L) (i : L.δ) : Prop :=
  IsTiedFree (C.into (i : WithTop L.δ))
    ((asTuple (C.step (le_top : (i : WithTop L.δ) ≤ ⊤)) (C.step_arrow _)
        (C.mark i ⊤ (WithTop.coe_lt_top i))).restrict (C.into (i : WithTop L.δ)) (C.into_arrow _))
    (asTuple (C.step (le_top : (i : WithTop L.δ) ≤ ⊤)) (C.step_arrow _)
      (C.mark i ⊤ (WithTop.coe_lt_top i)))
    (Equiv.refl _)

/-- A pre-chain whose marks are free is a tied witnessing chain. -/
def toChain (C : TiedListPreChain L) (hfree : ∀ i, C.FreeAt i) : TiedListWitnessingChain L where
  stage := C.stage
  into := C.into
  into_arrow := C.into_arrow
  step := C.step
  step_arrow := C.step_arrow
  step_comp := C.step_comp
  into_step := C.into_step
  first := C.first
  continuous := C.continuous
  top := C.top
  toTop := C.toTop
  toTop_arrow := C.toTop_arrow
  listToTop := C.listToTop
  listToTop_arrow := C.listToTop_arrow
  comm_A := C.comm_A
  mark := C.mark
  mark_step := C.mark_step
  mark_spec := C.mark_spec
  free := hfree

end TiedListPreChain
end General

end
end AEC
end

/-! ### From infra_713s_wu_limit -/
section
/-!
- result: Lemma 7.12(2) (uniqueness), arbitrary working scheme
- step: the limit step of the common objects `N_i`
- excerpt: aec.tex 3058 "At limits, coherent unions give the required arrows."
- note: piece of `infra_713s_wu_common`; general-scheme port of `infra_712u_packed_limit`
  (with `infra_712u_factor_continuous`). At a limit stage `k` of the two witnessing chains
  (continuous there, Definition 7.10 "A witnessing chain is a continuous chain"), a coherent
  system of common objects `N_i` (`i < k`) receiving both chains compatibly has a union
  (Definition 5.2 chain unions) receiving both stages `M_k`, `M'_k`. The hypothesis
  that some cofinal set of at most `μ` earlier indices exists (`hcover`) gives the "total
  cardinality µ" clause of the chain-union axiom (aec.tex 2101 "For an increasing nonempty chain
  of objects at level µ, whose union has total cardinality µ, the union is an object at that
  level"): the union is generated by the `N_d`, `d` in the cofinal set. REPAIR OF STUB
  DECOMPOSITION: the earlier bound `#(Set.Iio k) ≤ μ` is the special case of the
  whole set `Set.Iio k`; the cofinal form also serves chains longer than the level
  (`infra_713s_wu_long`). Interpretation, not a repair of the English proof.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- A vertexwise bijective system arrow has a two-sided inverse arrow (any shape; copy of
`infra_82_inverse_arrow_general`, which lives in Section 8). -/
theorem infra_713s_wu_inverse_arrow {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {X Y : SystemObject K S}
    (e : SystemArrow K S X Y) (hbij : ∀ v, Function.Bijective (e.onVertex v)) :
    ∃ g : SystemArrow K S Y X,
      (∀ v x, e.onVertex v (g.onVertex v x) = x) ∧
      (∀ v x, g.onVertex v (e.onVertex v x) = x) := by
  classical
  let E : ∀ v, (X.obj v).carrier ≃[K.τ] (Y.obj v).carrier := fun v =>
    { toEquiv := Equiv.ofBijective _ (hbij v)
      map_fun' := fun φ x => (e.onVertex v).map_fun φ x
      map_rel' := fun r x => (e.onVertex v).map_rel r x }
  have hEg : ∀ v, (e.onVertex v).comp (E v).symm.toEmbedding =
      Language.Embedding.refl K.τ (Y.obj v).carrier := fun v => by
    ext y
    exact (E v).apply_symm_apply y
  refine ⟨⟨fun v => (E v).symm.toEmbedding, fun v => K.coherence _ _ (e.onVertex v)
      (K.strong_refl _ (Y.inK v)) (e.onVertex_strong v) (hEg v), ?_⟩,
    fun v x => (E v).apply_symm_apply x, fun v x => (E v).symm_apply_apply x⟩
  intro i j h
  ext y
  apply (e.onVertex j).injective
  simp only [Language.Embedding.comp_apply, Language.Equiv.coe_toEmbedding]
  have hL : e.onVertex j ((E j).symm (Y.edge h y)) = Y.edge h y :=
    (E j).apply_symm_apply _
  have hR : e.onVertex j (X.edge h ((E i).symm y)) =
      Y.edge h (e.onVertex i ((E i).symm y)) := by
    simpa [Language.Embedding.comp_apply] using
      DFunLike.congr_fun (e.comm h) ((E i).symm y)
  have hy : e.onVertex i ((E i).symm y) = y := (E i).apply_symm_apply y
  rw [hL, hR, hy]

/-- A witnessing chain's reflexive step is the identity (any scheme). -/
theorem infra_713s_wu_step_refl {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {A : W.Object μ hμ} {L : TupleList W hμ A} [LinearOrder L.δ]
    (D : General.TiedListWitnessingChain L) (i : WithTop L.δ) (h : i ≤ i) :
    D.step h = SystemArrow.refl _ :=
  SystemArrow.ext fun v => DFunLike.ext _ _ fun x => by
    have e := DFunLike.congr_fun (D.step_comp h h v) x
    exact ((D.step h).onVertex v).injective e

/-- **Arrows out of a continuous stage (any scheme).** If a stage `M_k` of a witnessing chain is
continuous (Definition 7.10), a coherent family of arrows `M_{φ i} → Z` along a cofinal
monotone `φ` into `k` factors through `M_k`: the chain union of the earlier stages (Definition 5.2)
maps onto `M_k`, and its inverse (coherence) composed with the universal arrow gives the factor.
Port of `infra_712u_factor_continuous`. -/
theorem infra_713s_wu_factor_continuous {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {A : W.Object μ hμ} {L : TupleList W hμ A} [LinearOrder L.δ]
    (D : General.TiedListWitnessingChain L) (k : WithTop L.δ) (hs : ∀ i, ¬ i ⋖ k)
    (hne : ∃ i, i < k)
    {ι : Type u} [LinearOrder ι] [Nonempty ι] (φ : ι → WithTop L.δ) (hφm : Monotone φ)
    (hφ : ∀ i, φ i < k) (hcof : ∀ j, j < k → ∃ i, j ≤ φ i)
    (Z : W.Object μ hμ)
    (t : ∀ i : ι, SystemArrow K S (W.asSystem hμ (D.stage (φ i))) (W.asSystem hμ Z))
    (ht : ∀ i, W.permitted (X := D.stage (φ i)) (Y := Z) (t i))
    (htc : ∀ i j (h : i ≤ j), SystemArrow.comp (D.step (hφm h)) (t j) = t i) :
    ∃ T : SystemArrow K S (W.asSystem hμ (D.stage k)) (W.asSystem hμ Z),
      W.permitted (X := D.stage k) (Y := Z) T ∧
      ∀ i, SystemArrow.comp (D.step (le_of_lt (hφ i))) T = t i := by
  classical
  have hU := hW.1
  -- every element of `M_k` comes from some `M_{φ i}` (continuity and cofinality)
  have hcover : ∀ v (x : ((W.asSystem hμ (D.stage k)).obj v).carrier),
      ∃ i : ι, ∃ y, (D.step (le_of_lt (hφ i))).onVertex v y = x := by
    intro v x
    obtain ⟨j, hj, y, rfl⟩ := D.continuous k hs hne v x
    obtain ⟨i, hi⟩ := hcof j hj
    refine ⟨i, (D.step hi).onVertex v y, ?_⟩
    exact DFunLike.congr_fun (D.step_comp hi (le_of_lt (hφ i)) v) y
  have hrefl : ∀ i : ι, D.step (hφm (le_refl i)) = SystemArrow.refl _ :=
    fun i => infra_713s_wu_step_refl D _ _
  have hcomp : ∀ (i j l : ι) (hij : i ≤ j) (hjl : j ≤ l),
      SystemArrow.comp (D.step (hφm hij)) (D.step (hφm hjl)) = D.step (hφm (hij.trans hjl)) :=
    fun i j l hij hjl => SystemArrow.ext fun v => D.step_comp _ _ v
  have hcard : ∀ v, ∃ Aset : Set (Σ i : ι, ((W.asSystem hμ (D.stage (φ i))).obj v).carrier),
      #Aset ≤ μ ∧ ∀ i (x : ((W.asSystem hμ (D.stage (φ i))).obj v).carrier), ∃ p, p ∈ Aset ∧
        ∃ (m : ι) (him : i ≤ m) (hpm : p.1 ≤ m),
          (D.step (hφm him)).onVertex v x = (D.step (hφm hpm)).onVertex v p.2 := by
    intro v
    let c : ((W.asSystem hμ (D.stage k)).obj v).carrier →
        Σ i : ι, ((W.asSystem hμ (D.stage (φ i))).obj v).carrier :=
      fun x => ⟨(hcover v x).choose, (hcover v x).choose_spec.choose⟩
    have hc : ∀ x, (D.step (le_of_lt (hφ (c x).1))).onVertex v (c x).2 = x :=
      fun x => (hcover v x).choose_spec.choose_spec
    refine ⟨Set.range c, ?_, fun i x => ?_⟩
    · refine (Cardinal.mk_range_le).trans ?_
      exact (W.vertex_card hμ (D.stage k) v).le
    · let x' := (D.step (le_of_lt (hφ i))).onVertex v x
      refine ⟨c x', ⟨x', rfl⟩, max i (c x').1, le_max_left _ _, le_max_right _ _, ?_⟩
      apply ((D.step (le_of_lt (hφ (max i (c x').1)))).onVertex v).injective
      have e1 := DFunLike.congr_fun (D.step_comp (hφm (le_max_left i (c x').1))
        (le_of_lt (hφ (max i (c x').1))) v) x
      have e2 := DFunLike.congr_fun (D.step_comp (hφm (le_max_right i (c x').1))
        (le_of_lt (hφ (max i (c x').1))) v) (c x').2
      exact (e1.trans (hc x').symm).trans e2.symm
  obtain ⟨U₀, m, hm, hmc, hmcov, hfac⟩ := hU.union hμ ι (fun i => D.stage (φ i))
    (fun i j h => D.step (hφm h)) (fun i j h => D.step_arrow _) hrefl hcomp hcard
  -- the union maps onto `M_k`
  obtain ⟨toK, htoK, htoKc⟩ := hfac hμ (D.stage k) (fun i => D.step (le_of_lt (hφ i)))
    (fun i => D.step_arrow _) (fun i j h => SystemArrow.ext fun v => D.step_comp _ _ v) le_rfl
  have hbij : ∀ v, Function.Bijective (toK.onVertex v) := by
    intro v
    refine ⟨(toK.onVertex v).injective, fun x => ?_⟩
    obtain ⟨i, y, rfl⟩ := hcover v x
    refine ⟨(m i).onVertex v y, ?_⟩
    have := congrArg (fun F => SystemArrow.onVertex F v y) (htoKc i)
    exact this
  obtain ⟨inv, hinv1, hinv2⟩ := infra_713s_wu_inverse_arrow toK hbij
  have hinvp : W.permitted (X := D.stage k) (Y := U₀) inv :=
    W.coherent inv (SystemArrow.refl _) toK
      (W.structural_iso _ _ _ (W.isStructIso_refl _)) htoK
      (fun v => DFunLike.ext _ _ fun x => hinv1 v x)
  obtain ⟨ψ, hψ, hψc⟩ := hfac hμ Z t ht htc le_rfl
  refine ⟨SystemArrow.comp inv ψ, W.comp _ _ hinvp hψ, fun i => ?_⟩
  refine SystemArrow.ext fun v => DFunLike.ext _ _ fun y => ?_
  have e1 := congrArg (fun F => SystemArrow.onVertex F v y) (htoKc i)
  have e2 := congrArg (fun F => SystemArrow.onVertex F v y) (hψc i)
  show ψ.onVertex v (inv.onVertex v ((D.step _).onVertex v y)) = (t i).onVertex v y
  have e1' : (D.step (le_of_lt (hφ i))).onVertex v y = toK.onVertex v ((m i).onVertex v y) :=
    e1.symm
  rw [e1', hinv2]
  exact e2

/-- **Lemma 7.12(2), limit of the common objects (arbitrary scheme).** -/
theorem infra_713s_wu_limit {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {A : W.Object μ hμ} {L L' : TupleList W hμ A} [LinearOrder L.δ] [LinearOrder L'.δ]
    (C : General.TiedListWitnessingChain L) (C' : General.TiedListWitnessingChain L')
    (E : WithTop L.δ ≃o WithTop L'.δ) (k : WithTop L.δ) (hs : ∀ i, ¬ i ⋖ k) (hne : ∃ i, i < k)
    (hcover : ∃ D : Set (Set.Iio k), #D ≤ μ ∧ ∀ i : Set.Iio k, ∃ d ∈ D, i ≤ d)
    (N : Set.Iio k → W.Object μ hμ)
    (n : ∀ i j : Set.Iio k, i ≤ j → SystemArrow K S (W.asSystem hμ (N i)) (W.asSystem hμ (N j)))
    (hn : ∀ i j h, W.permitted (X := N i) (Y := N j) (n i j h))
    (hid : ∀ i, n i i le_rfl = SystemArrow.refl _)
    (hcomp : ∀ i j l (hij : i ≤ j) (hjl : j ≤ l),
      SystemArrow.comp (n i j hij) (n j l hjl) = n i l (hij.trans hjl))
    (G : ∀ i : Set.Iio k, SystemArrow K S (W.asSystem hμ (C.stage i)) (W.asSystem hμ (N i)))
    (G' : ∀ i : Set.Iio k, SystemArrow K S (W.asSystem hμ (C'.stage (E i))) (W.asSystem hμ (N i)))
    (hG : ∀ i : Set.Iio k, W.permitted (X := C.stage i) (Y := N i) (G i))
    (hG' : ∀ i : Set.Iio k, W.permitted (X := C'.stage (E i)) (Y := N i) (G' i))
    (hnG : ∀ i j (h : i ≤ j), SystemArrow.comp (G i) (n i j h) =
      SystemArrow.comp (C.step (show i.1 ≤ j.1 from h)) (G j))
    (hnG' : ∀ i j (h : i ≤ j), SystemArrow.comp (G' i) (n i j h) =
      SystemArrow.comp (C'.step (E.monotone (show i.1 ≤ j.1 from h))) (G' j)) :
    ∃ (U : W.Object μ hμ)
      (l : ∀ i : Set.Iio k, SystemArrow K S (W.asSystem hμ (N i)) (W.asSystem hμ U))
      (Gk : SystemArrow K S (W.asSystem hμ (C.stage k)) (W.asSystem hμ U))
      (Gk' : SystemArrow K S (W.asSystem hμ (C'.stage (E k))) (W.asSystem hμ U)),
      (∀ i, W.permitted (X := N i) (Y := U) (l i)) ∧
      W.permitted (X := C.stage k) (Y := U) Gk ∧ W.permitted (X := C'.stage (E k)) (Y := U) Gk' ∧
      (∀ i j (h : i ≤ j), SystemArrow.comp (n i j h) (l j) = l i) ∧
      (∀ i : Set.Iio k, SystemArrow.comp (C.step (le_of_lt i.2)) Gk = SystemArrow.comp (G i) (l i)) ∧
      (∀ i : Set.Iio k, SystemArrow.comp (C'.step (E.monotone (le_of_lt i.2))) Gk' =
        SystemArrow.comp (G' i) (l i)) := by
  classical
  have hU := hW.1
  have : Nonempty (Set.Iio k) := let ⟨i, hi⟩ := hne; ⟨⟨i, hi⟩⟩
  have hμ0 := W.eligible_infinite μ hμ
  -- the coherent union of the common objects (Definition 5.2, aec.tex 2101)
  obtain ⟨D, hD, hDc⟩ := hcover
  have hcardN : ∀ v, ∃ Aset : Set (Σ i : Set.Iio k, ((W.asSystem hμ (N i)).obj v).carrier),
      #Aset ≤ μ ∧ ∀ i (x : ((W.asSystem hμ (N i)).obj v).carrier), ∃ p, p ∈ Aset ∧
        ∃ (m : Set.Iio k) (him : i ≤ m) (hpm : p.1 ≤ m),
          (n i m him).onVertex v x = (n p.1 m hpm).onVertex v p.2 := by
    intro v
    refine ⟨{p | p.1 ∈ D}, ?_, fun i x => ?_⟩
    · calc #{p : Σ i : Set.Iio k, ((W.asSystem hμ (N i)).obj v).carrier | p.1 ∈ D}
          ≤ #(Σ d : D, ((W.asSystem hμ (N d.1)).obj v).carrier) := by
            refine Cardinal.mk_le_of_injective (f := fun p => ⟨⟨p.1.1, p.2⟩, p.1.2⟩) ?_
            rintro ⟨⟨a, x⟩, ha⟩ ⟨⟨b, y⟩, hb⟩ h
            simp only [Sigma.mk.inj_iff, Subtype.mk.injEq] at h
            obtain ⟨rfl, h2⟩ := h
            obtain rfl := eq_of_heq h2
            rfl
        _ = Cardinal.sum (fun d : D => #((W.asSystem hμ (N d.1)).obj v).carrier) :=
          Cardinal.mk_sigma _
        _ ≤ Cardinal.sum (fun _ : D => μ) :=
          Cardinal.sum_le_sum _ _ fun d => (W.vertex_card hμ (N d.1) v).le
        _ = #D * μ := by rw [Cardinal.sum_const']
        _ ≤ μ * μ := mul_le_mul_left hD μ
        _ = μ := Cardinal.mul_eq_self hμ0
    · obtain ⟨d, hd, hid'⟩ := hDc i
      refine ⟨⟨d, (n i d hid').onVertex v x⟩, hd, d, hid', le_rfl, ?_⟩
      rw [hid d]
      rfl
  obtain ⟨U, l, hl, hlc, -, -⟩ := hU.union hμ (Set.Iio k) N n hn hid hcomp hcardN
  -- both continuous stages factor through the union (aec.tex 3058 "coherent unions")
  obtain ⟨Gk, hGk, hGkc⟩ := infra_713s_wu_factor_continuous hW C k hs hne
    (fun i : Set.Iio k => i.1) (fun _ _ h => h) (fun i => i.2) (fun j hj => ⟨⟨j, hj⟩, le_rfl⟩)
    U (fun i => SystemArrow.comp (G i) (l i)) (fun i => W.comp _ _ (hG i) (hl i))
    (fun i j h => by
      rw [← hlc i j h]
      refine SystemArrow.ext fun v => DFunLike.ext _ _ fun x => ?_
      have := congrArg (fun F => SystemArrow.onVertex F v x) (hnG i j h)
      exact congrArg ((l j).onVertex v) this.symm)
  have hs' : ∀ i, ¬ i ⋖ E k := fun i hi => by
    have h1 : E (E.symm i) ⋖ E k := by rw [E.apply_symm_apply]; exact hi
    exact hs _ ((apply_covBy_apply_iff E).1 h1)
  obtain ⟨i0, hi0⟩ := hne
  obtain ⟨Gk', hGk', hGkc'⟩ := infra_713s_wu_factor_continuous hW C' (E k) hs'
    ⟨E i0, E.lt_iff_lt.2 hi0⟩
    (fun i : Set.Iio k => E i.1) (fun _ _ h => E.monotone h) (fun i => E.lt_iff_lt.2 i.2)
    (fun j hj => ⟨⟨E.symm j, by simpa using (E.symm.lt_iff_lt.2 hj)⟩, by simp⟩)
    U (fun i => SystemArrow.comp (G' i) (l i)) (fun i => W.comp _ _ (hG' i) (hl i))
    (fun i j h => by
      rw [← hlc i j h]
      refine SystemArrow.ext fun v => DFunLike.ext _ _ fun x => ?_
      have := congrArg (fun F => SystemArrow.onVertex F v x) (hnG' i j h)
      exact congrArg ((l j).onVertex v) this.symm)
  exact ⟨U, l, Gk, Gk', hl, hGk, hGk', hlc, hGkc, hGkc'⟩

end
end AEC
end

/-! ### From infra_713s_cf_project_mixed -/
section
/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: the mixed-level reading of the finite projections: a selection of coordinates of a tied free lift from level `ν` to a larger level `μ` is the tied free lift of the selected coordinates
- excerpt: aec.tex 3075 "The finite projections of a free lift are the free lifts of the finite projections, by Proposition 6.12. They are therefore the required products of the lifted marginal types. Applying witnessed uniqueness at the receiving base proves the first assertion, including its mixed-level interpretation."
- proof: as `infra_713s_cf_project`, with the bounded test taken at the receiving level `μ` (`infra_72_differing_test`), its size below the base level `ν` (closure of `ν`), and the move of the test into the base taken across levels (`infra_610s_ta_move`, `ν ≤ μ`).
- note: interpretation (not a repair): the mixed-level form of `infra_713s_cf_project`, used by `infra_713s_cont_whole` (Definition 7.7 lifts a type at `μ` to a chain at a larger level `μ'`).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

set_option maxHeartbeats 1600000 in
/-- **Finite projections of tied free lifts (any scheme, mixed levels `ν ≤ μ`).** -/
theorem infra_713s_cf_project_mixed {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν μ, ν ∈ T → μ ∈ T → ∀ (hν : ν ∈ W.eligible) (hμ : μ ∈ W.eligible), ν ≤ μ →
      ∀ {A : W.Object ν hν} {B : W.Object μ hμ}
        (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
        (hf : W.permitted (X := A) (Y := B) f)
        (p : TupleOver K S W hν A) (qB : TupleOver K S W hμ B) (eB : p.idx ≃ qB.idx),
        p.ν = ν → #p.idx < ν → qB.ν = μ →
        General.IsTiedFreeMixed f p qB eB →
        ∀ {ι : Type u} (ρ : ι → p.idx), Function.Injective ρ →
          General.IsTiedFreeMixed f (p.reindex ρ) (qB.reindex (fun j => eB (ρ j)))
            (Equiv.refl ι) := by
  classical
  obtain ⟨tail⟩ := infra_72_testing_tail W hW T5 hT5
  obtain ⟨T1, h1, Hseq⟩ := infra_69s_exists_seq W hW T5 hT5
  obtain ⟨T2, h2, Hex⟩ := infra_610s_exist W hW T5 hT5
  refine ⟨(tail.T ∩ T1) ∩ T2, (tail.subclass.inter h1).inter h2, ?_⟩
  rintro ν μ ⟨⟨hνT, hν1⟩, hν2⟩ ⟨⟨hμT, hμ1⟩, hμ2⟩ hν hμ hνμ A B f hf p qB eB hpν hidx hqBν hT ι ρ hρ
  have hν0 : ℵ₀ < ν := (tail.mem hνT).2.1
  have hιν : #ι < ν := (Cardinal.mk_le_of_injective hρ).trans_lt hidx
  have hιμ : #ι < μ := hιν.trans_le hνμ
  set q' := qB.reindex (fun j => eB (ρ j)) with hq'
  have hq'ν : q'.ν = μ := hqBν
  obtain ⟨r, er, hrν, -, hTr⟩ := Hex ν μ hν2 hμ2 hν hμ hνμ f hf (p.reindex ρ) hpν hιν
  have hS : SameGaloisType r q' er.symm (Equiv.refl ι).symm := by
    by_contra hneq
    obtain ⟨β, Y, hβ, hnot⟩ := infra_72_differing_test hW tail hμT r q' er.symm
      (Equiv.refl ι).symm hrν hq'ν hιμ hneq
    apply hnot
    -- the test is small at the base level `ν`
    have hτ0 : tail.g (max (#ι) ℵ₀) < ν :=
      (tail.mem hνT).2.2 _ (le_max_right _ _) (max_lt hιν hν0)
    obtain ⟨seq, hlo, hlong, -, -⟩ := Hseq ν hν1 hν p hpν hidx _ hτ0
    have hβτ : #β ≤ seq.τ := hβ.trans hlo
    have hβν : #β < ν := hβ.trans_lt hτ0
    obtain ⟨Y0, hmv⟩ := infra_610s_ta_move hW f hf hνμ seq Y hβν
    have d1 := hT seq Y Y0 hlong hβτ hβν hmv
    have d1' : W.DiagramEq (X := p.host) (Y := qB.host)
        (typeJoint (p := p.reindex ρ) Y0)
        (General.infra_612_anchored (Equiv.refl ι) q'.incl q'.val Y) :=
      infra_613s_diagramEq_of_eq (WorkingScheme.diagramEq_precomp p.host qB.host _ _
        (jointReindex (β := β) ρ) (jointReindex_injective ρ hρ) d1)
        (fun t => by cases t <;> rfl) (fun t => by cases t <;> rfl)
    let seqR := infra_713s_seqProject seq ρ hρ
    have hmvR : General.infra_78_isMoveMixed f seqR Y Y0 := fun i =>
      infra_613s_diagramEq_of_eq (WorkingScheme.diagramEq_precomp A B _ _
        (jointReindex (β := β) ρ) (jointReindex_injective ρ hρ) (hmv i))
        (fun t => by cases t <;> rfl) (fun t => by cases t <;> rfl)
    have d2 := hTr seqR Y Y0 hlong hβτ hβν hmvR
    have d := W.diagram_trans r.host p.host qB.host _ _ _
      (W.diagram_symm p.host r.host _ _ d2) d1'
    exact infra_613s_diagramEq_of_eq d (fun t => by cases t <;> rfl) (fun t => by cases t <;> rfl)
  intro seq' γ Z Z0 hlong hγ hγν hmv
  have dL := hTr seq' Z Z0 hlong hγ hγν hmv
  have hsum : #(ι ⊕ γ) < μ := by
    simp only [mk_sum, lift_id]
    exact add_lt_of_lt (hν0.le.trans hνμ) hιμ (hγν.trans_le hνμ)
  have hsr : #(ι ⊕ γ) < r.ν := by rw [hrν]; exact hsum
  have hsq : #(ι ⊕ γ) < q'.ν := by rw [hq'ν]; exact hsum
  have dS := infra_79s_diagramEq_of_sameGalois hS Z hsr hsq
  have dS' : W.DiagramEq (X := r.host) (Y := q'.host)
      (General.infra_612_anchored er r.incl r.val Z)
      (General.infra_612_anchored (Equiv.refl ι) q'.incl q'.val Z) :=
    infra_613s_diagramEq_of_eq dS (fun t => by cases t <;> rfl) (fun t => by cases t <;> rfl)
  exact W.diagram_trans _ r.host q'.host _ _ _ dL dS'

end
end AEC
end

/-! ### From infra_713s_cont_finite -/
section
/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: each finite sublist of the mark stays tied free at the union of the chain
- excerpt: aec.tex 3077 "Each finite sublist of the fixed mark is a finite tuple. Its actual free evaluations at the proper stages persist at the union by local character and transitivity."
- note: piece of `infra_713s_continuity`; the chain, arrow and lift are those of Definition 7.7
  (`General.SatisfiesContinuityTied`), at the levels of the closure tail that are also in the
  output class `T`. Interpretation (statement, Dec 8): aec.tex 2928 Definition 7.7 holds "at every
  sufficiently closed eligible level to which p is freely lifted", and 2938 "This is a direct
  application of Proposition 6.13": the chain level `µ'` is read as sufficiently closed for
  Proposition 6.13 as well (`µ' ∈ T`); Definition 7.7's tail is existential
  (`SatisfiesContinuityTied`: `∃ T ⊆ Cl.tail`), and `infra_713s_continuity` chooses it inside `T`.
- proof: for a finite injective selection `ix`, the stage hypotheses project to the selected
  coordinates (`infra_713s_cf_project`, aec.tex 3075 "The finite projections of a free lift are
  the free lifts of the finite projections"); local character (`infra_613s_local`, Prop 6.13)
  gives a stage `X_i` from which the selection is free over the union; transitivity
  (`infra_613s_trans`) gives freeness from `X_0`. Port of `infra_713_finite_continuity_level`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Finite sublists of the mark are tied free over the union of a Definition 7.7 chain.

Interpretation (statement): the chain level `µ'` lies in the output class `T` as well as in the
closure tail (aec.tex 2928 "at every sufficiently closed eligible level", 2938 "a direct
application of Proposition 6.13"). -/
theorem infra_713s_cont_finite {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ],
        General.ProductIndependentTied L → #(Σ i, L.indexAt i) < μ →
      ∀ μ' (hμ' : μ' ∈ W.eligible), μ' ∈ Cl.tail → μ' ∈ T → μ ≤ μ' →
      ∀ (C' : General.SameLevelChain W hμ')
        (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ' (C'.obj 0 C'.hlim.1)))
        (_hg : W.permitted (X := X) (Y := C'.obj 0 C'.hlim.1) g)
        (b : TupleOver K S W hμ' C'.unionObj) (e : L.whole.idx ≃ b.idx),
        b.ν = μ' →
        General.IsTiedFreeMixed g L.whole
          (b.restrict (C'.toUnion 0 C'.hlim.1) (C'.toUnion_arrow 0 C'.hlim.1)) e →
        (∀ (i : Ordinal.{u}) (hi : i < C'.δ),
          General.IsTiedFree (C'.le C'.hlim.1 hi (bot_le : (0 : Ordinal.{u}) ≤ i))
            (b.restrict (C'.toUnion 0 C'.hlim.1) (C'.toUnion_arrow 0 C'.hlim.1))
            (b.restrict (C'.toUnion i hi) (C'.toUnion_arrow i hi)) (Equiv.refl _)) →
        (∀ (ι : Type u) [Finite ι] (ix : ι → b.idx), Function.Injective ix →
          General.IsTiedFree (C'.toUnion 0 C'.hlim.1)
            ((b.restrict (C'.toUnion 0 C'.hlim.1) (C'.toUnion_arrow 0 C'.hlim.1)).reindex ix)
            (b.reindex ix) (Equiv.refl _)) := by
  classical
  obtain ⟨T1, h1, Hloc⟩ := infra_613s_local W hW T5 hT5
  obtain ⟨T2, h2, Hpr⟩ := infra_713s_cf_project W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  intro μ _ hμ X L _ _ _ hPI hsz μ' hμ' _ hμ'T hle C' g hg b e hb ht hst ι _ ix hix
  have hμ'inf : ℵ₀ ≤ μ' := W.eligible_infinite μ' hμ'
  have hιω : #ι < ℵ₀ := Cardinal.lt_aleph0_of_finite ι
  have hbidx : #b.idx < μ' := by
    have h0 : #b.idx = #(Σ i, L.indexAt i) := (Cardinal.mk_congr e).symm
    rw [h0]
    exact hsz.trans_le hle
  have hcof : ℵ₀ ≤ C'.δ.cof := Ordinal.aleph0_le_cof_iff.mpr (Ordinal.one_lt_cof_iff.mpr C'.hlim.2)
  -- the stage hypotheses, read on the selected coordinates
  have hAll : ∀ (i : Ordinal.{u}) (hi : i < C'.δ),
      General.IsTiedFree (C'.le C'.hlim.1 hi (bot_le : (0 : Ordinal.{u}) ≤ i))
        ((b.reindex ix).restrict (C'.toUnion 0 C'.hlim.1) (C'.toUnion_arrow 0 C'.hlim.1))
        ((b.reindex ix).restrict (C'.toUnion i hi) (C'.toUnion_arrow i hi)) (Equiv.refl _) :=
    fun i hi => Hpr μ' hμ'T.2 hμ' _ (C'.le_arrow C'.hlim.1 hi bot_le)
      (b.restrict (C'.toUnion 0 C'.hlim.1) (C'.toUnion_arrow 0 C'.hlim.1))
      (b.restrict (C'.toUnion i hi) (C'.toUnion_arrow i hi)) (Equiv.refl _) hb hbidx hb
      (hst i hi) ix hix
  -- local character: free over the union from some stage
  obtain ⟨i, hi, hF⟩ := Hloc μ' hμ'T.1 hμ' C' (b.reindex ix) hb (hιω.trans_le hμ'inf)
    (hιω.trans_le hcof)
  have hzero : (0 : Ordinal.{u}) ≤ i := bot_le
  have hA : General.IsTiedFree (C'.le C'.hlim.1 hi hzero)
      ((((b.reindex ix).restrict (C'.toUnion i hi) (C'.toUnion_arrow i hi))).restrict
        (C'.le C'.hlim.1 hi hzero) (C'.le_arrow C'.hlim.1 hi hzero))
      ((b.reindex ix).restrict (C'.toUnion i hi) (C'.toUnion_arrow i hi)) (Equiv.refl _) := by
    have hc := C'.toUnion_comp C'.hlim.1 hi hzero
    have key : ∀ (h : SystemArrow K S (W.asSystem hμ' (C'.obj 0 C'.hlim.1))
        (W.asSystem hμ' C'.unionObj)) (hh : W.permitted (X := C'.obj 0 C'.hlim.1)
        (Y := C'.unionObj) h),
        SystemArrow.comp (C'.le C'.hlim.1 hi hzero) (C'.toUnion i hi) = h →
        General.IsTiedFree (C'.le C'.hlim.1 hi hzero) ((b.reindex ix).restrict h hh)
          ((b.reindex ix).restrict (C'.toUnion i hi) (C'.toUnion_arrow i hi)) (Equiv.refl _) →
        General.IsTiedFree (C'.le C'.hlim.1 hi hzero)
          ((((b.reindex ix).restrict (C'.toUnion i hi) (C'.toUnion_arrow i hi))).restrict
            (C'.le C'.hlim.1 hi hzero) (C'.le_arrow C'.hlim.1 hi hzero))
          ((b.reindex ix).restrict (C'.toUnion i hi) (C'.toUnion_arrow i hi))
          (Equiv.refl _) := by
      intro h hh heq H
      subst heq
      exact H
    exact key _ _ hc (hAll i hi)
  -- transitivity: free from `X_0`
  have htrans := infra_613s_trans hW (C'.le C'.hlim.1 hi hzero) (C'.le_arrow C'.hlim.1 hi hzero)
    (C'.toUnion i hi) (C'.toUnion_arrow i hi) (b.reindex ix) hA hF
  have hcongr : ∀ (h : SystemArrow K S (W.asSystem hμ' (C'.obj 0 C'.hlim.1))
      (W.asSystem hμ' C'.unionObj)) (hh : W.permitted (X := C'.obj 0 C'.hlim.1)
      (Y := C'.unionObj) h),
      SystemArrow.comp (C'.le C'.hlim.1 hi hzero) (C'.toUnion i hi) = h →
      General.IsTiedFree h ((b.reindex ix).restrict h hh) (b.reindex ix) (Equiv.refl _) := by
    intro h hh heq
    subst heq
    exact htrans
  have hfin := hcongr (C'.toUnion 0 C'.hlim.1) (C'.toUnion_arrow 0 C'.hlim.1)
    (C'.toUnion_comp C'.hlim.1 hi hzero)
  exact hfin

end
end AEC
end

/-! ### From infra_713s_finite_base_change_mixed -/
section
/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: base change of level finite products across levels: tied free lifts from level `ν` to a larger level `μ` of the factors and of a level finite product form a level finite product over the receiving base
- excerpt: aec.tex 2733 "(p ⊗ q)^B = p_B ⊗ q^B"; aec.tex 3075 "Applying witnessed uniqueness at the receiving base proves the first assertion, including its mixed-level interpretation."
- proof: the binary case is `infra_612s_base_change` (Proposition 6.12, already stated across levels `ν ≤ μ`) as in `infra_713s_product_base_change`; the finite case by induction on the number of factors, the partial product lifted by Theorem 6.10 (`infra_610s_exist`, across levels).
- note: interpretation (not a repair): the mixed-level form of `infra_713s_finite_base_change`, piece of `infra_713s_lift_proj_mixed`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Binary base change across levels `ν ≤ μ` (port of `infra_713s_product_base_change`). -/
theorem infra_713s_product_base_change_mixed {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν μ, ν ∈ T → μ ∈ T → ∀ (hν : ν ∈ W.eligible) (hμ : μ ∈ W.eligible), ν ≤ μ →
      ∀ {X : W.Object ν hν} {B : W.Object μ hμ}
        (f : SystemArrow K S (W.asSystem hν X) (W.asSystem hμ B))
        (hf : W.permitted (X := X) (Y := B) f)
        (p q j : TupleOver K S W hν X) (e : p.idx ⊕ q.idx ≃ j.idx),
        p.ν = ν → q.ν = ν → j.ν = ν → #p.idx < ν → #q.idx < ν →
        General.IsProductTied p q j e →
        ∀ (pB qB jB : TupleOver K S W hμ B) (eP : p.idx ≃ pB.idx) (eQ : q.idx ≃ qB.idx)
          (eJ : j.idx ≃ jB.idx),
          pB.ν = μ → qB.ν = μ → jB.ν = μ →
          General.IsTiedFreeMixed f p pB eP → General.IsTiedFreeMixed f q qB eQ →
          General.IsTiedFreeMixed f j jB eJ →
          General.IsProductTied pB qB jB ((Equiv.sumCongr eP eQ).symm.trans (e.trans eJ)) := by
  obtain ⟨T1, h1, Hex⟩ := infra_610s_exist W hW T5 hT5
  obtain ⟨T2, h2, Hbc⟩ := infra_612s_base_change W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  rintro ν μ ⟨n1, n2⟩ ⟨m1, m2⟩ hν hμ hνμ X B f hf p q j e hp hq hj hpν hqν hP pB qB jB eP eQ eJ
    hpB hqB hjB hTP hTQ hTJ
  have hpBT : pB.ν ∈ T1 := by rw [hpB]; exact m1
  have hqBμ : #qB.idx < μ := (Cardinal.mk_congr eQ).symm.trans_lt (hqν.trans_le hνμ)
  obtain ⟨y, ey, hyν, -, hTy⟩ :=
    Hex μ pB.ν m1 hpBT hμ pB.hν hpB.ge pB.incl pB.incl_arrow qB hqB hqBμ
  have hyμ : y.ν = μ := hyν.trans hpB
  have hP' : General.IsProductTied pB qB (pB.join y) (Equiv.sumCongr (Equiv.refl pB.idx) ey) := by
    refine ⟨pB, Equiv.refl _, SameGaloisType.refl pB, y, ey, hTy, ?_⟩
    have h : (Equiv.sumCongr (Equiv.refl pB.idx) ey).symm.trans
        (Equiv.sumCongr (Equiv.refl pB.idx) ey) = Equiv.refl (pB.idx ⊕ y.idx) :=
      Equiv.symm_trans_self _
    exact h ▸ SameGaloisType.refl (pB.join y)
  have H := Hbc ν n2 hν X p q hp hq hpν hqν μ m2 hμ hνμ B f hf j e pB qB jB (pB.join y)
    eP eQ eJ (Equiv.sumCongr (Equiv.refl pB.idx) ey) hP hTP hTQ hTJ hP' hj hpB hqB
    jB (pB.join y) (Equiv.refl _) (Equiv.refl _) (SameGaloisType.refl _) (SameGaloisType.refl _)
    hjB hyμ
  have H2 := infra_612s_sameGalois_trans_equiv H
    ((Equiv.sumCongr eP eQ).trans (Equiv.sumCongr (Equiv.refl pB.idx) ey))
  refine ⟨pB, Equiv.refl _, SameGaloisType.refl pB, y, ey, hTy, ?_⟩
  refine infra_713s_sg_congr H2 (Equiv.ext fun k => rfl) (Equiv.ext fun k => ?_)
  · show _ = k
    rcases k with a | b
    · exact congrArg Sum.inl (eP.apply_symm_apply a)
    · show Sum.inr (ey (eQ (eQ.symm (ey.symm b)))) = Sum.inr b
      rw [eQ.apply_symm_apply, ey.apply_symm_apply]

/-- **Base change of level finite products across levels `ν ≤ μ` (any scheme).** -/
theorem infra_713s_finite_base_change_mixed {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν μ, ν ∈ T → μ ∈ T → ∀ (hν : ν ∈ W.eligible) (hμ : μ ∈ W.eligible), ν ≤ μ →
      ∀ {X : W.Object ν hν} {B : W.Object μ hμ}
        (f : SystemArrow K S (W.asSystem hν X) (W.asSystem hμ B))
        (hf : W.permitted (X := X) (Y := B) f)
        (n : ℕ) (b : Fin n → TupleOver K S W hν X), (∀ i, (b i).ν = ν ∧ Finite (b i).idx) →
        ∀ (j : TupleOver K S W hν X) (E : (Σ i, (b i).idx) ≃ j.idx),
        j.ν = ν → General.IsFiniteProductTiedLevel n b j E →
        ∀ (bB : Fin n → TupleOver K S W hμ B) (eB : ∀ i, (b i).idx ≃ (bB i).idx),
          (∀ i, (bB i).ν = μ) → (∀ i, General.IsTiedFreeMixed f (b i) (bB i) (eB i)) →
          ∀ (jB : TupleOver K S W hμ B) (eJ : j.idx ≃ jB.idx),
          jB.ν = μ → General.IsTiedFreeMixed f j jB eJ →
          General.IsFiniteProductTiedLevel n bB jB
            ((Equiv.sigmaCongrRight eB).symm.trans (E.trans eJ)) := by
  obtain ⟨T1, h1, Hex⟩ := infra_610s_exist W hW T5 hT5
  obtain ⟨T2, h2, Hbin⟩ := infra_713s_product_base_change_mixed W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  rintro ν μ ⟨n1, n2⟩ ⟨m1, m2⟩ hν hμ hνμ X B f hf n
  have hfinlt : ∀ (α : Type u), Finite α → #α < ν := fun α _ =>
    (Cardinal.lt_aleph0_of_finite α).trans_le (W.eligible_infinite _ hν)
  induction n with
  | zero =>
    intro b hb j E hj h bB eB hbB hT jB eJ hjB hJ
    have : IsEmpty j.idx := h
    exact eJ.symm.isEmpty
  | succ n ih =>
    intro b hb j E hj h bB eB hbB hT jB eJ hjB hJ
    obtain ⟨left, El, hlν, hL, e, hP, h1, h2⟩ := h
    have hfinL : Finite left.idx := by
      have : Finite (Σ i : Fin n, (b i.castSucc).idx) := by
        have := fun i : Fin n => (hb i.castSucc).2
        exact inferInstance
      exact Finite.of_equiv _ El
    obtain ⟨leftB, eL, hLν, -, hTL⟩ :=
      Hex ν μ n1 m1 hν hμ hνμ f hf left hlν (hfinlt _ hfinL)
    have IH := ih (fun i => b i.castSucc) (fun i => hb _) left El hlν hL
      (fun i => bB i.castSucc) (fun i => eB i.castSucc) (fun i => hbB _) (fun i => hT _)
      leftB eL hLν hTL
    have hlast := hb (Fin.last n)
    have := hlast.2
    have hPB := Hbin ν μ n2 m2 hν hμ hνμ f hf left (b (Fin.last n)) j e hlν hlast.1 hj
      (hfinlt _ hfinL) (hfinlt _ inferInstance) hP leftB (bB (Fin.last n)) jB eL (eB _) eJ hLν
      (hbB _) hjB hTL (hT _) hJ
    refine ⟨leftB, _, hLν, IH, _, hPB, fun i k => ?_, fun k => ?_⟩
    · show eJ (E ⟨i.castSucc, (eB i.castSucc).symm k⟩) =
        eJ (e (Sum.inl (eL.symm (eL (El ⟨i, (eB i.castSucc).symm k⟩)))))
      exact congrArg eJ ((h1 i _).trans (by rw [eL.symm_apply_apply]))
    · exact congrArg eJ (h2 ((eB (Fin.last n)).symm k))

end
end AEC
end

/-! ### From infra_713s_lift_proj -/
section
/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: The finite projections of a tied-free lift are tied finite products (Prop 6.12).
- excerpt: aec.tex 3075 "The finite projections of a free lift are the free lifts of the finite projections, by Proposition 6.12. They are therefore the required products of the lifted marginal types."
- note: piece of `infra_713s_lift`. Any-scheme port of `infra_713_lift_pi_permitted`
  (`AEC/Section7/Theorem713.lean`): the projections of `q` to the factors and to the selection are
  tied free lifts (`infra_713s_cf_project`, "the finite projections of a free lift are the free lifts
  of the finite projections"); the product given by product independence is read on a level copy
  (`infra_713s_finite_to_level`), and base change of level finite products
  (`infra_713s_finite_base_change`, Proposition 6.12 "(p ⊗ q)^B = p_B ⊗ q^B") makes the projection
  of `q` the product of the factor projections. Label: interpretation (not a REPAIR OF ENGLISH PROOF, not a REPAIR OF STUB DECOMPOSITION).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Tied freeness depends on the lower type only through its Galois type (one level, any
scheme; port of `infra_712u_tiedFree_base_sameGalois`). -/
theorem infra_713s_tiedFree_base_sameGalois {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {A B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
    (p p' : TupleOver K S W hμ A) (hlt : #p.idx < μ) (e : p'.idx ≃ p.idx)
    (hS : SameGaloisType p' p e (Equiv.refl _))
    (r : TupleOver K S W hμ B) (er : p.idx ≃ r.idx)
    (hT : General.IsTiedFree f p r er) : General.IsTiedFree f p' r (e.trans er) := by
  have hT' : General.IsTiedFreeMixed f p r er := hT
  have H := infra_79s_tiedFreeMixed_left_congr f er e hT' (q' := p')
    (fun {β} Z hβ => by
      have hs : #(p.idx ⊕ β) < μ := by
        rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
        exact Cardinal.add_lt_of_lt (W.eligible_infinite μ hμ) hlt hβ
      have D := infra_79s_diagramEq_of_sameGalois hS Z
        (infra_79s_lt_host p' (alignJoint e (typeJoint (p := p') Z)) hs)
        (infra_79s_lt_host p (alignJoint (Equiv.refl _) (typeJoint (p := p) Z)) hs)
      refine infra_79s_dEq_transport D (Equiv.sumCongr e (Equiv.refl β)) ?_ ?_
      · rintro (k | x)
        · show typeJoint (p := p') Z (Sum.inl k) = typeJoint (p := p') Z (Sum.inl (e.symm (e k)))
          rw [Equiv.symm_apply_apply]
        · rfl
      · rintro (k | x) <;> rfl)
  exact H

/-- The coordinates of an injective selection embed into the whole list. -/
theorem infra_713s_sel_injective {δ : Type u} {I : δ → Type u} {n : ℕ} (ix : Fin n → δ)
    (hinj : Function.Injective ix) :
    Function.Injective (fun p : Σ s : Fin n, I (ix s) => (⟨ix p.1, p.2⟩ : Σ i, I i)) := by
  rintro ⟨s, a⟩ ⟨t, b⟩ h
  simp only [Sigma.mk.inj_iff] at h
  obtain ⟨h1, h2⟩ := h
  obtain rfl := hinj h1
  simp only [heq_eq_eq] at h2
  subst h2; rfl

/-- **Finite products from tied free factor and selection lifts (any scheme; port of
`infra_713_pi_core`).** For a PI list over `X` and an injective selection `ix`, if `qs s` are tied
free lifts of the factors `L.one (ix s)` and `qJ` one of the selection `L.subConcat n ix` along a
permitted `f : X → B` (all at the level), then `qJ` is the finite tied product of the `qs s`. -/
theorem infra_713s_pi_core {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [L.FiniteEach],
        General.ProductIndependentTied L →
        ∀ (B : W.Object μ hμ)
          (f : SystemArrow K S (W.asSystem _ X) (W.asSystem _ B))
          (hf : W.permitted (X := X) (Y := B) f)
          (n : ℕ) (ix : Fin n → L.δ), Function.Injective ix →
          ∀ (qs : Fin n → TupleOver K S W hμ B) (es : ∀ s, L.indexAt (ix s) ≃ (qs s).idx),
            (∀ s, (qs s).ν = μ) → (∀ s, General.IsTiedFree f (L.one (ix s)) (qs s) (es s)) →
          ∀ (qJ : TupleOver K S W hμ B) (eJ : (Σ s, L.indexAt (ix s)) ≃ qJ.idx),
            qJ.ν = μ → General.IsTiedFree f (L.subConcat n ix) qJ eJ →
            General.IsFiniteProductTied n qs qJ ((Equiv.sigmaCongrRight es).symm.trans eJ) := by
  classical
  obtain ⟨T2, h2, Hbc⟩ := infra_713s_finite_base_change W hW T5 hT5
  refine ⟨T2, h2, ?_⟩
  intro μ m2 hμ X L _ hPI B f hf n ix hinj qs es hqs hTs qJ eJ hqJ hTJ
  have h0 : ℵ₀ ≤ μ := W.eligible_infinite μ hμ
  have hfin : ∀ s, Finite (L.indexAt (ix s)) := fun s => L.finite_each _
  -- the product over `X`, read on a level copy
  obtain ⟨joint0, E0, hF0, hS0⟩ := hPI n ix hinj
  have hfS : Finite (Σ s : Fin n, L.indexAt (ix s)) := inferInstance
  have hfJ0 : Finite joint0.idx := Finite.of_equiv (Σ s : Fin n, L.indexAt (ix s)) E0
  obtain ⟨joint0', eJ0, r0, hJ0ν, hr0, hR0⟩ := infra_713s_level_copy hW joint0
    ((Cardinal.lt_aleph0_of_finite _).le.trans h0)
  have hQ1 := infra_713s_sameGalois_pull hr0 hR0 hS0.symm
  have hlev0 := infra_713s_finite_to_level hW n (fun s => L.one (ix s)) hfin joint0 E0 hF0
    joint0' eJ0 r0 hr0 hR0
  have hQ2 : SameGaloisType joint0' (L.subConcat n ix) (eJ0.trans E0.symm) (Equiv.refl _) :=
    infra_713s_sg_congr (infra_612s_sameGalois_trans_equiv hQ1 E0.symm)
      (Equiv.ext fun t => rfl) (Equiv.ext fun t => E0.symm_apply_apply t)
  have hsub : #(L.subConcat n ix).idx < μ :=
    (Cardinal.lt_aleph0_of_finite (Σ s : Fin n, L.indexAt (ix s))).trans_le h0
  have hTJ' := infra_713s_tiedFree_base_sameGalois f (L.subConcat n ix) joint0' hsub
    (eJ0.trans E0.symm) hQ2 _ _ hTJ
  have H := Hbc μ m2 hμ f hf n (fun s => L.one (ix s)) (fun s => ⟨rfl, hfin s⟩) joint0'
    (E0.trans eJ0.symm) hJ0ν hlev0 qs es hqs hTs qJ _ hqJ hTJ'
  have hE : (Equiv.sigmaCongrRight es).symm.trans
      ((E0.trans eJ0.symm).trans ((eJ0.trans E0.symm).trans eJ)) =
      (Equiv.sigmaCongrRight es).symm.trans eJ := by
    ext t
    show eJ (E0.symm (eJ0 (eJ0.symm (E0 _)))) = eJ _
    exact congrArg eJ ((congrArg E0.symm (eJ0.apply_symm_apply _)).trans (E0.symm_apply_apply _))
  exact hE ▸ H.toPlain n _ _ _

/-- The finite projections of a tied-free lift are tied finite products (Prop 6.12). -/
theorem infra_713s_lift_proj {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ],
        General.ProductIndependentTied L → #(Σ i, L.indexAt i) < μ →
        ∀ (B : W.Object μ hμ)
            (f : SystemArrow K S (W.asSystem _ X) (W.asSystem _ B))
            (hf : W.permitted (X := X) (Y := B) f)
            (q : TupleOver K S W hμ B) (eq : L.whole.idx ≃ q.idx),
          General.IsTiedFree f L.whole q eq → q.ν = μ →
          (∀ (n : ℕ) (ix : Fin n → L.δ), Function.Injective ix →
            ∃ (joint : TupleOver K S W hμ B)
              (E : (Σ s, ((q.reindex (fun a : L.indexAt (ix s) => eq ⟨ix s, a⟩))).idx) ≃
                joint.idx),
              General.IsFiniteProductTied n
                (fun s => q.reindex (fun a : L.indexAt (ix s) => eq ⟨ix s, a⟩)) joint E ∧
              SameGaloisType
                (q.reindex (fun p : Σ s : Fin n, L.indexAt (ix s) => eq ⟨ix p.1, p.2⟩)) joint E
                (Equiv.refl _)) := by
  classical
  obtain ⟨T1, h1, Hcf⟩ := infra_713s_cf_project W hW T5 hT5
  obtain ⟨T2, h2, Hpi⟩ := infra_713s_pi_core W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  rintro μ ⟨m1, m2⟩ hμ X L _ _ _ hPI hS B f hf q eq htied hqν n ix hinj
  -- the projections of `q` are tied free lifts of the factors and of the selection
  have hTs : ∀ s, General.IsTiedFree f (L.one (ix s))
      (q.reindex (fun a : L.indexAt (ix s) => eq ⟨ix s, a⟩)) (Equiv.refl _) := fun s =>
    Hcf μ m1 hμ f hf L.whole q eq rfl hS hqν htied
      (fun a : L.indexAt (ix s) => (⟨ix s, a⟩ : Σ i, L.indexAt i)) sigma_mk_injective
  have hTJ : General.IsTiedFree f (L.subConcat n ix)
      (q.reindex (fun p : Σ s : Fin n, L.indexAt (ix s) => eq ⟨ix p.1, p.2⟩)) (Equiv.refl _) :=
    Hcf μ m1 hμ f hf L.whole q eq rfl hS hqν htied _ (infra_713s_sel_injective ix hinj)
  exact ⟨_, _, Hpi μ m2 hμ X L hPI B f hf n ix hinj
    (fun s => q.reindex (fun a : L.indexAt (ix s) => eq ⟨ix s, a⟩)) (fun s => Equiv.refl _)
    (fun s => hqν) hTs
    (q.reindex (fun p : Σ s : Fin n, L.indexAt (ix s) => eq ⟨ix p.1, p.2⟩)) (Equiv.refl _) hqν hTJ, infra_713s_sg_congr (SameGaloisType.refl _) (Equiv.ext fun t => rfl) rfl⟩

end
end AEC
end

/-! ### From infra_713s_wf_defs -/
section
/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: the Lemma 7.11 vocabulary on a pre-chain: selections of marks, products below a stage, freeness at a stage, the induction claim
- excerpt: aec.tex 3058 "Lemma 7.11. Suppose (M_i)_{i ≤ δ} is an all-dominated-increment chain over A for finite tuples (b_i)_{i < δ}. If a finite tuple x in an actual coupling has product over A with every finite selection of the accumulated b_i, then tp(x/M_δ) is free from A."
- note: piece of `infra_713s_wt_free`; general-scheme, pre-chain counterpart of `prodBelow`/`freeAt`/`Claim` (Lemma711Induction.lean) and `markTuple` (Lemma712Existence.lean). Definitions only. interpretation (Dec 8): the claim is stated on the pre-chain at stage `k`, the freeness of the marks below `k` being a hypothesis of the steps, in place of the single-model truncation `TupleList.below`/`truncate` (the induction at stage `k` only uses the stages `≤ k`).
-/


namespace AEC
noncomputable section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

namespace General
namespace TiedListPreChain

variable {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
  {A : W.Object μ hμ} {L : TupleList W hμ A} [LinearOrder L.δ]

/-- The finite selection `(b_{ix s})_s` of marks, as a tuple over `A` hosted with a coupled
tuple `x` over `M_δ`. -/
def selectionOver (C : TiedListPreChain L) (x : TupleOver K S W hμ (C.stage ⊤)) (n : ℕ)
    (ix : Fin n → L.δ) : TupleOver K S W hμ A where
  ν := x.ν
  hν := x.hν
  host := x.host
  incl := SystemArrow.comp (C.into ⊤) x.incl
  incl_arrow := W.comp (C.into ⊤) x.incl (C.into_arrow ⊤) x.incl_arrow
  idx := Σ s : Fin n, L.indexAt (ix s)
  val := fun p => x.incl.mapOcc (C.mark (ix p.1) ⊤ (WithTop.coe_lt_top _) p.2)

/-- Joint of a coupled tuple `x` with a finite selection of marks, over `A`. -/
def jointWith (C : TiedListPreChain L) (x : TupleOver K S W hμ (C.stage ⊤)) (n : ℕ)
    (ix : Fin n → L.δ) : TupleOver K S W hμ A where
  ν := x.ν
  hν := x.hν
  host := x.host
  incl := SystemArrow.comp (C.into ⊤) x.incl
  incl_arrow := W.comp (C.into ⊤) x.incl (C.into_arrow ⊤) x.incl_arrow
  idx := x.idx ⊕ (Σ s : Fin n, L.indexAt (ix s))
  val := fun
    | Sum.inl k => x.val k
    | Sum.inr p => x.incl.mapOcc (C.mark (ix p.1) ⊤ (WithTop.coe_lt_top _) p.2)

/-- `x` has the tied product over `A` with every finite injective selection of marks below `k`. -/
def prodBelow (C : TiedListPreChain L) (x : TupleOver K S W hμ (C.stage ⊤)) (k : WithTop L.δ) :
    Prop :=
  ∀ (n : ℕ) (ix : Fin n → L.δ), Function.Injective ix →
    (∀ s, ((ix s : L.δ) : WithTop L.δ) < k) →
    IsProductTied (x.restrict (C.into ⊤) (C.into_arrow ⊤)) (C.selectionOver x n ix)
      (C.jointWith x n ix) (Equiv.refl _)

/-- `tp(x/M_k)` is free from `A` (tied). -/
def freeAt (C : TiedListPreChain L) (x : TupleOver K S W hμ (C.stage ⊤)) (k : WithTop L.δ) :
    Prop :=
  IsTiedFree (C.into k)
    ((x.restrict (C.step (le_top : k ≤ ⊤)) (C.step_arrow _)).restrict (C.into k) (C.into_arrow k))
    (x.restrict (C.step (le_top : k ≤ ⊤)) (C.step_arrow _)) (Equiv.refl _)

/-- The induction claim of Lemma 7.11 at stage `k`. -/
def Claim (C : TiedListPreChain L) (k : WithTop L.δ) : Prop :=
  ∀ x : TupleOver K S W hμ (C.stage ⊤), Finite x.idx → x.ν = μ → C.prodBelow x k → C.freeAt x k

theorem prodBelow_mono (C : TiedListPreChain L) {x : TupleOver K S W hμ (C.stage ⊤)}
    {i j : WithTop L.δ} (hij : i ≤ j) (h : C.prodBelow x j) : C.prodBelow x i :=
  fun n ix hinj hlt => h n ix hinj (fun s => (hlt s).trans_le hij)

/-- The mark `bᵢ`, read at the top stage. -/
def markTuple (C : TiedListPreChain L) (i : L.δ) : TupleOver K S W hμ (C.stage ⊤) :=
  asTuple (SystemArrow.refl _) (W.structural_iso _ _ _ (W.isStructIso_refl _))
    (C.mark i ⊤ (WithTop.coe_lt_top i))

end TiedListPreChain
end General

/-- Transport of tied freeness along equal tuples and equal arrows (any scheme). -/
theorem infra_713s_tiedFree_transport {W : WorkingScheme K S} {μ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {X Y : W.Object μ hμ}
    {f f' : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y)}
    {q q' : TupleOver K S W hμ Y} (hq : q = q') (hff : f = f')
    (hf : W.permitted (X := X) (Y := Y) f) (hf' : W.permitted (X := X) (Y := Y) f') :
    General.IsTiedFree f (q.restrict f hf) q (Equiv.refl _) →
      General.IsTiedFree f' (q'.restrict f' hf') q' (Equiv.refl _) := by
  subst hq; subst hff; exact id

/-- Restricting twice is restricting along the composite (any scheme). -/
theorem infra_713s_restrict_restrict {W : WorkingScheme K S} {μ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {X Y Z : W.Object μ hμ} (q : TupleOver K S W hμ Z)
    (f : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hμ Z))
    (hf : W.permitted (X := Y) (Y := Z) f)
    (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (hg : W.permitted (X := X) (Y := Y) g)
    (k : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Z))
    (hk : W.permitted (X := X) (Y := Z) k) (h : SystemArrow.comp g f = k) :
    (q.restrict f hf).restrict g hg = q.restrict k hk := by
  subst h; rfl

end
end AEC
end

/-! ### From infra_713s_wt_limit -/
section
/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: the limit step: the coherent union of a chain of stages, mapped into the ambient
- excerpt: aec.tex 3062 "At limits take the coherent unions."
- note: piece of `infra_713s_witness` (Lemma 7.12(1), arbitrary scheme); general-scheme counterpart of `infra_712_limit`. Proved (Dec 8): `general_54_directed_union` (union bounded through the ambient, no index bound — REPAIR OF STUB DECOMPOSITION) (identity law from injectivity), the map into the ambient by its universal property, as in `infra_78s_el_cocone`.
-/


namespace AEC
noncomputable section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **7.12(1) limit step (scheme).** -/
theorem infra_713s_wt_limit {W : WorkingScheme K S} (hW : IsWorkingPackage W) {μ : Cardinal.{u}}
    (hμ : μ ∈ W.eligible) (N : W.Object μ hμ) (ι : Type u) [LinearOrder ι] [Nonempty ι] :
    ∀ (M : ι → W.Object μ hμ)
      (m : ∀ {i j : ι}, i ≤ j → SystemArrow K S (W.asSystem hμ (M i)) (W.asSystem hμ (M j))),
      (∀ {i j : ι} (h : i ≤ j), W.permitted (X := M i) (Y := M j) (m h)) →
      (∀ {i j k : ι} (hij : i ≤ j) (hjk : j ≤ k) (v : S.Vertex),
        ((m hjk).onVertex v).comp ((m hij).onVertex v) = (m (hij.trans hjk)).onVertex v) →
      ∀ (g : ∀ i, SystemArrow K S (W.asSystem hμ (M i)) (W.asSystem hμ N)),
        (∀ i, W.permitted (X := M i) (Y := N) (g i)) →
        (∀ {i j : ι} (hij : i ≤ j) (v : S.Vertex),
          ((g j).onVertex v).comp ((m hij).onVertex v) = (g i).onVertex v) →
        ∃ (U : W.Object μ hμ) (u : ∀ i, SystemArrow K S (W.asSystem hμ (M i)) (W.asSystem hμ U))
          (h : SystemArrow K S (W.asSystem hμ U) (W.asSystem hμ N)),
          (∀ i, W.permitted (X := M i) (Y := U) (u i)) ∧ W.permitted (X := U) (Y := N) h ∧
          (∀ {i j : ι} (hij : i ≤ j) (v : S.Vertex),
            ((u j).onVertex v).comp ((m hij).onVertex v) = (u i).onVertex v) ∧
          (∀ v (x : ((W.asSystem hμ U).obj v).carrier), ∃ i y, (u i).onVertex v y = x) ∧
          ∀ i (v : S.Vertex), (h.onVertex v).comp ((u i).onVertex v) = (g i).onVertex v := by
  intro M m hm hcomp g hg hgc
  have hμ0 : ℵ₀ ≤ μ := W.eligible_infinite μ hμ
  -- the self-steps are idempotent injective arrows, hence identities
  have hid : ∀ i, (fun i j (h : i ≤ j) => m h) i i le_rfl = SystemArrow.refl _ := fun i => by
    apply SystemArrow.ext; intro v; ext x
    exact ((m (le_refl i)).onVertex v).injective (DFunLike.congr_fun (hcomp (le_refl i) (le_refl i) v) x)
  have htr : ∀ i j k (hij : i ≤ j) (hjk : j ≤ k),
      SystemArrow.comp (m hij) (m hjk) = m (hij.trans hjk) :=
    fun i j k hij hjk => SystemArrow.ext fun v => hcomp hij hjk v
  -- the union has size μ: it embeds into the common ambient `N` (aec.tex 3062 "maintain a
  -- common ambient"), so no bound on the index set is needed.
  -- REPAIR OF STUB DECOMPOSITION (Dec 8): the former hypothesis `#ι ≤ μ` is dropped; the
  -- pre-chain only knows `#(Σ i, L.indexAt i) < μ`, and empty entries can make `L.δ` long.
  have hcov : ∀ v, ∃ A : Set (Σ i, ((W.asSystem hμ (M i)).obj v).carrier), #A ≤ μ ∧
      ∀ i (x : ((W.asSystem hμ (M i)).obj v).carrier), ∃ p, p ∈ A ∧
        ∃ (k : ι) (hik : i ≤ k) (hpk : p.1 ≤ k), (m hik).onVertex v x = (m hpk).onVertex v p.2 := by
    intro v
    let G : (Σ i, ((W.asSystem hμ (M i)).obj v).carrier) → ((W.asSystem hμ N).obj v).carrier :=
      fun p => (g p.1).onVertex v p.2
    let r : Set.range G → (Σ i, ((W.asSystem hμ (M i)).obj v).carrier) :=
      fun y => Classical.choose y.2
    have hr : ∀ y, G (r y) = y.1 := fun y => Classical.choose_spec y.2
    refine ⟨Set.range r, ?_, fun i x => ?_⟩
    · calc #(Set.range r) ≤ #(Set.range G) := Cardinal.mk_range_le
        _ ≤ #((W.asSystem hμ N).obj v).carrier := Cardinal.mk_subtype_le _
        _ = μ := W.vertex_card hμ N v
    · let y : Set.range G := ⟨G ⟨i, x⟩, ⟨i, x⟩, rfl⟩
      refine ⟨r y, ⟨y, rfl⟩, max i (r y).1, le_max_left _ _, le_max_right _ _, ?_⟩
      apply ((g (max i (r y).1)).onVertex v).injective
      have h1 := DFunLike.congr_fun (hgc (le_max_left i (r y).1) v) x
      have h2 := DFunLike.congr_fun (hgc (le_max_right i (r y).1) v) (r y).2
      rw [Language.Embedding.comp_apply] at h1 h2
      rw [h1, h2]
      exact (hr y).symm
  obtain ⟨U, u, hu, huc, hcovU, univ⟩ := General.general_54_directed_union W hW hμ ι M
    (fun i j h => m h) (fun i j h => hm h) hid htr hcov
  obtain ⟨h, hh, hhc⟩ := univ hμ N g hg (fun i j hij => SystemArrow.ext fun v => hgc hij v) le_rfl
  exact ⟨U, u, h, hu, hh, fun hij v => congrArg (fun e => e.onVertex v) (huc _ _ hij), hcovU,
    fun i v => congrArg (fun e => e.onVertex v) (hhc i)⟩

end
end AEC
end

/-! ### From infra_713s_lift_proj_mixed -/
section
/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: the mixed-level reading of the first assertion's products: the finite projections of a tied free lift from level `μ` to a larger level `μ'` are tied finite products of the projections of the factors
- excerpt: aec.tex 3075 "The finite projections of a free lift are the free lifts of the finite projections, by Proposition 6.12. They are therefore the required products of the lifted marginal types. Applying witnessed uniqueness at the receiving base proves the first assertion, including its mixed-level interpretation."
- proof: as `infra_713s_lift_proj`: the projections are tied free lifts (`infra_713s_cf_project_mixed`); the product of product independence, read on a level copy at `μ` (`infra_713s_finite_to_level`), base-changes to the receiving base at `μ'` (`infra_713s_finite_base_change_mixed`, aec.tex 2733 "(p ⊗ q)^B = p_B ⊗ q^B").
- note: interpretation (not a repair): the mixed-level form of `infra_713s_lift_proj`, piece of `infra_713s_cont_whole`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Tied freeness depends on the lower type only through its Galois type (mixed levels; the
mixed form of `infra_713s_tiedFree_base_sameGalois`). -/
theorem infra_713s_tiedFree_base_sameGalois_mixed {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} {W : WorkingScheme K S} {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible}
    {hμ : μ ∈ W.eligible} {A : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (p p' : TupleOver K S W hν A) (hlt : #p.idx < ν) (e : p'.idx ≃ p.idx)
    (hS : SameGaloisType p' p e (Equiv.refl _))
    (r : TupleOver K S W hμ B) (er : p.idx ≃ r.idx)
    (hT : General.IsTiedFreeMixed f p r er) : General.IsTiedFreeMixed f p' r (e.trans er) := by
  have H := infra_79s_tiedFreeMixed_left_congr f er e hT (q' := p')
    (fun {β} Z hβ => by
      have hs : #(p.idx ⊕ β) < ν := by
        rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
        exact Cardinal.add_lt_of_lt (W.eligible_infinite ν hν) hlt hβ
      have D := infra_79s_diagramEq_of_sameGalois hS Z
        (infra_79s_lt_host p' (alignJoint e (typeJoint (p := p') Z)) hs)
        (infra_79s_lt_host p (alignJoint (Equiv.refl _) (typeJoint (p := p) Z)) hs)
      refine infra_79s_dEq_transport D (Equiv.sumCongr e (Equiv.refl β)) ?_ ?_
      · rintro (k | x)
        · show typeJoint (p := p') Z (Sum.inl k) = typeJoint (p := p') Z (Sum.inl (e.symm (e k)))
          rw [Equiv.symm_apply_apply]
        · rfl
      · rintro (k | x) <;> rfl)
  exact H

/-- **Finite products from tied free factor and selection lifts across levels** (mixed form of
`infra_713s_pi_core`). -/
theorem infra_713s_pi_core_mixed {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ μ', μ ∈ T → μ' ∈ T → ∀ (hμ : μ ∈ W.eligible) (hμ' : μ' ∈ W.eligible), μ ≤ μ' →
      ∀ (X : W.Object μ hμ)
        (L : TupleList W hμ X) [L.FiniteEach],
        General.ProductIndependentTied L →
        ∀ (B : W.Object μ' hμ')
          (f : SystemArrow K S (W.asSystem _ X) (W.asSystem _ B))
          (hf : W.permitted (X := X) (Y := B) f)
          (n : ℕ) (ix : Fin n → L.δ), Function.Injective ix →
          ∀ (qs : Fin n → TupleOver K S W hμ' B) (es : ∀ s, L.indexAt (ix s) ≃ (qs s).idx),
            (∀ s, (qs s).ν = μ') →
            (∀ s, General.IsTiedFreeMixed f (L.one (ix s)) (qs s) (es s)) →
          ∀ (qJ : TupleOver K S W hμ' B) (eJ : (Σ s, L.indexAt (ix s)) ≃ qJ.idx),
            qJ.ν = μ' → General.IsTiedFreeMixed f (L.subConcat n ix) qJ eJ →
            General.IsFiniteProductTied n qs qJ ((Equiv.sigmaCongrRight es).symm.trans eJ) := by
  classical
  obtain ⟨T2, h2, Hbc⟩ := infra_713s_finite_base_change_mixed W hW T5 hT5
  refine ⟨T2, h2, ?_⟩
  intro μ μ' m2 m2' hμ hμ' hle X L _ hPI B f hf n ix hinj qs es hqs hTs qJ eJ hqJ hTJ
  have h0 : ℵ₀ ≤ μ := W.eligible_infinite μ hμ
  have hfin : ∀ s, Finite (L.indexAt (ix s)) := fun s => L.finite_each _
  -- the product over `X`, read on a level copy
  obtain ⟨joint0, E0, hF0, hS0⟩ := hPI n ix hinj
  have hfS : Finite (Σ s : Fin n, L.indexAt (ix s)) := inferInstance
  have hfJ0 : Finite joint0.idx := Finite.of_equiv (Σ s : Fin n, L.indexAt (ix s)) E0
  obtain ⟨joint0', eJ0, r0, hJ0ν, hr0, hR0⟩ := infra_713s_level_copy hW joint0
    ((Cardinal.lt_aleph0_of_finite _).le.trans h0)
  have hQ1 := infra_713s_sameGalois_pull hr0 hR0 hS0.symm
  have hlev0 := infra_713s_finite_to_level hW n (fun s => L.one (ix s)) hfin joint0 E0 hF0
    joint0' eJ0 r0 hr0 hR0
  have hQ2 : SameGaloisType joint0' (L.subConcat n ix) (eJ0.trans E0.symm) (Equiv.refl _) :=
    infra_713s_sg_congr (infra_612s_sameGalois_trans_equiv hQ1 E0.symm)
      (Equiv.ext fun t => rfl) (Equiv.ext fun t => E0.symm_apply_apply t)
  have hsub : #(L.subConcat n ix).idx < μ :=
    (Cardinal.lt_aleph0_of_finite (Σ s : Fin n, L.indexAt (ix s))).trans_le h0
  have hTJ' := infra_713s_tiedFree_base_sameGalois_mixed f (L.subConcat n ix) joint0' hsub
    (eJ0.trans E0.symm) hQ2 _ _ hTJ
  have H := Hbc μ μ' m2 m2' hμ hμ' hle f hf n (fun s => L.one (ix s)) (fun s => ⟨rfl, hfin s⟩)
    joint0' (E0.trans eJ0.symm) hJ0ν hlev0 qs es hqs hTs qJ _ hqJ hTJ'
  have hE : (Equiv.sigmaCongrRight es).symm.trans
      ((E0.trans eJ0.symm).trans ((eJ0.trans E0.symm).trans eJ)) =
      (Equiv.sigmaCongrRight es).symm.trans eJ := by
    ext t
    show eJ (E0.symm (eJ0 (eJ0.symm (E0 _)))) = eJ _
    exact congrArg eJ ((congrArg E0.symm (eJ0.apply_symm_apply _)).trans (E0.symm_apply_apply _))
  exact hE ▸ H.toPlain n _ _ _

/-- **The finite projections of a tied free lift across levels are tied finite products.** -/
theorem infra_713s_lift_proj_mixed {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ μ', μ ∈ T → μ' ∈ T → ∀ (hμ : μ ∈ W.eligible) (hμ' : μ' ∈ W.eligible), μ ≤ μ' →
      ∀ (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ],
        General.ProductIndependentTied L → #(Σ i, L.indexAt i) < μ →
        ∀ (B : W.Object μ' hμ')
            (f : SystemArrow K S (W.asSystem _ X) (W.asSystem _ B))
            (hf : W.permitted (X := X) (Y := B) f)
            (q : TupleOver K S W hμ' B) (eq : L.whole.idx ≃ q.idx),
          General.IsTiedFreeMixed f L.whole q eq → q.ν = μ' →
          (∀ (n : ℕ) (ix : Fin n → L.δ), Function.Injective ix →
            ∃ (joint : TupleOver K S W hμ' B)
              (E : (Σ s, ((q.reindex (fun a : L.indexAt (ix s) => eq ⟨ix s, a⟩))).idx) ≃
                joint.idx),
              General.IsFiniteProductTied n
                (fun s => q.reindex (fun a : L.indexAt (ix s) => eq ⟨ix s, a⟩)) joint E ∧
              SameGaloisType
                (q.reindex (fun p : Σ s : Fin n, L.indexAt (ix s) => eq ⟨ix p.1, p.2⟩)) joint E
                (Equiv.refl _)) := by
  classical
  obtain ⟨T1, h1, Hcf⟩ := infra_713s_cf_project_mixed W hW T5 hT5
  obtain ⟨T2, h2, Hpi⟩ := infra_713s_pi_core_mixed W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  rintro μ μ' ⟨m1, m2⟩ ⟨n1, n2⟩ hμ hμ' hle X L _ _ _ hPI hS B f hf q eq htied hqν n ix hinj
  -- the projections of `q` are tied free lifts of the factors and of the selection
  have hTs : ∀ s, General.IsTiedFreeMixed f (L.one (ix s))
      (q.reindex (fun a : L.indexAt (ix s) => eq ⟨ix s, a⟩)) (Equiv.refl _) := fun s =>
    Hcf μ μ' m1 n1 hμ hμ' hle f hf L.whole q eq rfl hS hqν htied
      (fun a : L.indexAt (ix s) => (⟨ix s, a⟩ : Σ i, L.indexAt i)) sigma_mk_injective
  have hTJ : General.IsTiedFreeMixed f (L.subConcat n ix)
      (q.reindex (fun p : Σ s : Fin n, L.indexAt (ix s) => eq ⟨ix p.1, p.2⟩)) (Equiv.refl _) :=
    Hcf μ μ' m1 n1 hμ hμ' hle f hf L.whole q eq rfl hS hqν htied _
      (infra_713s_sel_injective ix hinj)
  exact ⟨_, _, Hpi μ μ' m2 n2 hμ hμ' hle X L hPI B f hf n ix hinj
    (fun s => q.reindex (fun a : L.indexAt (ix s) => eq ⟨ix s, a⟩)) (fun s => Equiv.refl _)
    (fun s => hqν) hTs
    (q.reindex (fun p : Σ s : Fin n, L.indexAt (ix s) => eq ⟨ix p.1, p.2⟩)) (Equiv.refl _) hqν hTJ,
    infra_713s_sg_congr (SameGaloisType.refl _) (Equiv.ext fun t => rfl) rfl⟩

end
end AEC
end

/-! ### From infra_713s_wu_succ -/
section
/-!
- result: Lemma 7.12(2) (uniqueness), arbitrary working scheme
- step: the successor step of the common objects `N_i`
- excerpt: aec.tex 3058 "At a successor, take the free lift over N_i of the next common marginal type over A, with realization c. Its restriction to either image of M_i^r is the prescribed type of b, by transitivity. Amalgamate the next stage M_{i+1}^0 with this realization over its old stage, identifying b_i^0 with c. Then amalgamate M_{i+1}^1 in the same way, identifying its mark with the same c. The first amalgamation preserves the type of c over the other old-stage image, so the second identification is legitimate. Retain the old common object throughout."
- note: piece of `infra_713s_wu_common`; general-scheme port of `infra_712u_succ`.
  Old stages `M`, `M'` sit compatibly over `A` in `N`; the next marks `q`, `q'` are tied free
  from marginals of the same type. Interpretation, not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Restriction of tied freeness (any scheme).** If `q` over `B` is tied free along
`X → A → B` from `p`, its restriction to `A` is tied free along `X → A` from `p`
(port of `infra_712u_tiedFree_restrict`): a move along `g` pushes along the arrow `f` to a move
along `g ≫ f` (`diagram_preserved`). -/
theorem infra_713s_wu_tiedFree_restrict {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X A B : W.Object μ hμ}
    (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ A))
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f)
    (p : TupleOver K S W hμ X) (hidx : #p.idx < μ)
    (q : TupleOver K S W hμ B) (eB : p.idx ≃ q.idx)
    (h : General.IsTiedFree (SystemArrow.comp g f) p q eB) :
    General.IsTiedFree g p (q.restrict f hf) eB := by
  intro seq ι Z Z0 hκ hι hιμ hmove
  have hsum : #(p.idx ⊕ ι) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite μ hμ) hidx hιμ
  let fZ : ι → Occurrence K S (W.asSystem hμ B) := fun b => f.mapOcc (Z b)
  have hmove' : General.infra_73_isMove (SystemArrow.comp g f) seq fZ Z0 := by
    intro i
    have h1 := hmove i
    let ys := seqJoint
      (fun j => (⟨(seq.family i j).1, g.onVertex (seq.family i j).1 (seq.family i j).2⟩ :
        Occurrence K S (W.asSystem hμ A))) Z
    have h2 := W.diagram_preserved A B f hf ys hsum hsum
    have hpush : (fun t => (⟨(ys t).1, f.onVertex (ys t).1 (ys t).2⟩ :
        Occurrence K S (W.asSystem hμ B))) =
        seqJoint (fun j => (⟨(seq.family i j).1,
          (SystemArrow.comp g f).onVertex (seq.family i j).1 (seq.family i j).2⟩ :
            Occurrence K S (W.asSystem hμ B))) fZ := by
      funext t
      cases t <;> rfl
    rw [hpush] at h2
    exact W.diagram_trans _ _ _ _ _ _ h1 h2
  exact h seq fZ Z0 hκ hι hιμ hmove'

/-- **Lemma 7.12(2), successor of the common objects (arbitrary scheme).** -/
theorem infra_713s_wu_succ {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) {A M M' N : W.Object μ hμ}
        (a : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ M))
        (a' : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ M'))
        (g : SystemArrow K S (W.asSystem hμ M) (W.asSystem hμ N))
        (g' : SystemArrow K S (W.asSystem hμ M') (W.asSystem hμ N))
        (ha : W.permitted (X := A) (Y := M) a) (ha' : W.permitted (X := A) (Y := M') a')
        (hg : W.permitted (X := M) (Y := N) g) (hg' : W.permitted (X := M') (Y := N) g'),
        SystemArrow.comp a g = SystemArrow.comp a' g' →
        ∀ (q : TupleOver K S W hμ M) (q' : TupleOver K S W hμ M'),
          q.ν = μ → q'.ν = μ → #q.idx < μ →
          General.IsTiedFree a (q.restrict a ha) q (Equiv.refl _) →
          General.IsTiedFree a' (q'.restrict a' ha') q' (Equiv.refl _) →
          ∀ e : q'.idx ≃ q.idx,
          SameGaloisType (q'.restrict a' ha') (q.restrict a ha) e (Equiv.refl _) →
          ∃ (N₁ : W.Object μ hμ)
            (h : SystemArrow K S (W.asSystem hμ N) (W.asSystem hμ N₁))
            (k : SystemArrow K S (W.asSystem q.hν q.host) (W.asSystem hμ N₁))
            (k' : SystemArrow K S (W.asSystem q'.hν q'.host) (W.asSystem hμ N₁)),
            W.permitted (X := N) (Y := N₁) h ∧ W.permitted (X := q.host) (Y := N₁) k ∧
            W.permitted (X := q'.host) (Y := N₁) k' ∧
            SystemArrow.comp q.incl k = SystemArrow.comp g h ∧
            SystemArrow.comp q'.incl k' = SystemArrow.comp g' h ∧
            ∀ x : q.idx, k.mapOcc (q.val x) = k'.mapOcc (q'.val (e.symm x)) := by
  classical
  obtain ⟨Te, he, Hex⟩ := infra_610s_exist W hW T5 hT5
  obtain ⟨Tu, hu, Hun⟩ := infra_610s_unique W hW T5 hT5
  obtain ⟨Ta, ha5, Ham⟩ := infra_79s_amalgam_subclass W hW T5 hT5
  refine ⟨Te ∩ Tu ∩ Ta, (he.inter hu).inter ha5, ?_⟩
  rintro μ ⟨⟨me, mu⟩, ma⟩ hμ A M M' N a a' g g' ha ha' hg hg' hcomm q q' hqν hqν' hidx hq hq'
    e hS
  have hap := Ham μ ma hμ
  have hidx' : #q'.idx < μ := (Cardinal.mk_congr e).trans_lt hidx
  -- the free lift `c` of the common marginal over `N` (Theorem 6.10, aec.tex 3058)
  obtain ⟨r, er, hrν, -, hrM⟩ := Hex μ μ me me hμ hμ le_rfl (SystemArrow.comp a g)
    (W.comp a g ha hg) (q.restrict a ha) hqν hidx
  rcases r with ⟨ν1, hν1, R, ri, hri, ridx, rv⟩
  dsimp only at hrν er hrM
  subst ν1
  let r : TupleOver K S W hμ N := ⟨μ, hν1, R, ri, hri, ridx, rv⟩
  have hr : General.IsTiedFree (SystemArrow.comp a g) (q.restrict a ha) r er := hrM
  -- its restriction to either old stage is the prescribed type (transitivity + uniqueness)
  have hr1 := infra_713s_wu_tiedFree_restrict a g hg (q.restrict a ha) hidx r er hr
  have S1 := Hun μ μ mu mu hμ hμ le_rfl a ha (q.restrict a ha) q (r.restrict g hg)
    (Equiv.refl _) er hqν hidx hqν rfl hq hr1
  have hr' : General.IsTiedFree (SystemArrow.comp a' g') (q'.restrict a' ha') r (e.trans er) := by
    rw [← hcomm]
    exact infra_713s_tiedFree_base_sameGalois _ (q.restrict a ha) (q'.restrict a' ha') hidx e hS
      r er hr
  have hr2 := infra_713s_wu_tiedFree_restrict a' g' hg' (q'.restrict a' ha') hidx' r _ hr'
  have S2 := Hun μ μ mu mu hμ hμ le_rfl a' ha' (q'.restrict a' ha') q' (r.restrict g' hg')
    (Equiv.refl _) (e.trans er) hqν' hidx' hqν' rfl hq' hr2
  -- the two amalgamations identifying the marks with `c` (aec.tex 3058)
  obtain ⟨T1, f1, f2, hf1, hf2, hc1, hv1⟩ := infra_75s_type_amalgam hW q (r.restrict g hg)
    _ _ hqν rfl S1
  obtain ⟨T2, f1', f2', hf1', hf2', hc2, hv2⟩ := infra_75s_type_amalgam hW q' (r.restrict g' hg')
    _ _ hqν' rfl S2
  -- retain the common object: amalgamate the two over the host of `c`
  obtain ⟨H, b1, b2, hb1, hb2, hmid⟩ := hap R T1 T2 f2 f2' hf2 hf2'
  have hmid' : ∀ v y, b1.onVertex v (f2.onVertex v y) = b2.onVertex v (f2'.onVertex v y) :=
    fun v y => by
      have := congrArg (fun F => SystemArrow.onVertex F v y) hmid
      exact this
  refine ⟨H, SystemArrow.comp ri (SystemArrow.comp f2 b1), SystemArrow.comp f1 b1,
    SystemArrow.comp f1' b2, W.comp _ _ hri (W.comp _ _ hf2 hb1), W.comp _ _ hf1 hb1,
    W.comp _ _ hf1' hb2, ?_, ?_, fun x => ?_⟩
  · refine SystemArrow.ext fun v => ?_
    refine DFunLike.ext _ _ fun y => ?_
    have q1 := DFunLike.congr_fun (hc1 v) y
    exact congrArg (b1.onVertex v) q1
  · refine SystemArrow.ext fun v => ?_
    refine DFunLike.ext _ _ fun y => ?_
    have q2 := DFunLike.congr_fun (hc2 v) y
    exact (congrArg (b2.onVertex v) q2).trans (hmid' v _).symm
  · have E1 := congrArg (SystemArrow.mapOcc b1) (hv1 x)
    have E2 := congrArg (SystemArrow.mapOcc b2) (hv2 (e.symm x))
    have i2 : (e.trans er) (e.symm x) = er x := congrArg er (e.apply_symm_apply x)
    have hm : b1.mapOcc (f2.mapOcc (rv (er x))) = b2.mapOcc (f2'.mapOcc (rv (er x))) := by
      show (⟨(rv (er x)).1, _⟩ : Occurrence K S (W.asSystem hμ H)) = ⟨_, _⟩
      exact Sigma.ext rfl (heq_of_eq (hmid' _ _))
    have E2' : b2.mapOcc (f1'.mapOcc (q'.val (e.symm x))) = b2.mapOcc (f2'.mapOcc (rv (er x))) := by
      rw [← i2]; exact E2
    exact E1.trans (hm.trans E2'.symm)

end
end AEC
end

/-! ### From infra_713s_wf_first -/
section
/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: Lemma 7.11, first stage: the claim at the first stage M_0 = A
- excerpt: aec.tex 3060 "Induct on the stage." ; 3053 "A witnessing chain is a continuous chain (M_i)_{i ≤ δ} of objects, with M_0 = A"
- note: piece of `infra_713s_wf_claim`; general-scheme counterpart of `claim_first` (`infra_711_tiedFree_of_bijective`). Proved (Dec 8): the single-model proof is scheme-generic and is ported verbatim as `infra_713s_tiedFree_of_bijective` (any scheme). Not a repair.
-/


namespace AEC
noncomputable section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **Tied freeness along a vertexwise bijective arrow (any scheme).** Port of
`infra_711_tiedFree_of_bijective`: read the query through the inverse of the arrow. -/
theorem infra_713s_tiedFree_of_bijective {W : WorkingScheme K S} {μ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {A B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
    (hbij : ∀ v, Function.Bijective (f.onVertex v))
    (hf : W.permitted (X := A) (Y := B) f)
    (q : TupleOver K S W hμ B) :
    General.IsTiedFree f (q.restrict f hf) q (Equiv.refl _) := by
  intro seq ι Z Z0 hκI hι hιμ hmove
  let Z' : ι → Occurrence K S (W.asSystem hμ A) :=
    fun t => ⟨(Z t).1, Function.surjInv (hbij (Z t).1).2 (Z t).2⟩
  have hZ' : ∀ t, (⟨(Z' t).1, f.onVertex (Z' t).1 (Z' t).2⟩ :
      Occurrence K S (W.asSystem hμ B)) = Z t := by
    intro t
    show (⟨(Z t).1, f.onVertex (Z t).1 (Function.surjInv (hbij (Z t).1).2 (Z t).2)⟩ :
      Occurrence K S (W.asSystem hμ B)) = Z t
    exact Sigma.ext rfl (heq_of_eq (Function.surjInv_eq (hbij (Z t).1).2 (Z t).2))
  have hb0 := seq.few_exceptions Z0 hι
  have hb1 := seq.few_exceptions Z' hι
  have hex : ∃ i, W.DiagramEq (X := q.host) (Y := A)
      (typeJoint (p := q.restrict f hf) Z0) (seqJoint (seq.family i) Z0) ∧
      W.DiagramEq (X := q.host) (Y := A)
      (typeJoint (p := q.restrict f hf) Z') (seqJoint (seq.family i) Z') := by
    by_contra hno
    have hsub : (Set.univ : Set seq.κIndex) ⊆
        {i | ¬ W.DiagramEq (X := q.host) (Y := A)
          (typeJoint (p := q.restrict f hf) Z0) (seqJoint (seq.family i) Z0)} ∪
        {i | ¬ W.DiagramEq (X := q.host) (Y := A)
          (typeJoint (p := q.restrict f hf) Z') (seqJoint (seq.family i) Z')} := by
      intro i _
      by_cases h0 : W.DiagramEq (X := q.host) (Y := A)
          (typeJoint (p := q.restrict f hf) Z0) (seqJoint (seq.family i) Z0)
      · exact Or.inr fun h1 => hno ⟨i, h0, h1⟩
      · exact Or.inl h0
    have hc := (Cardinal.mk_le_mk_of_subset hsub).trans (Cardinal.mk_union_le _ _)
    rw [Cardinal.mk_univ] at hc
    have hτ : #ι + ℵ₀ ≤ seq.τ + ℵ₀ := add_le_add hι le_rfl
    have h2 : #seq.κIndex ≤ seq.τ + ℵ₀ :=
      hc.trans ((add_le_add (hb0.trans hτ) (hb1.trans hτ)).trans
        (Cardinal.add_eq_self ((le_add_left le_rfl : ℵ₀ ≤ seq.τ + ℵ₀))).le)
    exact absurd hκI (not_lt.2 h2)
  obtain ⟨i, h0, h1⟩ := hex
  have hmv := hmove i
  have hidx : #q.idx < μ := infra_78s_idx_lt_of_seq (q := q.restrict f hf) seq hκI
  have hsum : #(q.idx ⊕ ι) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite μ hμ) hidx hιμ
  let ys := seqJoint (seq.family i) Z'
  have h2 := W.diagram_preserved A B f hf ys hsum hsum
  have hpush : (fun t => (⟨(ys t).1, f.onVertex (ys t).1 (ys t).2⟩ :
      Occurrence K S (W.asSystem hμ B))) =
      seqJoint (fun j => (⟨(seq.family i j).1,
        f.onVertex (seq.family i j).1 (seq.family i j).2⟩ :
          Occurrence K S (W.asSystem hμ B))) Z := by
    funext t
    cases t with
    | inl a => rfl
    | inr t => exact hZ' t
  rw [hpush] at h2
  have hJ : typeJoint (p := q.restrict f hf) Z' =
      General.infra_612_anchored (Equiv.refl (q.restrict f hf).idx) q.incl q.val Z := by
    funext t
    cases t with
    | inl a => rfl
    | inr t =>
      show (⟨(Z' t).1, q.incl.onVertex (Z' t).1 (f.onVertex (Z' t).1 (Z' t).2)⟩ :
        Occurrence K S _) = ⟨(Z t).1, q.incl.onVertex (Z t).1 (Z t).2⟩
      have := hZ' t
      rw [← this]
  have key := W.diagram_trans _ _ _ _ _ _ h0
    (W.diagram_trans _ _ _ _ _ _ hmv
      (W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ h2)
        (W.diagram_symm _ _ _ _ h1)))
  exact hJ ▸ key

/-- **Lemma 7.11, first stage (scheme).** -/
theorem infra_713s_wf_first {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X : W.Object μ hμ} {L : TupleList W hμ X} [LinearOrder L.δ]
    (C : General.TiedListPreChain L) (j : WithTop L.δ) (hmin : ∀ k, j ≤ k) : C.Claim j :=
  fun _ _ _ _ => infra_713s_tiedFree_of_bijective (C.into j) (C.first j hmin) (C.into_arrow j) _

end
end AEC
end

/-! ### From infra_713s_wf_limit -/
section
/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: Lemma 7.11, limit stage: local character for the finite tuple, the induction hypothesis and transitivity
- excerpt: aec.tex 3062 "At a limit j, local character for the finite tuple x gives a proper stage i < j from which x/M_j is free. The induction hypothesis and transitivity give freeness from A."
- note: piece of `infra_713s_wf_claim`; general-scheme counterpart of `claim_limit` / `infra_711_limit` (Proposition 6.13 on the stages below `j`: `infra_613s_local`, `infra_613s_trans`). Proved (Dec 8): port of `infra_711_belowChain` + `claim_limit`; the stages below `j`, re-indexed by their order type, form a `General.SameLevelChain` with union `M_j` (the pre-chain's `continuous` field). Not a repair.
-/


namespace AEC
noncomputable section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- The stages below a limit stage `j` of a pre-chain, as a `SameLevelChain` with union `M_j`
(port of `infra_711_belowChain`). -/
def infra_713s_belowChain {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {A : W.Object μ hμ} {L : TupleList W hμ A} [LinearOrder L.δ] [WellFoundedLT L.δ]
    (C : General.TiedListPreChain L) (j : WithTop L.δ)
    (hnc : ∀ i, ¬ i ⋖ j) (hex : ∃ i, i < j) : General.SameLevelChain W hμ := by
  classical
  let α := {i : WithTop L.δ // i < j}
  let r : α → α → Prop := (· < ·)
  let e : (k : Ordinal.{u}) → k < Ordinal.type r → α := fun k hk => Ordinal.enum r ⟨k, hk⟩
  have emono : ∀ {k k' : Ordinal.{u}} (hk : k < Ordinal.type r) (hk' : k' < Ordinal.type r),
      k ≤ k' → (e k hk).1 ≤ (e k' hk').1 := by
    intro k k' hk hk' hkk'
    have := (Ordinal.enum_le_enum r (o₁ := ⟨k', hk'⟩) (o₂ := ⟨k, hk⟩)).2 hkk'
    exact not_lt.1 this
  exact
  { δ := Ordinal.type r
    hlim := by
      obtain ⟨i0, hi0⟩ := hex
      have hne : Nonempty α := ⟨⟨i0, hi0⟩⟩
      have hpos : (0 : Ordinal.{u}) < Ordinal.type r :=
        pos_iff_ne_zero.2 (Ordinal.type_ne_zero_iff_nonempty.2 hne)
      refine ⟨hpos, (Order.isSuccLimit_iff _).2 ⟨not_isMin_iff.2 ⟨0, hpos⟩, ?_⟩⟩
      intro b hb
      let m : α := e b hb.lt
      apply hnc m.1
      refine ⟨m.2, fun y hmy hyj => ?_⟩
      let a : α := ⟨y, hyj⟩
      have hta : Ordinal.typein r a ≤ b := hb.le_of_lt (Ordinal.typein_lt_type r a)
      have h1 : (e _ (Ordinal.typein_lt_type r a)).1 ≤ m.1 := emono _ _ hta
      have h2 : e _ (Ordinal.typein_lt_type r a) = a := Ordinal.enum_typein r a
      rw [h2] at h1
      exact absurd hmy (not_lt.2 h1)
    obj := fun k hk => C.stage (e k hk).1
    le := fun hk hk' hkk' => C.step (emono hk hk' hkk')
    le_arrow := fun hk hk' hkk' => C.step_arrow _
    le_comp := fun hi hj hk hij hjk => by
      apply SystemArrow.ext; intro v; exact C.step_comp _ _ v
    unionObj := C.stage j
    toUnion := fun k hk => C.step (e k hk).2.le
    toUnion_arrow := fun k hk => C.step_arrow _
    toUnion_comp := fun hi hj hij => by
      apply SystemArrow.ext; intro v; exact C.step_comp _ _ v
    joint := fun x => by
      obtain ⟨v, y⟩ := x
      obtain ⟨i, h, y', hy⟩ := C.continuous j hnc hex v y
      let a : α := ⟨i, h⟩
      refine ⟨Ordinal.typein r a, Ordinal.typein_lt_type r a, ?_⟩
      have key : ∀ b : α, b = a → ∃ z : Occurrence K S (W.asSystem hμ (C.stage b.1)),
          (C.step b.2.le).mapOcc z = ⟨v, y⟩ := by
        rintro b rfl
        exact ⟨⟨v, y'⟩, by rw [← hy]; rfl⟩
      exact key _ (Ordinal.enum_typein r a) }

/-- **Lemma 7.11, limit stage (scheme).** -/
theorem infra_713s_wf_limit (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ] (C : General.TiedListPreChain L) (j : WithTop L.δ),
        (∀ i, ¬ i ⋖ j) → (∃ i, i < j) → (∀ i, i < j → C.Claim i) → C.Claim j := by
  obtain ⟨T, hT, H⟩ := infra_613s_local W hW T5 hT5
  refine ⟨T, hT, ?_⟩
  intro μ hμT hμ X L _ _ _ C j hnc hex IH x hfin hxν hprod
  classical
  let p := x.restrict (C.step (le_top : j ≤ ⊤)) (C.step_arrow _)
  have : Finite p.idx := hfin
  let D := infra_713s_belowChain C j hnc hex
  have hpμ : #p.idx < μ := (Cardinal.lt_aleph0_of_finite _).trans_le (W.eligible_infinite μ hμ)
  have hcof : #p.idx < D.δ.cof := (Cardinal.lt_aleph0_of_finite _).trans_le
    (Ordinal.aleph0_le_cof_iff.mpr (Ordinal.one_lt_cof_iff.mpr D.hlim.2))
  obtain ⟨k, hk, hloc⟩ := H μ hμT hμ D p hxν hpμ hcof
  let ek := Ordinal.enum (α := {i : WithTop L.δ // i < j}) (· < ·) ⟨k, hk⟩
  have hc := IH ek.1 ek.2 x hfin hxν (C.prodBelow_mono ek.2.le hprod)
  have hXA : General.IsTiedFree (C.into ek.1)
      ((p.restrict (C.step ek.2.le) (C.step_arrow _)).restrict (C.into _) (C.into_arrow _))
      (p.restrict (C.step ek.2.le) (C.step_arrow _)) (Equiv.refl _) := by
    refine infra_713s_tiedFree_transport ?_ rfl (C.into_arrow _) (C.into_arrow _) hc
    refine (infra_713s_restrict_restrict x _ _ _ _ _ _ ?_).symm
    apply SystemArrow.ext; intro v; exact C.step_comp _ _ v
  have htr := infra_613s_trans hW (C.into ek.1) (C.into_arrow _)
    (C.step ek.2.le) (C.step_arrow _) p hXA hloc
  refine infra_713s_tiedFree_transport rfl ?_ _ (C.into_arrow j) htr
  apply SystemArrow.ext; intro v; exact C.into_step _ v

end
end AEC
end

/-! ### From infra_713s_wp_transfer -/
section
/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: tied products are invariant under Galois-type changes of the factors and the joint at the level of A
- excerpt: aec.tex 3062 "its products with finite selections of previous marks are still the original ones, since arrows preserve types."
- note: piece of `infra_713s_wf_products`; general-scheme counterpart of `infra_712_productTied_transfer` (Galois transitivity through middles at the level, `infra_79s_tiedFreeMixed_left_congr`). Proved (Dec 8). The single-model proof uses cross-level transitivity (`infra_612_galois_trans_cross_level_of_base_end`, recursion-closed levels), which has no general counterpart; instead the product witness is first moved to the level of `A` (`infra_713s_productTied_level`: level copies of the realization and of the lift, Definition 5.2(2), Galois identifications pulled back inside one amalgam as in `infra_713s_to_level`), after which only same-level transitivity `infra_79s_galois_trans` is used (Section 7 preamble 2802 "All objects and extensions in a displayed type are at one eligible level"). Label: interpretation.
-/


namespace AEC
noncomputable section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}


/-- Bounded lists compare across an arrow, read from a list in the target. -/
theorem infra_713s_lt_of_arrow' {W : WorkingScheme K S} {μ ν : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible} {X : W.Object μ hμ} {Y : W.Object ν hν}
    (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν Y))
    {α : Type u} (ys : α → Occurrence K S (W.asSystem hν Y)) (hα : #α < μ) : #α < ν := by
  by_cases hv : Nonempty S.Vertex
  · obtain ⟨v⟩ := hv
    have a := W.vertex_card hμ X v
    have b := W.vertex_card hν Y v
    have : μ ≤ ν := by
      rw [← a, ← b]
      exact Cardinal.mk_le_of_injective (f.onVertex v).injective
    exact hα.trans_le this
  · have hα0 : IsEmpty α := ⟨fun a => hv ⟨(ys a).1⟩⟩
    rw [Cardinal.mk_eq_zero]
    exact lt_of_lt_of_le Cardinal.aleph0_pos (W.eligible_infinite ν hν)

/-- **Restriction of mixed tied freeness (any scheme).** Mixed-level form of
`infra_713s_wu_tiedFree_restrict`: a move along `g` pushes along `f` to a move along `g ≫ f`
(`diagram_preserved`). -/
theorem infra_713s_tiedFreeMixed_restrict {W : WorkingScheme K S} {μ ν ρ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible} {hρ : ρ ∈ W.eligible}
    {X : W.Object μ hμ} {A : W.Object ν hν} {B : W.Object ρ hρ}
    (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν A))
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hρ B))
    (hf : W.permitted (X := A) (Y := B) f)
    (p : TupleOver K S W hμ X) (hidx : #p.idx < μ)
    (q : TupleOver K S W hρ B) (eB : p.idx ≃ q.idx)
    (h : General.IsTiedFreeMixed (SystemArrow.comp g f) p q eB) :
    General.IsTiedFreeMixed g p (q.restrict f hf) eB := by
  intro seq ι Z Z0 hκ hι hιμ hmove
  have hsum : #(p.idx ⊕ ι) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite μ hμ) hidx hιμ
  let fZ : ι → Occurrence K S (W.asSystem hρ B) := fun b => f.mapOcc (Z b)
  have hmove' : General.infra_78_isMoveMixed (SystemArrow.comp g f) seq fZ Z0 := by
    intro i
    have h1 := hmove i
    let ys := seqJoint
      (fun j => (⟨(seq.family i j).1, g.onVertex (seq.family i j).1 (seq.family i j).2⟩ :
        Occurrence K S (W.asSystem hν A))) Z
    have hsν : #(p.idx ⊕ ι) < ν := infra_713s_lt_of_arrow' g ys hsum
    have hsρ : #(p.idx ⊕ ι) < ρ := infra_713s_lt_of_arrow' f (fun t => f.mapOcc (ys t)) hsν
    have h2 := W.diagram_preserved A B f hf ys hsν hsρ
    have hpush : (fun t => (⟨(ys t).1, f.onVertex (ys t).1 (ys t).2⟩ :
        Occurrence K S (W.asSystem hρ B))) =
        seqJoint (fun j => (⟨(seq.family i j).1,
          (SystemArrow.comp g f).onVertex (seq.family i j).1 (seq.family i j).2⟩ :
            Occurrence K S (W.asSystem hρ B))) fZ := by
      funext t
      cases t <;> rfl
    rw [hpush] at h2
    exact W.diagram_trans _ _ _ _ _ _ h1 h2
  exact h seq fZ Z0 hκ hι hιμ hmove'

/-- **A tied product has a witness at the level of `A` (any scheme).** Level copies of the
realization and of the lift (Definition 5.2(2)); the Galois identifications pull back inside one
amalgam (`infra_713s_sameGalois_pull`), tied freeness restricts along the copy arrow of the
realization and transfers to the copy of the lift by `diagram_preserved`. -/
theorem infra_713s_productTied_level {W : WorkingScheme K S} (hW : IsWorkingPackage W)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    {p q J : TupleOver K S W hμ A} {e : p.idx ⊕ q.idx ≃ J.idx}
    (hfp : Finite p.idx) (hfq : Finite q.idx) (h : General.IsProductTied p q J e) :
    ∃ (x : TupleOver K S W hμ A) (ex : p.idx ≃ x.idx), x.ν = μ ∧
      SameGaloisType p x ex (Equiv.refl x.idx) ∧
      ∃ (y : TupleOver K S W x.hν x.host) (ey : q.idx ≃ y.idx), y.ν = μ ∧
        General.IsTiedFreeMixed x.incl q y ey ∧
        SameGaloisType J (x.join y) (e.symm.trans (Equiv.sumCongr ex ey))
          (Equiv.refl (x.idx ⊕ y.idx)) := by
  classical
  obtain ⟨x, ex, hS, y, ey, hT, hJ⟩ := h
  have hfx : Finite x.idx := Finite.of_equiv _ ex
  have hfy : Finite y.idx := Finite.of_equiv _ ey
  obtain ⟨x0, e0, rx, hx0, hrx, hR⟩ := infra_713s_level_copy hW x
    ((Cardinal.lt_aleph0_of_finite _).le.trans (W.eligible_infinite _ hμ))
  rcases x0 with ⟨ν0, hν0, H0, i0, hi0, idx0, v0⟩
  dsimp only at hx0 e0 rx hrx hR
  subst ν0
  let x0 : TupleOver K S W hμ A := ⟨μ, hν0, H0, i0, hi0, idx0, v0⟩
  -- the realization at the level
  have hS0 : SameGaloisType p x0 (ex.trans e0.symm) (Equiv.refl _) := by
    have h1 := infra_713s_sameGalois_pull (t' := x0) hrx hR (infra_73s_sgt_symm hS)
    exact infra_79s_sameGalois_reindex (infra_73s_sgt_symm h1) e0.symm _ _ (fun j => by simp)
      (fun j => by simp; exact rfl)
  -- the lift, restricted to the copy of the realization's host
  have hinc : SystemArrow.comp x0.incl rx = x.incl :=
    SystemArrow.ext (fun v => by ext a; exact hR.1 v a)
  have hidx : #q.idx < μ := (Cardinal.lt_aleph0_of_finite _).trans_le (W.eligible_infinite _ hμ)
  have hT0 : General.IsTiedFreeMixed x0.incl q (y.restrict rx hrx) ey := by
    rw [← hinc] at hT
    exact infra_713s_tiedFreeMixed_restrict x0.incl rx hrx q hidx y ey hT
  let y0 : TupleOver K S W hν0 H0 := y.restrict rx hrx
  have : Finite y0.idx := hfy
  obtain ⟨y1, e1, ry, hy1, hry, hR1⟩ := infra_713s_level_copy hW y0
    ((Cardinal.lt_aleph0_of_finite _).le.trans (W.eligible_infinite _ hν0))
  -- tied freeness of the level copy of the lift
  have hT1 : General.IsTiedFreeMixed x0.incl q y1 (ey.trans e1.symm) := by
    intro seq ι Z Z0 hlen hιτ hιν hmove
    have d := hT0 seq Z Z0 hlen hιτ hιν hmove
    have hsz : #(q.idx ⊕ ι) < μ := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      exact Cardinal.add_lt_of_lt (W.eligible_infinite μ hμ) hidx hιν
    let xs1 := General.infra_612_anchored (ey.trans e1.symm) y1.incl y1.val Z
    have hs1 : #(q.idx ⊕ ι) < y1.ν := by rw [hy1]; exact hsz
    have D := W.diagram_preserved y1.host y0.host ry hry xs1 hs1
      (infra_79s_lt_of_arrow ry xs1 hs1)
    have hpush : (fun t => (⟨(xs1 t).1, ry.onVertex (xs1 t).1 (xs1 t).2⟩ :
        Occurrence K S (W.asSystem y0.hν y0.host))) =
        General.infra_612_anchored ey y0.incl y0.val Z := by
      funext t
      rcases t with k | j
      · have := hR1.2 (e1.symm (ey k))
        exact this.symm.trans (congrArg y0.val (e1.apply_symm_apply _))
      · show (⟨(Z j).1, ry.onVertex (Z j).1 (y1.incl.onVertex (Z j).1 (Z j).2)⟩ :
          Occurrence K S _) = ⟨(Z j).1, y0.incl.onVertex (Z j).1 (Z j).2⟩
        rw [hR1.1]
    rw [hpush] at D
    exact W.diagram_trans _ _ _ _ _ _ d (W.diagram_symm _ _ _ _ D)
  -- the joint at the level
  have hRJ : General.HostRel713 (x0.join y1) (x.join y) ry (Equiv.sumCongr e0 e1) := by
    refine ⟨fun v a => ?_, fun k => ?_⟩
    · show ry.onVertex v (y1.incl.onVertex v (x0.incl.onVertex v a)) =
        y.incl.onVertex v (x.incl.onVertex v a)
      rw [hR1.1 v, ← hR.1 v a]; rfl
    · rcases k with a | b
      · have hx := hR.2 a
        show (⟨(x.val (e0 a)).1, y.incl.onVertex _ (x.val (e0 a)).2⟩ : Occurrence K S _) =
          ⟨(x0.val a).1, ry.onVertex _ (y1.incl.onVertex _ (x0.val a).2)⟩
        rw [hx]
        show (⟨(x0.val a).1, y.incl.onVertex _ (rx.onVertex _ (x0.val a).2)⟩ :
          Occurrence K S _) = _
        rw [hR1.1]; rfl
      · exact hR1.2 b
  have hJ1 := infra_713s_sameGalois_pull (t' := x0.join y1) (t := x.join y) (r := ry) hry hRJ (infra_73s_sgt_symm hJ)
  refine ⟨x0, ex.trans e0.symm, rfl, hS0, y1, ey.trans e1.symm, hy1, hT1, ?_⟩
  refine infra_79s_sameGalois_reindex (infra_73s_sgt_symm hJ1) (Equiv.sumCongr e0 e1).symm _ _
    ?_ ?_
  · intro j; rcases j with a | b <;> exact rfl
  · intro j
    rcases j with a | b
    · show Sum.inl a = Sum.inl (e0.symm (e0 a)); rw [e0.symm_apply_apply]
    · show Sum.inr b = Sum.inr (e1.symm (e1 b)); rw [e1.symm_apply_apply]

/-- **Transfer of tied products along Galois identifications (scheme).** -/
theorem infra_713s_wp_transfer (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    [CategoricalUnbounded K] (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) {A : W.Object μ hμ}
        {p q J p' q' J' : TupleOver K S W hμ A} {e : p.idx ⊕ q.idx ≃ J.idx}
        (e' : p'.idx ⊕ q'.idx ≃ J'.idx) (ep : p'.idx ≃ p.idx) (eq : q'.idx ≃ q.idx)
        (g : J'.idx ≃ J.idx),
        (∀ s, g (e' s) = e (Sum.map ep eq s)) →
        SameGaloisType p' p ep (Equiv.refl _) → SameGaloisType q' q eq (Equiv.refl _) →
        SameGaloisType J' J g (Equiv.refl _) →
        p.ν = μ → p'.ν = μ → q.ν = μ → q'.ν = μ → J.ν = μ → J'.ν = μ →
        Finite p'.idx → Finite q.idx → Finite J'.idx →
        General.IsProductTied p q J e → General.IsProductTied p' q' J' e' := by
  classical
  obtain ⟨T, hT, Htr⟩ := infra_79s_galois_trans W hW T5 hT5
  refine ⟨T, hT, ?_⟩
  intro μ hμT hμ A p q J p' q' J' e e' ep eq g hg hP hQ hJ hp hp' hq hq' hj hj' hfp hfq hfj h
  have hfp0 : Finite p.idx := Finite.of_equiv _ ep
  have hfq' : Finite q'.idx := Finite.of_equiv _ eq.symm
  have hfJ : Finite J.idx := Finite.of_equiv _ g
  have hfin : ∀ (α : Type u), Finite α → #α < μ := fun α _ =>
    (Cardinal.lt_aleph0_of_finite _).trans_le (W.eligible_infinite _ hμ)
  obtain ⟨x, ex, hx, hSx, y, ey, hy, hT1, hJx⟩ := infra_713s_productTied_level hW hfp0 hfq h
  -- the realization: `p' ~ p ~ x`, middle at the level
  have hX : SameGaloisType p' x (ep.trans ex) (Equiv.refl _) := by
    have h2 : SameGaloisType p x (Equiv.refl _) ex.symm :=
      infra_79s_sameGalois_reindex hSx ex.symm _ _ (fun j => by simp) (fun j => by simp)
    have R := Htr μ μ hμT hμT hμ hμ le_rfl A p' p x ep (Equiv.refl _) ex.symm hp hp'.le hx.le
      (hfin _ hfp0) hP h2
    exact infra_79s_sameGalois_reindex R ex _ _ (fun j => by simp) (fun j => by simp)
  refine ⟨x, ep.trans ex, hX, y, eq.trans ey, ?_, ?_⟩
  · refine infra_79s_tiedFreeMixed_left_congr (q := q) (q' := q') x.incl ey eq hT1
      (fun {β} Z hβ => ?_)
    have hs : #(q.idx ⊕ β) < μ := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      exact Cardinal.add_lt_of_lt (W.eligible_infinite μ hμ) (hfin _ hfq) hβ
    have D := infra_79s_diagramEq_of_sameGalois hQ Z (hq'.symm ▸ hs) (hq.symm ▸ hs)
    refine infra_612s_dEq_comp D (Sum.map eq id)
      (Sum.map_injective.2 ⟨eq.injective, Function.injective_id⟩) ?_ ?_
    · rintro (k | j)
      · show _ = typeJoint (p := q') Z (Sum.inl (eq.symm (eq k)))
        rw [Equiv.symm_apply_apply]
      · rfl
    · rintro (k | j) <;> rfl
  · let EJ : J.idx ≃ x.idx ⊕ y.idx := e.symm.trans (Equiv.sumCongr ex ey)
    have h2 : SameGaloisType J (x.join y) (Equiv.refl _) EJ.symm :=
      infra_79s_sameGalois_reindex hJx EJ.symm _ _ (fun j => by
        show j = e (Sum.map ex.symm ey.symm (Sum.map ex ey (e.symm j)))
        rcases hk : e.symm j with a | b <;> simp <;> rw [← hk, Equiv.apply_symm_apply])
        (fun j => rfl)
    have R := Htr μ μ hμT hμT hμ hμ le_rfl A J' J (x.join y) g (Equiv.refl _) EJ.symm hj
      hj'.le (by simpa [TupleOver.join] using hy.le) (hfin _ hfJ) hJ h2
    have hE : g.trans EJ = e'.symm.trans (Equiv.sumCongr (ep.trans ex) (eq.trans ey)) := by
      ext t
      obtain ⟨s, rfl⟩ := e'.surjective t
      rcases s with a | b <;> simp [EJ, hg]
    refine infra_79s_sameGalois_reindex R EJ _ _ (fun j => ?_)
      (fun j => (EJ.apply_symm_apply j).symm)
    rw [← hE]; simp

end
end AEC
end

/-! ### From infra_713s_wu_packed -/
section
/-!
- result: Lemma 7.12(2) (uniqueness), arbitrary working scheme
- step: packed states of the common-object recursion and their successor, limit and base steps
- excerpt: aec.tex 3056-3058 "Build common objects N_i and coherent arrows from M_i^0, M_i^1 into N_i, agreeing on A and identifying all marks already processed. At a successor, take the free lift over N_i of the next common marginal type over A ... Retain the old common object throughout. At limits, coherent unions give the required arrows."
- note: piece of `infra_713s_wu_recursion`; general-scheme port of the packed recursion of
  `Lemma712Common` (`infra_712u_State`, `_succ_R`, `_trivial_R`, `_base_R`, `_stable_R`,
  `_cof_R`, `_nontriv_card`). Level-`μ` objects of an arbitrary scheme have their own
  carriers, so a packed arrow is a function on the disjoint union of all level-`μ` occurrences
  (`infra_713s_wuU`) that agrees on the occurrences of its source with a permitted arrow; all
  laws are stated on the source occurrences only. Interpretation, not a repair.
-/


namespace AEC
noncomputable section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}
  {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}

/-- The disjoint union of the occurrences of all level-`μ` objects. -/
abbrev infra_713s_wuU (W : WorkingScheme K S) (μ : Cardinal.{u}) (hμ : μ ∈ W.eligible) :
    Type u :=
  Σ X : W.Object μ hμ, Occurrence K S (W.asSystem hμ X)

/-- `f` agrees on the occurrences of `X` with a permitted arrow `X → Y`. -/
def infra_713s_wuIsArr (X Y : W.Object μ hμ)
    (f : infra_713s_wuU W μ hμ → infra_713s_wuU W μ hμ) : Prop :=
  ∃ a : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y), W.permitted (X := X) (Y := Y) a ∧
    ∀ o, f ⟨X, o⟩ = ⟨Y, a.mapOcc o⟩

open Classical in
/-- The packed form of an arrow (identity off its source). -/
def infra_713s_wuPack {X Y : W.Object μ hμ}
    (a : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y)) :
    infra_713s_wuU W μ hμ → infra_713s_wuU W μ hμ := fun z =>
  if h : z.1 = X then ⟨Y, a.mapOcc (h ▸ z.2)⟩ else z

theorem infra_713s_wuPack_apply {X Y : W.Object μ hμ}
    (a : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (o : Occurrence K S (W.asSystem hμ X)) :
    infra_713s_wuPack a ⟨X, o⟩ = ⟨Y, a.mapOcc o⟩ := by
  unfold infra_713s_wuPack
  rw [dite_eq_left rfl]

theorem infra_713s_wuIsArr.of_arrow {X Y : W.Object μ hμ}
    (a : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (ha : W.permitted (X := X) (Y := Y) a) :
    infra_713s_wuIsArr X Y (infra_713s_wuPack a) :=
  ⟨a, ha, infra_713s_wuPack_apply a⟩

/-- The arrow underlying a packed arrow. -/
def infra_713s_wuIsArr.arr {X Y : W.Object μ hμ}
    {f : infra_713s_wuU W μ hμ → infra_713s_wuU W μ hμ} (h : infra_713s_wuIsArr X Y f) :
    SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y) :=
  Classical.choose h

theorem infra_713s_wuIsArr.arr_perm {X Y : W.Object μ hμ}
    {f : infra_713s_wuU W μ hμ → infra_713s_wuU W μ hμ} (h : infra_713s_wuIsArr X Y f) :
    W.permitted (X := X) (Y := Y) h.arr :=
  (Classical.choose_spec h).1

theorem infra_713s_wuIsArr.arr_apply {X Y : W.Object μ hμ}
    {f : infra_713s_wuU W μ hμ → infra_713s_wuU W μ hμ} (h : infra_713s_wuIsArr X Y f)
    (o : Occurrence K S (W.asSystem hμ X)) : f ⟨X, o⟩ = ⟨Y, h.arr.mapOcc o⟩ :=
  (Classical.choose_spec h).2 o

theorem infra_713s_wu_occ_inj {Y : W.Object μ hμ} {o o' : Occurrence K S (W.asSystem hμ Y)}
    (h : (⟨Y, o⟩ : infra_713s_wuU W μ hμ) = ⟨Y, o'⟩) : o = o' :=
  eq_of_heq (Sigma.mk.inj_iff.mp h).2

theorem infra_713s_wu_arrow_eq {X Y : SystemObject K S} {a b : SystemArrow K S X Y}
    (h : ∀ o : Occurrence K S X, a.mapOcc o = b.mapOcc o) : a = b :=
  SystemArrow.ext fun v => DFunLike.ext _ _ fun x => eq_of_heq (Sigma.mk.inj_iff.mp (h ⟨v, x⟩)).2

theorem infra_713s_wuIsArr.comp {X Y Z : W.Object μ hμ}
    {f g : infra_713s_wuU W μ hμ → infra_713s_wuU W μ hμ}
    (hf : infra_713s_wuIsArr X Y f) (hg : infra_713s_wuIsArr Y Z g) :
    infra_713s_wuIsArr X Z (g ∘ f) :=
  ⟨SystemArrow.comp hf.arr hg.arr, W.comp _ _ hf.arr_perm hg.arr_perm, fun o => by
    show g (f ⟨X, o⟩) = _
    rw [hf.arr_apply, hg.arr_apply]
    rfl⟩

theorem infra_713s_wuIsArr.id (X : W.Object μ hμ) : infra_713s_wuIsArr X X id :=
  ⟨SystemArrow.refl _, W.structural_iso _ _ _ (W.isStructIso_refl _), fun o => rfl⟩

section ChainFacts
variable {A₀ : W.Object μ hμ} {L₀ : TupleList W hμ A₀} [LinearOrder L₀.δ]
  (D : General.TiedListWitnessingChain L₀)

theorem infra_713s_wu_step_mapOcc {i j k : WithTop L₀.δ} (hij : i ≤ j) (hjk : j ≤ k)
    (o : Occurrence K S (W.asSystem hμ (D.stage i))) :
    (D.step hjk).mapOcc ((D.step hij).mapOcc o) = (D.step (hij.trans hjk)).mapOcc o := by
  obtain ⟨v, x⟩ := o
  exact congrArg (fun y => (⟨v, y⟩ : Occurrence K S (W.asSystem hμ (D.stage k))))
    (DFunLike.congr_fun (D.step_comp hij hjk v) x)

theorem infra_713s_wu_into_mapOcc {i j : WithTop L₀.δ} (h : i ≤ j)
    (o : Occurrence K S (W.asSystem hμ A₀)) :
    (D.step h).mapOcc ((D.into i).mapOcc o) = (D.into j).mapOcc o := by
  obtain ⟨v, x⟩ := o
  exact congrArg (fun y => (⟨v, y⟩ : Occurrence K S (W.asSystem hμ (D.stage j))))
    (DFunLike.congr_fun (D.into_step h v) x)

theorem infra_713s_wu_step_self {i : WithTop L₀.δ} (h : i ≤ i)
    (o : Occurrence K S (W.asSystem hμ (D.stage i))) : (D.step h).mapOcc o = o := by
  rw [infra_713s_wu_step_refl D i h]
  rfl

/-- An onto step of a witnessing chain has a permitted inverse. -/
theorem infra_713s_wu_step_inverse {i j : WithTop L₀.δ} (h : i ≤ j)
    (hs : ∀ v, Function.Surjective ((D.step h).onVertex v)) :
    ∃ ψ : SystemArrow K S (W.asSystem hμ (D.stage j)) (W.asSystem hμ (D.stage i)),
      W.permitted (X := D.stage j) (Y := D.stage i) ψ ∧
      (∀ o, ψ.mapOcc ((D.step h).mapOcc o) = o) ∧ ∀ o, (D.step h).mapOcc (ψ.mapOcc o) = o := by
  obtain ⟨ψ, h1, h2⟩ := infra_713s_wu_inverse_arrow (D.step h)
    fun v => ⟨((D.step h).onVertex v).injective, hs v⟩
  refine ⟨ψ, W.coherent ψ (SystemArrow.refl _) (D.step h)
    (W.structural_iso _ _ _ (W.isStructIso_refl _)) (D.step_arrow h)
    (fun v => DFunLike.ext _ _ fun x => h1 v x), fun o => ?_, fun o => ?_⟩
  · obtain ⟨v, x⟩ := o
    exact congrArg (Sigma.mk v) (h2 v x)
  · obtain ⟨v, x⟩ := o
    exact congrArg (Sigma.mk v) (h1 v x)

/-- At a first stage the inclusion of `A` has a permitted inverse (`M_0 = A`). -/
theorem infra_713s_wu_into_inverse (k : WithTop L₀.δ) (hk : ∀ j, k ≤ j) :
    ∃ r : SystemArrow K S (W.asSystem hμ (D.stage k)) (W.asSystem hμ A₀),
      W.permitted (X := D.stage k) (Y := A₀) r ∧
      (∀ o, r.mapOcc ((D.into k).mapOcc o) = o) ∧ ∀ o, (D.into k).mapOcc (r.mapOcc o) = o := by
  obtain ⟨r, h1, h2⟩ := infra_713s_wu_inverse_arrow (D.into k) (D.first k hk)
  refine ⟨r, W.coherent r (SystemArrow.refl _) (D.into k)
    (W.structural_iso _ _ _ (W.isStructIso_refl _)) (D.into_arrow k)
    (fun v => DFunLike.ext _ _ fun x => h1 v x), fun o => ?_, fun o => ?_⟩
  · obtain ⟨v, x⟩ := o
    exact congrArg (Sigma.mk v) (h2 v x)
  · obtain ⟨v, x⟩ := o
    exact congrArg (Sigma.mk v) (h1 v x)

/-- **Onto steps pass to limits** (continuity; port of `infra_712u_surj_limit`). -/
theorem infra_713s_wu_surj_limit (k : WithTop L₀.δ) (hs : ∀ i, ¬ i ⋖ k) (b : WithTop L₀.δ)
    (hb : b < k)
    (hsb : ∀ i (h : b ≤ i), i < k → ∀ v, Function.Surjective ((D.step h).onVertex v)) :
    ∀ v, Function.Surjective ((D.step (le_of_lt hb)).onVertex v) := by
  intro v x
  obtain ⟨i, h, y, rfl⟩ := D.continuous k hs ⟨b, hb⟩ v x
  have him : i ≤ max i b := le_max_left _ _
  have hbm : b ≤ max i b := le_max_right _ _
  have hmk : max i b < k := max_lt h hb
  obtain ⟨z, hz⟩ := hsb (max i b) hbm hmk v ((D.step him).onVertex v y)
  refine ⟨z, ?_⟩
  have e1 := DFunLike.congr_fun (D.step_comp hbm (le_of_lt hmk) v) z
  have e2 := DFunLike.congr_fun (D.step_comp him (le_of_lt hmk) v) y
  exact e1.symm.trans ((congrArg _ hz).trans e2)

/-- **Few non-onto steps (stub).** -/
theorem infra_713s_wu_nonsurj_card (v : S.Vertex) :
    #{β : WithTop L₀.δ // ∃ k, ∃ h : β ⋖ k, ¬ Function.Surjective ((D.step h.le).onVertex v)} ≤
      μ := by
  classical
  let F : {β : WithTop L₀.δ // ∃ k, ∃ h : β ⋖ k,
      ¬ Function.Surjective ((D.step h.le).onVertex v)} →
      ((W.asSystem hμ (D.stage ⊤)).obj v).carrier := fun b =>
    (D.step (le_top : b.2.choose ≤ ⊤)).onVertex v
      (not_forall.1 b.2.choose_spec.choose_spec).choose
  have key : ∀ b1 b2 : {β : WithTop L₀.δ // ∃ k, ∃ h : β ⋖ k,
      ¬ Function.Surjective ((D.step h.le).onVertex v)}, b1.1 < b2.1 → F b1 ≠ F b2 := by
    intro b1 b2 hlt heq
    have h1 := b1.2.choose_spec.choose
    have h2 := b2.2.choose_spec.choose
    have hk1 : b1.2.choose ≤ b2.1 := le_of_not_gt fun h => h1.2 hlt h
    have hy2 := (not_forall.1 b2.2.choose_spec.choose_spec).choose_spec
    apply hy2
    refine ⟨(D.step hk1).onVertex v (not_forall.1 b1.2.choose_spec.choose_spec).choose, ?_⟩
    have e1 := DFunLike.congr_fun (D.step_comp hk1 h2.le v)
      (not_forall.1 b1.2.choose_spec.choose_spec).choose
    have e2 := DFunLike.congr_fun (D.step_comp (hk1.trans h2.le) (le_top : b2.2.choose ≤ ⊤)
      v) (not_forall.1 b1.2.choose_spec.choose_spec).choose
    apply (D.step (le_top : b2.2.choose ≤ ⊤)).onVertex v |>.injective
    refine (congrArg _ e1).trans (e2.trans ?_)
    exact heq
  refine (Cardinal.mk_le_of_injective (f := F) ?_).trans (W.vertex_card hμ (D.stage ⊤) v).le
  intro b1 b2 h
  rcases lt_trichotomy b1.1 b2.1 with hl | he | hg
  · exact absurd h (key b1 b2 hl)
  · exact Subtype.ext he
  · exact absurd h.symm (key b2 b1 hg)

end ChainFacts

/-- The successor property of `infra_713s_wu_succ` at one level. -/
def infra_713s_wuSuccHyp (W : WorkingScheme K S) (μ : Cardinal.{u}) (hμ : μ ∈ W.eligible) :
    Prop :=
  ∀ {A M M' N : W.Object μ hμ}
        (a : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ M))
        (a' : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ M'))
        (g : SystemArrow K S (W.asSystem hμ M) (W.asSystem hμ N))
        (g' : SystemArrow K S (W.asSystem hμ M') (W.asSystem hμ N))
        (ha : W.permitted (X := A) (Y := M) a) (ha' : W.permitted (X := A) (Y := M') a')
        (hg : W.permitted (X := M) (Y := N) g) (hg' : W.permitted (X := M') (Y := N) g'),
        SystemArrow.comp a g = SystemArrow.comp a' g' →
        ∀ (q : TupleOver K S W hμ M) (q' : TupleOver K S W hμ M'),
          q.ν = μ → q'.ν = μ → #q.idx < μ →
          General.IsTiedFree a (q.restrict a ha) q (Equiv.refl _) →
          General.IsTiedFree a' (q'.restrict a' ha') q' (Equiv.refl _) →
          ∀ e : q'.idx ≃ q.idx,
          SameGaloisType (q'.restrict a' ha') (q.restrict a ha) e (Equiv.refl _) →
          ∃ (N₁ : W.Object μ hμ)
            (h : SystemArrow K S (W.asSystem hμ N) (W.asSystem hμ N₁))
            (k : SystemArrow K S (W.asSystem q.hν q.host) (W.asSystem hμ N₁))
            (k' : SystemArrow K S (W.asSystem q'.hν q'.host) (W.asSystem hμ N₁)),
            W.permitted (X := N) (Y := N₁) h ∧ W.permitted (X := q.host) (Y := N₁) k ∧
            W.permitted (X := q'.host) (Y := N₁) k' ∧
            SystemArrow.comp q.incl k = SystemArrow.comp g h ∧
            SystemArrow.comp q'.incl k' = SystemArrow.comp g' h ∧
            ∀ x : q.idx, k.mapOcc (q.val x) = k'.mapOcc (q'.val (e.symm x))

/-- A packed state: the common object with the packed arrows from both current stages. -/
abbrev infra_713s_wuState (W : WorkingScheme K S) (μ : Cardinal.{u}) (hμ : μ ∈ W.eligible) :=
  W.Object μ hμ × (infra_713s_wuU W μ hμ → infra_713s_wuU W μ hμ) ×
    (infra_713s_wuU W μ hμ → infra_713s_wuU W μ hμ)

section Chain
variable {A : W.Object μ hμ} {L L' : TupleList W hμ A} [LinearOrder L.δ] [LinearOrder L'.δ]
  (C : General.TiedListWitnessingChain L) (C' : General.TiedListWitnessingChain L')
  (e : L.δ ≃o L'.δ) (ei : ∀ i, L.indexAt i ≃ L'.indexAt (e i))

/-- A state is valid at stage `k`: both arrows, agreeing on `A`, identifying the marks below
`k` (aec.tex 3056 "agreeing on A and identifying all marks already processed"). -/
def infra_713s_wuOK (k : WithTop L.δ) (s : infra_713s_wuState W μ hμ) : Prop :=
  infra_713s_wuIsArr (C.stage k) s.1 s.2.1 ∧
  infra_713s_wuIsArr (C'.stage (e.withTopCongr k)) s.1 s.2.2 ∧
  (∀ o : Occurrence K S (W.asSystem hμ A),
    s.2.1 ⟨C.stage k, (C.into k).mapOcc o⟩ =
      s.2.2 ⟨C'.stage (e.withTopCongr k), (C'.into (e.withTopCongr k)).mapOcc o⟩) ∧
  ∀ (m : L.δ) (hm : (m : WithTop L.δ) < k) (a : L.indexAt m),
    s.2.1 ⟨C.stage k, C.mark m k hm a⟩ =
      s.2.2 ⟨C'.stage (e.withTopCongr k),
        C'.mark (e m) (e.withTopCongr k) (e.withTopCongr.strictMono hm) (ei m a)⟩

/-- Successor specification: a valid state at `k` with a transition from the old object
compatible with the chain steps. -/
def infra_713s_wuSuccSpec (β k : WithTop L.δ) (s : infra_713s_wuState W μ hμ)
    (R : infra_713s_wuState W μ hμ × (infra_713s_wuU W μ hμ → infra_713s_wuU W μ hμ)) : Prop :=
  infra_713s_wuOK C C' e ei k R.1 ∧ infra_713s_wuIsArr s.1 R.1.1 R.2 ∧
  ∀ h : β ≤ k,
    (∀ o, R.1.2.1 ⟨C.stage k, (C.step h).mapOcc o⟩ = R.2 (s.2.1 ⟨C.stage β, o⟩)) ∧
    (∀ o, R.1.2.2 ⟨C'.stage (e.withTopCongr k), (C'.step (e.withTopCongr.monotone h)).mapOcc o⟩ =
      R.2 (s.2.2 ⟨C'.stage (e.withTopCongr β), o⟩))

/-- A trivial index: empty entry, both chains' steps onto. -/
def infra_713s_wuTriv (β : WithTop L.δ) : Prop :=
  (∀ j : L.δ, β = ↑j → IsEmpty (L.indexAt j)) ∧
  ∀ k (h : β ⋖ k) v, Function.Surjective ((C.step h.le).onVertex v) ∧
    Function.Surjective ((C'.step (e.withTopCongr.monotone h.le)).onVertex v)

/-- Limit hypotheses on the earlier states and transitions. -/
def infra_713s_wuLimHyp (k : WithTop L.δ) (cf : Set.Iio k → infra_713s_wuState W μ hμ)
    (mf : Set.Iio k → Set.Iio k → infra_713s_wuU W μ hμ → infra_713s_wuU W μ hμ) : Prop :=
  (∀ i, ¬ i ⋖ k) ∧ (∃ i, i < k) ∧ (∀ i : Set.Iio k, infra_713s_wuOK C C' e ei i.1 (cf i)) ∧
  (∀ i j, i ≤ j → infra_713s_wuIsArr (cf i).1 (cf j).1 (mf i j)) ∧
  (∀ i o, mf i i ⟨(cf i).1, o⟩ = ⟨(cf i).1, o⟩) ∧
  (∀ i j l, i ≤ j → j ≤ l → ∀ o, mf i l ⟨(cf i).1, o⟩ = mf j l (mf i j ⟨(cf i).1, o⟩)) ∧
  (∀ i j (h : i ≤ j) o, mf i j ((cf i).2.1 ⟨C.stage i.1, o⟩) =
    (cf j).2.1 ⟨C.stage j.1, (C.step (show i.1 ≤ j.1 from h)).mapOcc o⟩) ∧
  (∀ i j (h : i ≤ j) o, mf i j ((cf i).2.2 ⟨C'.stage (e.withTopCongr i.1), o⟩) =
    (cf j).2.2 ⟨C'.stage (e.withTopCongr j.1),
      (C'.step (e.withTopCongr.monotone (show i.1 ≤ j.1 from h))).mapOcc o⟩)

/-- Limit specification. -/
def infra_713s_wuLimSpec (k : WithTop L.δ) (cf : Set.Iio k → infra_713s_wuState W μ hμ)
    (mf : Set.Iio k → Set.Iio k → infra_713s_wuU W μ hμ → infra_713s_wuU W μ hμ)
    (R : infra_713s_wuState W μ hμ × (Set.Iio k → infra_713s_wuU W μ hμ → infra_713s_wuU W μ hμ)) :
    Prop :=
  infra_713s_wuOK C C' e ei k R.1 ∧ (∀ i, infra_713s_wuIsArr (cf i).1 R.1.1 (R.2 i)) ∧
  (∀ i j, i ≤ j → ∀ o, R.2 j (mf i j ⟨(cf i).1, o⟩) = R.2 i ⟨(cf i).1, o⟩) ∧
  (∀ i o, R.1.2.1 ⟨C.stage k, (C.step (le_of_lt i.2)).mapOcc o⟩ =
    R.2 i ((cf i).2.1 ⟨C.stage i.1, o⟩)) ∧
  (∀ i o, R.1.2.2 ⟨C'.stage (e.withTopCongr k),
      (C'.step (e.withTopCongr.monotone (le_of_lt i.2))).mapOcc o⟩ =
    R.2 i ((cf i).2.2 ⟨C'.stage (e.withTopCongr i.1), o⟩))

/-- The system is constant from `b` on (same object, identity transitions, onto steps). -/
def infra_713s_wuStableAt (k : WithTop L.δ) (cf : Set.Iio k → infra_713s_wuState W μ hμ)
    (mf : Set.Iio k → Set.Iio k → infra_713s_wuU W μ hμ → infra_713s_wuU W μ hμ)
    (b : Set.Iio k) : Prop :=
  (∀ i, b ≤ i → (cf i).1 = (cf b).1) ∧
  (∀ i, b ≤ i → ∀ w : infra_713s_wuU W μ hμ, w.1 = (cf b).1 → mf b i w = w) ∧
  (∀ i (h : b ≤ i) v, Function.Surjective ((C.step (show b.1 ≤ i.1 from h)).onVertex v)) ∧
  (∀ i (h : b ≤ i) v, Function.Surjective
    ((C'.step (e.withTopCongr.monotone (show b.1 ≤ i.1 from h))).onVertex v))

/-- **7.12(2) successor, packed (any scheme).** -/
theorem infra_713s_wu_succ_R (Hs : infra_713s_wuSuccHyp W μ hμ) (hap : General.AmalgamationAt W hμ)
    (hW : IsWorkingPackage W) (hsz : #(Σ i, L.indexAt i) < μ)
    (hone : ∀ i, SameGaloisType (L.one i) (L'.one (e i)) (ei i) (Equiv.refl _))
    (β k : WithTop L.δ) (hβ : β ⋖ k) (s : infra_713s_wuState W μ hμ)
    (hs : infra_713s_wuOK C C' e ei β s) :
    ∃ R, infra_713s_wuSuccSpec C C' e ei β k s R := by
  classical
  have hβt : β ≠ ⊤ := fun h => by
    subst h
    exact not_top_lt hβ.lt
  obtain ⟨j, rfl⟩ := WithTop.ne_top_iff_exists.1 hβt
  obtain ⟨hG, hG', hA, hmk⟩ := hs
  let g := hG.arr
  let g' := hG'.arr
  have hcomm : SystemArrow.comp (C.into (j : WithTop L.δ)) g =
      SystemArrow.comp (C'.into ((e j : L'.δ) : WithTop L'.δ)) g' :=
    infra_713s_wu_arrow_eq fun o => infra_713s_wu_occ_inj (by
      have := hA o
      rw [hG.arr_apply, hG'.arr_apply] at this
      exact this)
  have hidx : #(L.indexAt j) < μ := lt_of_le_of_lt (Cardinal.mk_le_of_injective
    (f := fun a => (⟨j, a⟩ : Σ i, L.indexAt i)) (fun a b h => eq_of_heq (Sigma.mk.inj_iff.mp h).2))
    hsz
  let q := asTuple (C.step (le_top : (j : WithTop L.δ) ≤ ⊤)) (C.step_arrow _)
    (C.mark j ⊤ (WithTop.coe_lt_top j))
  let q' := asTuple (C'.step (le_top : ((e j : L'.δ) : WithTop L'.δ) ≤ ⊤)) (C'.step_arrow _)
    (C'.mark (e j) ⊤ (WithTop.coe_lt_top (e j)))
  let qr := q.restrict (C.into (j : WithTop L.δ)) (C.into_arrow _)
  let q'r := q'.restrict (C'.into ((e j : L'.δ) : WithTop L'.δ)) (C'.into_arrow _)
  -- the chains' ambients identify the marks with the list entries
  have M1 : SameGaloisType (L.one j) qr (Equiv.refl _) (Equiv.refl _) := by
    refine ⟨μ, hμ, C.top, C.listToTop, C.toTop, C.listToTop_arrow, C.toTop_arrow, fun v => ?_,
      fun a => (C.mark_spec j a).symm⟩
    show (C.listToTop.onVertex v).comp (L.incl.onVertex v) =
      (C.toTop.onVertex v).comp (((C.step _).onVertex v).comp ((C.into _).onVertex v))
    rw [C.into_step]
    exact (C.comm_A v).symm
  have M2 : SameGaloisType q'r (L'.one (e j)) (Equiv.refl _) (Equiv.refl _) := by
    refine ⟨μ, hμ, C'.top, C'.toTop, C'.listToTop, C'.toTop_arrow, C'.listToTop_arrow,
      fun v => ?_, fun a => C'.mark_spec (e j) a⟩
    show (C'.toTop.onVertex v).comp (((C'.step _).onVertex v).comp ((C'.into _).onVertex v)) =
      (C'.listToTop.onVertex v).comp (L'.incl.onVertex v)
    rw [C'.into_step]
    exact C'.comm_A v
  have sg_congr : ∀ {t1 t2 : TupleOver K S W hμ A} {ι : Type u} {f f' : t1.idx ≃ ι}
      {g g' : t2.idx ≃ ι}, SameGaloisType t1 t2 f g → f = f' → g = g' →
      SameGaloisType t1 t2 f' g' := by
    intro _ _ _ _ _ _ _ h hf hg
    subst hf
    subst hg
    exact h
  have tr_eq : ∀ {t1 t2 : TupleOver K S W hμ A} {ι ι' : Type u} {e1 : t1.idx ≃ ι}
      {e2 : t2.idx ≃ ι}, SameGaloisType t1 t2 e1 e2 → ∀ g : ι ≃ ι',
      SameGaloisType t1 t2 (e1.trans g) (e2.trans g) := by
    rintro _ _ _ _ _ _ ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, hv⟩ g
    exact ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, fun i => hv (g.symm i)⟩
  -- the next marks have the same type over `A` (transitivity, aec.tex 3058)
  have T1 : SameGaloisType q'r (L.one j) (ei j).symm (Equiv.refl _) :=
    infra_79s_trans_at hW hap (r1 := L'.one (e j)) rfl le_rfl le_rfl
      (sg_congr (tr_eq M2 (ei j).symm) (Equiv.refl_trans _) (Equiv.refl_trans _))
      (sg_congr (tr_eq (hone j).symm (ei j).symm) (Equiv.refl_trans _) (Equiv.self_trans_symm _))
  have T2 : SameGaloisType q'r qr (ei j).symm (Equiv.refl _) :=
    infra_79s_trans_at hW hap (r1 := L.one j) rfl le_rfl le_rfl T1 M1
  obtain ⟨N₁, h, kk, kk', hh, hkk, hkk', H1, H2, H3⟩ := Hs (C.into (j : WithTop L.δ))
    (C'.into ((e j : L'.δ) : WithTop L'.δ)) g g' (C.into_arrow _) (C'.into_arrow _)
    hG.arr_perm hG'.arr_perm hcomm q q' rfl rfl hidx (C.free j) (C'.free (e j)) (ei j).symm T2
  have KK : ∀ y, kk.mapOcc ((C.step (le_top : (j : WithTop L.δ) ≤ ⊤)).mapOcc y) =
      h.mapOcc (g.mapOcc y) := fun y => congrArg (fun F => SystemArrow.mapOcc F y) H1
  have KK' : ∀ y, kk'.mapOcc ((C'.step (le_top : ((e j : L'.δ) : WithTop L'.δ) ≤ ⊤)).mapOcc y) =
      h.mapOcc (g'.mapOcc y) := fun y => congrArg (fun F => SystemArrow.mapOcc F y) H2
  let G₁ := SystemArrow.comp (C.step (le_top : k ≤ ⊤)) kk
  let G₁' := SystemArrow.comp (C'.step (le_top : e.withTopCongr k ≤ ⊤)) kk'
  refine ⟨((N₁, infra_713s_wuPack G₁, infra_713s_wuPack G₁'), infra_713s_wuPack h),
    ⟨infra_713s_wuIsArr.of_arrow G₁ (W.comp _ _ (C.step_arrow _) hkk),
      infra_713s_wuIsArr.of_arrow G₁' (W.comp _ _ (C'.step_arrow _) hkk'), fun o => ?_,
      fun m hm a => ?_⟩, infra_713s_wuIsArr.of_arrow h hh, fun hjk => ⟨fun o => ?_, fun o => ?_⟩⟩
  · dsimp only
    rw [infra_713s_wuPack_apply, infra_713s_wuPack_apply]
    refine congrArg (Sigma.mk N₁) ?_
    show kk.mapOcc ((C.step _).mapOcc ((C.into k).mapOcc o)) =
      kk'.mapOcc ((C'.step _).mapOcc ((C'.into _).mapOcc o))
    rw [infra_713s_wu_into_mapOcc, infra_713s_wu_into_mapOcc,
      ← infra_713s_wu_into_mapOcc C (le_top : (j : WithTop L.δ) ≤ ⊤),
      ← infra_713s_wu_into_mapOcc C' (le_top : ((e j : L'.δ) : WithTop L'.δ) ≤ ⊤), KK, KK']
    exact congrArg (fun F => SystemArrow.mapOcc h (SystemArrow.mapOcc F o)) hcomm
  · dsimp only
    rw [infra_713s_wuPack_apply, infra_713s_wuPack_apply]
    refine congrArg (Sigma.mk N₁) ?_
    have hle : (m : WithTop L.δ) ≤ j := by
      by_contra hc
      exact hβ.2 (lt_of_not_ge hc) hm
    have inner : kk.mapOcc (C.mark m ⊤ (WithTop.coe_lt_top m) a) =
        kk'.mapOcc (C'.mark (e m) ⊤ (WithTop.coe_lt_top (e m)) (ei m a)) := by
      rcases hle.lt_or_eq with hlt | heq
      · have := hmk m hlt a
        rw [hG.arr_apply, hG'.arr_apply] at this
        refine (congrArg kk.mapOcc (C.mark_step m hlt (le_top : (j : WithTop L.δ) ≤ ⊤) a).symm).trans
          ((KK _).trans ((congrArg h.mapOcc (infra_713s_wu_occ_inj this)).trans ?_))
        refine (KK' _).symm.trans (congrArg kk'.mapOcc ?_)
        exact C'.mark_step (e m) (e.withTopCongr.strictMono hlt)
          (le_top : ((e j : L'.δ) : WithTop L'.δ) ≤ ⊤) (ei m a)
      · have hj : m = j := WithTop.coe_injective heq
        subst hj
        exact H3 a
    exact (congrArg kk.mapOcc (C.mark_step m hm (le_top : k ≤ ⊤) a)).trans (inner.trans
      (congrArg kk'.mapOcc (C'.mark_step (e m) (e.withTopCongr.strictMono hm)
        (le_top : e.withTopCongr k ≤ ⊤) (ei m a))).symm)
  · dsimp only
    rw [infra_713s_wuPack_apply, hG.arr_apply, infra_713s_wuPack_apply]
    refine congrArg (Sigma.mk N₁) ?_
    exact (congrArg kk.mapOcc (infra_713s_wu_step_mapOcc C hjk (le_top : k ≤ ⊤) o)).trans (KK o)
  · dsimp only
    rw [infra_713s_wuPack_apply, hG'.arr_apply, infra_713s_wuPack_apply]
    refine congrArg (Sigma.mk N₁) ?_
    exact (congrArg kk'.mapOcc (infra_713s_wu_step_mapOcc C' (e.withTopCongr.monotone hjk)
      (le_top : e.withTopCongr k ≤ ⊤) o)).trans (KK' o)

/-- **Trivial successor step, packed (any scheme).** Empty entry and onto steps: keep the
state ("Retain the old common object throughout", aec.tex 3058). -/
theorem infra_713s_wu_trivial_R (β k : WithTop L.δ) (hβ : β ⋖ k) (s : infra_713s_wuState W μ hμ)
    (hs : infra_713s_wuOK C C' e ei β s) (hT : infra_713s_wuTriv C C' e β) :
    ∃ R, infra_713s_wuSuccSpec C C' e ei β k s R ∧ R.1.1 = s.1 ∧ R.2 = id := by
  obtain ⟨hG, hG', hA, hmk⟩ := hs
  obtain ⟨ψ, hψ, hψ1, -⟩ := infra_713s_wu_step_inverse C hβ.le fun v => (hT.2 k hβ v).1
  obtain ⟨ψ', hψ', hψ1', -⟩ := infra_713s_wu_step_inverse C' (e.withTopCongr.monotone hβ.le)
    fun v => (hT.2 k hβ v).2
  refine ⟨((s.1, s.2.1 ∘ infra_713s_wuPack ψ, s.2.2 ∘ infra_713s_wuPack ψ'), id),
    ⟨⟨(infra_713s_wuIsArr.of_arrow ψ hψ).comp hG, (infra_713s_wuIsArr.of_arrow ψ' hψ').comp hG',
      fun o => ?_, fun m hm a => ?_⟩, infra_713s_wuIsArr.id _, fun h => ⟨fun o => ?_, fun o => ?_⟩⟩,
    rfl, rfl⟩
  · show s.2.1 (infra_713s_wuPack ψ ⟨_, _⟩) = s.2.2 (infra_713s_wuPack ψ' ⟨_, _⟩)
    rw [infra_713s_wuPack_apply, infra_713s_wuPack_apply, ← infra_713s_wu_into_mapOcc C hβ.le,
      ← infra_713s_wu_into_mapOcc C' (e.withTopCongr.monotone hβ.le), hψ1, hψ1']
    exact hA o
  · have hle : (m : WithTop L.δ) ≤ β := le_of_not_gt fun h => hβ.2 h hm
    rcases hle.lt_or_eq with hlt | heq
    · show s.2.1 (infra_713s_wuPack ψ ⟨_, _⟩) = s.2.2 (infra_713s_wuPack ψ' ⟨_, _⟩)
      rw [infra_713s_wuPack_apply, infra_713s_wuPack_apply, ← C.mark_step m hlt hβ.le,
        ← C'.mark_step (e m) (e.withTopCongr.strictMono hlt) (e.withTopCongr.monotone hβ.le),
        hψ1, hψ1']
      exact hmk m hlt a
    · exact ((hT.1 m heq.symm).false a).elim
  · show s.2.1 (infra_713s_wuPack ψ ⟨_, _⟩) = s.2.1 ⟨_, o⟩
    rw [infra_713s_wuPack_apply, hψ1]
  · show s.2.2 (infra_713s_wuPack ψ' ⟨_, _⟩) = s.2.2 ⟨_, o⟩
    rw [infra_713s_wuPack_apply, hψ1']

/-- **The base state (any scheme).** `M_0 = A` on both chains: the inverse inclusions. -/
theorem infra_713s_wu_base_R (k : WithTop L.δ) (hk : IsMin k) :
    ∃ s, infra_713s_wuOK C C' e ei k s := by
  have hk' : ∀ j, k ≤ j := fun j => (le_total k j).elim id (fun h => hk h)
  have hE : ∀ j, e.withTopCongr k ≤ j := fun j => by
    obtain ⟨i, rfl⟩ := e.withTopCongr.surjective j
    exact e.withTopCongr.monotone (hk' i)
  obtain ⟨r, hr, hr1, -⟩ := infra_713s_wu_into_inverse C k hk'
  obtain ⟨r', hr', hr1', -⟩ := infra_713s_wu_into_inverse C' _ hE
  refine ⟨(A, infra_713s_wuPack r, infra_713s_wuPack r'), infra_713s_wuIsArr.of_arrow r hr,
    infra_713s_wuIsArr.of_arrow r' hr', fun o => ?_, fun m hm => absurd hm (not_lt.2 (hk' _))⟩
  show infra_713s_wuPack r ⟨_, _⟩ = infra_713s_wuPack r' ⟨_, _⟩
  rw [infra_713s_wuPack_apply, infra_713s_wuPack_apply, hr1, hr1']

/-- **Validity at a limit (any scheme).** -/
theorem infra_713s_wu_limit_finish (k : WithTop L.δ) (hs : ∀ i, ¬ i ⋖ k) (hne : ∃ i, i < k)
    (cf : Set.Iio k → infra_713s_wuState W μ hμ)
    (hok : ∀ i : Set.Iio k, infra_713s_wuOK C C' e ei i.1 (cf i))
    (R : infra_713s_wuState W μ hμ)
    (l : Set.Iio k → infra_713s_wuU W μ hμ → infra_713s_wuU W μ hμ)
    (HG : infra_713s_wuIsArr (C.stage k) R.1 R.2.1)
    (HG' : infra_713s_wuIsArr (C'.stage (e.withTopCongr k)) R.1 R.2.2)
    (H1 : ∀ i o, R.2.1 ⟨C.stage k, (C.step (le_of_lt i.2)).mapOcc o⟩ =
      l i ((cf i).2.1 ⟨C.stage i.1, o⟩))
    (H2 : ∀ i o, R.2.2 ⟨C'.stage (e.withTopCongr k),
        (C'.step (e.withTopCongr.monotone (le_of_lt i.2))).mapOcc o⟩ =
      l i ((cf i).2.2 ⟨C'.stage (e.withTopCongr i.1), o⟩)) :
    infra_713s_wuOK C C' e ei k R := by
  obtain ⟨i0, hi0⟩ := hne
  refine ⟨HG, HG', fun o => ?_, fun m hmk a => ?_⟩
  · rw [← infra_713s_wu_into_mapOcc C (le_of_lt hi0),
      ← infra_713s_wu_into_mapOcc C' (e.withTopCongr.monotone (le_of_lt hi0))]
    exact (H1 ⟨i0, hi0⟩ _).trans ((congrArg (l ⟨i0, hi0⟩) ((hok ⟨i0, hi0⟩).2.2.1 o)).trans
      (H2 ⟨i0, hi0⟩ _).symm)
  · have : ∃ i, (m : WithTop L.δ) < i ∧ i < k := by
      by_contra hc
      push Not at hc
      exact hs m ⟨hmk, fun i h1 h2 => absurd (hc i h1) (not_le.2 h2)⟩
    obtain ⟨i, hmi, hik⟩ := this
    rw [← C.mark_step m hmi (le_of_lt hik),
      ← C'.mark_step (e m) (e.withTopCongr.strictMono hmi) (e.withTopCongr.monotone (le_of_lt hik))]
    exact (H1 ⟨i, hik⟩ _).trans ((congrArg (l ⟨i, hik⟩) ((hok ⟨i, hik⟩).2.2.2 m hmi a)).trans
      (H2 ⟨i, hik⟩ _).symm)

/-- **7.12(2) limit, cofinal union (any scheme).** At a limit with a cofinal set of at most `μ`
earlier indices, the coherent union of the common objects (`infra_713s_wu_limit`, aec.tex 3058
"At limits, coherent unions give the required arrows") is the next state. -/
theorem infra_713s_wu_cof_R (hW : IsWorkingPackage W) (k : WithTop L.δ)
    (cf : Set.Iio k → infra_713s_wuState W μ hμ)
    (mf : Set.Iio k → Set.Iio k → infra_713s_wuU W μ hμ → infra_713s_wuU W μ hμ)
    (H : infra_713s_wuLimHyp C C' e ei k cf mf)
    (HC : ∃ D : Set (Set.Iio k), #D ≤ μ ∧ ∀ i, ∃ d ∈ D, i ≤ d) :
    ∃ R, infra_713s_wuLimSpec C C' e ei k cf mf R := by
  obtain ⟨hs, hne, hok, hn, hnid, hntr, hnG, hnG'⟩ := H
  let n : ∀ i j : Set.Iio k, i ≤ j →
      SystemArrow K S (W.asSystem hμ (cf i).1) (W.asSystem hμ (cf j).1) :=
    fun i j h => (hn i j h).arr
  have hnapp : ∀ i j (h : i ≤ j) o, mf i j ⟨(cf i).1, o⟩ = ⟨(cf j).1, (n i j h).mapOcc o⟩ :=
    fun i j h o => (hn i j h).arr_apply o
  have hid : ∀ i, n i i le_rfl = SystemArrow.refl _ := fun i =>
    infra_713s_wu_arrow_eq fun o => infra_713s_wu_occ_inj ((hnapp i i le_rfl o).symm.trans (hnid i o))
  have hcomp : ∀ i j l (hij : i ≤ j) (hjl : j ≤ l),
      SystemArrow.comp (n i j hij) (n j l hjl) = n i l (hij.trans hjl) :=
    fun i j l hij hjl => infra_713s_wu_arrow_eq fun o => infra_713s_wu_occ_inj (by
      have := hntr i j l hij hjl o
      rw [hnapp i l (hij.trans hjl), hnapp i j hij, hnapp j l hjl] at this
      exact this.symm)
  let G : ∀ i : Set.Iio k, SystemArrow K S (W.asSystem hμ (C.stage i)) (W.asSystem hμ (cf i).1) :=
    fun i => (hok i).1.arr
  let G' : ∀ i : Set.Iio k,
      SystemArrow K S (W.asSystem hμ (C'.stage (e.withTopCongr i))) (W.asSystem hμ (cf i).1) :=
    fun i => (hok i).2.1.arr
  have hnGa : ∀ i j (h : i ≤ j), SystemArrow.comp (G i) (n i j h) =
      SystemArrow.comp (C.step (show i.1 ≤ j.1 from h)) (G j) :=
    fun i j h => infra_713s_wu_arrow_eq fun o => infra_713s_wu_occ_inj (by
      have := hnG i j h o
      rw [(hok i).1.arr_apply, hnapp i j h, (hok j).1.arr_apply] at this
      exact this)
  have hnGa' : ∀ i j (h : i ≤ j), SystemArrow.comp (G' i) (n i j h) =
      SystemArrow.comp (C'.step (e.withTopCongr.monotone (show i.1 ≤ j.1 from h))) (G' j) :=
    fun i j h => infra_713s_wu_arrow_eq fun o => infra_713s_wu_occ_inj (by
      have := hnG' i j h o
      rw [(hok i).2.1.arr_apply, hnapp i j h, (hok j).2.1.arr_apply] at this
      exact this)
  obtain ⟨U, l, Gk, Gk', hl, hGk, hGk', hlc, hGkc, hGkc'⟩ := infra_713s_wu_limit hW C C'
    e.withTopCongr k hs hne HC (fun i => (cf i).1) n (fun i j h => (hn i j h).arr_perm) hid hcomp
    G G' (fun i => (hok i).1.arr_perm) (fun i => (hok i).2.1.arr_perm) hnGa hnGa'
  have H1 : ∀ i o, infra_713s_wuPack Gk ⟨C.stage k, (C.step (le_of_lt i.2)).mapOcc o⟩ =
      infra_713s_wuPack (l i) ((cf i).2.1 ⟨C.stage i.1, o⟩) := fun i o => by
    rw [infra_713s_wuPack_apply, (hok i).1.arr_apply, infra_713s_wuPack_apply]
    exact congrArg (Sigma.mk U) (congrArg (fun F => SystemArrow.mapOcc F o) (hGkc i))
  have H2 : ∀ i o, infra_713s_wuPack Gk' ⟨C'.stage (e.withTopCongr k),
      (C'.step (e.withTopCongr.monotone (le_of_lt i.2))).mapOcc o⟩ =
      infra_713s_wuPack (l i) ((cf i).2.2 ⟨C'.stage (e.withTopCongr i.1), o⟩) := fun i o => by
    rw [infra_713s_wuPack_apply, (hok i).2.1.arr_apply, infra_713s_wuPack_apply]
    exact congrArg (Sigma.mk U) (congrArg (fun F => SystemArrow.mapOcc F o) (hGkc' i))
  refine ⟨((U, infra_713s_wuPack Gk, infra_713s_wuPack Gk'), fun i => infra_713s_wuPack (l i)),
    infra_713s_wu_limit_finish C C' e ei k hs hne cf hok _ _
      (infra_713s_wuIsArr.of_arrow Gk hGk) (infra_713s_wuIsArr.of_arrow Gk' hGk') H1 H2,
    fun i => infra_713s_wuIsArr.of_arrow (l i) (hl i), fun i j h o => ?_, H1, H2⟩
  show infra_713s_wuPack (l j) (mf i j ⟨(cf i).1, o⟩) = infra_713s_wuPack (l i) ⟨(cf i).1, o⟩
  rw [hnapp i j h, infra_713s_wuPack_apply, infra_713s_wuPack_apply]
  exact congrArg (Sigma.mk U) (congrArg (fun F => SystemArrow.mapOcc F o) (hlc i j h))

/-- One side of the stable limit: the function on `M_κ` is the one on `M_{φ b}` after the
inverse of the onto step `φ b → κ`. -/
theorem infra_713s_wu_stable_side {A₀ : W.Object μ hμ} {L₀ : TupleList W hμ A₀}
    [LinearOrder L₀.δ] (D : General.TiedListWitnessingChain L₀) (κ : WithTop L₀.δ)
    {ι : Type u} [LinearOrder ι] (φ : ι → WithTop L₀.δ) (hφm : Monotone φ) (hφ : ∀ i, φ i < κ)
    (b : ι) (Nb : W.Object μ hμ) (G : ι → infra_713s_wuU W μ hμ → infra_713s_wuU W μ hμ)
    (n : ι → ι → infra_713s_wuU W μ hμ → infra_713s_wuU W μ hμ)
    (hGb : infra_713s_wuIsArr (D.stage (φ b)) Nb (G b))
    (hnb : ∀ i, b ≤ i → ∀ w : infra_713s_wuU W μ hμ, w.1 = Nb → n b i w = w)
    (hsb : ∀ i (h : b ≤ i) v, Function.Surjective ((D.step (hφm h)).onVertex v))
    (hsk : ∀ v, Function.Surjective ((D.step (le_of_lt (hφ b))).onVertex v))
    (hnG : ∀ i j (h : i ≤ j) o, n i j (G i ⟨D.stage (φ i), o⟩) =
      G j ⟨D.stage (φ j), (D.step (hφm h)).mapOcc o⟩) :
    ∃ Gk, infra_713s_wuIsArr (D.stage κ) Nb Gk ∧
      ∀ i o, Gk ⟨D.stage κ, (D.step (le_of_lt (hφ i))).mapOcc o⟩ =
        (if i ≤ b then n i b else id) (G i ⟨D.stage (φ i), o⟩) := by
  obtain ⟨ψ, hψ, hψ1, -⟩ := infra_713s_wu_step_inverse D (le_of_lt (hφ b)) hsk
  refine ⟨G b ∘ infra_713s_wuPack ψ, (infra_713s_wuIsArr.of_arrow ψ hψ).comp hGb, fun i o => ?_⟩
  show G b (infra_713s_wuPack ψ ⟨_, _⟩) = _
  by_cases hib : i ≤ b
  · rw [ite_eq_left hib, hnG i b hib o, ← infra_713s_wu_step_mapOcc D (hφm hib) (le_of_lt (hφ b)),
      infra_713s_wuPack_apply, hψ1]
  · have hbi : b ≤ i := le_of_lt (lt_of_not_ge hib)
    rw [ite_eq_right hib]
    obtain ⟨v, y⟩ := o
    obtain ⟨x, rfl⟩ := hsb i hbi v y
    have hx : (⟨v, (D.step (hφm hbi)).onVertex v x⟩ : Occurrence K S (W.asSystem hμ (D.stage (φ i))))
        = (D.step (hφm hbi)).mapOcc ⟨v, x⟩ := rfl
    rw [hx, infra_713s_wu_step_mapOcc, infra_713s_wuPack_apply, hψ1, ← hnG b i hbi ⟨v, x⟩]
    refine (hnb i hbi _ ?_).symm
    rw [hGb.arr_apply]

/-- **7.12(2) limit, stable case (any scheme).** The system is constant from `b` on: keep
`N_b` ("Retain the old common object throughout", aec.tex 3058). -/
theorem infra_713s_wu_stable_R (k : WithTop L.δ) (cf : Set.Iio k → infra_713s_wuState W μ hμ)
    (mf : Set.Iio k → Set.Iio k → infra_713s_wuU W μ hμ → infra_713s_wuU W μ hμ)
    (H : infra_713s_wuLimHyp C C' e ei k cf mf) (b : Set.Iio k)
    (HS : infra_713s_wuStableAt C C' e k cf mf b) :
    ∃ R, infra_713s_wuLimSpec C C' e ei k cf mf R ∧ R.1.1 = (cf b).1 ∧
      (∀ i, b ≤ i → ∀ w : infra_713s_wuU W μ hμ, w.1 = (cf i).1 → R.2 i w = w) ∧
      (∀ i, i ≤ b → ∀ w, R.2 i w = mf i b w) := by
  classical
  obtain ⟨hs, hne, hok, hn, hnid, hntr, hnG, hnG'⟩ := H
  obtain ⟨hNb, hnb, hsb, hsb'⟩ := HS
  let E := e.withTopCongr
  have hs' : ∀ i, ¬ i ⋖ E k := fun i hi => by
    have h1 : E (E.symm i) ⋖ E k := by rw [E.apply_symm_apply]; exact hi
    exact hs _ ((apply_covBy_apply_iff E).1 h1)
  have hsk := infra_713s_wu_surj_limit C k hs b.1 b.2 (fun i h hi v => hsb ⟨i, hi⟩ h v)
  have hsk' := infra_713s_wu_surj_limit C' (E k) hs' (E b.1) (E.strictMono b.2)
    (fun i' h hi' v => by
      obtain ⟨i, rfl⟩ := E.surjective i'
      exact hsb' ⟨i, E.lt_iff_lt.1 hi'⟩ (E.le_iff_le.1 h) v)
  obtain ⟨Gk, HG, H1⟩ := infra_713s_wu_stable_side C k (fun i : Set.Iio k => i.1)
    (fun _ _ h => h) (fun i => i.2) b (cf b).1 (fun i => (cf i).2.1) mf (hok b).1 hnb hsb hsk
    hnG
  obtain ⟨Gk', HG', H2⟩ := infra_713s_wu_stable_side C' (E k) (fun i : Set.Iio k => E i.1)
    (fun _ _ h => E.monotone h) (fun i => E.strictMono i.2) b (cf b).1 (fun i => (cf i).2.2) mf
    (hok b).2.1 hnb hsb' hsk' hnG'
  have hnapp : ∀ i j (h : i ≤ j) o, mf i j ⟨(cf i).1, o⟩ = ⟨(cf j).1, (hn i j h).arr.mapOcc o⟩ :=
    fun i j h o => (hn i j h).arr_apply o
  -- transitions from `i ≥ b` are the identity on their source
  have hid : ∀ i j, b ≤ i → i ≤ j → ∀ w : infra_713s_wuU W μ hμ, w.1 = (cf i).1 → mf i j w = w := by
    intro i j hbi hij w hw
    obtain ⟨X, o⟩ := w
    dsimp only at hw
    rw [hNb i hbi] at hw
    subst hw
    have h1 := hntr b i j hbi hij o
    rw [hnb i hbi ⟨(cf b).1, o⟩ rfl, hnb j (hbi.trans hij) ⟨(cf b).1, o⟩ rfl] at h1
    exact h1.symm
  let Rl : Set.Iio k → infra_713s_wuU W μ hμ → infra_713s_wuU W μ hμ :=
    fun i => if i ≤ b then mf i b else id
  refine ⟨(((cf b).1, Gk, Gk'), Rl), ⟨infra_713s_wu_limit_finish C C' e ei k hs hne cf hok _ Rl
    HG HG' H1 H2, fun i => ?_, fun i j hij o => ?_, H1, H2⟩, rfl, fun i hbi w hw => ?_,
    fun i hib w => by simp only [Rl, ite_eq_left hib]⟩
  · by_cases hib : i ≤ b
    · simp only [Rl, ite_eq_left hib]
      exact hn i b hib
    · simp only [Rl, ite_eq_right hib]
      rw [hNb i (le_of_lt (lt_of_not_ge hib))]
      exact infra_713s_wuIsArr.id _
  · by_cases hjb : j ≤ b
    · simp only [Rl, ite_eq_left hjb, ite_eq_left (hij.trans hjb)]
      exact (hntr i j b hij hjb o).symm
    · simp only [Rl, ite_eq_right hjb]
      by_cases hib : i ≤ b
      · simp only [ite_eq_left hib, id]
        have hbj : b ≤ j := le_of_lt (lt_of_not_ge hjb)
        rw [hntr i b j hib hbj o, hnapp i b hib o]
        exact hnb j hbj _ rfl
      · simp only [ite_eq_right hib, id]
        exact hid i j (le_of_lt (lt_of_not_ge hib)) hij _ rfl
  · by_cases hib : i ≤ b
    · obtain rfl := le_antisymm hib hbi
      simp only [Rl, ite_eq_left hib]
      obtain ⟨X, o⟩ := w
      dsimp only at hw
      subst hw
      exact hnid i o
    · simp only [Rl, ite_eq_right hib, id]

/-- **Few nontrivial indices (any scheme).** -/
theorem infra_713s_wu_nontriv_card (hsz : #(Σ i, L.indexAt i) < μ) :
    #{β : WithTop L.δ // ¬ infra_713s_wuTriv C C' e β} ≤ μ := by
  classical
  have hμ0 := W.eligible_infinite μ hμ
  have := S.vertexFinite
  let S1 : Set (WithTop L.δ) := {β | ∃ j : L.δ, β = ↑j ∧ Nonempty (L.indexAt j)}
  let S2 : Set (WithTop L.δ) := ⋃ v, {β | ∃ k, ∃ h : β ⋖ k,
    ¬ Function.Surjective ((C.step h.le).onVertex v)}
  let S3 : Set (WithTop L.δ) := ⋃ v, {β | ∃ k, ∃ h : β ⋖ k,
    ¬ Function.Surjective ((C'.step (e.withTopCongr.monotone h.le)).onVertex v)}
  have hsub : {β : WithTop L.δ | ¬ infra_713s_wuTriv C C' e β} ⊆ S1 ∪ S2 ∪ S3 := by
    intro β hβ
    by_contra hc
    apply hβ
    refine ⟨fun j hj => ?_, fun k h v => ⟨fun x => ?_, fun x => ?_⟩⟩
    · by_contra hne
      exact hc (Or.inl (Or.inl ⟨j, hj, not_isEmpty_iff.1 hne⟩))
    · by_contra hx
      exact hc (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨v, k, h, fun hs => hx (hs x)⟩)))
    · by_contra hx
      exact hc (Or.inr (Set.mem_iUnion.2 ⟨v, k, h, fun hs => hx (hs x)⟩))
  have h1 : #S1 ≤ μ := by
    refine (Cardinal.mk_le_of_injective (f := fun b : S1 =>
      (⟨b.2.choose, Classical.choice b.2.choose_spec.2⟩ : Σ i, L.indexAt i)) ?_).trans hsz.le
    intro b1 b2 h
    have := congrArg Sigma.fst h
    exact Subtype.ext (b1.2.choose_spec.1.trans ((congrArg _ this).trans b2.2.choose_spec.1.symm))
  have hV : #S.Vertex ≤ μ := (Cardinal.lt_aleph0_of_finite S.Vertex).le.trans hμ0
  have hUn : ∀ f : S.Vertex → Set (WithTop L.δ), (∀ v, #(f v) ≤ μ) → #(⋃ v, f v) ≤ μ := by
    intro f hf
    calc #(⋃ v, f v) ≤ Cardinal.sum (fun v => #(f v)) := Cardinal.mk_iUnion_le_sum_mk
      _ ≤ Cardinal.sum (fun _ : S.Vertex => μ) := Cardinal.sum_le_sum _ _ hf
      _ = #S.Vertex * μ := Cardinal.sum_const' _ _
      _ ≤ μ * μ := mul_le_mul_left hV μ
      _ = μ := Cardinal.mul_eq_self hμ0
  have h2 : #S2 ≤ μ := hUn _ fun v => infra_713s_wu_nonsurj_card C v
  have h3 : #S3 ≤ μ := hUn _ fun v => by
    refine (Cardinal.mk_le_of_injective (f := fun b =>
      (⟨e.withTopCongr b.1, e.withTopCongr b.2.choose,
        (apply_covBy_apply_iff e.withTopCongr).2 b.2.choose_spec.choose,
        b.2.choose_spec.choose_spec⟩ : {β' : WithTop L'.δ // ∃ k, ∃ h : β' ⋖ k,
          ¬ Function.Surjective ((C'.step h.le).onVertex v)})) ?_).trans
      (infra_713s_wu_nonsurj_card C' v)
    intro b1 b2 h
    exact Subtype.ext (e.withTopCongr.injective (congrArg Subtype.val h))
  calc #{β : WithTop L.δ // ¬ infra_713s_wuTriv C C' e β}
      ≤ #(S1 ∪ S2 ∪ S3 : Set (WithTop L.δ)) := Cardinal.mk_le_mk_of_subset hsub
    _ ≤ #(S1 ∪ S2 : Set (WithTop L.δ)) + #S3 := Cardinal.mk_union_le _ _
    _ ≤ (#S1 + #S2) + #S3 := by gcongr; exact Cardinal.mk_union_le _ _
    _ ≤ μ := Cardinal.add_le_of_le hμ0 (Cardinal.add_le_of_le hμ0 h1 h2) h3

end Chain

end
end AEC
end

/-! ### From infra_713s_wf_sc_pair -/
section
/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: Lemma 7.11, successor: the finite product rules for the tuple (x, b_i)
- excerpt: aec.tex 3060 "At a successor i + 1, the finite tuple (x, b_i) has product with every finite selection of earlier marks, by the finite product rules."
- note: piece of `infra_713s_wf_sc_prod`; general-scheme counterpart of `infra_711_succ_pair` (level-joint Proposition 6.12 symmetry/associativity: `infra_612s_symm`, `infra_612s_assoc`). Proved (Dec 8): verbatim port; the freeness of `b_{i₀}` is the pre-chain hypothesis `C.FreeAt i0`; cross-level transitivity and `infra_711_product_joint_transfer` are replaced by same-level `infra_79s_galois_trans` (`infra_713s_trans_base`) and `infra_713s_wp_transfer` (every joint is at the level of `A`); the model-independent index equivalences `infra_711_consEquiv`, `infra_711_equiv_aux(2)` are reused unchanged. Not a repair.
-/


namespace AEC
noncomputable section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- The pair `(x, bᵢ)` as a tuple over `M_δ` hosted with `x` (counterpart of `infra_711_pairUp`). -/
def infra_713s_pairUp {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {A : W.Object μ hμ} {L : TupleList W hμ A} [LinearOrder L.δ]
    (C : General.TiedListPreChain L) (x : TupleOver K S W hμ (C.stage ⊤)) (i0 : L.δ) :
    TupleOver K S W hμ (C.stage ⊤) where
  ν := x.ν
  hν := x.hν
  host := x.host
  incl := x.incl
  incl_arrow := x.incl_arrow
  idx := (C.jointWith x 1 (fun _ => i0)).idx
  val := (C.jointWith x 1 (fun _ => i0)).val

/-- A tied product with a level-`μ` joint exists for a level first factor (any scheme; port of
`infra_711_product_exists_level`, via Theorem 6.10 `infra_610s_exist`). -/
theorem infra_713s_product_exists_level {W : WorkingScheme K S} {μ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    (Hex : ∀ (hμ' : μ ∈ W.eligible), μ ≤ μ → ∀ {A' : W.Object μ hμ} {B : W.Object μ hμ'}
        (f : SystemArrow K S (W.asSystem hμ A') (W.asSystem hμ' B))
        (hf : W.permitted (X := A') (Y := B) f) (p : TupleOver K S W hμ A'),
        p.ν = μ → #p.idx < μ →
        ∃ (qB : TupleOver K S W hμ' B) (eB : p.idx ≃ qB.idx), qB.ν = μ ∧
          (∀ {β : Type u} (Z : β → Occurrence K S (W.asSystem hμ A')), #β < μ →
            W.DiagramEq (X := p.host) (Y := qB.host) (typeJoint (p := p) Z)
              (alignJoint eB.symm (typeJoint (p := qB.restrict f hf) Z))) ∧
          General.IsTiedFreeMixed f p qB eB)
    (p q : TupleOver K S W hμ A) (hp : p.ν = μ) (hq : q.ν = μ) (hqμ : #q.idx < μ) :
    ∃ (jt : TupleOver K S W hμ A) (e : p.idx ⊕ q.idx ≃ jt.idx),
      jt.ν = μ ∧ General.IsProductTied p q jt e := by
  rcases p with ⟨ν, hν, H, incl, hi, idx, val⟩
  simp only at hp
  subst hp
  obtain ⟨y, ey, hyν, -, hyT⟩ := Hex hν le_rfl (B := H) incl hi q hq hqμ
  let p : TupleOver K S W hμ A := ⟨ν, hν, H, incl, hi, idx, val⟩
  refine ⟨p.join y, Equiv.sumCongr (Equiv.refl _) ey, hyν, p, Equiv.refl _,
    SameGaloisType.refl p, y, ey, hyT, ?_⟩
  have hh : (Equiv.sumCongr (Equiv.refl p.idx) ey).symm.trans
      (Equiv.sumCongr (Equiv.refl p.idx) ey) = Equiv.refl (p.idx ⊕ y.idx) :=
    Equiv.symm_trans_self _
  exact hh ▸ SameGaloisType.refl (p.join y)

/-- Normalize a Galois identification so that the first side carries the identity. -/
theorem infra_713s_normalize {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {A : W.Object μ hμ} {t1 t2 : TupleOver K S W hμ A} {ι : Type u}
    {e1 : t1.idx ≃ ι} {e2 : t2.idx ≃ ι} (h : SameGaloisType t1 t2 e1 e2) :
    SameGaloisType t2 t1 (Equiv.refl _) (e1.trans e2.symm) := by
  have h' := infra_612s_sameGalois_trans_equiv (infra_73s_sgt_symm h) e2.symm
  rw [Equiv.self_trans_symm] at h'
  exact h'

/-- Same-level transitivity in the shape of `infra_612_galois_trans_cross_level_of_base_end`. -/
theorem infra_713s_trans_base {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {A : W.Object μ hμ}
    (Htr : ∀ (X : W.Object μ hμ) (p r1 r2 : TupleOver K S W hμ X) {I : Type u}
        (e0 : p.idx ≃ I) (e1 : r1.idx ≃ I) (e2 : r2.idx ≃ I),
        r1.ν = μ → p.ν ≤ μ → r2.ν ≤ μ → #I < μ →
        SameGaloisType p r1 e0 e1 → SameGaloisType r1 r2 e1 e2 → SameGaloisType p r2 e0 e2)
    {t1 t2 t3 : TupleOver K S W hμ A} (e12 : t1.idx ≃ t2.idx) (e32 : t3.idx ≃ t2.idx)
    (hf : Finite t2.idx) (h2 : t2.ν = μ) (h1 : t1.ν ≤ μ) (h3 : t3.ν ≤ μ)
    (h12 : SameGaloisType t1 t2 e12 (Equiv.refl t2.idx))
    (h32 : SameGaloisType t2 t3 (Equiv.refl t2.idx) e32) :
    SameGaloisType t1 t3 (e12.trans e32.symm) (Equiv.refl t3.idx) := by
  have R := Htr A t1 t2 t3 e12 (Equiv.refl _) e32 h2 h1 h3
    ((Cardinal.lt_aleph0_of_finite _).trans_le (W.eligible_infinite _ hμ)) h12 h32
  have R' := infra_612s_sameGalois_trans_equiv R e32.symm
  rwa [Equiv.self_trans_symm] at R'

/-- **Lemma 7.11, successor: finite product rules (scheme).** -/
theorem infra_713s_wf_sc_pair (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ] (C : General.TiedListPreChain L),
        C.AllDominatedIncrement →
        ∀ (i0 : L.δ) (j : WithTop L.δ), (i0 : WithTop L.δ) ⋖ j → C.FreeAt i0 →
          ∀ x : TupleOver K S W hμ (C.stage ⊤), Finite x.idx → x.ν = μ → C.prodBelow x j →
            C.prodBelow (infra_713s_pairUp C x i0) (i0 : WithTop L.δ) := by
  classical
  obtain ⟨T1, h1, Hex0⟩ := infra_610s_exist W hW T5 hT5
  obtain ⟨T2, h2, Hsym⟩ := infra_612s_symm W hW T5 hT5
  obtain ⟨T3, h3, Has⟩ := infra_612s_assoc W hW T5 hT5
  obtain ⟨T4, h4, Htr⟩ := infra_79s_galois_trans W hW T5 hT5
  obtain ⟨T6, h6, Hwt⟩ := infra_713s_wp_transfer W hW T5 hT5
  refine ⟨T1 ∩ T2 ∩ T3 ∩ T4 ∩ T6, (((h1.inter h2).inter h3).inter h4).inter h6, ?_⟩
  rintro μ ⟨⟨⟨⟨m1, m2⟩, m3⟩, m4⟩, m6⟩ hμ A L _ _ _ C _ i0 j h hF x hfin hxν hprod n ix hinj hlt
  have HtrA := Htr μ μ m4 m4 hμ hμ le_rfl
  have HexA := Hex0 μ μ m1 m1 hμ
  have HsymA := Hsym μ m2 hμ
  have HasA := Has μ m3 hμ
  have hfinI : ∀ i, Finite (L.indexAt i) := L.finite_each
  rcases x with ⟨ν, hν, H, xi, hxi, idx, val⟩
  simp only at hxν
  subst hxν
  have hfinx : Finite idx := hfin
  set x : TupleOver K S W hμ (C.stage ⊤) := ⟨ν, hν, H, xi, hxi, idx, val⟩ with hxdef
  have hlt' : ∀ (α : Type u), Finite α → #α < ν := fun α _ =>
    (Cardinal.lt_aleph0_of_finite _).trans_le (W.eligible_infinite _ hμ)
  let ix1 : Fin 1 → L.δ := fun _ => i0
  let ixc : Fin (n + 1) → L.δ := Fin.cons i0 ix
  have hlt0 : ∀ s, ix s < i0 := fun s => WithTop.coe_lt_coe.mp (hlt s)
  have hinjc : Function.Injective ixc :=
    Fin.cons_injective_iff.mpr ⟨fun ⟨s, hs⟩ => (hlt0 s).ne hs, hinj⟩
  have hltj : ∀ s, ((ixc s : L.δ) : WithTop L.δ) < j := by
    intro s
    induction s using Fin.cases with
    | zero => exact h.lt
    | succ s => exact (hlt s).trans h.lt
  have hPQ := hprod 1 ix1 (fun a b _ => Subsingleton.elim a b) (fun _ => h.lt)
  have h₂ := hprod (n + 1) ixc hinjc hltj
  let s0 := C.step (le_top : (i0 : WithTop L.δ) ≤ ⊤)
  have hcnt : ∀ {m : ℕ} (ix' : Fin m → L.δ), #(Σ s : Fin m, L.indexAt (ix' s)) < ν :=
    fun ix' => hlt' _ inferInstance
  have hxc : #idx < ν := hlt' _ hfinx
  have hperm := W.structural_iso H H (SystemArrow.refl _) (W.isStructIso_refl H)
  have hcomm0 : ∀ v a, xi.onVertex v ((C.into ⊤).onVertex v a) =
      xi.onVertex v (s0.onVertex v ((C.into i0).onVertex v a)) := by
    intro v a
    rw [← C.into_step (le_top : (i0 : WithTop L.δ) ≤ ⊤) v]
    rfl
  -- `tp(b_{i₀}/M_{i₀})` free from `A`, pushed into `x`'s host
  let bT := asTuple s0 (C.step_arrow _) (C.mark i0 ⊤ (WithTop.coe_lt_top i0))
  have hfree : General.IsTiedFree (C.into (i0 : WithTop L.δ))
      (bT.restrict (C.into i0) (C.into_arrow _)) bT (Equiv.refl _) := hF
  have hIμ : #(L.indexAt i0) < ν := hlt' _ inferInstance
  have hpush := infra_75s_target_push (C.into (i0 : WithTop L.δ))
    (bT.restrict (C.into i0) (C.into_arrow _)) hIμ bT (Equiv.refl _) rfl xi hxi hfree
  let qB0 : TupleOver K S W hμ (C.stage (i0 : WithTop L.δ)) :=
    ⟨ν, hμ, H, SystemArrow.comp s0 xi, W.comp s0 xi (C.step_arrow _) hxi,
      L.indexAt i0, fun k => xi.mapOcc (C.mark i0 ⊤ (WithTop.coe_lt_top i0) k)⟩
  have hpush' : General.IsTiedFreeMixed (C.into (i0 : WithTop L.δ))
      (bT.restrict (C.into i0) (C.into_arrow _)) qB0 (Equiv.refl _) := hpush
  let B0 := C.selectionOver x 1 ix1
  let Bb := C.selectionOver x n ix
  let S2 := C.selectionOver x (n + 1) ixc
  let φ : B0.idx ≃ L.indexAt i0 :=
    { toFun := fun p => p.2
      invFun := fun k => ⟨0, k⟩
      left_inv := by
        rintro ⟨a, k⟩
        obtain rfl : a = 0 := Subsingleton.elim a 0
        rfl
      right_inv := fun _ => rfl }
  have hQ : General.IsTiedFreeMixed (C.into (i0 : WithTop L.δ)) B0 qB0
      (φ.trans (Equiv.refl _)) := by
    refine infra_79s_tiedFreeMixed_left_congr (C.into (i0 : WithTop L.δ))
      (q := bT.restrict (C.into i0) (C.into_arrow _)) (q' := B0) (qB := qB0) (Equiv.refl _) φ hpush' ?_
    intro ι Z hι
    have hα : #(B0.idx ⊕ ι) < ν := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      exact Cardinal.add_lt_of_lt (W.eligible_infinite _ hμ) (hcnt ix1) hι
    have d := W.diagram_preserved (C.stage ⊤) H xi hxi
      (fun t => typeJoint (p := bT.restrict (C.into i0) (C.into_arrow _)) Z (Sum.map φ id t))
      hα hα
    refine W.diagram_symm _ _ _ _ (infra_613s_diagramEq_of_eq d (fun t => rfl) ?_)
    rintro (k | z)
    · rfl
    · show (⟨(Z z).1, xi.onVertex (Z z).1 (s0.onVertex (Z z).1
          ((C.into i0).onVertex (Z z).1 (Z z).2))⟩ :
          Occurrence K S (W.asSystem hμ H)) =
        ⟨(Z z).1, xi.onVertex (Z z).1 ((C.into ⊤).onVertex (Z z).1 (Z z).2)⟩
      rw [hcomm0]
  -- `b̄` realized in `M_{i₀}`: `b̄ ⊗ b_{i₀}`
  let xb : TupleOver K S W hμ A :=
    ⟨ν, hμ, C.stage (i0 : WithTop L.δ), C.into i0, C.into_arrow _, Bb.idx,
      fun p => C.mark (ix p.1) i0 (hlt p.1) p.2⟩
  have hSxb : SameGaloisType Bb xb (Equiv.refl _) (Equiv.refl _) := by
    refine ⟨ν, hμ, H, SystemArrow.refl _, SystemArrow.comp s0 xi, hperm,
      W.comp s0 xi (C.step_arrow _) hxi, ?_, ?_⟩
    · intro v; ext a; exact hcomm0 v a
    · intro p
      show xi.mapOcc (C.mark (ix p.1) ⊤ _ p.2) =
        xi.mapOcc (s0.mapOcc (C.mark (ix p.1) i0 (hlt p.1) p.2))
      exact congrArg xi.mapOcc (C.mark_step (ix p.1) (hlt p.1) le_top p.2).symm
  let e₁ : Bb.idx ⊕ B0.idx ≃ (xb.join qB0).idx :=
    Equiv.sumCongr (Equiv.refl _) (φ.trans (Equiv.refl _))
  have hprodBB0 : General.IsProductTied Bb B0 (xb.join qB0) e₁ := by
    refine ⟨xb, Equiv.refl _, hSxb, qB0, φ.trans (Equiv.refl _), hQ, ?_⟩
    have hh : e₁.symm.trans e₁ = Equiv.refl _ := Equiv.symm_trans_self _
    exact hh ▸ SameGaloisType.refl (xb.join qB0)
  obtain ⟨J', e', hJ'ν, hJ'⟩ := infra_713s_product_exists_level HexA B0 Bb rfl rfl (hcnt ix)
  have Sy := HsymA A Bb B0 rfl rfl (hcnt ix) (hcnt ix1) (xb.join qB0) J' e₁ e' hprodBB0 hJ'
    (xb.join qB0) J' (Equiv.refl _) (Equiv.refl _) (SameGaloisType.refl _)
    (SameGaloisType.refl _) rfl hJ'ν
  rw [Equiv.refl_trans, Equiv.refl_trans] at Sy
  have Sy' := infra_612s_sameGalois_trans_equiv Sy e₁
  rw [Equiv.symm_trans_self] at Sy'
  -- the selection `S2` is `xb.join qB0` reindexed
  let consE : B0.idx ⊕ Bb.idx ≃ S2.idx := infra_711_consEquiv L.indexAt i0 ix
  let κ : S2.idx ≃ (xb.join qB0).idx :=
    consE.symm.trans ((Equiv.sumCongr φ (Equiv.refl _)).trans (Equiv.sumComm _ _))
  have D1 : SameGaloisType S2 (xb.join qB0) κ (Equiv.refl _) := by
    refine ⟨ν, hμ, H, SystemArrow.refl _, SystemArrow.refl _, hperm, hperm, ?_, ?_⟩
    · intro v; ext a; exact hcomm0 v a
    · rintro (p | a)
      · show xi.mapOcc (C.mark (ix p.1) ⊤ _ p.2) =
          xi.mapOcc (s0.mapOcc (C.mark (ix p.1) i0 (hlt p.1) p.2))
        exact congrArg xi.mapOcc (C.mark_step (ix p.1) (hlt p.1) le_top p.2).symm
      · rfl
  have hfS2 : Finite S2.idx := inferInstanceAs (Finite (Σ s : Fin (n + 1), L.indexAt (ixc s)))
  have hfB0 : Finite B0.idx := inferInstanceAs (Finite (Σ s : Fin 1, L.indexAt (ix1 s)))
  have hfBb : Finite Bb.idx := inferInstanceAs (Finite (Σ s : Fin n, L.indexAt (ix s)))
  have hfxq : Finite (xb.join qB0).idx := by
    have := hfBb; exact inferInstanceAs (Finite (Bb.idx ⊕ L.indexAt i0))
  have T := infra_713s_trans_base HtrA κ _ hfxq rfl le_rfl hJ'ν.le D1 Sy'
  have hQR : General.IsProductTied B0 Bb S2 consE :=
    Hwt _ m6 hμ (p := B0) (q := Bb) (J := J') (e := e') (p' := B0) (q' := Bb) (J' := S2) consE
      (Equiv.refl _) (Equiv.refl _) _
      (by
        have key : ∀ s, (κ.trans ((e'.symm.trans (Equiv.sumComm _ _)).trans e₁).symm) (consE s)
            = e' s := fun s =>
          (congrArg (fun t => ((e'.symm.trans (Equiv.sumComm _ _)).trans e₁).symm
            (((Equiv.sumCongr φ (Equiv.refl _)).trans (Equiv.sumComm _ _)) t))
            (Equiv.symm_apply_apply consE s)).trans (infra_711_equiv_aux e' φ s)
        rintro (s | s)
        · exact key (Sum.inl s)
        · exact key (Sum.inr s))
      (SameGaloisType.refl _) (SameGaloisType.refl _) T rfl rfl rfl rfl hJ'ν rfl hfB0 hfBb hfS2
      hJ'
  -- `(x, b_{i₀}) ⊗ b̄` by associativity
  let PQ := C.jointWith x 1 ix1
  let J2 := C.jointWith x (n + 1) ixc
  obtain ⟨J1, e1, hJ1ν, hJ1⟩ := infra_713s_product_exists_level HexA PQ Bb rfl rfl (hcnt ix)
  have As := HasA A (x.restrict (C.into ⊤) (C.into_arrow ⊤)) B0 rfl rfl hxc (hcnt ix1) Bb rfl
    (hcnt ix) PQ S2 J1 J2 (Equiv.refl _) consE e1 (Equiv.refl _) hPQ hJ1 hQR h₂ rfl rfl
    J1 J2 (Equiv.refl _) (Equiv.refl _) (SameGaloisType.refl _) (SameGaloisType.refl _) hJ1ν rfl
  rw [Equiv.refl_trans, Equiv.refl_trans] at As
  have As' := infra_713s_normalize As
  let Jg := C.jointWith (infra_713s_pairUp C x i0) n ix
  let m : Jg.idx ≃ J2.idx :=
    (Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _) consE)
  have D2 : SameGaloisType Jg J2 m (Equiv.refl _) := by
    refine ⟨ν, hμ, H, SystemArrow.refl _, SystemArrow.refl _, hperm, hperm, fun v => rfl, ?_⟩
    rintro (k | ⟨s, a⟩)
    · rfl
    · induction s using Fin.cases with
      | zero => rfl
      | succ s => rfl
  have hfJ2 : Finite J2.idx := inferInstanceAs (Finite (idx ⊕ Σ s : Fin (n + 1), L.indexAt (ixc s)))
  have T2 := infra_713s_trans_base HtrA m _ hfJ2 rfl le_rfl hJ1ν.le D2 As'
  have hfPQ : Finite PQ.idx := inferInstanceAs (Finite (idx ⊕ Σ s : Fin 1, L.indexAt (ix1 s)))
  have hfJg : Finite Jg.idx := inferInstanceAs
    (Finite ((idx ⊕ Σ s : Fin 1, L.indexAt (ix1 s)) ⊕ Σ s : Fin n, L.indexAt (ix s)))
  exact Hwt _ m6 hμ (p := PQ) (q := Bb) (J := J1) (e := e1) (p' := PQ) (q' := Bb) (J' := Jg)
    (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) _
    (by rintro ((s | s) | s) <;> exact infra_711_equiv_aux2 e1 consE _)
    (SameGaloisType.refl _) (SameGaloisType.refl _) T2 rfl rfl rfl rfl hJ1ν rfl hfPQ hfBb hfJg hJ1

end
end AEC
end

/-! ### From infra_713s_wp_list -/
section
/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: products in the list: each entry has the tied product with every finite selection of earlier entries
- excerpt: aec.tex 3053 "A list (b_i)_{i < δ} of finite tuples is product-independent over A if each finite sublist has the product of its marginal types over A." ; 3062 "its products with finite selections of previous marks are still the original ones"
- note: piece of `infra_713s_wf_products`; general-scheme counterpart of `infra_712_products_L` (Definition 7.10 regrouped as `bᵢ ⊗ (selection)`: level copies `infra_712_finiteProduct_toLevel`, Proposition 6.12 symmetry/permutation). Proved (Dec 8): verbatim port, with the general level copies `infra_713s_level_copy` / `infra_713s_finite_to_level`, Proposition 6.12 `infra_612s_exist` / `infra_612s_symm` / `infra_612s_perm`, the cross-level transitivity of the single-model proof replaced by same-level `infra_79s_galois_trans` (every middle and end is a level copy at the level of `A`), and the transfer `infra_713s_wp_transfer`. Not a repair.
-/


namespace AEC
noncomputable section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- The joint `bᵢ ⌢ (b_{ix 0}, …)` of a list entry and a selection, in the list's ambient (any
scheme; the single-model `TupleList.consJoint` is its `oneVertexShape` instance). -/
def General.consJoint {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {A : W.Object μ hμ} (L : TupleList W hμ A) (i : L.δ) (n : ℕ) (ix : Fin n → L.δ) :
    TupleOver K S W hμ A where
  ν := μ
  hν := hμ
  host := L.host
  incl := L.incl
  incl_arrow := L.incl_arrow
  idx := L.indexAt i ⊕ Σ s : Fin n, L.indexAt (ix s)
  val := fun
    | Sum.inl k => L.val i k
    | Sum.inr p => L.val (ix p.1) p.2


/-- Two Galois identifications through a level-`μ` middle compose (same-level transitivity
`infra_79s_galois_trans`; general form of `infra_712_gtrans`). -/
theorem infra_713s_gtrans {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {A : W.Object μ hμ}
    (Htr : ∀ (X : W.Object μ hμ) (p r1 r2 : TupleOver K S W hμ X) {I : Type u}
        (e0 : p.idx ≃ I) (e1 : r1.idx ≃ I) (e2 : r2.idx ≃ I),
        r1.ν = μ → p.ν ≤ μ → r2.ν ≤ μ → #I < μ →
        SameGaloisType p r1 e0 e1 → SameGaloisType r1 r2 e1 e2 → SameGaloisType p r2 e0 e2)
    {t1 t2 t3 : TupleOver K S W hμ A} {ι ι' : Type u}
    (a : t1.idx ≃ ι) (b : t2.idx ≃ ι) (c : t2.idx ≃ ι') (d : t3.idx ≃ ι')
    (h2 : t2.ν = μ) (h1 : t1.ν ≤ μ) (h3 : t3.ν ≤ μ) (hf : Finite t1.idx)
    (h12 : SameGaloisType t1 t2 a b) (h23 : SameGaloisType t2 t3 c d) :
    SameGaloisType t1 t3 ((a.trans b.symm).trans (c.trans d.symm)) (Equiv.refl _) := by
  have h12' := infra_612s_sameGalois_trans_equiv h12 b.symm
  rw [Equiv.self_trans_symm] at h12'
  have h23' := infra_612s_sameGalois_trans_equiv h23 c.symm
  rw [Equiv.self_trans_symm] at h23'
  have hfi : Finite t2.idx := Finite.of_equiv _ (a.trans b.symm)
  have R := Htr A t1 t2 t3 (a.trans b.symm) (Equiv.refl _) (d.trans c.symm) h2 h1 h3
    ((Cardinal.lt_aleph0_of_finite _).trans_le (W.eligible_infinite _ hμ)) h12' h23'
  have R' := infra_612s_sameGalois_trans_equiv R (c.trans d.symm)
  have hE : (d.trans c.symm).trans (c.trans d.symm) = Equiv.refl _ := by ext; simp
  rwa [hE] at R'

/-- **7.12(1) products in the list (scheme).** -/
theorem infra_713s_wp_list (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ],
        General.ProductIndependentTied L →
        ∀ (i : L.δ) (n : ℕ) (ix : Fin n → L.δ), Function.Injective ix → (∀ s, ix s < i) →
          General.IsProductTied (L.one i) (L.subConcat n ix) (General.consJoint L i n ix)
            (Equiv.refl _) := by
  have infra_713s_sg_congr_left {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
      {A : W.Object μ hμ} {t1 t2 : TupleOver K S W hμ A} {ι : Type u}
      {f f' : t1.idx ≃ ι} {g : t2.idx ≃ ι} (h : SameGaloisType t1 t2 f g)
      (hf : ∀ x, f x = f' x) : SameGaloisType t1 t2 f' g := Equiv.ext hf ▸ h
  classical
  obtain ⟨T1, h1, Hex⟩ := infra_612s_exist W hW T5 hT5
  obtain ⟨T2, h2, Hsym⟩ := infra_612s_symm W hW T5 hT5
  obtain ⟨T3, h3, Hperm⟩ := infra_612s_perm W hW T5 hT5
  obtain ⟨T4, h4, Htr⟩ := infra_79s_galois_trans W hW T5 hT5
  obtain ⟨T6, h6, Hwt⟩ := infra_713s_wp_transfer W hW T5 hT5
  refine ⟨T1 ∩ T2 ∩ T3 ∩ T4 ∩ T6, (((h1.inter h2).inter h3).inter h4).inter h6, ?_⟩
  rintro μ ⟨⟨⟨⟨m1, m2⟩, m3⟩, m4⟩, m6⟩ hμ A L _ _ _ hind i n ix hinj hlt
  have HtrA := Htr μ μ m4 m4 hμ hμ le_rfl
  have hfe := L.finite_each
  have hfin : ∀ (α : Type u), Finite α → #α < μ := fun α _ =>
    (Cardinal.lt_aleph0_of_finite _).trans_le (W.eligible_infinite _ hμ)
  have hcard : ∀ (α : Type u), Finite α → #α ≤ μ := fun α h => (hfin α h).le
  have hfS : ∀ m (jx : Fin m → L.δ), Finite (Σ s, (L.one (jx s)).idx) := fun m jx =>
    inferInstanceAs (Finite (Σ s, L.indexAt (jx s)))
  -- the last entry of an injective selection (port of `infra_712_products_L_snoc`)
  have snoc : ∀ (n : ℕ) (ixs : Fin (n + 1) → L.δ), Function.Injective ixs →
      General.IsProductTied (L.one (ixs (Fin.last n))) (L.subConcat n (fun s => ixs s.castSucc))
        (General.consJoint L (ixs (Fin.last n)) n (fun s => ixs s.castSucc)) (Equiv.refl _) := by
    intro n ixs hinj
    obtain ⟨joint, E, hF, hS⟩ := hind (n + 1) ixs hinj
    obtain ⟨left, El, hleft, e, hP, hc1, hc2⟩ := hF
    have hfJ : Finite joint.idx := Finite.of_equiv _ E
    have hfL : Finite left.idx := Finite.of_equiv _ El
    obtain ⟨joint', eJ, rJ, hJν, hrJ, hRJ⟩ := infra_713s_level_copy hW joint (hcard _ hfJ)
    obtain ⟨left', eL, rL, hLν, hrL, hRL⟩ := infra_713s_level_copy hW left (hcard _ hfL)
    have hfL' : Finite left'.idx := Finite.of_equiv _ eL.symm
    have hfJ' : Finite joint'.idx := Finite.of_equiv _ eJ.symm
    have hfb : Finite (L.one (ixs (Fin.last n))).idx := hfe _
    have hP1 := infra_713s_productTied_pull_left hrL hRL
      (infra_713s_productTied_pull_joint hrJ hRJ hP)
    obtain ⟨J2, e2, hP2⟩ := Hex μ m1 hμ A (L.one (ixs (Fin.last n))) left' rfl hLν
      (hfin _ hfb) (hfin _ hfL')
    have hfJ2 : Finite J2.idx := Finite.of_equiv _ e2
    obtain ⟨J2', eJ2, rJ2, hJ2ν, hrJ2, hRJ2⟩ := infra_713s_level_copy hW J2 (hcard _ hfJ2)
    have hfJ2' : Finite J2'.idx := Finite.of_equiv _ eJ2.symm
    have hP2' := infra_713s_productTied_pull_joint hrJ2 hRJ2 hP2
    have hsym := Hsym μ m2 hμ A left' (L.one (ixs (Fin.last n))) hLν rfl (hfin _ hfL')
      (hfin _ hfb) joint' J2' _ _ hP1 hP2' joint' J2' (Equiv.refl _) (Equiv.refl _)
      (SameGaloisType.refl _) (SameGaloisType.refl _) hJν hJ2ν
    rw [Equiv.refl_trans, Equiv.refl_trans] at hsym
    -- the joint side
    let c : (General.consJoint L (ixs (Fin.last n)) n (fun s => ixs s.castSucc)).idx ≃
        (L.subConcat (n + 1) ixs).idx :=
      (Equiv.sumComm _ _).trans ((Equiv.sumCongr El (Equiv.refl _)).trans (e.trans E.symm))
    have hcv : ∀ k, (L.subConcat (n + 1) ixs).val (c k) =
        (General.consJoint L (ixs (Fin.last n)) n (fun s => ixs s.castSucc)).val k := by
      rintro (a | ⟨s, a⟩)
      · have hc : c (Sum.inl a) = ⟨Fin.last n, a⟩ := by
          show E.symm (e (Sum.inr a)) = _
          exact E.symm_apply_eq.2 (hc2 a).symm
        rw [hc]; rfl
      · have hc : c (Sum.inr ⟨s, a⟩) = ⟨s.castSucc, a⟩ := by
          show E.symm (e (Sum.inl (El ⟨s, a⟩))) = _
          exact E.symm_apply_eq.2 (hc1 s a).symm
        rw [hc]; rfl
    have hJ0 : SameGaloisType (General.consJoint L (ixs (Fin.last n)) n (fun s => ixs s.castSucc))
        joint (c.trans E) (Equiv.refl _) := by
      obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩ := hS
      refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, fun i => ?_⟩
      rw [← hcv, show c ((c.trans E).symm i) = E.symm i from c.apply_symm_apply (E.symm i)]
      exact hval i
    have hJ1 := infra_73s_sgt_symm (infra_713s_sameGalois_pull hrJ hRJ (infra_73s_sgt_symm hJ0))
    have hJ := infra_713s_gtrans HtrA _ _ _ _ hJν le_rfl hJ2ν.le
      (inferInstanceAs
        (Finite (L.indexAt (ixs (Fin.last n)) ⊕ Σ s : Fin n, L.indexAt (ixs s.castSucc))))
      hJ1 hsym
    -- the selection side
    obtain ⟨joint0, E0, hF0, hS0⟩ := hind n (fun s => ixs s.castSucc)
      (hinj.comp (Fin.castSucc_injective _))
    have hfJ0 : Finite joint0.idx := Finite.of_equiv _ E0
    obtain ⟨joint0', eJ0, r0, hJ0ν, hr0, hR0⟩ := infra_713s_level_copy hW joint0 (hcard _ hfJ0)
    have hQ1 := infra_73s_sgt_symm (infra_713s_sameGalois_pull hr0 hR0 (infra_73s_sgt_symm hS0))
    have hlev0 := infra_713s_finite_to_level hW n (fun s => L.one (ixs s.castSucc))
      (fun s => hfe _) joint0 E0 hF0 joint0' eJ0 r0 hr0 hR0
    have hlevL := infra_713s_finite_to_level hW n (fun s => L.one (ixs s.castSucc))
      (fun s => hfe _) left El hleft left' eL rL hrL hRL
    have hperm := Hperm μ m3 hμ A left' left' hLν hLν (hfin _ hfL') (hfin _ hfL') n
      (fun s => L.one (ixs s.castSucc))
      (fun s => ⟨rfl, hfin _ (hfe (ixs s.castSucc))⟩) 1
      joint0' left' _ _ hlev0 hlevL joint0' left' (Equiv.refl _) (Equiv.refl _)
      (SameGaloisType.refl _) (SameGaloisType.refl _) hJ0ν hLν
    rw [Equiv.refl_trans, Equiv.refl_trans] at hperm
    have hQ := infra_713s_gtrans HtrA _ _ _ _ hJ0ν le_rfl hLν.le
      (hfS n (fun s => ixs s.castSucc)) hQ1 hperm
    have hQ' : SameGaloisType (L.subConcat n (fun s => ixs s.castSucc)) left' (El.trans eL.symm)
        (Equiv.refl _) := by
      refine infra_713s_sg_congr_left hQ (fun x => ?_)
      have h : E0.symm (eJ0 ((E0.trans (eJ0.trans (Equiv.refl _)).symm) x)) = x := by
        show E0.symm (eJ0 (eJ0.symm (E0 x))) = x
        rw [eJ0.apply_symm_apply]; exact E0.symm_apply_apply x
      exact congrArg (El.trans eL.symm) h
    have hJ' : SameGaloisType (General.consJoint L (ixs (Fin.last n)) n (fun s => ixs s.castSucc))
        J2' ((Equiv.sumCongr (Equiv.refl _) (El.trans eL.symm)).trans (e2.trans eJ2.symm))
        (Equiv.refl _) := by
      refine infra_713s_sg_congr_left hJ (fun k => ?_)
      rcases k with a | y
      · have hE : E (c (Sum.inl a)) = e (Sum.inr a) := E.apply_symm_apply _
        have h1 : ((eL.sumCongr (Equiv.refl (L.one (ixs (Fin.last n))).idx)).trans
            (e.trans eJ.symm)).symm (eJ.symm (e (Sum.inr a))) = Sum.inr a :=
          Equiv.symm_apply_apply _ (Sum.inr a)
        show (e2.trans eJ2.symm) ((Equiv.sumComm _ _).symm
          (((eL.sumCongr (Equiv.refl (L.one (ixs (Fin.last n))).idx)).trans
            (e.trans eJ.symm)).symm (eJ.symm (E (c (Sum.inl a)))))) =
              (e2.trans eJ2.symm) (Sum.inl a)
        rw [hE, h1]
        rfl
      · have hE : E (c (Sum.inr y)) = e (Sum.inl (El y)) := E.apply_symm_apply _
        have h1 : ((eL.sumCongr (Equiv.refl (L.one (ixs (Fin.last n))).idx)).trans
            (e.trans eJ.symm)).symm (eJ.symm (e (Sum.inl (El y)))) =
              Sum.inl (eL.symm (El y)) := by
          rw [Equiv.symm_apply_eq]
          show _ = eJ.symm (e (Sum.inl (eL (eL.symm (El y)))))
          rw [eL.apply_symm_apply]
        show (e2.trans eJ2.symm) ((Equiv.sumComm _ _).symm
          (((eL.sumCongr (Equiv.refl (L.one (ixs (Fin.last n))).idx)).trans
            (e.trans eJ.symm)).symm (eJ.symm (E (c (Sum.inr y)))))) = (e2.trans eJ2.symm) _
        rw [hE, h1]
        rfl
    exact Hwt μ m6 hμ (p := L.one (ixs (Fin.last n))) (q := left')
      (J := J2') (e := e2.trans eJ2.symm) (p' := L.one (ixs (Fin.last n)))
      (q' := L.subConcat n (fun s => ixs s.castSucc))
      (J' := General.consJoint L (ixs (Fin.last n)) n (fun s => ixs s.castSucc))
      (Equiv.refl _) (Equiv.refl _) (El.trans eL.symm)
      ((Equiv.sumCongr (Equiv.refl _) (El.trans eL.symm)).trans (e2.trans eJ2.symm))
      (fun s => rfl) (SameGaloisType.refl _) hQ' hJ' rfl rfl hLν rfl hJ2ν rfl hfb hfL'
      (inferInstanceAs
        (Finite (L.indexAt (ixs (Fin.last n)) ⊕ Σ s : Fin n, L.indexAt (ixs s.castSucc))))
      hP2'
  -- apply it to the injective selection `snoc ix i` (port of `infra_712_products_L`)
  let ixs : Fin (n + 1) → L.δ := Fin.snoc (α := fun _ => L.δ) ix i
  have hinj' : Function.Injective ixs := by
    intro a b hab
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast t =>
        simp only [ixs, Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact absurd hab.symm (hlt t).ne
    | cast s =>
      induction b using Fin.lastCases with
      | last =>
        simp only [ixs, Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact absurd hab (hlt s).ne
      | cast t =>
        simp only [ixs, Fin.snoc_castSucc] at hab
        rw [hinj hab]
  have key := snoc n ixs hinj'
  have e1 : ixs (Fin.last n) = i := Fin.snoc_last (α := fun _ => L.δ) _ _
  have e2 : (fun s : Fin n => ixs s.castSucc) = ix :=
    funext fun s => Fin.snoc_castSucc (α := fun _ => L.δ) _ _ _
  rw [e1, e2] at key
  exact key

end
end AEC
end
