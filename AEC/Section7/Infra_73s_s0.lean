module

public import AEC.Section7.Infra_72
public import AEC.Section7.BlockRestriction
public import AEC.Section6.ApproximationSequence
public import AEC.Section6.Infra_610s_b_b
public import AEC.Section7.Infra_79s_s0_b
public import AEC.Section6.infra_69s_exists_seq
public import AEC.Section7.Infra_79s_s0_a

@[expose] public section
/-! ### From infra_73s_br_fix -/
section
/-!
- result: Proposition 7.3 (isolation dichotomy), arbitrary working scheme
- step: bounded diagram homogeneity: an isomorphism A ≃ A_* fixing a bounded list of the block copy
- excerpt: aec.tex 2876 "Also, an isomorphism f: A_* ≃ A may be chosen to fix those bounded lists, by bounded
  diagram homogeneity."
- note: piece of `infra_73s_block_restrict`. The list `xs` of A_* and its image in A have the same diagram
  (Definition 5.2(3), arrows preserve bounded diagrams); homogeneity (`W.diagram_iso`) gives a structural
  isomorphism φ : A → A_* sending the image back to `xs` (the inverse direction of the paper's f). Not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Prop 7.3, homogeneity for the block copy (any scheme).** -/
theorem infra_73s_br_fix {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A Astar : W.Object μ hμ}
    (i : SystemArrow K S (W.asSystem hμ Astar) (W.asSystem hμ A))
    (hi : W.permitted (X := Astar) (Y := A) i)
    {α : Type u} (xs : α → Occurrence K S (W.asSystem hμ Astar)) (hα : #α < μ) :
    ∃ (φ : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ Astar))
      (hφ : W.permitted (X := A) (Y := Astar) φ),
      ∀ a, (⟨(xs a).1, φ.onVertex (xs a).1 (i.onVertex (xs a).1 (xs a).2)⟩ :
        Occurrence K S (W.asSystem hμ Astar)) = xs a := by
  have hD := W.diagram_symm _ _ _ _ (W.diagram_preserved Astar A i hi xs hα hα)
  obtain ⟨φ, hφ, hval⟩ := (W.diagram_iso A Astar _ xs hα).1 hD
  exact ⟨φ, W.structural_iso A Astar φ hφ, fun a => (hval a).symm⟩

end
end AEC
end

/-! ### From infra_73s_br_moved -/
section
/-!
- result: Proposition 7.3 (isolation dichotomy), arbitrary working scheme
- step: a block-moved test has the same answer
- excerpt: aec.tex 2872 "Move every position of the test lying in J into the initial χ^+ part of J,
  preserving the order and equality pattern of the test ... Leave the positions outside J unchanged. No
  position of either candidate separates the interior of J, so the move preserves the natural diagram with
  either candidate."
- note: piece of `infra_73s_br_core`; port of `infra_73_moved_answer` / `infra_73_moved_pattern`
  (BlockRestriction.lean): the order-pattern step is `General.NaturalPresentation.natDiag_pattern`
  (Definition 5.2(3) "they depend only on labels and the order and equality pattern of all positions used")
  in the placement order J', in place of `SameNaturalDiagram`. Not an interpretation, not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

set_option maxHeartbeats 1600000 in
/-- **Prop 7.3, block restriction: q answers a test and its block-moved copy alike (any scheme).** -/
theorem infra_73s_br_moved {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {R : Set Cardinal.{u}} (tail : Infra72TestingTail W R)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {Bk M : Type u} [LinearOrder Bk] [LinearOrder M] [Nonempty (Bk ×ₗ M)]
    [Fact (IsPadded (Bk ×ₗ M))] (hI : #(Bk ×ₗ M) = μ) {A : W.Object μ hμ}
    (ψ : SystemArrow K S (W.asSystem hμ (tail.N.pres hμ (Bk ×ₗ M) hI)) (W.asSystem hμ A))
    (q : GaloisTypeRep K S W hμ A)
    {J' : Type u} [LinearOrder J'] [Nonempty J'] [Fact (IsPadded J')] (hJ' : #J' = μ)
    (slot : Bk ×ₗ M ↪o J')
    (z : q.idx → EMTerm (General.SigLab tail.fs) (General.sigArity tail.fs) J')
    {χ : Cardinal.{u}}
    (hz : ∀ {β : Type u} (_ : #β ≤ χ)
      (p : β → Occurrence K S (W.asSystem hμ (tail.N.pres hμ (Bk ×ₗ M) hI))),
      W.DiagramEq (X := q.host) (Y := tail.N.pres hμ J' hJ')
        (Sum.elim q.val (fun b => General.occMap (SystemArrow.comp ψ q.incl) (p b)))
        (Sum.elim (fun a => tail.N.occ hμ J' hJ' (z a))
          (fun b => (tail.N.atLevel hμ).pushOcc slot hI hJ' (p b))))
    (b : Bk) (hclean : ∀ a k, ¬ Infra73MeetsBlock slot ((z a).pos k) b)
    (mv : Bk ×ₗ M → Bk ×ₗ M) (T : Set (Bk ×ₗ M)) (hmono : StrictMonoOn mv T)
    (hout : ∀ x ∈ T, (ofLex x).1 ≠ b → mv x = x)
    (hin : ∀ x ∈ T, (ofLex x).1 = b → (ofLex (mv x)).1 = b)
    {β : Type u} (hβ : #β ≤ χ) (hlen : #(q.idx ⊕ β) < μ)
    (s : β → EMTerm (General.SigLab tail.fs) (General.sigArity tail.fs) (Bk ×ₗ M))
    (hs : ∀ j k, (s j).pos k ∈ T) :
    W.DiagramEq (X := q.host) (Y := q.host)
      (typeJoint (p := q) (fun j => General.occMap ψ (tail.N.occ hμ (Bk ×ₗ M) hI (s j))))
      (typeJoint (p := q) (fun j => General.occMap ψ (tail.N.occ hμ (Bk ×ₗ M) hI
        (infra_73_moveTerm mv T hmono (s j) (hs j))))) := by
  classical
  let mT : β → EMTerm (General.SigLab tail.fs) (General.sigArity tail.fs) (Bk ×ₗ M) :=
    fun j => infra_73_moveTerm mv T hmono (s j) (hs j)
  let p1 : β → Occurrence K S (W.asSystem hμ (tail.N.pres hμ (Bk ×ₗ M) hI)) :=
    fun j => tail.N.occ hμ (Bk ×ₗ M) hI (s j)
  let p2 : β → Occurrence K S (W.asSystem hμ (tail.N.pres hμ (Bk ×ₗ M) hI)) :=
    fun j => tail.N.occ hμ (Bk ×ₗ M) hI (mT j)
  have h1 := hz hβ p1
  have h2 := hz hβ p2
  have hpush : ∀ t : EMTerm (General.SigLab tail.fs) (General.sigArity tail.fs) (Bk ×ₗ M),
      (tail.N.atLevel hμ).pushOcc slot hI hJ' (tail.N.occ hμ (Bk ×ₗ M) hI t) =
        tail.N.occ hμ J' hJ' (EMTerm.along slot t) := by
    intro t
    exact (tail.N.atLevel hμ).pushOcc_term slot hI hJ' t.label.1 (General.sigTerm t)
  -- the order pattern: no placement position meets block `b`
  have hzc : ∀ a (k : Fin (General.sigArity tail.fs (z a).label)) (p : Bk ×ₗ M), p ∈ T →
      ((z a).pos k < slot p ↔ (z a).pos k < slot (mv p)) ∧
        (slot p < (z a).pos k ↔ slot (mv p) < (z a).pos k) := by
    intro a k p hp
    by_cases hpb : (ofLex p).1 = b
    · have hq := hin p hp hpb
      have e1 : p = toLex (b, (ofLex p).2) := by rw [← hpb]; rfl
      have e2 : mv p = toLex (b, (ofLex (mv p)).2) := by rw [← hq]; rfl
      have h := infra_73_not_meets slot _ b (hclean a k) (ofLex p).2 (ofLex (mv p)).2
      rw [← e1, ← e2] at h
      exact h
    · rw [hout p hp hpb]
      exact ⟨Iff.rfl, Iff.rfl⟩
  let t1 : q.idx ⊕ β → EMTerm (General.SigLab tail.fs) (General.sigArity tail.fs) J' :=
    Sum.elim z (fun j => EMTerm.along slot (s j))
  let t2 : q.idx ⊕ β → EMTerm (General.SigLab tail.fs) (General.sigArity tail.fs) J' :=
    Sum.elim z (fun j => EMTerm.along slot (mT j))
  have hnat : tail.N.NatDiag t1 t2 := by
    refine tail.N.natDiag_pattern t1 t2 (fun c => by cases c <;> rfl) ?_
    intro c d k l hk hl hk' hl'
    cases c with
    | inl a =>
      cases d with
      | inl a' => exact Iff.rfl
      | inr j => exact (hzc a ⟨k, hk⟩ _ (hs j _)).1
    | inr j =>
      cases d with
      | inl a => exact (hzc a ⟨l, hl⟩ _ (hs j _)).2
      | inr j' =>
        change slot ((s j).pos ⟨k, hk⟩) < slot ((s j').pos ⟨l, hl⟩) ↔
          slot (mv ((s j).pos ⟨k, hk'⟩)) < slot (mv ((s j').pos ⟨l, hl'⟩))
        rw [slot.lt_iff_lt, slot.lt_iff_lt]
        exact (hmono.lt_iff_lt (hs j _) (hs j' _)).symm
  have hkey := hnat hμ hμ J' J' hJ' hJ' hlen hlen (OrderIso.refl J').toOrderEmbedding
    (OrderIso.refl J').toOrderEmbedding
  simp only [EMTerm.along_refl] at hkey
  have r1 : (fun c => tail.N.occ hμ J' hJ' (t1 c)) = Sum.elim (fun a => tail.N.occ hμ J' hJ' (z a))
      (fun b => (tail.N.atLevel hμ).pushOcc slot hI hJ' (p1 b)) := by
    funext c; cases c with
    | inl a => rfl
    | inr j => exact (hpush (s j)).symm
  have r2 : (fun c => tail.N.occ hμ J' hJ' (t2 c)) = Sum.elim (fun a => tail.N.occ hμ J' hJ' (z a))
      (fun b => (tail.N.atLevel hμ).pushOcc slot hI hJ' (p2 b)) := by
    funext c; cases c with
    | inl a => rfl
    | inr j => exact (hpush (mT j)).symm
  rw [r1, r2] at hkey
  have hc := W.diagram_trans _ _ _ _ _ _ h1
    (W.diagram_trans _ _ _ _ _ _ hkey (W.diagram_symm _ _ _ _ h2))
  convert hc using 1 <;> funext c <;> cases c <;> rfl

end
end AEC
end

/-! ### From infra_73s_br_place -/
section
/-!
- result: Proposition 7.3 (isolation dichotomy), arbitrary working scheme
- step: Lemma 6.4 placements of a type over the displayed presentation of A
- excerpt: aec.tex 2870 "By Lemma 6.4, give both types placements over the displayed presentation of A";
  aec.tex 2630 (Lemma 6.4) "Let P be any chosen parameter set in a well-ordered presentation ... one order
  enlargement realizes all these prescriptions simultaneously."
- note: piece of `infra_73s_br_core`; `General.general_64_wellOrdered` with host `q.host`, arrow
  `ψ ; q.incl` and prescription `q.val` for every query (coherent by reflexivity), the realizing tuple read
  through term representatives (`exists_termRep`, Definition 5.2(2) "Its elements are represented by labels
  applied to finite increasing lists"). Not an interpretation, not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Prop 7.3, block restriction: a Lemma 6.4 placement of q over F(I) ≅ A (any scheme).** -/
theorem infra_73s_br_place {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {R : Set Cardinal.{u}}
    (tail : Infra72TestingTail W R) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (hμT : μ ∈ tail.T)
    {I : Type u} [LinearOrder I] [Nonempty I] [Fact (IsPadded I)] [WellFoundedLT I]
    (hI : #I = μ) {A : W.Object μ hμ}
    (ψ : SystemArrow K S (W.asSystem hμ (tail.N.pres hμ I hI)) (W.asSystem hμ A))
    (hψ : W.permitted (X := tail.N.pres hμ I hI) (Y := A) ψ)
    (q : GaloisTypeRep K S W hμ A) (hqν : q.ν = μ)
    (σ χ : Cardinal.{u}) (hσ : ℵ₀ ≤ σ) (hσχ : σ < χ) (hχμ : χ < μ) (hpow : χ ^ σ = χ)
    (hb : ∀ v, #(tail.fs.Lab v) < χ) (hα : #q.idx ≤ σ) :
    ∃ (J' : Type u) (_ : LinearOrder J') (_ : Nonempty J') (_ : Fact (IsPadded J'))
      (hJ' : #J' = μ) (slot : I ↪o J')
      (z : q.idx → EMTerm (General.SigLab tail.fs) (General.sigArity tail.fs) J'),
      ∀ {β : Type u} (_ : #β ≤ χ)
        (p : β → Occurrence K S (W.asSystem hμ (tail.N.pres hμ I hI))),
        W.DiagramEq (X := q.host) (Y := tail.N.pres hμ J' hJ')
          (Sum.elim q.val (fun b => General.occMap (SystemArrow.comp ψ q.incl) (p b)))
          (Sum.elim (fun a => tail.N.occ hμ J' hJ' (z a))
            (fun b => (tail.N.atLevel hμ).pushOcc slot hI hJ' (p b))) := by
  classical
  obtain ⟨ν, hν, host, incl, hincl, idx, val⟩ := q
  dsimp only at hqν hα ⊢
  subst hqν
  have hsame : hν = hμ := proof_irrel _ _
  subst hsame
  have hμC : ν ∈ tail.C.tail := (tail.mem hμT).1
  have hμ0 : ℵ₀ < ν := (tail.mem hμT).2.1
  have hlabμ : ∀ v, #(tail.fs.Lab v) < ν := fun v => (hb v).trans hχμ
  have hcoh : ∀ {β β' : Type u} (hβ : #β ≤ χ) (hβ' : #β' ≤ χ)
      (p : β → Occurrence K S (W.asSystem hν ((tail.N.atLevel hν).pres I hI))) (ι : β' → β),
      W.DiagramEq (X := host) (Y := host)
        (fun i => Sum.elim val (fun b => General.occMap (SystemArrow.comp ψ incl) (p b))
          (Sum.map id ι i))
        (Sum.elim val (fun b => General.occMap (SystemArrow.comp ψ incl) (p (ι b)))) := by
    intro β β' hβ hβ' p ι
    have he : (fun i => Sum.elim val (fun b => General.occMap (SystemArrow.comp ψ incl) (p b))
        (Sum.map id ι i)) =
        Sum.elim val (fun b => General.occMap (SystemArrow.comp ψ incl) (p (ι b))) := by
      funext i; cases i <;> rfl
    rw [he]
    exact W.diagram_refl _ _
  obtain ⟨J', _, _, _, hJ', slot, z, hz⟩ := General.general_64_wellOrdered hW.core tail.C hμC hμ0
    hlabμ tail.N hI σ χ hσ hσχ hχμ hpow hb (α := idx) hα
    (fun {β} _ _ => host) (fun {β} _ _ => SystemArrow.comp ψ incl)
    (fun {β} _ _ => W.comp ψ incl hψ hincl) (fun {β} _ _ => val) hcoh
  choose rep hrep using tail.N.exists_termRep hν J' hJ'
  refine ⟨J', inferInstance, inferInstance, inferInstance, hJ', slot, fun a => rep (z a), ?_⟩
  intro β hβ p
  have h := hz hβ p
  have he : (fun a => tail.N.occ hν J' hJ' (rep (z a))) = z := funext fun a => hrep (z a)
  rw [he]
  exact h

end
end AEC
end

/-! ### From infra_73s_br_seq -/
section
/-!
- result: Proposition 7.3 (isolation dichotomy), arbitrary working scheme
- step: an approximation list of bounded length
- excerpt: aec.tex 2866 "Choose an infinite χ large enough ... for the approximation lists for q and its
  marginal p ... These choices are uniform in σ. Increasing χ if necessary, all the supports in the chosen
  approximation lists have cardinality at most χ."; aec.tex 2868 "Let J_0 consist of the supports of the
  approximation lists ... Its size has a bound depending only on σ."
- note: piece of `infra_73s_br_core`. Definition 6.8 bounds the exceptional indices of every query
  (`few_exceptions`), so any subfamily of an approximation list with the same τ is again one; keeping
  (τ + ℵ₀)⁺ of its rows makes the list size a function of τ, as "a bound depending only on σ" requires.
  Not an interpretation, not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Prop 7.3, block restriction: a sublist of length (τ + ℵ₀)⁺ is an approximation list (any scheme).** -/
theorem infra_73s_br_seq {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {base : W.Object μ hμ}
    {p : GaloisTypeRep K S W hμ base} (seq : ApproximationSequence p)
    (hlong : seq.τ + ℵ₀ < #seq.κIndex) :
    ∃ seq' : ApproximationSequence p, seq'.τ = seq.τ ∧
      #seq'.κIndex = Order.succ (seq.τ + ℵ₀) ∧
      ∀ k, ∃ k', seq'.family k = seq.family k' := by
  classical
  obtain ⟨X, hX⟩ := Cardinal.le_mk_iff_exists_set.mp (Order.succ_le_of_lt hlong)
  refine ⟨{
    τ := seq.τ
    κIndex := X
    family := fun i => seq.family i.1
    concat_bounded := by
      refine lt_of_le_of_lt ?_ seq.concat_bounded
      refine mk_le_of_injective (f := fun x : X × p.idx => (x.1.1, x.2)) ?_
      rintro ⟨⟨a, ha⟩, b⟩ ⟨⟨a', ha'⟩, b'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    few_exceptions := by
      intro ι Z hι
      refine le_trans ?_ (seq.few_exceptions Z hι)
      refine mk_le_of_injective (f := fun i => ⟨i.1.1, i.2⟩) ?_
      rintro ⟨⟨a, ha⟩, h⟩ ⟨⟨a', ha'⟩, h'⟩ hh
      simp only [Subtype.mk.injEq] at hh
      subst hh
      rfl }, rfl, hX, fun k => ⟨k.1, rfl⟩⟩

end
end AEC
end

/-! ### From infra_73s_exclusive -/
section
/-!
- result: Proposition 7.3 (isolation dichotomy), arbitrary working scheme
- step: exclusivity: a relatively isolated type is not in the second alternative
- excerpt: aec.tex 2852 "Proposition 7.3. There is a bound function h, depending only on the fixed
  working scheme, with the following property. Put σ = |u, c| + ℵ_0. At sufficiently closed
  eligible levels, precisely one of the following alternatives holds for q = tp(u, c/A): 1. q is
  isolated relative to u by a fragment of size at most h(σ); 2. there are an extension A ≤ B at
  the same level and an extension q_B of q such that q_B ≠ q_{B^fr}, q_B ↾ u = tp(u/A)_{B^fr}."
- proof: aec.tex 2880 "Lemma 7.2 excludes the second alternative when q is isolated, even if an
  initially given isolating fragment was larger." The same-level `infra_72_tied_of_isolated_scheme`.
- note: piece of `general_proposition_7_3`. "q_B ≠ q_{B^fr}" and "q_B ↾ u = tp(u/A)_{B^fr}" are read
  with tied freeness (aec.tex 2802 "We write p_{B^fr} for the free lift p^B of Theorem 6.10";
  interpretation already recorded for Section 7). Not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Prop 7.3, exclusivity (any scheme).** An isolating fragment of any bounded size excludes the
second alternative. -/
theorem infra_73s_exclusive {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) {A : W.Object μ hμ} (q : GaloisTypeRep K S W hμ A)
        {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx),
        q.ν = μ → #q.idx < μ →
        (∃ (ι : Type u) (Z : ι → Occurrence K S (W.asSystem hμ A)), IsIsolatingFragment q e Z) →
        ¬ (∃ (B : W.Object μ hμ) (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
          (hf : W.permitted (X := A) (Y := B) f) (qB : GaloisTypeRep K S W hμ B)
          (eB : q.idx ≃ qB.idx),
          qB.ν = μ ∧ SameGaloisType q (qB.restrict f hf) eB (Equiv.refl qB.idx) ∧
          General.IsTiedFreeMixed f (q.marginal e) (qB.marginal (eB.symm.trans e))
            (Equiv.refl uIdx) ∧
          ¬ General.IsTiedFreeMixed f q qB eB) := by
  obtain ⟨T, hT, h72⟩ := infra_72_tied_of_isolated_scheme W hW T5 hT5
  refine ⟨T, hT, ?_⟩
  rintro μ hμT hμ A q uIdx cIdx e hq hidx ⟨ι, Z, hZ⟩ ⟨B, f, hf, qB, eB, hB, hExt, hMarg, hnot⟩
  exact hnot (h72 A B f hf q qB eB e rfl hμT hidx hq hB (IsRelativelyIsolated.of_fragment hZ)
    hExt hMarg)

end
end AEC
end

/-! ### From infra_73s_restrict_fixed -/
section
/-!
- result: Proposition 7.3 (isolation dichotomy), arbitrary working scheme
- step: an arrow A → A fixing a long approximation list of q pointwise does not change q
- excerpt: aec.tex 2876 "The approximation lists for q^0 and p lie in A_*. Their majority evaluations show
  that q^0 and p over A are free from A_*. Also, an isomorphism f: A_* ≃ A may be chosen to fix those
  bounded lists, by bounded diagram homogeneity. The transport assertion for free types then gives
  f q^0 ↾ A_* = q."
- note: piece of `infra_73s_alt2_of_block`; port of `infra_73_restrict_fixed` (AltTwoTied.lean): the
  differing test (`infra_72_differing_test`, testing theorem at arity σ) against the majority of the fixed
  list. The block copy A_* ≤ A followed by f: A_* ≃ A is one arrow g: A → A. "Choose an infinite χ large
  enough for the testing theorem at arity σ" (2866) is the bound `c`. Not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Prop 7.3, a fixing arrow keeps the type (any scheme).** -/
theorem infra_73s_restrict_fixed {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ c : Cardinal.{u} → Cardinal.{u}, ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) {A : W.Object μ hμ} (q : GaloisTypeRep K S W hμ A),
        q.ν = μ → #q.idx < μ →
        ∀ (seq : ApproximationSequence q), c (#q.idx + ℵ₀) ≤ seq.τ → seq.τ < μ →
          seq.τ + ℵ₀ < #(seq.κIndex) →
        ∀ (g : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ A))
          (hg : W.permitted (X := A) (Y := A) g),
          (∀ i j, (⟨(seq.family i j).1, g.onVertex _ (seq.family i j).2⟩ :
            Occurrence K S (W.asSystem hμ A)) = seq.family i j) →
          SameGaloisType q (q.restrict g hg) (Equiv.refl q.idx) (Equiv.refl q.idx) := by
  classical
  obtain ⟨tail⟩ := infra_72_testing_tail W hW T5 hT5
  refine ⟨tail.g, tail.T, tail.subclass, ?_⟩
  intro μ hμT hμ A q hq hidx seq hc hτμ hlong g hg hfix
  by_contra hneq
  obtain ⟨β, Y, hβ, hnot⟩ := infra_72_differing_test hW tail hμT q (q.restrict g hg)
    (Equiv.refl _) (Equiv.refl _) hq hq hidx hneq
  apply hnot
  have hmu := W.eligible_infinite μ hμ
  have hmax : max #q.idx ℵ₀ = #q.idx + ℵ₀ := (Cardinal.add_eq_max' le_rfl).symm
  have hβτ : #β ≤ seq.τ := hβ.trans (hmax ▸ hc)
  have hβμ : #β < μ := hβτ.trans_lt hτμ
  have hκ : #β + ℵ₀ < #seq.κIndex := (add_le_add hβτ le_rfl).trans_lt hlong
  -- the fixing arrow preserves the joint of every member of the list with `Y`
  have hpres : ∀ i, W.DiagramEq (X := A) (Y := A) (seqJoint (seq.family i) Y)
      (seqJoint (seq.family i) (General.pushParams g Y)) := by
    intro i
    have hcard : #(q.idx ⊕ β) < μ := by
      rw [mk_sum, lift_id, lift_id]; exact add_lt_of_lt hmu hidx hβμ
    have h := W.diagram_preserved A A g hg (seqJoint (seq.family i) Y) hcard hcard
    have e : (fun t => (⟨(seqJoint (seq.family i) Y t).1,
        g.onVertex _ (seqJoint (seq.family i) Y t).2⟩ : Occurrence K S (W.asSystem hμ A))) =
        seqJoint (seq.family i) (General.pushParams g Y) := by
      funext t
      rcases t with j | k
      · exact hfix i j
      · rfl
    rw [e] at h
    exact h
  -- so the type on the moved query is the majority value on `Y`
  have hmaj : IsMajorityValue seq Y q.hν q.host
      (typeJoint (p := q) (General.pushParams g Y)) := by
    have hfew := infra_72_majority_eq_type seq (General.pushParams g Y) hβτ
    refine le_trans (Cardinal.mk_le_of_injective (f := fun i => ⟨i.1, fun hgood =>
      i.2 (W.diagram_trans _ _ _ _ _ _ (hpres i.1) hgood)⟩) ?_) hfew
    intro a b hab
    simp only [Subtype.mk.injEq] at hab
    exact Subtype.ext hab
  have hU := infra_72_majority_unique seq Y _ _ hmaj (infra_72_majority_eq_type seq Y hβτ) hκ
  have e1 : alignJoint (Equiv.refl _) (typeJoint (p := q) Y) = typeJoint (p := q) Y :=
    funext (by rintro (j | k) <;> rfl)
  have e2 : alignJoint (Equiv.refl (q.restrict g hg).idx) (typeJoint (p := q.restrict g hg) Y) =
      typeJoint (p := q) (General.pushParams g Y) :=
    funext (by rintro (j | k) <;> rfl)
  rw [e1]
  have h' : W.DiagramEq (X := q.host) (Y := q.host) (typeJoint (p := q) Y)
      (typeJoint (p := q) (General.pushParams g Y)) := W.diagram_symm _ _ _ _ hU
  rw [← e2] at h'
  exact h'

end
end AEC
end

/-! ### From infra_73s_tied_of_fixed -/
section
/-!
- result: Proposition 7.3 (isolation dichotomy), arbitrary working scheme
- step: an arrow A → A fixing a long approximation list of p pointwise makes p tied free along it
- excerpt: aec.tex 2876 "The approximation lists for q^0 and p lie in A_*. Their majority evaluations show
  that q^0 and p over A are free from A_*."
- note: piece of `infra_73s_alt2_of_block`; port of `infra_73_tied_of_fixed` (AltTwoTied.lean): the free
  lift of Theorem 6.10 (`infra_610s_exist`) is identified with p by the differing test, using a common move
  (`infra_613s_common_move`) and the majority of the fixed list. "free" is tied freeness
  (`General.IsTiedFreeMixed`, aec.tex 2802 "We write p_{B^fr} for the free lift p^B of Theorem 6.10";
  interpretation already recorded for Section 7). Not a repair.
  REPAIR OF STUB DECOMPOSITION (Dec 8): the bound `c` is also exported as monotone (it is the monotone
  testing bound of Proposition 6.3, aec.tex 2606 "there is a monotone cardinal function g(σ)"), so that
  `infra_73s_alt2_of_block` can apply this step to the marginal p, whose arity is at most that of q.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Prop 7.3, a fixing arrow makes the type tied free (any scheme).** -/
theorem infra_73s_tied_of_fixed {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ c : Cardinal.{u} → Cardinal.{u}, Monotone c ∧ ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) {A : W.Object μ hμ} (q : GaloisTypeRep K S W hμ A),
        q.ν = μ → #q.idx < μ →
        ∀ (seq : ApproximationSequence q), c (#q.idx + ℵ₀) ≤ seq.τ → seq.τ < μ →
          seq.τ + ℵ₀ < #(seq.κIndex) →
        ∀ (g : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ A))
          (hg : W.permitted (X := A) (Y := A) g),
          (∀ i j, (⟨(seq.family i j).1, g.onVertex _ (seq.family i j).2⟩ :
            Occurrence K S (W.asSystem hμ A)) = seq.family i j) →
          General.IsTiedFreeMixed g q q (Equiv.refl q.idx) := by
  classical
  obtain ⟨tail⟩ := infra_72_testing_tail W hW T5 hT5
  obtain ⟨T6, h6, H6⟩ := infra_610s_exist W hW T5 hT5
  obtain ⟨μ0, -, hμ0⟩ := W.eligible_unbounded 0
  refine ⟨tail.g, (tail.bound hμ0).1, tail.T ∩ T6, tail.subclass.inter h6, ?_⟩
  rintro μ ⟨mt, m6⟩ hμ A q hq hidx seq hc hτμ hlong g hg hfix
  -- the free lift of Theorem 6.10 along `g`
  obtain ⟨qT, eT, hTν, -, hTt⟩ := H6 μ μ m6 m6 hμ hμ le_rfl g hg q hq hidx
  -- it is `q` itself: a separating query of testing size is moved onto itself by the fixed list
  have hS : SameGaloisType qT q eT.symm (Equiv.refl q.idx) := by
    by_contra hneq
    obtain ⟨β, Y, hβ, hnot⟩ := infra_72_differing_test hW tail mt qT q eT.symm
      (Equiv.refl _) hTν hq hidx hneq
    apply hnot
    have hmax : max #q.idx ℵ₀ = #q.idx + ℵ₀ := (Cardinal.add_eq_max' le_rfl).symm
    have hβτ : #β ≤ seq.τ := hβ.trans (hmax ▸ hc)
    have hβμ : #β < μ := hβτ.trans_lt hτμ
    have hmove : General.infra_78_isMoveMixed g seq Y Y := by
      intro i
      have e : (fun j => (⟨(seq.family i j).1, g.onVertex (seq.family i j).1
          (seq.family i j).2⟩ : Occurrence K S (W.asSystem hμ A))) = seq.family i :=
        funext (hfix i)
      rw [e]
      exact W.diagram_refl _ _
    have d := hTt seq Y Y hlong hβτ hβμ hmove
    have eL : alignJoint eT.symm (typeJoint (p := qT) Y) =
        infra_612_anchored eT qT.incl qT.val Y :=
      funext (by rintro (i | j) <;> rfl)
    have eR : alignJoint (Equiv.refl q.idx) (typeJoint (p := q) Y) = typeJoint (p := q) Y :=
      funext (by rintro (i | j) <;> rfl)
    rw [eL, eR]
    exact W.diagram_symm _ _ _ _ d
  have H := infra_79s_tiedFreeMixed_right_congr g eT eT.symm hTt hS hidx
    (le_of_eq hTν.symm) (le_of_eq hq.symm)
  rwa [Equiv.self_trans_symm] at H

end
end AEC
end

/-! ### From infra_73s_br_core -/
section
/-!
- result: Proposition 7.3 (isolation dichotomy), arbitrary working scheme
- step: the block copy: a bounded fragment Z_0 such that every competitor has the restriction of q to a
  block copy i : A_* → A whose image contains the approximation list
- excerpt: aec.tex 2866-2876 "Choose an infinite χ large enough for the testing theorem at arity σ, for the
  approximation lists for q and its marginal p, and for the finitely many joint comparisons made below.
  These choices are uniform in σ. ... Present A = F (I) on a well-order of the level cardinality µ. We may
  choose I to have more than σ disjoint consecutive blocks, each of order type and cardinality µ ... Let
  J_0 consist of the supports of the approximation lists, together with an initial segment of order type
  χ^+ in every candidate block. Its size has a bound depending only on σ. Let Z_0 be the set of all term
  values on J_0. ... Choose q^1 ≠ q^0 = q with the same marginal p and the same diagram on Z_0. By Lemma
  6.4, give both types placements over the displayed presentation of A, and amalgamate their support
  orders over I. ... We can therefore choose a candidate block J whose interior contains neither a hit nor
  a cut of either placement. Set A_* = F (J_0 ∪ J) ≤ A. ... The restrictions of q^0 and q^1 to A_* are
  equal. ... The testing theorem proves equality over A_*. ... an isomorphism f: A_* ≃ A may be chosen to
  fix those bounded lists, by bounded diagram homogeneity."
- note: piece of `infra_73s_block_restrict`; port of `infra_73_block_restriction` (BlockRestriction.lean)
  to the General presentation API (`TermPresentationData` / `General.NaturalPresentation`: `pres`,
  `natural`, `arrow`; Lemma 6.4 `General.general_64_wellOrdered`; homogeneity `W.diagram_iso`; testing
  `infra_72_differing_test`). The order combinatorics (`Infra73MeetsBlock`, `infra_73_clean_block`,
  `infra_73_mv`, `infra_73_reservoir`) are order-generic and are reused. The input bound `c` is "χ large
  enough for the testing theorem ... and for the finitely many joint comparisons made below" (2866): the
  approximation list is at least `c(σ)` long. Here A_* is returned with its inclusion
  `i` and a preimage `xs` of the list; the isomorphism f is `infra_73s_br_fix`. Assembled (Dec 8) over
  `infra_73s_br_seq` (a list of length (τ+ℵ₀)⁺), `infra_73s_br_place` (Lemma 6.4 placements),
  `infra_73s_br_moved` (the moved test), with `infra_73_clean_block` and `infra_72_differing_test` inline.
  The bounds are functions of σ = |q| + ℵ₀ only: τ(σ) = max(c(σ), σ, ℵ₀), χ(σ) = 2^max(g(σ), σ, b) (so
  χ^σ = χ, σ < χ, labels < χ, and the testing bound g(σ) ≤ χ: "χ large enough for the testing theorem at
  arity σ"), h(σ) = max(|labels|, ℵ₀, (τ+ℵ₀)⁺, χ⁺) ("Choose h(σ) to bound the size of Z_0 for these uniform
  choices"), and the level class is the testing tail, the approximation-list class and the levels closed
  under these functions. Interpretation (uniformity in σ read as: for each bound `c` one `h` and
  one eligible subclass serve every σ below the level), not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal



set_option maxHeartbeats 4000000 in
/-- **Prop 7.3, block restriction: the block copy A_* (any scheme).** -/
theorem infra_73s_br_core {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (c : Cardinal.{u} → Cardinal.{u}) :
    ∃ h : Cardinal.{u} → Cardinal.{u}, ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) {A : W.Object μ hμ} (q : GaloisTypeRep K S W hμ A)
        {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx),
        q.ν = μ → #q.idx < μ →
        ∃ seq : ApproximationSequence q, c (#q.idx + ℵ₀) ≤ seq.τ ∧ seq.τ < μ ∧
          seq.τ + ℵ₀ < #(seq.κIndex) ∧
        ∃ (ι : Type u) (Z : ι → Occurrence K S (W.asSystem hμ A)),
          #ι ≤ h (#q.idx + ℵ₀) ∧ #ι < μ ∧
          ∀ (q' : GaloisTypeRep K S W hμ A) (e' : q'.idx ≃ uIdx ⊕ cIdx), q'.ν = μ →
            SameGaloisType (q.marginal e) (q'.marginal e') (Equiv.refl uIdx) (Equiv.refl uIdx) →
            W.DiagramEq (X := q.host) (Y := q'.host)
              (alignJoint e (typeJoint (p := q) Z)) (alignJoint e' (typeJoint (p := q') Z)) →
            ∃ (Astar : W.Object μ hμ) (i : SystemArrow K S (W.asSystem hμ Astar) (W.asSystem hμ A))
              (hi : W.permitted (X := Astar) (Y := A) i)
              (xs : seq.κIndex × q.idx → Occurrence K S (W.asSystem hμ Astar)),
              (∀ k j, (⟨(xs (k, j)).1, i.onVertex (xs (k, j)).1 (xs (k, j)).2⟩ :
                Occurrence K S (W.asSystem hμ A)) = seq.family k j) ∧
              SameGaloisType (q.restrict i hi) (q'.restrict i hi) e e' := by
  have infra_73s_br_levels {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
      {W : WorkingScheme K S} {T5 : Set Cardinal.{u}} (hT5 : EligibleSubclass W.eligible T5)
      (tail : Infra72TestingTail W T5) (F : Cardinal.{u} → Cardinal.{u}) :
      EligibleSubclass T5 (testingClosed tail.C F) := by
    refine ⟨fun μ hμ => hμ.1.1, fun κ => ?_, testingClosed_countablySupClosed tail.C hT5.2.2 F⟩
    obtain ⟨μ, hκ, hcl, h0, hgμ⟩ := general_closedTail_under tail.C.P T5 hT5.2.1 hT5.2.2 F κ
    exact ⟨μ, hκ, hcl, h0, hgμ⟩
  have infra_73s_diag_comp {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
      {W : WorkingScheme K S} {ν ν' : Cardinal.{u}} {hν : ν ∈ W.eligible} {hν' : ν' ∈ W.eligible}
      {X : W.Object ν hν} {Y : W.Object ν' hν'} (hνν' : ν = ν') {α β : Type u} (φ : β → α)
      (xs : α → Occurrence K S (W.asSystem hν X)) (ys : α → Occurrence K S (W.asSystem hν' Y))
      (hα : #α < ν) (hβ : #β < ν) (h : W.DiagramEq (X := X) (Y := Y) xs ys) :
      W.DiagramEq (X := X) (Y := Y) (fun b => xs (φ b)) (fun b => ys (φ b)) := by
    subst hνν'
    have : hν = hν' := proof_irrel _ _
    subst this
    exact General.diagEq_comp_map φ xs ys hα hβ h
  classical
  obtain ⟨tail⟩ := infra_72_testing_tail W hW T5 hT5
  obtain ⟨T69, hT69, H69⟩ := infra_69s_exists_seq W hW T5 hT5
  have := S.vertexFinite
  let L0 : Cardinal.{u} := #(General.SigLab tail.fs)
  let τf : Cardinal.{u} → Cardinal.{u} := fun σ => max (max (c σ) σ) ℵ₀
  let χf : Cardinal.{u} → Cardinal.{u} := fun σ =>
    2 ^ max (tail.g σ) (max σ (General.labelSup tail.fs))
  let hf : Cardinal.{u} → Cardinal.{u} := fun σ =>
    max (max L0 ℵ₀) (max (Order.succ (τf σ + ℵ₀)) (Order.succ (χf σ)))
  let F : Cardinal.{u} → Cardinal.{u} := fun σ => max (max (τf σ) (χf σ)) (hf σ)
  refine ⟨hf, (tail.T ∩ T69) ∩ testingClosed tail.C F,
    (tail.subclass.inter hT69).inter (infra_73s_br_levels hT5 tail F), ?_⟩
  rintro μ ⟨⟨hμT, hμ69⟩, hμF⟩ hμ A q uIdx cIdx e hq hidx
  set σ : Cardinal.{u} := #q.idx + ℵ₀ with hσdef
  have hσ : ℵ₀ ≤ σ := le_add_self
  have hμ0 : ℵ₀ < μ := (tail.mem hμT).2.1
  have hμinf : ℵ₀ ≤ μ := hμ0.le
  have hσμ : σ < μ := add_lt_of_lt hμinf hidx hμ0
  have hFμ : F σ < μ := hμF.2.2 σ hσ hσμ
  have hτμ : τf σ < μ := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hFμ
  have hχμ : χf σ < μ := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hFμ
  have hhμ : hf σ < μ := (le_max_right _ _).trans_lt hFμ
  -- an approximation list of length `(τ + ℵ₀)⁺`
  obtain ⟨seq0, hlam, hlong0, hτ0μ, hτ0⟩ := H69 μ hμ69 hμ q hq hidx (max (c σ) σ)
    ((le_max_left _ _).trans_lt hτμ)
  obtain ⟨seq, hτeq, hκcard, -⟩ := infra_73s_br_seq seq0 hlong0
  have hτ : seq.τ = τf σ := hτeq.trans hτ0
  refine ⟨seq, ?_, ?_, ?_, ?_⟩
  · rw [hτ]; exact (le_max_left _ _).trans (le_max_left _ _)
  · rw [hτ]; exact hτμ
  · rw [hκcard, hτeq]; exact Order.lt_succ (seq0.τ + ℵ₀)
  -- bounds
  let χ : Cardinal.{u} := χf σ
  let H : Cardinal.{u} := hf σ
  have hHinf : ℵ₀ ≤ H := (le_max_right L0 ℵ₀).trans (le_max_left _ _)
  have hL0H : L0 ≤ H := (le_max_left L0 ℵ₀).trans (le_max_left _ _)
  have hτH : Order.succ (τf σ + ℵ₀) ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have hχH : Order.succ χ ≤ H := (le_max_right _ _).trans (le_max_right _ _)
  have hσH : σ ≤ H := (le_max_right (c σ) σ).trans ((le_max_left _ ℵ₀).trans
    (le_self_add.trans ((Order.le_succ _).trans hτH)))
  have hidxσ : #q.idx ≤ σ := le_self_add
  let x0 : Cardinal.{u} := max (tail.g σ) (max σ (General.labelSup tail.fs))
  have hx0 : ℵ₀ ≤ x0 := hσ.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hxχ : x0 < χ := cantor x0
  have hσχ : σ < χ := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hxχ
  have hgχ : tail.g σ ≤ χ := (le_max_left _ _).trans hxχ.le
  have hχinf : ℵ₀ ≤ χ := hx0.trans hxχ.le
  have hlabχ : ∀ v, #(tail.fs.Lab v) < χ := fun v =>
    ((le_ciSup (f := fun v => #(tail.fs.Lab v)) (Set.finite_range _).bddAbove v).trans
      ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hxχ
  have hpow : χ ^ σ = χ := by
    change (2 ^ x0) ^ σ = 2 ^ x0
    rw [← power_mul, mul_eq_left hx0 ((le_max_left _ _).trans (le_max_right _ _))
      (aleph0_pos.trans_le hσ).ne']
  -- the block presentation `A ≅ F(Bk ×ₗ M)`
  let Bk : Type u := (Order.succ σ).ord.ToType
  let M : Type u := lvlOrder μ
  have hBk : #Bk = Order.succ σ := mk_ord_toType _
  have hM : #M = μ := mk_lvlOrder hμinf
  have : Nonempty Bk := by
    rw [← mk_ne_zero_iff, hBk]
    exact ((zero_le (a := σ)).trans_lt (Order.lt_succ σ)).ne'
  have : Nonempty (Bk ×ₗ M) := ⟨toLex (Classical.arbitrary Bk, Classical.arbitrary M)⟩
  have : Fact (IsPadded (Bk ×ₗ M)) := ⟨ret_padded _⟩
  have hI : #(Bk ×ₗ M) = μ := by
    change #(Bk × M) = μ
    rw [mk_prod, lift_id, lift_id, hBk, hM]
    exact Cardinal.mul_eq_right hμinf (Order.succ_le_of_lt hσμ)
      ((zero_le (a := σ)).trans_lt (Order.lt_succ σ)).ne'
  have h0 : #PEmpty.{u + 1} < μ := by rw [mk_eq_zero]; exact aleph0_pos.trans_le hμinf
  obtain ⟨ψ, hψ, -⟩ :=
    (W.diagram_iso (tail.N.pres hμ (Bk ×ₗ M) hI) A _ _ h0).1 (W.diagram_empty _ A)
  have hψp : W.permitted (X := tail.N.pres hμ (Bk ×ₗ M) hI) (Y := A) ψ :=
    W.structural_iso _ _ ψ hψ
  have hbij := W.isStructIso_bijective _ _ ψ hψ
  let back : Occurrence K S (W.asSystem hμ A) →
      Occurrence K S (W.asSystem hμ (tail.N.pres hμ (Bk ×ₗ M) hI)) :=
    fun o => ⟨o.1, Function.surjInv (hbij o.1).2 o.2⟩
  have hback : ∀ o, General.occMap ψ (back o) = o := by
    rintro ⟨v, x⟩
    exact congrArg (Sigma.mk v) (Function.surjInv_eq (hbij v).2 x)
  choose repI hrepI using tail.N.exists_termRep hμ (Bk ×ₗ M) hI
  -- `J₀`: supports of the list and a reservoir of type `χ⁺` in every block
  have hres_le : (Order.succ χ).ord ≤ (max μ 1).ord :=
    Cardinal.ord_le_ord.mpr ((Order.succ_le_of_lt hχμ).trans (le_max_left _ _))
  let ρres : (Order.succ χ).ord.ToType ↪o M := infra_73_toType_le hres_le
  let L : seq.κIndex × q.idx →
      EMTerm (General.SigLab tail.fs) (General.sigArity tail.fs) (Bk ×ₗ M) :=
    fun x => repI (back (seq.family x.1 x.2))
  let SeqSupp : Set (Bk ×ₗ M) := ⋃ x, termSupport (L x)
  let Res : Set (Bk ×ₗ M) := {x | (ofLex x).2 ∈ Set.range ρres}
  let J0 : Set (Bk ×ₗ M) := SeqSupp ∪ Res
  let ιZ : Type u :=
    {t : EMTerm (General.SigLab tail.fs) (General.sigArity tail.fs) (Bk ×ₗ M) //
      termSupport t ⊆ J0}
  let Z : ιZ → Occurrence K S (W.asSystem hμ A) :=
    fun t => General.occMap ψ (tail.N.occ hμ (Bk ×ₗ M) hI t.1)
  have hfam : #(seq.κIndex × q.idx) ≤ H := by
    rw [mk_prod, lift_id, lift_id, hκcard, hτ0]
    calc Order.succ (τf σ + ℵ₀) * #q.idx ≤ H * H := mul_le_mul' hτH (hidxσ.trans hσH)
      _ = H := mul_eq_self hHinf
  have hSeq : #SeqSupp ≤ H :=
    (infra_73_card_iUnion_countable _ (fun x => infra_73_card_termSupport _)).trans
      ((mul_le_mul' hfam hHinf).trans (mul_eq_self hHinf).le)
  have hRes : #Res ≤ H := by
    let Fm : Res → Bk × (Order.succ χ).ord.ToType :=
      fun x => ((ofLex x.1).1, Classical.choose x.2)
    have hF : Function.Injective Fm := by
      rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      simp only [Fm, Prod.mk.injEq] at hxy
      apply Subtype.ext
      change x = y
      have h2 : (ofLex x).2 = (ofLex y).2 := by
        rw [← Classical.choose_spec hx, ← Classical.choose_spec hy, hxy.2]
      exact congrArg toLex (Prod.ext hxy.1 h2)
    refine (mk_le_of_injective hF).trans ?_
    rw [mk_prod, lift_id, lift_id, hBk, mk_ord_toType]
    calc Order.succ σ * Order.succ χ ≤ H * H :=
          mul_le_mul' ((Order.succ_le_succ hσχ.le).trans hχH) hχH
      _ = H := mul_eq_self hHinf
  have hJ0 : #J0 ≤ H :=
    (mk_union_le _ _).trans ((add_le_add hSeq hRes).trans (add_eq_self hHinf).le)
  have hιZ : #ιZ ≤ H := by
    refine (infra_73_card_terms J0).trans ?_
    calc L0 * max ℵ₀ #J0 ≤ H * H := mul_le_mul' hL0H (max_le hHinf hJ0)
      _ = H := mul_eq_self hHinf
  refine ⟨ιZ, Z, hιZ, hιZ.trans_lt hhμ, ?_⟩
  intro q' e' hq'ν hMarg hDE
  -- Lemma 6.4 placements of `q` and `q'`
  have hidx' : #q'.idx = #q.idx := Cardinal.mk_congr (e'.trans e.symm)
  have hidxσ' : #q'.idx ≤ σ := hidx'.le.trans hidxσ
  obtain ⟨Jq, _, _, _, hJq, slot0, z0, hz0⟩ :=
    infra_73s_br_place hW tail hμT hI ψ hψp q hq σ χ hσ hσχ hχμ hpow hlabχ hidxσ
  obtain ⟨Jq', _, _, _, hJq', slot1, z1, hz1⟩ :=
    infra_73s_br_place hW tail hμT hI ψ hψp q' hq'ν σ χ hσ hσχ hχμ hpow hlabχ hidxσ'
  -- a candidate block met by neither placement
  let X0 : Set Jq := ⋃ a, termSupport (z0 a)
  let X1 : Set Jq' := ⋃ a, termSupport (z1 a)
  have hX0 : #X0 ≤ σ :=
    (infra_73_card_iUnion_countable _ (fun a => infra_73_card_termSupport _)).trans
      ((mul_le_mul' hidxσ hσ).trans (mul_eq_self hσ).le)
  have hX1 : #X1 ≤ σ :=
    (infra_73_card_iUnion_countable _ (fun a => infra_73_card_termSupport _)).trans
      ((mul_le_mul' hidxσ' hσ).trans (mul_eq_self hσ).le)
  obtain ⟨b, hb0, hb1⟩ := infra_73_clean_block slot0 slot1 X0 X1 hσ hX0 hX1
    (by rw [hBk]; exact Order.lt_succ σ)
  have clean0 : ∀ a k, ¬ Infra73MeetsBlock slot0 ((z0 a).pos k) b :=
    fun a k => hb0 _ (Set.mem_iUnion.mpr ⟨a, k, rfl⟩)
  have clean1 : ∀ a k, ¬ Infra73MeetsBlock slot1 ((z1 a).pos k) b :=
    fun a k => hb1 _ (Set.mem_iUnion.mpr ⟨a, k, rfl⟩)
  -- `A_* = F(J₀ ∪ J)`
  let Sset : Set (Bk ×ₗ M) := J0 ∪ {x | (ofLex x).1 = b}
  have : Nonempty Sset := ⟨⟨toLex (b, Classical.arbitrary M), Or.inr rfl⟩⟩
  have : Fact (IsPadded Sset) := ⟨ret_padded _⟩
  have hS : #Sset = μ := by
    refine le_antisymm ((mk_set_le Sset).trans hI.le) ?_
    rw [← hM]
    refine mk_le_of_injective (f := fun m : M => (⟨toLex (b, m), Or.inr rfl⟩ : Sset)) ?_
    intro m m' hmm
    have h := congrArg (fun x : Sset => (ofLex x.1).2) hmm
    exact h
  let incS : Sset ↪o (Bk ×ₗ M) := OrderEmbedding.subtype _
  obtain ⟨arr, harr, hspec⟩ := (tail.N.atLevel hμ).arrow Sset (Bk ×ₗ M) incS hS hI
  let Astar : W.Object μ hμ := tail.N.pres hμ Sset hS
  let i : SystemArrow K S (W.asSystem hμ Astar) (W.asSystem hμ A) := SystemArrow.comp arr ψ
  have hi : W.permitted (X := Astar) (Y := A) i := W.comp arr ψ harr hψp
  have himg : ∀ t : EMTerm (General.SigLab tail.fs) (General.sigArity tail.fs) Sset,
      General.occMap i (tail.N.occ hμ Sset hS t) =
        General.occMap ψ (tail.N.occ hμ (Bk ×ₗ M) hI (EMTerm.along incS t)) := by
    intro t
    have h1 := (tail.N.atLevel hμ).occMap_arrow_eq_pushOcc incS hS hI arr hspec
      (tail.N.occ hμ Sset hS t)
    have h2 := (tail.N.atLevel hμ).pushOcc_term incS hS hI t.label.1 (General.sigTerm t)
    exact (congrArg (General.occMap ψ) h1).trans (congrArg (General.occMap ψ) h2)
  have hsub : ∀ x, termSupport (L x) ⊆ Sset :=
    fun x y hy => Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨x, hy⟩))
  let xs : seq.κIndex × q.idx → Occurrence K S (W.asSystem hμ Astar) :=
    fun x => tail.N.occ hμ Sset hS ((L x).restrict Sset (hsub x))
  refine ⟨Astar, i, hi, xs, ?_, ?_⟩
  · intro k j
    have h := himg ((L (k, j)).restrict Sset (hsub (k, j)))
    rw [EMTerm.along_restrict, hrepI, hback] at h
    exact h
  -- the restrictions to `A_*` agree on every test (the testing theorem)
  by_contra hneq
  have hιμ : #(uIdx ⊕ cIdx) < μ := by rw [← Cardinal.mk_congr e]; exact hidx
  obtain ⟨β, Y, hβ, hnot⟩ := infra_72_differing_test hW tail hμT (q.restrict i hi)
    (q'.restrict i hi) e e' hq hq'ν hιμ hneq
  have hσ' : max #(uIdx ⊕ cIdx) ℵ₀ = σ := by
    rw [← Cardinal.mk_congr e, hσdef, add_eq_max' le_rfl]
  rw [hσ'] at hβ
  have hβχ : #β ≤ χ := hβ.trans hgχ
  apply hnot
  choose repS hrepS using tail.N.exists_termRep hμ Sset hS
  let sT : β → EMTerm (General.SigLab tail.fs) (General.sigArity tail.fs) (Bk ×ₗ M) :=
    fun j => EMTerm.along incS (repS (Y j))
  have hY : ∀ j, General.occMap i (Y j) =
      General.occMap ψ (tail.N.occ hμ (Bk ×ₗ M) hI (sT j)) := by
    intro j
    rw [← himg, hrepS]
  let T : Set (Bk ×ₗ M) := ⋃ j, termSupport (sT j)
  have hsT : ∀ j k, (sT j).pos k ∈ T := fun j k => Set.mem_iUnion.mpr ⟨j, k, rfl⟩
  have hTS : ∀ x ∈ T, x ∈ Sset := by
    intro x hx
    obtain ⟨j, k, rfl⟩ := Set.mem_iUnion.mp hx
    exact ((repS (Y j)).pos k).2
  have hT : #T ≤ χ :=
    (infra_73_card_iUnion_countable _ (fun j => infra_73_card_termSupport _)).trans
      ((mul_le_mul' hβχ hχinf).trans (mul_eq_self hχinf).le)
  let Tb : Set M := {m | toLex (b, m) ∈ T}
  have hTb : #Tb ≤ χ := by
    refine (mk_le_of_injective (f := fun m : Tb => (⟨toLex (b, m.1), m.2⟩ : T)) ?_).trans hT
    intro m m' hmm
    apply Subtype.ext
    have h := congrArg (fun x : T => (ofLex x.1).2) hmm
    exact h
  let emb : Tb ↪o (Order.succ χ).ord.ToType := Classical.choice (infra_73_reservoir χ Tb hTb)
  let mv := infra_73_mv b ρres T emb
  have hmono : StrictMonoOn mv T := infra_73_mv_strictMonoOn b ρres T emb
  have hout : ∀ x ∈ T, (ofLex x).1 ≠ b → mv x = x :=
    fun x _ hx => infra_73_mv_out b ρres T emb x hx
  have hin : ∀ x ∈ T, (ofLex x).1 = b → (ofLex (mv x)).1 = b :=
    fun x hx hb => (infra_73_mv_in b ρres T emb x hx hb).1
  let mT : β → EMTerm (General.SigLab tail.fs) (General.sigArity tail.fs) (Bk ×ₗ M) :=
    fun j => infra_73_moveTerm mv T hmono (sT j) (hsT j)
  have hmJ0 : ∀ j, termSupport (mT j) ⊆ J0 := by
    rintro j _ ⟨k, rfl⟩
    have hx := hsT j k
    by_cases hxb : (ofLex ((sT j).pos k)).1 = b
    · exact Or.inr (infra_73_mv_in b ρres T emb _ hx hxb).2
    · change mv ((sT j).pos k) ∈ J0
      rw [hout _ hx hxb]
      rcases hTS _ hx with h | h
      · exact h
      · exact absurd h hxb
  let κm : β → ιZ := fun j => ⟨mT j, hmJ0 j⟩
  have hlen0 : #(q.idx ⊕ β) < μ := by
    rw [mk_sum, lift_id, lift_id]; exact add_lt_of_lt hμinf hidx (hβχ.trans_lt hχμ)
  have hlen1 : #(q'.idx ⊕ β) < μ := by
    rw [mk_sum, lift_id, lift_id, hidx']; exact add_lt_of_lt hμinf hidx (hβχ.trans_lt hχμ)
  have hlenβ : #((uIdx ⊕ cIdx) ⊕ β) < μ := by
    rw [mk_sum, lift_id, lift_id]; exact add_lt_of_lt hμinf hιμ (hβχ.trans_lt hχμ)
  have hlenZ : #((uIdx ⊕ cIdx) ⊕ ιZ) < μ := by
    rw [mk_sum, lift_id, lift_id]; exact add_lt_of_lt hμinf hιμ (hιZ.trans_lt hhμ)
  have a0 := infra_73s_br_moved tail hI ψ q hJq slot0 z0 hz0 b clean0 mv T hmono hout hin
    hβχ hlen0 sT hsT
  have a1 := infra_73s_br_moved tail hI ψ q' hJq' slot1 z1 hz1 b clean1 mv T hmono hout hin
    hβχ hlen1 sT hsT
  have al0 := infra_73s_diag_comp rfl (Sum.map e.symm id) _ _ (by rw [hq]; exact hlen0)
    (by rw [hq]; exact hlenβ) a0
  have al1 := infra_73s_diag_comp rfl (Sum.map e'.symm id) _ _ (by rw [hq'ν]; exact hlen1)
    (by rw [hq'ν]; exact hlenβ) a1
  have hZ := infra_73s_diag_comp (hq.trans hq'ν.symm) (Sum.map id κm) _ _
    (by rw [hq]; exact hlenZ) (by rw [hq]; exact hlenβ) hDE
  have hZ' : W.DiagramEq (X := q.host) (Y := q'.host)
      (fun c => typeJoint (p := q) (fun j => General.occMap ψ (tail.N.occ hμ (Bk ×ₗ M) hI
        (mT j))) (Sum.map e.symm id c))
      (fun c => typeJoint (p := q') (fun j => General.occMap ψ (tail.N.occ hμ (Bk ×ₗ M) hI
        (mT j))) (Sum.map e'.symm id c)) := by
    convert hZ using 1 <;> funext c <;> cases c <;> rfl
  have hc := W.diagram_trans _ _ _ _ _ _ al0
    (W.diagram_trans _ _ _ _ _ _ hZ' (W.diagram_symm _ _ _ _ al1))
  have e1 : alignJoint e (typeJoint (p := q.restrict i hi) Y) =
      fun c => typeJoint (p := q) (fun j => General.occMap ψ (tail.N.occ hμ (Bk ×ₗ M) hI
        (sT j))) (Sum.map e.symm id c) := by
    funext c
    cases c with
    | inl x => rfl
    | inr j =>
      exact congrArg (fun o : Occurrence K S (W.asSystem hμ A) =>
        (⟨o.1, q.incl.onVertex o.1 o.2⟩ : Occurrence K S (W.asSystem q.hν q.host))) (hY j)
  have e2 : alignJoint e' (typeJoint (p := q'.restrict i hi) Y) =
      fun c => typeJoint (p := q') (fun j => General.occMap ψ (tail.N.occ hμ (Bk ×ₗ M) hI
        (sT j))) (Sum.map e'.symm id c) := by
    funext c
    cases c with
    | inl x => rfl
    | inr j =>
      exact congrArg (fun o : Occurrence K S (W.asSystem hμ A) =>
        (⟨o.1, q'.incl.onVertex o.1 o.2⟩ : Occurrence K S (W.asSystem q'.hν q'.host))) (hY j)
  rw [← e1, ← e2] at hc
  exact hc

end
end AEC
end

/-! ### From infra_73s_alt2_of_block -/
section
/-!
- result: Proposition 7.3 (isolation dichotomy), arbitrary working scheme
- step: the second alternative from the block restriction
- excerpt: aec.tex 2878 "Transport the inclusion A_* ≤ A along f, viewing its larger object as an
  extension B of the original base A. Transport q^1 as well. Its restriction is q because the two
  restrictions to A_* agree. Its marginal is the free lift of p. Its joint type is not free, since the
  unique free lift before transport was q^0, distinct from q^1. This is the second alternative."
- note: piece of `infra_73s_alt2_exists`; port of `infra_73_alt2_tied` (AltTwoTied.lean). The block
  restriction is the arrow g: A → A (A_* ≤ A composed with f: A_* ≃ A); B := A, f := g, q_B := q^1.
  Uses `infra_73s_restrict_fixed`, `infra_73s_tied_of_fixed` (for q and for its marginal p), Galois
  transitivity (`infra_79s_galois_trans`), the congruence `infra_79s_tiedFreeMixed_right_congr` and the
  uniqueness half of Theorem 6.10 (`infra_610s_unique`). Not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The `u`-copies of an approximation list approximate the `u`-marginal (any scheme; port of
`ApproximationSequence.marginalSeq`, Lemma 6.9 (S3) `ApproximationSequence.subtuple_uniform`). -/
def infra_73s_marginalSeq {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    {q : GaloisTypeRep K S W hμ A} {uIdx cIdx : Type u}
    (e : q.idx ≃ uIdx ⊕ cIdx) (seq : ApproximationSequence q) :
    ApproximationSequence (q.marginal e) where
  τ := seq.τ
  κIndex := seq.κIndex
  family i k := seq.family i (e.symm (Sum.inl k))
  concat_bounded := by
    have hρ : Function.Injective (fun k : uIdx => e.symm (Sum.inl k)) :=
      fun a b h => Sum.inl_injective (e.symm.injective h)
    exact lt_of_le_of_lt
      (mk_le_of_injective (Function.Injective.prodMap (f := id) Function.injective_id hρ))
      seq.concat_bounded
  few_exceptions := fun Z hι =>
    seq.subtuple_uniform (fun k => e.symm (Sum.inl k))
      (fun a b h => Sum.inl_injective (e.symm.injective h)) Z hι


theorem infra_73s_sgt_symm {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    {t1 t2 : GaloisTypeRep K S W hμ A} {ι : Type u} {e1 : t1.idx ≃ ι} {e2 : t2.idx ≃ ι}
    (h : SameGaloisType t1 t2 e1 e2) : SameGaloisType t2 t1 e2 e1 := by
  rcases h with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩
  exact ⟨ρ, hρ, top, f2, f1, hf2, hf1, fun v => (hcomm v).symm, fun i => (hval i).symm⟩


/-- **Prop 7.3, the second alternative from a block arrow (any scheme).** -/
theorem infra_73s_alt2_of_block {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ c : Cardinal.{u} → Cardinal.{u}, ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) {A : W.Object μ hμ} (q : GaloisTypeRep K S W hμ A)
        {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx),
        q.ν = μ → #q.idx < μ →
        ∀ (seq : ApproximationSequence q), c (#q.idx + ℵ₀) ≤ seq.τ → seq.τ < μ →
          seq.τ + ℵ₀ < #(seq.κIndex) →
        ∀ (q' : GaloisTypeRep K S W hμ A) (e' : q'.idx ≃ uIdx ⊕ cIdx), q'.ν = μ →
          SameGaloisType (q.marginal e) (q'.marginal e') (Equiv.refl uIdx) (Equiv.refl uIdx) →
          ¬ SameGaloisType q q' e e' →
        ∀ (g : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ A))
          (hg : W.permitted (X := A) (Y := A) g),
          (∀ i j, (⟨(seq.family i j).1, g.onVertex _ (seq.family i j).2⟩ :
              Occurrence K S (W.asSystem hμ A)) = seq.family i j) →
          SameGaloisType (q.restrict g hg) (q'.restrict g hg) e e' →
        (∃ (B : W.Object μ hμ) (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
          (hf : W.permitted (X := A) (Y := B) f) (qB : GaloisTypeRep K S W hμ B)
          (eB : q.idx ≃ qB.idx),
          qB.ν = μ ∧ SameGaloisType q (qB.restrict f hf) eB (Equiv.refl qB.idx) ∧
          General.IsTiedFreeMixed f (q.marginal e) (qB.marginal (eB.symm.trans e))
            (Equiv.refl uIdx) ∧
          ¬ General.IsTiedFreeMixed f q qB eB) := by
  have infra_73s_sgt_reindex {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
      {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
      {t1 t2 : GaloisTypeRep K S W hμ A} {ι ι' : Type u} {e1 : t1.idx ≃ ι} {e2 : t2.idx ≃ ι}
      (h : SameGaloisType t1 t2 e1 e2) (k : ι ≃ ι') :
      SameGaloisType t1 t2 (e1.trans k) (e2.trans k) := by
    rcases h with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩
    exact ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, fun i => hval (k.symm i)⟩
  have infra_73s_sgt_congr_right {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
      {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
      {t1 t2 : GaloisTypeRep K S W hμ A} {ι : Type u} {e1 : t1.idx ≃ ι} {e2 e2' : t2.idx ≃ ι}
      (h : SameGaloisType t1 t2 e1 e2) (h' : e2 = e2') : SameGaloisType t1 t2 e1 e2' := h' ▸ h
  classical
  obtain ⟨c1, T1, h1, H1⟩ := infra_73s_restrict_fixed W hW T5 hT5
  obtain ⟨c2, hc2, T2, h2, H2⟩ := infra_73s_tied_of_fixed W hW T5 hT5
  obtain ⟨T3, h3, H3⟩ := infra_610s_unique W hW T5 hT5
  obtain ⟨T4, h4, H4⟩ := infra_79s_galois_trans W hW T5 hT5
  refine ⟨fun σ => max (c1 σ) (c2 σ), T1 ∩ T2 ∩ T3 ∩ T4, ((h1.inter h2).inter h3).inter h4, ?_⟩
  rintro μ ⟨⟨⟨m1, m2⟩, m3⟩, m4⟩ hμ A q uIdx cIdx e hq hidx seq hc hτμ hlong q' e' hq'ν hMarg
    hneq g hg hfix hres
  have hc1 : c1 (#q.idx + ℵ₀) ≤ seq.τ := (le_max_left _ _).trans hc
  have hc2' : c2 (#q.idx + ℵ₀) ≤ seq.τ := (le_max_right _ _).trans hc
  have hρ : Function.Injective (fun k : uIdx => e.symm (Sum.inl k)) :=
    fun a b h => Sum.inl_injective (e.symm.injective h)
  have hpidx : #uIdx ≤ #q.idx := mk_le_of_injective hρ
  let eB : q.idx ≃ q'.idx := e.trans e'.symm
  have heB : eB.symm.trans e = e' := by
    ext k
    simp [eB]
  have hI : #(uIdx ⊕ cIdx) < μ := by rw [← Cardinal.mk_congr e]; exact hidx
  refine ⟨A, g, hg, q', eB, hq'ν, ?_, ?_, ?_⟩
  · -- the restriction of q^1 is q (aec.tex 2878 "Its restriction is q because the two restrictions
    -- to A_* agree")
    have h12 := H1 μ m1 hμ q hq hidx seq hc1 hτμ hlong g hg hfix
    have h12' := infra_73s_sgt_reindex h12 e
    have h13 := H4 μ μ m4 m4 hμ hμ le_rfl A q (q.restrict g hg) (q'.restrict g hg) e e e'
      hq (le_of_eq hq) (le_of_eq hq'ν) hI h12' hres
    exact infra_73s_sgt_congr_right (infra_73s_sgt_reindex h13 e'.symm) (Equiv.self_trans_symm e')
  · -- its marginal is the free lift of p (aec.tex 2878 "Its marginal is the free lift of p")
    rw [heB]
    have hTp := H2 μ m2 hμ (q.marginal e) hq (hpidx.trans_lt hidx) (infra_73s_marginalSeq e seq)
      ((hc2 (add_le_add hpidx le_rfl)).trans hc2') hτμ hlong g hg
      (fun i k => hfix i (e.symm (Sum.inl k)))
    have H := infra_79s_tiedFreeMixed_right_congr g (q := q.marginal e) (qB := q.marginal e)
      (qB' := q'.marginal e') (Equiv.refl uIdx) (Equiv.refl uIdx) hTp hMarg
      (hpidx.trans_lt hidx) (le_of_eq hq.symm) (le_of_eq hq'ν.symm)
    exact H
  · -- its joint type is not free (aec.tex 2878 "since the unique free lift before transport was q^0,
    -- distinct from q^1")
    intro hT
    have hTq := H2 μ m2 hμ q hq hidx seq hc2' hτμ hlong g hg hfix
    have hU := H3 μ μ m3 m3 hμ hμ le_rfl g hg q q' q eB (Equiv.refl q.idx) hq hidx hq'ν hq hT hTq
    apply hneq
    have h1 := infra_73s_sgt_reindex (infra_73s_sgt_symm hU) e
    have hl : (Equiv.refl q.idx).symm.trans e = e := by
      ext k
      rfl
    rw [hl, heB] at h1
    exact h1

end
end AEC
end

/-! ### From infra_73s_block_restrict -/
section
/-!
- result: Proposition 7.3 (isolation dichotomy), arbitrary working scheme
- step: the block restriction: a bounded fragment Z_0 on which every competitor has the restriction of q
  to a block copy A_* of A, by an arrow A → A fixing a long approximation list of q
- excerpt: aec.tex 2866-2876 "Choose an infinite χ large enough for the testing theorem at arity σ, for the
  approximation lists for q and its marginal p, and for the finitely many joint comparisons made below.
  These choices are uniform in σ. ... Present A = F (I) on a well-order of the level cardinality µ. We may
  choose I to have more than σ disjoint consecutive blocks, each of order type and cardinality µ ... Let
  J_0 consist of the supports of the approximation lists, together with an initial segment of order type
  χ^+ in every candidate block. Its size has a bound depending only on σ. Let Z_0 be the set of all term
  values on J_0. ... Choose q^1 ≠ q^0 = q with the same marginal p and the same diagram on Z_0. By Lemma
  6.4, give both types placements over the displayed presentation of A, and amalgamate their support
  orders over I. ... We can therefore choose a candidate block J whose interior contains neither a hit nor
  a cut of either placement. Set A_* = F (J_0 ∪ J) ≤ A. ... The restrictions of q^0 and q^1 to A_* are
  equal. ... The testing theorem proves equality over A_*. ... an isomorphism f: A_* ≃ A may be chosen to
  fix those bounded lists, by bounded diagram homogeneity."
- note: piece of `infra_73s_alt2_exists`; assembled (Dec 8) from `infra_73s_br_core` (the block copy
  i : A_* → A, 2866-2874) and `infra_73s_br_fix` (2876 "an isomorphism f: A_* ≃ A may be chosen to fix
  those bounded lists"), with g = φ ≫ i; port of `infra_73_block_restriction` (BlockRestriction.lean)
  to the General presentation API (`TermPresentationData` / `General.NaturalPresentation`: `pres`,
  `natural`, `arrow`; Lemma 6.4 `General.general_64_wellOrdered`; homogeneity `W.diagram_iso`; testing
  `infra_72_differing_test`). The order combinatorics (`Infra73MeetsBlock`, `infra_73_clean_block`,
  `infra_73_mv`, `infra_73_reservoir`) are order-generic and are reused. The input bound `c` is "χ large
  enough for the testing theorem ... and for the finitely many joint comparisons made below" (2866): the
  approximation list is at least `c(σ)` long. `A_* ≤ A` followed by `f : A_* ≃ A` is one arrow
  `g : A → A` fixing the list. Interpretation (uniformity in σ read as: for each bound `c` one `h` and
  one eligible subclass serve every σ below the level), not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Prop 7.3, block restriction (any scheme).** -/
theorem infra_73s_block_restrict {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (c : Cardinal.{u} → Cardinal.{u}) :
    ∃ h : Cardinal.{u} → Cardinal.{u}, ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) {A : W.Object μ hμ} (q : GaloisTypeRep K S W hμ A)
        {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx),
        q.ν = μ → #q.idx < μ →
        ∃ seq : ApproximationSequence q, c (#q.idx + ℵ₀) ≤ seq.τ ∧ seq.τ < μ ∧
          seq.τ + ℵ₀ < #(seq.κIndex) ∧
        ∃ (ι : Type u) (Z : ι → Occurrence K S (W.asSystem hμ A)),
          #ι ≤ h (#q.idx + ℵ₀) ∧ #ι < μ ∧
          ∀ (q' : GaloisTypeRep K S W hμ A) (e' : q'.idx ≃ uIdx ⊕ cIdx), q'.ν = μ →
            SameGaloisType (q.marginal e) (q'.marginal e') (Equiv.refl uIdx) (Equiv.refl uIdx) →
            W.DiagramEq (X := q.host) (Y := q'.host)
              (alignJoint e (typeJoint (p := q) Z)) (alignJoint e' (typeJoint (p := q') Z)) →
            ∃ (g : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ A))
              (hg : W.permitted (X := A) (Y := A) g),
              (∀ i j, (⟨(seq.family i j).1, g.onVertex _ (seq.family i j).2⟩ :
              Occurrence K S (W.asSystem hμ A)) = seq.family i j) ∧
              SameGaloisType (q.restrict g hg) (q'.restrict g hg) e e' := by
  obtain ⟨h, T, hT, H⟩ := infra_73s_br_core W hW T5 hT5 c
  refine ⟨h, T, hT, ?_⟩
  intro μ hμT hμ A q uIdx cIdx e hq hidx
  obtain ⟨seq, hc, hτμ, hlong, ι, Z, hι, hιμ, hZ⟩ := H μ hμT hμ q e hq hidx
  refine ⟨seq, hc, hτμ, hlong, ι, Z, hι, hιμ, ?_⟩
  intro q' e' hq'ν hm hde
  obtain ⟨Astar, i, hi, xs, hxs, hS⟩ := hZ q' e' hq'ν hm hde
  obtain ⟨φ, hφ, hfixφ⟩ := infra_73s_br_fix i hi xs seq.concat_bounded
  refine ⟨SystemArrow.comp φ i, W.comp φ i hφ hi, ?_, infra_79s_restrict_type φ hφ hS⟩
  intro k j
  have hk := congrArg (fun o : Occurrence K S (W.asSystem hμ Astar) =>
    (⟨o.1, i.onVertex o.1 o.2⟩ : Occurrence K S (W.asSystem hμ A))) (hfixφ (k, j))
  rw [← hxs k j]
  exact hk

end
end AEC
end

/-! ### From infra_73s_alt2_exists -/
section
/-!
- result: Proposition 7.3 (isolation dichotomy), arbitrary working scheme
- step: exhaustiveness: without a fragment of size at most h(σ) the second alternative holds
- excerpt: aec.tex 2852 "Proposition 7.3. There is a bound function h, depending only on the fixed
  working scheme, with the following property. Put σ = |u, c| + ℵ_0. At sufficiently closed
  eligible levels, precisely one of the following alternatives holds for q = tp(u, c/A): 1. q is
  isolated relative to u by a fragment of size at most h(σ); 2. there are an extension A ≤ B at
  the same level and an extension q_B of q such that q_B ≠ q_{B^fr}, q_B ↾ u = tp(u/A)_{B^fr}."
- proof: aec.tex 2866-2878 (block restriction): "Present A = F(I) on a well-order of the level
  cardinality µ. We may choose I to have more than σ disjoint consecutive blocks ... Let J_0 consist
  of the supports of the approximation lists, together with an initial segment of order type χ^+ in
  every candidate block ... If Z_0 isolates q, we have the first alternative. Suppose it does not.
  ... Set A_* = F(J_0 ∪ J) ≤ A ... The restrictions of q^0 and q^1 to A_* are equal ... Transport
  the inclusion A_* ≤ A along f ... This is the second alternative."
- note: piece of `general_proposition_7_3`; single-model source `infra_73_block_restriction`
  (BlockRestriction.lean) and `infra_73_alt2_tied` (AltTwoTied.lean). Assembled (Dec 8) from
  `infra_73s_block_restrict` (2866-2876, the fragment Z_0 and the block arrow) and
  `infra_73s_alt2_of_block` (2878, the second alternative); the competitor q^1 ("Choose q^1 ≠ q^0 = q with
  the same marginal p and the same diagram on Z_0") is the failure of `IsIsolatingFragment`. The bound `c`
  of `infra_73s_alt2_of_block` is fed to `infra_73s_block_restrict` ("Choose an infinite χ large enough for
  the testing theorem at arity σ"). Route: port of the single-model files to the General presentation
  API (no any-scheme block presentation existed). Not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Prop 7.3, exhaustiveness (any scheme).** -/
theorem infra_73s_alt2_exists {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ h : Cardinal.{u} → Cardinal.{u}, ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) {A : W.Object μ hμ} (q : GaloisTypeRep K S W hμ A)
        {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx),
        q.ν = μ → #q.idx < μ →
        ¬ (∃ (ι : Type u) (Z : ι → Occurrence K S (W.asSystem hμ A)),
          #ι ≤ h (#q.idx + ℵ₀) ∧ IsIsolatingFragment q e Z) →
        (∃ (B : W.Object μ hμ) (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
          (hf : W.permitted (X := A) (Y := B) f) (qB : GaloisTypeRep K S W hμ B)
          (eB : q.idx ≃ qB.idx),
          qB.ν = μ ∧ SameGaloisType q (qB.restrict f hf) eB (Equiv.refl qB.idx) ∧
          General.IsTiedFreeMixed f (q.marginal e) (qB.marginal (eB.symm.trans e))
            (Equiv.refl uIdx) ∧
          ¬ General.IsTiedFreeMixed f q qB eB) := by
  obtain ⟨c, T4, h4, H4⟩ := infra_73s_alt2_of_block W hW T5 hT5
  obtain ⟨h, T6, h6, H6⟩ := infra_73s_block_restrict W hW T5 hT5 c
  refine ⟨h, T4 ∩ T6, h4.inter h6, ?_⟩
  rintro μ ⟨m4, m6⟩ hμ A q uIdx cIdx e hq hidx hnot
  obtain ⟨seq, hc, hτμ, hlong, ι, Z, hι, hιμ, hZ⟩ := H6 μ m6 hμ q e hq hidx
  have hnF : ¬ IsIsolatingFragment q e Z := fun hF => hnot ⟨ι, Z, hι, hF⟩
  have hforall : ¬ ∀ (q' : GaloisTypeRep K S W hμ A) (e' : q'.idx ≃ uIdx ⊕ cIdx),
      q'.ν = μ →
      SameGaloisType (q.marginal e) (q'.marginal e') (Equiv.refl uIdx) (Equiv.refl uIdx) →
      W.DiagramEq (X := q.host) (Y := q'.host)
        (alignJoint e (typeJoint (p := q) Z)) (alignJoint e' (typeJoint (p := q') Z)) →
      SameGaloisType q q' e e' := fun hall => hnF ⟨hιμ, hall⟩
  obtain ⟨q', hq'⟩ := not_forall.mp hforall
  obtain ⟨e', he'⟩ := not_forall.mp hq'
  obtain ⟨hq'ν, he'⟩ := not_imp.mp he'
  obtain ⟨hm, he'⟩ := not_imp.mp he'
  obtain ⟨hde, hneq⟩ := not_imp.mp he'
  obtain ⟨g, hg, hfix, hres⟩ := hZ q' e' hq'ν hm hde
  exact H4 μ m4 hμ q e hq hidx seq hc hτμ hlong q' e' hq'ν hm hneq g hg hfix hres

end
end AEC
end
