module

public import AEC.Section7.Infra_72
public import AEC.Section7.GeneralPackage
public import AEC.Section6.infra_general_tail_closed_under_subclass
public import AEC.Section7.GeneralVocabulary
public import AEC.Section6.infra_613s_trans
public import AEC.Section7.Infra_79s_s0_b
public import AEC.Section7.Infra_79s_s0_a
public import AEC.Section7.Infra_713s_s0_Part1
public import AEC.Section6.GaloisCrossLevel
public import AEC.Section6.Infra_610s_b_b
public import AEC.Section6.Results
public import AEC.Section5.EligibleSubclass

@[expose] public section
/-! ### From infra_72s_mixed_answer -/
section
/-!
- result: Lemma 7.2 (second assertion, mixed-level form), arbitrary working scheme
- step: the answer computed in the level-ν sections is the answer in the host of qB
- excerpt: aec.tex 2850 "In the mixed-level case, perform these comparisons at the uniform test bound below the source level. Mixed realization supplies the required sections, and the same argument applies to those diagrams."
- note: piece of `infra_72s_tied_of_isolated_mixed`; scheme form of the last step (`ans`, `d`, `d2`) of the single-model `infra_72_tied_of_isolated_mixed`. Not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Lemma 7.2 mixed, the answer carried back.** With the sections `A → B₀ → B` and
`C → host(qB)` of `infra_72s_mixed_ext`, the anchored joint of the tuple `val'` of `C` with a
query `Z₁` of `B₀` has the diagram of the anchored joint of `qB` with the pushed query `Z`. -/
theorem infra_72s_mixed_answer {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A B₀ C : W.Object ν hν} {B : W.Object μ hμ}
    (j : SystemArrow K S (W.asSystem hν B₀) (W.asSystem hμ B))
    (q : GaloisTypeRep K S W hν A) (qB : GaloisTypeRep K S W hμ B) (eB : q.idx ≃ qB.idx)
    (hidx : #q.idx < ν) (hBν : ν ≤ qB.ν)
    (jC : SystemArrow K S (W.asSystem hν C) (W.asSystem qB.hν qB.host))
    (hjC : W.permitted (X := C) (Y := qB.host) jC)
    (inc' : SystemArrow K S (W.asSystem hν B₀) (W.asSystem hν C))
    (hsq : inc'.comp jC = j.comp qB.incl)
    (val' : qB.idx → Occurrence K S (W.asSystem hν C))
    (hval : ∀ k, jC.mapOcc (val' k) = qB.val k)
    {ι : Type u} (hι : #ι < ν)
    (Z : ι → Occurrence K S (W.asSystem hμ B))
    (Z₁ : ι → Occurrence K S (W.asSystem hν B₀))
    (hZ : ∀ k, j.mapOcc (Z₁ k) = Z k)
    (Z0 : ι → Occurrence K S (W.asSystem hν A))
    (ans : W.DiagramEq (X := q.host) (Y := C) (typeJoint (p := q) Z0)
      (infra_612_anchored eB inc' val' Z₁)) :
    W.DiagramEq (X := q.host) (Y := qB.host) (typeJoint (p := q) Z0)
      (infra_612_anchored eB qB.incl qB.val Z) := by
  have hcard : #(q.idx ⊕ ι) < ν := by
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt (W.eligible_infinite ν hν) hidx hι
  have hp := W.diagram_preserved C qB.host jC hjC
    (infra_612_anchored eB inc' val' Z₁) hcard (hcard.trans_le hBν)
  have hpush : (fun t => (⟨(infra_612_anchored eB inc' val' Z₁ t).1,
      jC.onVertex _ (infra_612_anchored eB inc' val' Z₁ t).2⟩ :
        Occurrence K S (W.asSystem qB.hν qB.host))) =
      infra_612_anchored eB qB.incl qB.val Z := by
    funext t
    rcases t with k | k
    · exact hval (eB k)
    · have hs := DFunLike.congr_fun (congrArg (fun g => g.onVertex (Z₁ k).1) hsq) (Z₁ k).2
      show _ = (⟨(Z k).1, qB.incl.onVertex (Z k).1 (Z k).2⟩ :
        Occurrence K S (W.asSystem qB.hν qB.host))
      rw [← hZ k]
      exact congrArg (fun y => (⟨(Z₁ k).1, y⟩ : Occurrence K S (W.asSystem qB.hν qB.host))) hs
  rw [hpush] at hp
  exact W.diagram_trans _ _ _ _ _ _ ans hp

end
end AEC
end

/-! ### From infra_72s_mixed_ext -/
section
/-!
- result: Lemma 7.2 (second assertion, mixed-level form), arbitrary working scheme
- step: the hypothesis tp(u, c/A)-extension read in level-ν sections
- excerpt: aec.tex 2850 "In the mixed-level case, perform these comparisons at the uniform test bound below the source level. Mixed realization supplies the required sections, and the same argument applies to those diagrams."
- note: piece of `infra_72s_tied_of_isolated_mixed`; scheme form of `infra_72_ext_factor` composed with the level-ν realization of `infra_78_same_level_realization`. Not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Lemma 7.2 mixed, the extension hypothesis in the sections.** `A → B₀ → B` factors `f`
with `B₀` at the level `ν` of `A`, and `C` (level `ν`) is a section of the host of `qB`
receiving `B₀` and the tuple. If `qB` restricted along `f` has the type of `q`, then the tuple
`val'` of `C`, read over `B₀` and restricted along `A → B₀`, has the type of `q`. -/
theorem infra_72s_mixed_ext {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A B₀ C : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f)
    (f₀ : SystemArrow K S (W.asSystem hν A) (W.asSystem hν B₀))
    (hf₀ : W.permitted (X := A) (Y := B₀) f₀)
    (j : SystemArrow K S (W.asSystem hν B₀) (W.asSystem hμ B))
    (hcomp : f₀.comp j = f)
    (q : GaloisTypeRep K S W hν A) (qB : GaloisTypeRep K S W hμ B) (eB : q.idx ≃ qB.idx)
    (jC : SystemArrow K S (W.asSystem hν C) (W.asSystem qB.hν qB.host))
    (hjC : W.permitted (X := C) (Y := qB.host) jC)
    (inc' : SystemArrow K S (W.asSystem hν B₀) (W.asSystem hν C))
    (hinc' : W.permitted (X := B₀) (Y := C) inc')
    (hsq : inc'.comp jC = j.comp qB.incl)
    (val' : qB.idx → Occurrence K S (W.asSystem hν C))
    (hval : ∀ k, jC.mapOcc (val' k) = qB.val k)
    (hExt : SameGaloisType q (qB.restrict f hf) eB (Equiv.refl qB.idx)) :
    SameGaloisType q
      ((⟨ν, hν, C, inc', hinc', qB.idx, val'⟩ : GaloisTypeRep K S W hν B₀).restrict f₀ hf₀)
      eB (Equiv.refl qB.idx) := by
  rcases hExt with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, hv⟩
  refine ⟨ρ, hρ, top, f1, jC.comp f2, hf1, W.comp jC f2 hjC hf2, fun v => ?_, fun k => ?_⟩
  · have h1 := hc v
    have hs := congrArg (fun g => g.onVertex v) hsq
    have hj := congrArg (fun g => g.onVertex v) hcomp
    simp only [SystemArrow.comp, GaloisTypeRep.restrict] at h1 hs hj ⊢
    rw [h1, ← hj]
    ext x
    have := DFunLike.congr_fun hs (f₀.onVertex v x)
    simp only [Language.Embedding.comp_apply] at this
    exact congrArg (fun y => f2.onVertex v y) this.symm
  · refine (hv k).trans ?_
    change (⟨(qB.val k).1, f2.onVertex (qB.val k).1 (qB.val k).2⟩ :
      Occurrence K S (W.asSystem hρ top)) = ⟨(val' k).1, f2.onVertex _ (jC.onVertex _ (val' k).2)⟩
    rw [← hval k]
    rfl

end
end AEC
end

/-! ### From infra_72s_mixed_marg -/
section
/-!
- result: Lemma 7.2 (second assertion, mixed-level form), arbitrary working scheme
- step: the hypothesis tp(u/B) = tp(u/A)_{B^fr} read in the level-ν sections
- excerpt: aec.tex 2850 "In the mixed-level case, perform these comparisons at the uniform test bound below the source level. Mixed realization supplies the required sections, and the same argument applies to those diagrams."
- note: piece of `infra_72s_tied_of_isolated_mixed`; scheme form of `infra_72_tiedFree_restrict_factor` composed with the level-ν realization (`hMT` of the single-model `infra_72_tied_of_isolated_mixed`). Not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Lemma 7.2 mixed, the marginal hypothesis in the sections.** With the sections
`A → B₀ → B` and `C → host(qB)` of `infra_72s_mixed_ext`, if the `u`-marginal of `qB` is a mixed
tied-free extension of that of `q` along `f`, the `u`-marginal of the tuple `val'` of `C` over
`B₀` is a same-level tied-free extension of that of `q` along `f₀`. -/
theorem infra_72s_mixed_marg {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    (hνμ : ν ≤ μ) {A B₀ C : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (f₀ : SystemArrow K S (W.asSystem hν A) (W.asSystem hν B₀))
    (j : SystemArrow K S (W.asSystem hν B₀) (W.asSystem hμ B))
    (hj : W.permitted (X := B₀) (Y := B) j)
    (hcomp : f₀.comp j = f)
    (q : GaloisTypeRep K S W hν A) (qB : GaloisTypeRep K S W hμ B) (eB : q.idx ≃ qB.idx)
    {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx)
    (huν : #uIdx < ν) (hBν : ν ≤ qB.ν)
    (jC : SystemArrow K S (W.asSystem hν C) (W.asSystem qB.hν qB.host))
    (hjC : W.permitted (X := C) (Y := qB.host) jC)
    (inc' : SystemArrow K S (W.asSystem hν B₀) (W.asSystem hν C))
    (hinc' : W.permitted (X := B₀) (Y := C) inc')
    (hsq : inc'.comp jC = j.comp qB.incl)
    (val' : qB.idx → Occurrence K S (W.asSystem hν C))
    (hval : ∀ k, jC.mapOcc (val' k) = qB.val k)
    (hMarg : General.IsTiedFreeMixed f (q.marginal e)
      (qB.marginal (eB.symm.trans e)) (Equiv.refl uIdx)) :
    General.IsTiedFreeMixed f₀ (q.marginal e)
      ((⟨ν, hν, C, inc', hinc', qB.idx, val'⟩ : GaloisTypeRep K S W hν B₀).marginal
        (eB.symm.trans e)) (Equiv.refl uIdx) := by
  intro seq ι Z Z0 hlong hιτ hιν hmv
  have hcard : #(uIdx ⊕ ι) < ν := by
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt (W.eligible_infinite ν hν) huν hιν
  have hmv' : General.infra_78_isMoveMixed f seq (General.pushParams j Z) Z0 := by
    intro i
    have hp := W.diagram_preserved B₀ B j hj
      (seqJoint (fun k => ⟨(seq.family i k).1, f₀.onVertex (seq.family i k).1
        (seq.family i k).2⟩) Z) hcard (hcard.trans_le hνμ)
    have hpush : (fun t => (⟨(seqJoint (fun k => ⟨(seq.family i k).1,
        f₀.onVertex (seq.family i k).1 (seq.family i k).2⟩) Z t).1,
        j.onVertex _ (seqJoint (fun k => ⟨(seq.family i k).1,
        f₀.onVertex (seq.family i k).1 (seq.family i k).2⟩) Z t).2⟩ :
          Occurrence K S (W.asSystem hμ B))) =
        seqJoint (fun k => ⟨(seq.family i k).1, f.onVertex (seq.family i k).1
          (seq.family i k).2⟩) (General.pushParams j Z) := by
      funext t
      rcases t with k | k
      · rw [← hcomp]; rfl
      · rfl
    rw [hpush] at hp
    exact W.diagram_trans _ _ _ _ _ _ (hmv i) hp
  have d1 := hMarg seq (General.pushParams j Z) Z0 hlong hιτ hιν hmv'
  have hp := W.diagram_preserved C qB.host jC hjC
    (infra_612_anchored (Equiv.refl uIdx) inc'
      (fun i => val' ((eB.symm.trans e).symm (Sum.inl i))) Z) hcard (hcard.trans_le hBν)
  have hpush : (fun t => (⟨(infra_612_anchored (Equiv.refl uIdx) inc'
      (fun i => val' ((eB.symm.trans e).symm (Sum.inl i))) Z t).1,
      jC.onVertex _ (infra_612_anchored (Equiv.refl uIdx) inc'
      (fun i => val' ((eB.symm.trans e).symm (Sum.inl i))) Z t).2⟩ :
        Occurrence K S (W.asSystem qB.hν qB.host))) =
      infra_612_anchored (Equiv.refl uIdx) qB.incl
        (fun i => qB.val ((eB.symm.trans e).symm (Sum.inl i))) (General.pushParams j Z) := by
    funext t
    rcases t with k | k
    · exact hval _
    · have hs := DFunLike.congr_fun (congrArg (fun g => g.onVertex (Z k).1) hsq) (Z k).2
      exact congrArg (fun y => (⟨(Z k).1, y⟩ : Occurrence K S (W.asSystem qB.hν qB.host))) hs
  rw [hpush] at hp
  exact W.diagram_trans _ _ _ _ _ _ d1 (W.diagram_symm _ _ _ _ hp)

end
end AEC
end

/-! ### From infra_72s_mixed_move -/
section
/-!
- result: Lemma 7.2 (second assertion, mixed-level form), arbitrary working scheme
- step: a query from B is read in a level-ν section B₀ of B containing it
- excerpt: aec.tex 2850 "In the mixed-level case, perform these comparisons at the uniform test bound below the source level. Mixed realization supplies the required sections, and the same argument applies to those diagrams."
- note: piece of `infra_72s_tied_of_isolated_mixed`; scheme form of the step `hmv0` of the single-model `infra_72_tied_of_isolated_mixed`. Not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Lemma 7.2 mixed, a sequence-move read in a section.** If `f = f₀ ≫ j` with `B₀` at the
level `ν` of `A` and the query `Z` of `B` comes from `Z₁` in `B₀`, a mixed sequence-move of `Z`
along `f` is a sequence-move of `Z₁` along `f₀`. -/
theorem infra_72s_mixed_move {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    (hνμ : ν ≤ μ) {A B₀ : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (f₀ : SystemArrow K S (W.asSystem hν A) (W.asSystem hν B₀))
    (j : SystemArrow K S (W.asSystem hν B₀) (W.asSystem hμ B))
    (hj : W.permitted (X := B₀) (Y := B) j)
    (hcomp : f₀.comp j = f)
    {q : GaloisTypeRep K S W hν A} (hidx : #q.idx < ν) (seq : ApproximationSequence q)
    {ι : Type u} (hι : #ι < ν)
    (Z : ι → Occurrence K S (W.asSystem hμ B))
    (Z₁ : ι → Occurrence K S (W.asSystem hν B₀))
    (hZ : ∀ k, j.mapOcc (Z₁ k) = Z k)
    (Z0 : ι → Occurrence K S (W.asSystem hν A))
    (hmove : General.infra_78_isMoveMixed f seq Z Z0) :
    General.infra_78_isMoveMixed f₀ seq Z₁ Z0 := by
  intro i
  have hcard : #(q.idx ⊕ ι) < ν := by
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt (W.eligible_infinite ν hν) hidx hι
  have hp := W.diagram_preserved B₀ B j hj
    (seqJoint (fun k => ⟨(seq.family i k).1, f₀.onVertex (seq.family i k).1
      (seq.family i k).2⟩) Z₁) hcard (hcard.trans_le hνμ)
  have hpush : (fun t => (⟨(seqJoint (fun k => ⟨(seq.family i k).1, f₀.onVertex (seq.family i k).1
      (seq.family i k).2⟩) Z₁ t).1, j.onVertex _ (seqJoint (fun k => ⟨(seq.family i k).1,
      f₀.onVertex (seq.family i k).1 (seq.family i k).2⟩) Z₁ t).2⟩ :
        Occurrence K S (W.asSystem hμ B))) =
      seqJoint (fun k => ⟨(seq.family i k).1, f.onVertex (seq.family i k).1
        (seq.family i k).2⟩) Z := by
    funext t
    rcases t with k | k
    · rw [← hcomp]; rfl
    · exact hZ k
  rw [hpush] at hp
  exact W.diagram_trans _ _ _ _ _ _ (hmove i) (W.diagram_symm _ _ _ _ hp)

end
end AEC
end

/-! ### From infra_72s_ret_subclass -/
section
/-!
- result: Lemma 7.2 (same-level), amalgamation and retractions
- source: source/openai-tex/build/sections/06-calculus.tex:249
- step: The retraction tail is an eligible subclass.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- REPAIR OF STUB DECOMPOSITION (not of the paper). aec.tex 2643: "At sufficiently closed
levels, C has amalgamation." `retAmalgamationTail` returns a `Tail`. Its set is the
`testingClosed` class of `general_tail_closed_under` for the testing function of
`general_proposition_6_15`, cut by `labelSup fs < μ` (`eligibleTail` at `succ (labelSup)`).
`infra_general_tail_closed_under_subclass` makes that closure an `EligibleSubclass`, and
`EligibleSubclass.tail` keeps the label cut. The levelwise amalgam and retraction clauses are
those of `retAmalgamationTail`, whose statement is unchanged. -/
theorem infra_72s_ret_subclass {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, ∃ hE : EligibleSubclass W.eligible T, T ⊆ T5 ∧
      ∀ μ (hμ : μ ∈ T), General.AmalgamationAt W (hE.1 hμ) ∧
        ∀ (A B : W.Object μ (hE.1 hμ))
          (incl : SystemArrow K S (W.asSystem (hE.1 hμ) A) (W.asSystem (hE.1 hμ) B)),
          W.permitted (X := A) (Y := B) incl →
            Nonempty (ApproximateRetraction K S W (hE.1 hμ) A B incl) := by
  classical
  obtain ⟨fs, ⟨G⟩⟩ := General.general_presentationData_F W hW
  obtain ⟨C⟩ := general_levelClosure W hW T5 hT5
  obtain ⟨g, hg⟩ := General.general_lemma_6_5_testing hW.core C fs G
  obtain ⟨T0, hE0, hT0C, hTg⟩ :=
    General.infra_general_tail_closed_under_subclass hT5 C g
  let α := Order.succ (General.labelSup fs)
  let T := eligibleTail T0 α
  have hE : EligibleSubclass W.eligible T := hE0.tail α
  refine ⟨T, hE, fun μ hμ => (hT0C hμ.1).1, ?_⟩
  intro μ hμ
  have hμT0 : μ ∈ T0 := hμ.1
  have hlabLt : General.labelSup fs < μ := (Order.lt_succ _).trans_le hμ.2
  have hel : μ ∈ W.eligible := hE.1 hμ
  have hμinf := W.eligible_infinite μ hel
  have := S.vertexFinite
  have hlab (v : S.Vertex) : #(fs.Lab v) < μ :=
    (le_ciSup (f := fun v => #(fs.Lab v)) (Set.finite_range _).bddAbove v).trans_lt hlabLt
  have hR := retWell_card hμinf
  have : Fact (IsPadded (RetWell μ)) := ⟨ret_padded _⟩
  let Pobj := G.pres hel (RetWell μ) hR
  have h0 : #PEmpty.{u + 1} < μ := by rw [mk_eq_zero]; exact aleph0_pos.trans_le hμinf
  let cut (i : lvlOrder μ) := missedBlocks μ i
  let inc (i : lvlOrder μ) := OrderEmbedding.subtype (· ∈ cut i)
  have hcut (i : lvlOrder μ) : #(cut i) = μ := compl_card hμinf i
  have ne (i : lvlOrder μ) : Nonempty ↥(cut i) :=
    mk_ne_zero_iff.mp (by rw [hcut]; exact (aleph0_pos.trans_le hμinf).ne')
  have pad (i : lvlOrder μ) : Fact (IsPadded ↥(cut i)) := ⟨ret_padded _⟩
  have embed (i : lvlOrder μ) :
      ∀ (B : W.Object μ hel)
        (f : SystemArrow K S (W.asSystem hel (G.pres hel ↥(cut i) (hcut i)))
          (W.asSystem hel B)),
        W.permitted (X := G.pres hel ↥(cut i) (hcut i)) (Y := B) f →
        ∃ g0 : SystemArrow K S (W.asSystem hel B) (W.asSystem hel Pobj),
          W.permitted (X := B) (Y := Pobj) g0 ∧
          ∀ v x, g0.onVertex v (f.onVertex v (G.e hel ↥(cut i) (hcut i) v x)) =
            G.e hel (RetWell μ) hR v ((W.template.onOrder (inc i)).onVertex v x) := by
    intro B f hf
    haveI : Nonempty ↥(cut i) := ne i
    haveI : Fact (IsPadded ↥(cut i)) := pad i
    obtain ⟨strip, V, hs, hsc, hV, hd, hc, hds⟩ := retWell_strips hμinf i
    obtain ⟨Tw, hTw, hfr⟩ := infra_615_stripTower_of_strip ↥(cut i) (hcut i) (RetWell μ)
      (inc i) strip V hR hs hsc hV hd hc hds
    haveI : ∀ n, Fact (IsPadded ↥(Tw.X n)) := fun n =>
      ⟨G.adm_mono ↥(cut i) _ Fact.out (Tw.bse n) ((Tw.card n).trans Tw.card_base.symm)⟩
    have hfresh : ∀ n, IsPadded ↥(Tw.X (n + 1) \ Tw.X n) := fun n => by
      rw [hfr n]
      refine G.adm_mono ↥(∅ ∪ V n) ↥(V n) (ret_padded _) ?_ ?_
      · exact OrderEmbedding.ofStrictMono (fun x => ⟨x.1, by simpa using x.2⟩)
          (fun _ _ h => h)
      · simp
    obtain ⟨g0, hg0, hcomm⟩ := General.general_615_tower_exhaust hW.core C (hT0C hμT0)
      (hTg μ hμT0).1 hlab G (hg hel) (hTg μ hμT0).2 Tw hfresh hR f hf
    refine ⟨g0, hg0, ?_⟩
    intro v x
    rw [hTw] at hcomm
    exact hcomm v x
  constructor
  · intro A B D f g hf hg
    let i := Classical.arbitrary (lvlOrder μ)
    let U := G.pres hel ↥(cut i) (hcut i)
    obtain ⟨φ, hφ, -⟩ := (W.diagram_iso U A _ _ h0).1 (W.diagram_empty U A)
    have hp := W.structural_iso U A φ hφ
    obtain ⟨l, hl, hlf⟩ := embed i B (φ.comp f) (W.comp _ _ hp hf)
    obtain ⟨r, hr, hrg⟩ := embed i D (φ.comp g) (W.comp _ _ hp hg)
    refine ⟨Pobj, l, r, hl, hr, SystemArrow.ext (fun v => ?_)⟩
    ext x
    obtain ⟨y, rfl⟩ := (W.isStructIso_bijective U A φ hφ v).surjective x
    obtain ⟨z, rfl⟩ := (G.e hel ↥(cut i) (hcut i) v).surjective y
    exact (hlf v z).trans (hrg v z).symm
  intro A B incl hincl
  obtain ⟨ψ, hψ, -⟩ := (W.diagram_iso Pobj A _ _ h0).1 (W.diagram_empty Pobj A)
  let val (v : S.Vertex) (t : EMTerm (fs.Lab v) (fs.arity v) (RetWell μ)) :=
    ψ.onVertex v (G.e hel (RetWell μ) hR v (fs.realize v t))
  have one (i : lvlOrder μ) : ∃ r : SystemArrow K S (W.asSystem hel B) (W.asSystem hel A),
      W.permitted (X := B) (Y := A) r ∧
      ∀ v t, termSupport t ⊆ missedBlocks μ i →
        r.onVertex v (incl.onVertex v (val v t)) = val v t := by
    let Cset := cut i
    let emb := inc i
    have hC := hcut i
    haveI : Nonempty ↥Cset := ne i
    haveI : Fact (IsPadded ↥Cset) := pad i
    obtain ⟨j, hj, hjv⟩ := G.arrow hel hel ↥Cset (RetWell μ) emb hC hR
    let f := SystemArrow.comp j (SystemArrow.comp ψ incl)
    have hf := W.comp j (SystemArrow.comp ψ incl) hj
      (W.comp ψ incl (W.structural_iso Pobj A ψ hψ) hincl)
    obtain ⟨g0, hg0, hfix⟩ := embed i B f hf
    refine ⟨SystemArrow.comp g0 ψ, W.comp g0 ψ hg0 (W.structural_iso Pobj A ψ hψ), ?_⟩
    intro v t ht
    let y := fs.realize v (t.restrict Cset ht)
    have hy : (W.template.onOrder emb).onVertex v y = fs.realize v t := by
      unfold y
      rw [fs.realize_map]
      exact congrArg (fs.realize v) (t.along_restrict Cset ht)
    have hjy := hjv v y
    rw [hy] at hjy
    have h := hfix v y
    change g0.onVertex v (incl.onVertex v (ψ.onVertex v
      (j.onVertex v (G.e hel ↥Cset hC v y)))) = _ at h
    rw [hjy, hy] at h
    exact congrArg (ψ.onVertex v) h
  choose r hr hfix using one
  refine ⟨⟨lvlOrder μ, mk_lvlOrder hμinf, r, hr, ?_⟩⟩
  intro a
  obtain ⟨x, hx⟩ := (W.isStructIso_bijective Pobj A ψ hψ a.1).surjective a.2
  obtain ⟨t, ht⟩ := fs.realize_surjective a.1 ((G.e hel (RetWell μ) hR a.1).symm x)
  have hva : val a.1 t = a.2 := by simp [val, ht, hx]
  change Set.Finite {i | (r i).onVertex a.1 (incl.onVertex a.1 a.2) ≠ a.2}
  apply (Set.finite_range (fun k => blockOf (t.pos k))).subset
  intro i hi
  by_contra hmiss
  have hs : termSupport t ⊆ missedBlocks μ i := by
    rintro _ ⟨k, rfl⟩ hk
    exact hmiss ⟨k, hk⟩
  exact hi (by simpa only [hva] using hfix i a.1 t hs)

end
end AEC
end

/-! ### From infra_72s_tiedFree_restrict_factor -/
section
/-!
- result: Lemma 7.2 (mixed-level form)
- source: source/openai-tex/build/sections/07-isolation.tex:64-73
- step: A mixed tied-free extension restricts along an intermediate base.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- General port of `infra_72_tiedFree_restrict_factor`. If `f : A → B` factors as
`A → A' → B` with levels `ν ≤ ν' ≤ μ`, a mixed tied-free extension over `B` read back
over `A'` is a mixed tied-free extension along `A → A'`. Not a paper statement: the
single-model lemma is an internal step, with `ν' = ν`. -/
theorem infra_72s_tiedFree_restrict_factor {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} {W : WorkingScheme K S}
    {ν ν' μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hν' : ν' ∈ W.eligible}
    {hμ : μ ∈ W.eligible} (hνν' : ν ≤ ν') (hν'μ : ν' ≤ μ)
    {A : W.Object ν hν} {A' : W.Object ν' hν'} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (_hf : W.permitted (X := A) (Y := B) f)
    (f₀ : SystemArrow K S (W.asSystem hν A) (W.asSystem hν' A'))
    (_hf₀ : W.permitted (X := A) (Y := A') f₀)
    (j : SystemArrow K S (W.asSystem hν' A') (W.asSystem hμ B))
    (hj : W.permitted (X := A') (Y := B) j)
    (hcomp : SystemArrow.comp f₀ j = f)
    (q : GaloisTypeRep K S W hν A) (qB : GaloisTypeRep K S W hμ B)
    (eB : q.idx ≃ qB.idx) (hidx : #q.idx < ν)
    (hT : General.IsTiedFreeMixed f q qB eB) :
    General.IsTiedFreeMixed f₀ q (qB.restrict j hj) eB := by
  intro seq ι Z Z0 hlong hιτ hιν hmv
  have hcard : #(q.idx ⊕ ι) < ν := by
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt (W.eligible_infinite ν hν) hidx hιν
  have hmv' : General.infra_78_isMoveMixed f seq (General.pushParams j Z) Z0 := by
    intro i
    let src := seqJoint
      (fun k => (⟨(seq.family i k).1, f₀.onVertex (seq.family i k).1 (seq.family i k).2⟩ :
        Occurrence K S (W.asSystem hν' A'))) Z
    have hp := W.diagram_preserved A' B j hj src
      (hcard.trans_le hνν') (hcard.trans_le (hνν'.trans hν'μ))
    have himg : (fun t => (⟨(src t).1, j.onVertex (src t).1 (src t).2⟩ :
        Occurrence K S (W.asSystem hμ B))) =
        seqJoint (fun k => (⟨(seq.family i k).1,
          f.onVertex (seq.family i k).1 (seq.family i k).2⟩ :
          Occurrence K S (W.asSystem hμ B))) (General.pushParams j Z) := by
      funext t
      cases t with
      | inl k =>
        change (⟨(seq.family i k).1, j.onVertex _ (f₀.onVertex _ (seq.family i k).2)⟩ :
          Occurrence K S (W.asSystem hμ B)) =
          ⟨(seq.family i k).1, f.onVertex _ (seq.family i k).2⟩
        exact Sigma.ext rfl (heq_of_eq (congrFun (congrArg (fun g => g.onVertex (seq.family i k).1)
          hcomp) (seq.family i k).2))
      | inr t => rfl
    rw [himg] at hp
    exact W.diagram_trans A A' B _ _ _ (hmv i) hp
  have T := hT seq (General.pushParams j Z) Z0 hlong hιτ hιν hmv'
  refine infra_613s_diagramEq_of_eq T (fun _ => rfl) ?_
  intro t
  cases t with
  | inl i => rfl
  | inr t =>
    change (⟨(Z t).1, (SystemArrow.comp j qB.incl).onVertex (Z t).1 (Z t).2⟩ :
      Occurrence K S (W.asSystem qB.hν qB.host)) =
      ⟨(Z t).1, qB.incl.onVertex (Z t).1 (j.onVertex (Z t).1 (Z t).2)⟩
    rfl

end
end AEC
end

/-! ### From infra_72s_tied_of_isolated_mixed -/
section
/-!
- result: Lemma 7.2 (second assertion, mixed-level form), arbitrary working scheme
- source: source/openai-tex/build/sections/07-isolation.tex:55-62
- step: "The second assertion also holds when A is at a smaller eligible level than B, provided
  (u, c) and the required uniform bounds are below the level of A."
- excerpt: "Suppose A ≤ B, q = tp(u, c/A) is isolated relative to u, and an actual coupling over B
  satisfies tp(u/B) = tp(u/A)_{B^fr}. Then tp(u, c/B) = q_{B^fr}."
- note: same-level any-scheme form is `infra_72_tied_of_isolated_scheme` (proved); single-model
  mixed form is `infra_72_tied_of_isolated_mixed` (proved). Needed by Lemma 8.2 (aec.tex 3329
  "Their joint types with the marks lift freely by the mixed-level form of Lemma 7.2").
- proof (aec.tex 2850 "In the mixed-level case, perform these comparisons at the uniform test
  bound below the source level. Mixed realization supplies the required sections, and the same
  argument applies to those diagrams."): per query `Z` of `B`, a level-`ν` section `B₀` of `B`
  containing `f(A)` and `Z`, and a level-`ν` section `C` of the host of `qB` containing `B₀` and
  the tuple (`infra_79s_tuple_section`, the downward Löwenheim–Skolem clause of the working
  package); the hypotheses read in the sections (`infra_72s_mixed_ext`, `infra_72s_mixed_marg`,
  `infra_72s_mixed_move`); the same-level `infra_72_tied_of_isolated_scheme` at `ν`; the answer
  carried back along `C → host(qB)` (`infra_72s_mixed_answer`). Port of the single-model
  `infra_72_tied_of_isolated_mixed` (`infra_72_level_hull`, `infra_78_same_level_realization`).
  Interpretation of the proof route ("the required sections" read as level-`ν` sections of `B`
  and of the host of `qB`), not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Lemma 7.2(2), mixed-level form, any working scheme** (aec.tex 2830). Same shape as
`infra_72_tied_of_isolated_scheme` with `ν ≤ μ` in place of `ν = μ`; both levels sufficiently
closed, the tuple below the smaller level ("provided (u, c) and the required uniform bounds are
below the level of A"). -/
theorem infra_72s_tied_of_isolated_mixed {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalInUnboundedlyMany K]
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ _hT : EligibleSubclass R T,
      ∀ {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
        (A : W.Object ν hν) (B : W.Object μ hμ)
        (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
        (hf : W.permitted (X := A) (Y := B) f)
        (q : GaloisTypeRep K S W hν A) (qB : GaloisTypeRep K S W hμ B)
        (eB : q.idx ≃ qB.idx) {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx),
        ν ≤ μ → ν ∈ T → μ ∈ T →
        #q.idx < ν → q.ν = ν → qB.ν = μ →
        IsRelativelyIsolated q e →
        SameGaloisType q (qB.restrict f hf) eB (Equiv.refl qB.idx) →
        AEC.General.IsTiedFreeMixed f (q.marginal e)
          (qB.marginal (eB.symm.trans e)) (Equiv.refl uIdx) →
        AEC.General.IsTiedFreeMixed f q qB eB := by
  obtain ⟨T, hT, hsame⟩ := infra_72_tied_of_isolated_scheme W hW R hR
  refine ⟨T, hT, ?_⟩
  intro ν μ hν hμ A B f hf q qB eB uIdx cIdx e hνμ hνT hμT hidx hq hB hIso hExt hMarg seq ι Z Z0
    hlong hιτ hιν hmove
  have hqBidx : #qB.idx < ν := by rw [← Cardinal.mk_congr eB]; exact hidx
  have huν : #uIdx < ν := by
    refine lt_of_le_of_lt ?_ hidx
    exact Cardinal.mk_le_of_injective (f := fun i : uIdx => e.symm (Sum.inl i))
      (fun a b h => Sum.inl.inj (e.symm.injective h))
  have hBν : ν ≤ qB.ν := by rw [hB]; exact hνμ
  obtain ⟨B₀, j, f₀, Z₁, hj, hf₀, hcomp, hZ⟩ :=
    infra_79s_tuple_section hW B f hf Z hνμ hιν.le
  obtain ⟨C, jC, inc', val', hjC, hinc', hsq, hval⟩ :=
    infra_79s_tuple_section hW qB.host (j.comp qB.incl) (W.comp j qB.incl hj qB.incl_arrow)
      qB.val hBν hqBidx.le
  let r' : GaloisTypeRep K S W hν B₀ := ⟨ν, hν, C, inc', hinc', qB.idx, val'⟩
  have hExt' := infra_72s_mixed_ext f hf f₀ hf₀ j hcomp q qB eB jC hjC inc' hinc' hsq val'
    hval hExt
  have hMarg' := infra_72s_mixed_marg hνμ f f₀ j hj hcomp q qB eB e huν hBν jC hjC inc'
    hinc' hsq val' hval hMarg
  have hT0 := hsame (A := A) (B := B₀) f₀ hf₀ q r' eB e rfl hνT hidx hq rfl hIso hExt' hMarg'
  have hmv0 := infra_72s_mixed_move hνμ f f₀ j hj hcomp hidx seq hιν Z Z₁ hZ Z0 hmove
  have ans := hT0 seq Z₁ Z0 hlong hιτ hιν hmv0
  exact infra_72s_mixed_answer j q qB eB hidx hBν jC hjC inc' hsq val' hval hιν Z Z₁ hZ Z0 ans

end
end AEC
end

/-! ### From infra_72s_mi_over_A -/
section
/-!
- result: Lemma 7.2 (second assertion, "Moreover" clause, mixed-level form), arbitrary working
  scheme: the competitor read over `A`
- source: source/openai-tex/build/sections/07-isolation.tex:41-43
- step: a competitor `q''` over `B` with the prescribed marginal on `u` (`tp(u/B)`) and the same
  diagram over the pushed fragment `f Z` is, read over `A`, the type `q` (2812 "tp(u'/A) = p and
  D(u', c', Z) = D(u, c, Z) ⇒ q' = q", applied over `A`).
- plan (steps (a)-(c) of the single-model `infra_72_mixed_level`): (a) the marginal over `A`:
  restrict the marginal identity over `B` along `f` and chain with `hExt` (cross-level
  transitivity `infra_79s_galois_trans`); (b) the diagram over `Z`: `hExt` and the hypothesis on
  `f Z`; (c) a level-`ν` copy of the read competitor (`infra_713s_level_copy`) is identified with
  `q` by the isolation of `q`, and the identification is carried to the read competitor by the
  testing theorem across levels (`infra_79s_id_testing`).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Marginals of a Galois identification (any scheme; single-model `infra_72_sgt_marginal`). -/
theorem infra_72s_sgt_marginal {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {ν : Cardinal.{u}} {hν : ν ∈ W.eligible} {A : W.Object ν hν}
    {t1 t2 : GaloisTypeRep K S W hν A} {ι : Type u} {e1 : t1.idx ≃ ι} {e2 : t2.idx ≃ ι}
    (h : SameGaloisType t1 t2 e1 e2) {uIdx cIdx : Type u} (E : ι ≃ uIdx ⊕ cIdx) :
    SameGaloisType (t1.marginal (e1.trans E)) (t2.marginal (e2.trans E))
      (Equiv.refl uIdx) (Equiv.refl uIdx) := by
  rcases h with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, hv⟩
  exact ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, fun k => hv (E.symm (Sum.inl k))⟩

/-- Restriction of a Galois identification along a base arrow (any scheme). -/
theorem infra_72s_sgt_restrict {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {A : W.Object μ hμ} {B : W.Object ν hν}
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hν B))
    (hf : W.permitted (X := A) (Y := B) f)
    {t1 t2 : GaloisTypeRep K S W hν B} {ι : Type u}
    {e1 : t1.idx ≃ ι} {e2 : t2.idx ≃ ι} (h : SameGaloisType t1 t2 e1 e2) :
    SameGaloisType (t1.restrict f hf) (t2.restrict f hf) e1 e2 := by
  rcases h with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩
  refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, fun v => ?_, hval⟩
  exact congrArg (fun φ => φ.comp (f.onVertex v)) (hcomm v)

/-- Diagram equality transported along pointwise equal lists (any scheme). -/
theorem infra_72s_dEq_congr {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {α : Type u} {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {hν : ν ∈ W.eligible} {X : W.Object μ hμ} {Y : W.Object ν hν}
    {xs xs' : α → Occurrence K S (W.asSystem hμ X)}
    {ys ys' : α → Occurrence K S (W.asSystem hν Y)}
    (h : W.DiagramEq (X := X) (Y := Y) xs ys) (hx : ∀ t, xs t = xs' t)
    (hy : ∀ t, ys t = ys' t) : W.DiagramEq (X := X) (Y := Y) xs' ys' := by
  have e1 : xs = xs' := funext hx
  have e2 : ys = ys' := funext hy
  subst e1
  subst e2
  exact h


end
end AEC
end

/-! ### From infra_72s_mixed_isolated -/
section
/-!
- result: Lemma 7.2 (second assertion, "Moreover" clause, mixed-level form), arbitrary working
  scheme
- source: source/openai-tex/build/sections/07-isolation.tex:64-69
- step: "Moreover this type is isolated relative to u, using the same isolating fragment as q.
  The second assertion also holds when A is at a smaller eligible level than B, provided (u, c)
  and the required uniform bounds are below the level of A."
- note: single-model form is the second conjunct of `infra_72_mixed_level` (proved,
  AEC/Section7/Lemma72Mixed.lean); the first conjunct's any-scheme form is
  `infra_72s_tied_of_isolated_mixed` (proved). Hypotheses are exactly those of
  `infra_72s_tied_of_isolated_mixed`, with the isolating fragment `Z` named. Needed by Lemma 8.2
  (aec.tex 3329 "Those lists compute the transported types").
- plan (port of `infra_72_mixed_level`, steps (a)-(e)): a competitor `q''` over `B` with the
  mark marginal and the diagram over `f Z` is read over `A` (marginal over `A` from the tied
  marginal; diagram over `Z` from `hExt`), realized at level `ν`, identified with `q` by the
  isolation of `q`; then `q''` is also the tied free lift (`infra_72s_tied_of_isolated_mixed`)
  and Theorem 6.10 uniqueness (`infra_610s_unique`) identifies `q''` with `qB`.
- assembled: steps (a)-(c) are the stub `infra_72s_mi_over_A`; (d) the competitor's marginal is
  tied free (`infra_79s_tiedFreeMixed_right_congr`); (e) both are tied free lifts of `q`
  (`infra_72s_tied_of_isolated_mixed`), identified by `infra_610s_unique`. Not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_72s_mixed_isolated {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalInUnboundedlyMany K]
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ _hT : EligibleSubclass R T,
      ∀ {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
        (A : W.Object ν hν) (B : W.Object μ hμ)
        (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
        (hf : W.permitted (X := A) (Y := B) f)
        (q : GaloisTypeRep K S W hν A) (qB : GaloisTypeRep K S W hμ B)
        (eB : q.idx ≃ qB.idx) {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx)
        {wι : Type u} (Z : wι → Occurrence K S (W.asSystem hν A)),
        ν ≤ μ → ν ∈ T → μ ∈ T →
        #q.idx < ν → q.ν = ν → qB.ν = μ →
        IsIsolatingFragment q e Z →
        SameGaloisType q (qB.restrict f hf) eB (Equiv.refl qB.idx) →
        AEC.General.IsTiedFreeMixed f (q.marginal e)
          (qB.marginal (eB.symm.trans e)) (Equiv.refl uIdx) →
        IsIsolatingFragment qB (eB.symm.trans e) (General.pushParams f Z) := by
  have infra_72s_mi_over_A {K : AbstractElementaryClass.{u}}
      {S : SystemShape.{u}} [CategoricalInUnboundedlyMany K]
      (W : WorkingScheme K S) (hW : IsWorkingPackage W)
      (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
      ∃ T, ∃ _hT : EligibleSubclass R T,
        ∀ {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
          (A : W.Object ν hν) (B : W.Object μ hμ)
          (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
          (hf : W.permitted (X := A) (Y := B) f)
          (q : GaloisTypeRep K S W hν A) (qB : GaloisTypeRep K S W hμ B)
          (eB : q.idx ≃ qB.idx) {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx)
          {wι : Type u} (Z : wι → Occurrence K S (W.asSystem hν A)),
          ν ≤ μ → ν ∈ T → μ ∈ T →
          #q.idx < ν → q.ν = ν → qB.ν = μ →
          IsIsolatingFragment q e Z →
          SameGaloisType q (qB.restrict f hf) eB (Equiv.refl qB.idx) →
          ∀ (q'' : GaloisTypeRep K S W hμ B) (e'' : q''.idx ≃ uIdx ⊕ cIdx), q''.ν = μ →
            SameGaloisType (qB.marginal (eB.symm.trans e)) (q''.marginal e'')
              (Equiv.refl uIdx) (Equiv.refl uIdx) →
            W.DiagramEq (X := qB.host) (Y := q''.host)
              (alignJoint (eB.symm.trans e) (typeJoint (p := qB) (General.pushParams f Z)))
              (alignJoint e'' (typeJoint (p := q'') (General.pushParams f Z))) →
            SameGaloisType q (q''.restrict f hf) (e.trans e''.symm) (Equiv.refl _) := by
    classical
    obtain ⟨T1, hT1, hGT⟩ := infra_79s_galois_trans W hW R hR
    have hR1 : EligibleSubclass W.eligible T1 := EligibleSubclass.trans hT1 hR
    obtain ⟨T2, hT2, hIT⟩ := infra_79s_id_testing W hW T1 hR1
    refine ⟨T2, EligibleSubclass.trans hT2 hT1, ?_⟩
    intro ν μ hν hμ A B f hf q qB eB uIdx cIdx e wι Z hνμ hνT hμT hidx hqν hBν hZ hExt
      q'' e'' hν'' hMargB hDEW
    have hν1 : ν ∈ T1 := hT2.1 hνT
    have hμ1 : μ ∈ T1 := hT2.1 hμT
    let qA : GaloisTypeRep K S W hν A := q''.restrict f hf
    have hνinf : ℵ₀ ≤ ν := W.eligible_infinite ν hν
    have hUC : #(uIdx ⊕ cIdx) < ν := by rw [← Cardinal.mk_congr e]; exact hidx
    have huν : #uIdx < ν := by
      refine lt_of_le_of_lt ?_ hUC
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      exact le_self_add
    have hqAidx : #qA.idx < ν := by
      change #q''.idx < ν
      rw [Cardinal.mk_congr e'']
      exact hUC
    have hqBidx : #qB.idx < ν := by rw [← Cardinal.mk_congr eB]; exact hidx
    have hbnd : ∀ {β : Type u}, #β < ν → #((uIdx ⊕ cIdx) ⊕ β) < ν := fun hβ => by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      exact Cardinal.add_lt_of_lt hνinf hUC hβ
    -- (a) the marginal over `A`
    have m1 : SameGaloisType (q.marginal e) ((qB.restrict f hf).marginal (eB.symm.trans e))
        (Equiv.refl uIdx) (Equiv.refl uIdx) := by
      have h := infra_72s_sgt_marginal hExt (eB.symm.trans e)
      have hE : eB.trans (eB.symm.trans e) = e := by
        ext k
        simp
      rw [hE] at h
      exact h
    have m2 : SameGaloisType ((qB.restrict f hf).marginal (eB.symm.trans e)) (qA.marginal e'')
        (Equiv.refl uIdx) (Equiv.refl uIdx) :=
      infra_72s_sgt_restrict f hf hMargB
    have hMargA : SameGaloisType (q.marginal e) (qA.marginal e'')
        (Equiv.refl uIdx) (Equiv.refl uIdx) :=
      hGT ν μ hν1 hμ1 hν hμ hνμ A (q.marginal e) ((qB.restrict f hf).marginal (eB.symm.trans e))
        (qA.marginal e'') (Equiv.refl uIdx) (Equiv.refl uIdx) (Equiv.refl uIdx) hBν
        (by change q.ν ≤ μ; rw [hqν]; exact hνμ) hν''.le huν m1 m2
    -- (b) the diagram over `Z`
    have hWA : W.DiagramEq (X := q.host) (Y := q''.host)
        (alignJoint e (typeJoint (p := q) Z)) (alignJoint e'' (typeJoint (p := qA) Z)) := by
      have hs : #(qB.idx ⊕ wι) < ν := by
        rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
        exact Cardinal.add_lt_of_lt hνinf hqBidx hZ.1
      have d0 := infra_79s_diagramEq_of_sameGalois hExt Z (by rw [hqν]; exact hs)
        (by change #(qB.idx ⊕ wι) < qB.ν; rw [hBν]; exact hs.trans_le hνμ)
      let E : qB.idx ⊕ wι ≃ (uIdx ⊕ cIdx) ⊕ wι :=
        Equiv.sumCongr (eB.symm.trans e) (Equiv.refl wι)
      have d1 := (W.diagram_reindex q.host qB.host E _ _).mp d0
      have d2 := infra_72s_dEq_congr d1
        (xs' := alignJoint e (typeJoint (p := q) Z))
        (ys' := alignJoint (eB.symm.trans e) (typeJoint (p := qB) (General.pushParams f Z)))
        (fun b => by
          cases b with
          | inl k =>
            simp only [E, alignJoint, typeJoint, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
              Sum.map_inl, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
          | inr j => rfl)
        (fun b => by cases b <;> rfl)
      have d3 := W.diagram_trans _ _ _ _ _ _ d2 hDEW
      exact infra_72s_dEq_congr d3 (fun _ => rfl) (fun b => by cases b <;> rfl)
    -- (c) a level-`ν` copy of the read competitor
    obtain ⟨r', er, rr, hr'ν, hrr, hRel⟩ := infra_713s_level_copy hW qA hqAidx.le
    have hTr : ∀ {β : Type u} (Y : β → Occurrence K S (W.asSystem hν A)), #β < ν →
        W.DiagramEq (X := r'.host) (Y := q''.host)
          (alignJoint (er.trans e'') (typeJoint (p := r') Y))
          (alignJoint e'' (typeJoint (p := qA) Y)) := by
      intro β Y hβ
      have hb := hbnd hβ
      have d := W.diagram_preserved r'.host qA.host rr hrr
        (alignJoint (er.trans e'') (typeJoint (p := r') Y)) (by rw [hr'ν]; exact hb)
        (by change _ < q''.ν; rw [hν'']; exact hb.trans_le hνμ)
      refine infra_72s_dEq_congr d (fun _ => rfl) (fun b => ?_)
      rcases b with k | j
      · have h2 := hRel.2 (er.symm (e''.symm k))
        have h3 : qA.val (er (er.symm (e''.symm k))) = qA.val (e''.symm k) :=
          congrArg qA.val (Equiv.apply_symm_apply er _)
        exact (h3.symm.trans h2).symm
      · have h1 := hRel.1 (Y j).1 (Y j).2
        exact congrArg (Sigma.mk (Y j).1) h1
    have hRq : SameGaloisType r' qA er (Equiv.refl qA.idx) := by
      have h := infra_713s_sameGalois_pull hrr hRel (SameGaloisType.refl qA)
      exact h
    have hMr : SameGaloisType (q.marginal e) (r'.marginal (er.trans e''))
        (Equiv.refl uIdx) (Equiv.refl uIdx) := by
      have h := infra_72s_sgt_marginal (SameGaloisType.symm hRq) e''
      exact hGT ν μ hν1 hμ1 hν hμ hνμ A (q.marginal e) (qA.marginal e'')
        (r'.marginal (er.trans e'')) (Equiv.refl uIdx) (Equiv.refl uIdx) (Equiv.refl uIdx) hν''
        (by change q.ν ≤ μ; rw [hqν]; exact hνμ) (by change r'.ν ≤ μ; rw [hr'ν]; exact hνμ)
        huν hMargA h
    have hWr : W.DiagramEq (X := q.host) (Y := r'.host)
        (alignJoint e (typeJoint (p := q) Z)) (alignJoint (er.trans e'') (typeJoint (p := r') Z)) :=
      W.diagram_trans _ _ _ _ _ _ hWA (W.diagram_symm _ _ _ _ (hTr Z hZ.1))
    have hSameR := hZ.2 r' (er.trans e'') hr'ν hMr hWr
    -- the identification carried to the read competitor (testing theorem across levels)
    obtain ⟨τ0, hτ0, hTest⟩ := hIT ν μ hνT hμT hν hμ hνμ (#qA.idx) hqAidx
    let E : qA.idx ≃ q.idx := e''.trans e.symm
    have hQ := hTest A qA q E hν'' hqν le_rfl (fun {β} Y hβ => by
      have hβν : #β < ν := hβ.trans_lt hτ0
      have hb := hbnd hβν
      have dS := infra_79s_diagramEq_of_sameGalois hSameR Y
        (by rw [hqν]; exact hb)
        (by rw [hr'ν]; exact hb)
      have dQ := W.diagram_trans _ _ _ _ _ _ dS (hTr Y hβν)
      let G : (uIdx ⊕ cIdx) ⊕ β ≃ q.idx ⊕ β := Equiv.sumCongr e.symm (Equiv.refl β)
      have dR := W.diagram_symm _ _ _ _ ((W.diagram_reindex q.host q''.host G _ _).mp dQ)
      refine infra_72s_dEq_congr dR (fun b => ?_) (fun b => ?_)
      · rcases b with k | j
        · rfl
        · rfl
      · rcases b with k | j
        · simp only [G, alignJoint, typeJoint, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
            Sum.map_inl, Equiv.symm_symm, Equiv.symm_apply_apply]
        · rfl)
    exact SameGaloisType.unswap_refl (SameGaloisType.symm hQ)
  obtain ⟨T1, hT1, h72⟩ := infra_72s_tied_of_isolated_mixed W hW R hR
  have hR1 : EligibleSubclass W.eligible T1 := EligibleSubclass.trans hT1 hR
  obtain ⟨T2, hT2, hOA⟩ := infra_72s_mi_over_A W hW T1 hR1
  have hR2 : EligibleSubclass W.eligible T2 := EligibleSubclass.trans hT2 hR1
  obtain ⟨T3, hT3, hU⟩ := infra_610s_unique W hW T2 hR2
  refine ⟨T3, EligibleSubclass.trans hT3 (EligibleSubclass.trans hT2 hT1), ?_⟩
  intro ν μ hν hμ A B f hf q qB eB uIdx cIdx e wι Z hνμ hνT hμT hidx hqν hBν hZ hExt hMT
  have hν2 : ν ∈ T2 := hT3.1 hνT
  have hμ2 : μ ∈ T2 := hT3.1 hμT
  have hν1 : ν ∈ T1 := hT2.1 hν2
  have hμ1 : μ ∈ T1 := hT2.1 hμ2
  have huν : #uIdx < ν :=
    (Cardinal.mk_le_of_injective (f := fun i : uIdx => e.symm (Sum.inl i))
      (fun a b h => Sum.inl.inj (e.symm.injective h))).trans_lt hidx
  refine ⟨hZ.1.trans_le hνμ, fun q'' e'' hν'' hMargB hDEW => ?_⟩
  have hExt'' := hOA A B f hf q qB eB e Z hνμ hν2 hμ2 hidx hqν hBν hZ hExt q'' e'' hν''
    hMargB hDEW
  let eB'' : q.idx ≃ q''.idx := e.trans e''.symm
  have he'' : eB''.symm.trans e = e'' := by
    ext k
    simp [eB'']
  have hMT'' : AEC.General.IsTiedFreeMixed f (q.marginal e)
      (q''.marginal (eB''.symm.trans e)) (Equiv.refl uIdx) := by
    rw [he'']
    have H := infra_79s_tiedFreeMixed_right_congr f (q := q.marginal e)
      (qB := qB.marginal (eB.symm.trans e)) (qB' := q''.marginal e'')
      (Equiv.refl uIdx) (Equiv.refl uIdx) hMT
      hMargB huν (hνμ.trans hBν.ge) (hνμ.trans hν''.ge)
    exact (Equiv.refl_trans (Equiv.refl uIdx)) ▸ H
  have hIso : IsRelativelyIsolated q e := IsRelativelyIsolated.of_fragment hZ
  have TB := h72 A B f hf q qB eB e hνμ hν1 hμ1 hidx hqν hBν hIso hExt hMT
  have T'' := h72 A B f hf q q'' eB'' e hνμ hν1 hμ1 hidx hqν hν'' hIso hExt'' hMT''
  obtain ⟨ρ, hρ, top, g1, g2, h1, h2, hc, hv⟩ :=
    hU ν μ hνT hμT hν hμ hνμ f hf q qB q'' eB eB'' hqν hidx hBν hν'' TB T''
  refine ⟨ρ, hρ, top, g1, g2, h1, h2, hc, fun i => ?_⟩
  have hk : e''.symm i = eB''.symm.symm (e.symm i) := by
    simp [eB'']
  have h := hv (e.symm i)
  rw [← hk] at h
  exact h

end
end AEC
end

/-! ### From infra_72s_diagonal -/
section
/-!
- result: Lemma 7.2 (same-level and mixed), at every bound below the level
- source: source/openai-tex/build/sections/08-marked-increments.tex:391
- step: One tail on which Lemma 7.2 applies for every infinite σ below the level.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Same-level Lemma 7.2 at one level `μ`, for tuples of size at most `σ`
(aec.tex 3103, the free-lift clause, and aec.tex 3119, the same isolating fragment).
The index split is `u ⊕ c`, the shape used for `tp(b, u)`.
REPAIR OF STUB DECOMPOSITION (not of the paper): the conclusion is the pair
`isolation_free` and `isolation_restrict` from `general_lemma_7_2`
(`GeneralPackage.lean`). `isolation_free` does not use `#q.idx ≤ σ`. -/
def Lemma72SameLevel {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (σ μ : Cardinal.{u}) : Prop :=
  ∀ (hμ : μ ∈ W.eligible) (A : W.Object μ hμ)
    (q : GaloisTypeRep K S W hμ A) {uIdx cIdx : Type u}
    (e : q.idx ≃ uIdx ⊕ cIdx),
    q.ν = μ → #q.idx ≤ σ → #q.idx < μ →
    IsRelativelyIsolated q e →
    ∀ (B : W.Object μ hμ)
      (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
      (hf : W.permitted (X := A) (Y := B) f)
      (qB : GaloisTypeRep K S W hμ B) (eB : q.idx ≃ qB.idx),
      qB.ν = μ →
      SameGaloisType q (qB.restrict f hf) eB (Equiv.refl qB.idx) →
      IsFreeLift (q.marginal e) (qB.marginal (eB.symm.trans e)) f hf (Equiv.refl uIdx) →
      IsFreeLift q qB f hf eB ∧
        ∃ (wι : Type u) (Z : wι → Occurrence K S (W.asSystem hμ A)),
          IsIsolatingFragment q e Z ∧
            General.IsRestrictIsolatingFragment f hf qB (eB.symm.trans e)
              (General.pushParams f Z)

/-- Mixed Lemma 7.2 for bases at `ν ≤ μ`, tuples of size at most `σ` below `ν`
(aec.tex 3119). -/
def Lemma72Mixed {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (σ ν μ : Cardinal.{u}) : Prop :=
  ∀ (hν : ν ∈ W.eligible) (hμ : μ ∈ W.eligible)
    (A : W.Object ν hν) (B : W.Object μ hμ)
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f)
    (q : GaloisTypeRep K S W hν A) (qB : GaloisTypeRep K S W hμ B)
    (eB : q.idx ≃ qB.idx) {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx)
    {wι : Type u} (Z : wι → Occurrence K S (W.asSystem hν A)),
    ν ≤ μ → #q.idx ≤ σ → #q.idx < ν → q.ν = ν → qB.ν = μ →
    IsIsolatingFragment q e Z →
    SameGaloisType q (qB.restrict f hf) eB (Equiv.refl qB.idx) →
    General.IsTiedFreeMixed f (q.marginal e) (qB.marginal (eB.symm.trans e))
      (Equiv.refl uIdx) →
    General.IsTiedFreeMixed f q qB eB


end
end AEC
end
