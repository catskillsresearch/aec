module

public import AEC.Section7.Infra_72
public import AEC.Section7.Infra_79s_s0_a
public import AEC.Section6.Infra_67s
public import AEC.Section6.infra_613s_trans
public import AEC.Section7.GeneralPackage
public import AEC.Section6.Infra_610s_b_a
public import AEC.Section7.TiedDescent
public import AEC.Section6.infra_69s_exists_seq

@[expose] public section
/-! ### From infra_79s_id_seq -/
section
/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- step: a long bounded approximation sequence for the restricted large mark inside X
- excerpt: aec.tex 3026 "The retained anchors and bounded diagram homogeneity identify its marginal with the original p by an isomorphism A' ≃ X. Transport gives the required object over X."
- note: piece of `infra_79s_identify`; Lemma 6.9 (aec.tex 2701 "At sufficiently closed levels there are approximation sequences for p = tp(v/A) at size τ, of every prescribed bounded infinite length κ"), used as in aec.tex 2916 "Choose a sufficiently long bounded approximation list (w_i)_{i<τ} for this type inside A, where τ < ν".
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- A level-`ν` section of a host containing the base image and a tuple of size `≤ ν`
(Def 5.2(2) downward; aec.tex 2916 "a level-ν section containing A and w"). -/
theorem infra_79s_seq_section {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {ν lv : Cardinal.{u}}
    {hν : ν ∈ W.eligible} {hlv : lv ∈ W.eligible} {X : W.Object ν hν} (H : W.Object lv hlv)
    (inc : SystemArrow K S (W.asSystem hν X) (W.asSystem hlv H))
    (hinc : W.permitted (X := X) (Y := H) inc) {idx : Type u}
    (val : idx → Occurrence K S (W.asSystem hlv H)) (hνl : ν ≤ lv) (hidx : #idx ≤ ν) :
    ∃ (C : W.Object ν hν) (j : SystemArrow K S (W.asSystem hν C) (W.asSystem hlv H))
      (inc' : SystemArrow K S (W.asSystem hν X) (W.asSystem hν C))
      (val' : idx → Occurrence K S (W.asSystem hν C)),
      W.permitted (X := C) (Y := H) j ∧ W.permitted (X := X) (Y := C) inc' ∧
      inc'.comp j = inc ∧ ∀ i, j.mapOcc (val' i) = val i := by
  classical
  let xs := Sum.elim inc.mapOcc val
  have hb : #(Occurrence K S (W.asSystem hν X) ⊕ idx) ≤ ν := by
    rw [mk_sum, lift_id, lift_id]
    exact (add_le_add (General.cardOcc X) hidx).trans (add_eq_self (W.eligible_infinite _ hν)).le
  obtain ⟨C, j, hj, hjr⟩ := hW.2.1.downward hlv hν H _ xs hνl hb
  obtain ⟨inc', hinc', hc⟩ := infra_79s_factorImage inc j hinc hj (fun x => hjr (.inl x))
  have hv : ∀ i, ∃ y, j.mapOcc y = val i := fun i => by
    obtain ⟨y, hy⟩ := hjr (.inr i)
    exact ⟨y, hy.symm⟩
  choose val' hval' using hv
  exact ⟨C, j, inc', val', hj, hinc', hc, hval'⟩

/-- **Lemma 6.9 for a mixed host.** At closed levels `ν ≤ l` of the tail, a bounded tuple over a
level-`ν` object `X`, hosted at level `l` and restricted along a permitted `ι : X → B`, has
approximation sequences inside `X` of every bounded size `τ ≥ τ0` with length above `τ + ℵ₀`. -/
theorem infra_79s_id_seq {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν ≤ l →
      ∀ {X : W.Object ν hν} {B : W.Object l hl}
        (ι : SystemArrow K S (W.asSystem hν X) (W.asSystem hl B))
        (hι : W.permitted (X := X) (Y := B) ι) (q : GaloisTypeRep K S W hl B),
        q.ν = l → #q.idx < ν → ∀ τ0, τ0 < ν →
        ∃ seq : ApproximationSequence (q.restrict ι hι),
          τ0 ≤ seq.τ ∧ seq.τ + ℵ₀ < #seq.κIndex := by
  classical
  obtain ⟨tail⟩ := infra_72_testing_tail W hW T5 hT5
  refine ⟨tail.T, tail.subclass, ?_⟩
  intro ν l hνT hlT hν hl hνl X B ι hι q hq hidx τ0 hτ0
  have hν0 : ℵ₀ < ν := (tail.mem hνT).2.1
  let σ : Cardinal.{u} := max τ0 ℵ₀
  have hσν : σ < ν := max_lt hτ0 hν0
  have hsucc : Order.succ σ < ν := by
    obtain ⟨ℓ, -, hℓ, hℓν⟩ := (tail.mem hνT).1.2.2 σ hσν
    exact (Order.succ_le_of_lt hℓ).trans_lt hℓν
  have hql : ν ≤ q.ν := le_of_le_of_eq hνl hq.symm
  obtain ⟨C, j, inc', val', hj, hinc', hc, hv⟩ := infra_79s_seq_section hW q.host
    (SystemArrow.comp ι q.incl) (W.comp ι q.incl hι q.incl_arrow) q.val hql hidx.le
  obtain ⟨R⟩ := tail.retract hνT X C inc' hinc'
  obtain ⟨seq, hτ, hlong⟩ :=
    General.retractionSequence hinc' val' R (le_max_right _ _) hsucc hidx
  have hνinf := W.eligible_infinite ν hν
  refine ⟨⟨seq.τ, seq.κIndex, seq.family, seq.concat_bounded, ?_⟩, ?_, hlong⟩
  · intro β Z hβ
    have hβν : #β < ν := hβ.trans_lt (hτ ▸ hσν)
    have hcν : #(q.idx ⊕ β) < ν := by
      rw [mk_sum, lift_id, lift_id]
      exact add_lt_of_lt hνinf hidx hβν
    have hcl : #(q.idx ⊕ β) < q.ν := lt_of_lt_of_le hcν hql
    have dA := W.diagram_preserved C q.host j hj
      (typeJoint (p := asTuple inc' hinc' val') Z) hcν hcl
    have eA : (fun t => (⟨(typeJoint (p := asTuple inc' hinc' val') Z t).1,
        j.onVertex _ (typeJoint (p := asTuple inc' hinc' val') Z t).2⟩ :
          Occurrence K S (W.asSystem q.hν q.host))) =
        typeJoint (p := q.restrict ι hι) Z := by
      funext t
      rcases t with i | k
      · exact hv i
      · show j.mapOcc (inc'.mapOcc (Z k)) = (SystemArrow.comp ι q.incl).mapOcc (Z k)
        rw [← SystemArrow.mapOcc_comp, hc]
    rw [eA] at dA
    refine (Cardinal.mk_le_of_injective (f := fun i => (⟨i.1, fun hs => i.2
      (W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ dA) hs)⟩ :
        {i : seq.κIndex // ¬ W.DiagramEq (X := C) (Y := X)
          (typeJoint (p := asTuple inc' hinc' val') Z) (seqJoint (seq.family i) Z)}))
      (fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h))).trans (seq.few_exceptions Z hβ)
  · show τ0 ≤ seq.τ
    rw [hτ]
    exact le_max_left _ _

end
end AEC
end

/-! ### From infra_79s_id_testing -/
section
/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- step: bounded diagram homogeneity: small tests decide the type over X
- excerpt: aec.tex 3026 "The retained anchors and bounded diagram homogeneity identify its marginal with the original p by an isomorphism A' ≃ X. Transport gives the required object over X."
- note: piece of `infra_79s_identify`; Theorem 6.6 (aec.tex 2643 "an amalgam over A identifying v_0 and v_1 exists if and only if their diagrams agree on all parameter queries in A of size at most g(|v_i| + ℵ₀)"), for hosts above the level of the base as in aec.tex 2916 "The type tp(w/A) is a small-level type, computed by taking a level-ν section containing A and w".
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Same-level bounded testing (Theorem 6.6, sufficiency, aec.tex 2643), with the amalgam at the
level of the base. -/
theorem infra_79s_testing_level {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {R : Set Cardinal.{u}}
    (tail : Infra72TestingTail W R)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (hT : μ ∈ tail.T)
    {base : W.Object μ hμ} (q q' : GaloisTypeRep K S W hμ base) (e : q.idx ≃ q'.idx)
    (hq : q.ν = μ) (hq' : q'.ν = μ) {ρ : Cardinal.{u}} (hρ : ℵ₀ ≤ ρ) (hρμ : ρ < μ)
    (hι : #q.idx ≤ ρ)
    (hagree : ∀ {β : Type u} (Z : β → Occurrence K S (W.asSystem hμ base)), #β ≤ tail.g ρ →
      W.DiagramEq (X := q.host) (Y := q'.host)
        (alignJoint e (typeJoint (p := q) Z)) (typeJoint (p := q') Z)) :
    ∃ (top : W.Object μ hμ) (f1 : SystemArrow K S (W.asSystem q.hν q.host) (W.asSystem hμ top))
      (f2 : SystemArrow K S (W.asSystem q'.hν q'.host) (W.asSystem hμ top)),
      W.permitted (X := q.host) (Y := top) f1 ∧ W.permitted (X := q'.host) (Y := top) f2 ∧
      (∀ v, (f1.onVertex v).comp (q.incl.onVertex v) = (f2.onVertex v).comp (q'.incl.onVertex v)) ∧
      ∀ i, f1.mapOcc (q.val (e.symm i)) = f2.mapOcc (q'.val i) := by
  classical
  obtain ⟨ν, hlevel, host, incl, hincl, idx, val⟩ := q
  obtain ⟨ν', hlevel', host', incl', hincl', idx', val'⟩ := q'
  dsimp at hq hq' e hι hagree ⊢
  subst ν
  subst ν'
  have hsame : hlevel = hlevel' := proof_irrel hlevel hlevel'
  subst hsame
  have hsame2 : hlevel = hμ := proof_irrel _ _
  subst hsame2
  have hι' : #idx' ≤ ρ := (mk_congr e).symm.le.trans hι
  have hμC : μ ∈ tail.C.tail := (tail.mem hT).1
  have hμ0 : ℵ₀ < μ := (tail.mem hT).2.1
  have hclosed : ∀ σ, ℵ₀ ≤ σ → σ < μ → tail.g σ < μ := (tail.mem hT).2.2
  have hμinf := W.eligible_infinite μ hlevel
  have := S.vertexFinite
  have hlabμ := tail.lab hT
  have hlab (v : S.Vertex) : #(tail.fs.Lab v) < μ :=
    (le_ciSup (f := fun v => #(tail.fs.Lab v)) (Set.finite_range _).bddAbove v).trans_lt hlabμ
  have hI := retWell_card hμinf
  haveI : Fact (IsPadded (RetWell μ)) := ⟨ret_padded _⟩
  haveI : Nonempty (RetWell μ) :=
    mk_ne_zero_iff.mp (by rw [hI]; exact (aleph0_pos.trans_le hμinf).ne')
  let G := tail.N.pres hlevel (RetWell μ) hI
  have hempty : #PEmpty.{u + 1} < μ := by rw [mk_eq_zero]; exact aleph0_pos.trans_le hμinf
  obtain ⟨φ, hφ, -⟩ :=
    (W.diagram_iso G base (fun i : PEmpty.{u + 1} => i.elim) (fun i => i.elim) hempty).1
      (W.diagram_empty G base)
  have hφp : W.permitted (X := G) (Y := base) φ := W.structural_iso G base φ hφ
  let f0 := SystemArrow.comp φ incl
  let f1 := SystemArrow.comp φ incl'
  have hf0 := W.comp φ incl hφp hincl
  have hf1 := W.comp φ incl' hφp hincl'
  let d0 : idx' → Occurrence K S (W.asSystem hlevel host) := fun i => val (e.symm i)
  let d1 : idx' → Occurrence K S (W.asSystem hlevel host') := fun i => val' i
  have htests : ∀ {β : Type u} (c : β → Occurrence K S (W.asSystem hlevel G)), #β ≤ tail.g ρ →
      W.DiagramEq (X := host) (Y := host')
        (Sum.elim (fun i => General.occMap f0 (c i)) d0)
        (Sum.elim (fun i => General.occMap f1 (c i)) d1) := by
    intro β c hc
    let Z : β → Occurrence K S (W.asSystem hlevel base) := fun j => General.occMap φ (c j)
    have hDE := hagree Z hc
    let p : GaloisTypeRep K S W hlevel base := ⟨μ, hlevel, host, incl, hincl, idx, val⟩
    let p' : GaloisTypeRep K S W hlevel base := ⟨μ, hlevel, host', incl', hincl', idx', val'⟩
    have hL : alignJoint e (typeJoint (p := p) Z) =
        Sum.elim d0 (fun j => General.occMap f0 (c j)) := by
      funext t
      cases t with
      | inl i => rfl
      | inr j => rfl
    have hR : typeJoint (p := p') Z = Sum.elim d1 (fun j => General.occMap f1 (c j)) := by
      funext t
      cases t with
      | inl i => rfl
      | inr j => rfl
    change W.DiagramEq (X := host) (Y := host') (alignJoint e (typeJoint (p := p) Z))
      (typeJoint (p := p') Z) at hDE
    rw [hL, hR] at hDE
    exact (General.diagEq_sumComm d0 (fun j => General.occMap f0 (c j))
      d1 (fun j => General.occMap f1 (c j))).mp hDE
  obtain ⟨top, g0, g1, hg0, hg1, hbase, hd⟩ :=
    General.general_66_sufficiency hW tail.C hμC hμ0 hlab tail.N (tail.bound hlevel) hclosed hI
      f0 f1 hf0 hf1 hρ hρμ hι' d0 d1 htests
  refine ⟨top, g0, g1, hg0, hg1, ?_, fun i => hd i⟩
  intro v
  ext y
  obtain ⟨x, hx⟩ := (W.isStructIso_bijective G base φ hφ v).surjective y
  have hcomm := hbase v x
  change (g0.onVertex v) ((incl.onVertex v) ((φ.onVertex v) x)) =
    (g1.onVertex v) ((incl'.onVertex v) ((φ.onVertex v) x)) at hcomm
  rw [hx] at hcomm
  exact hcomm

/-- A level-`ν` section of a host containing the base image and a tuple of size `≤ ν`. -/
theorem infra_79s_tuple_section {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {ν lv : Cardinal.{u}}
    {hν : ν ∈ W.eligible} {hlv : lv ∈ W.eligible} {X : W.Object ν hν} (H : W.Object lv hlv)
    (inc : SystemArrow K S (W.asSystem hν X) (W.asSystem hlv H))
    (hinc : W.permitted (X := X) (Y := H) inc) {idx : Type u}
    (val : idx → Occurrence K S (W.asSystem hlv H)) (hνl : ν ≤ lv) (hidx : #idx ≤ ν) :
    ∃ (C : W.Object ν hν) (j : SystemArrow K S (W.asSystem hν C) (W.asSystem hlv H))
      (inc' : SystemArrow K S (W.asSystem hν X) (W.asSystem hν C))
      (val' : idx → Occurrence K S (W.asSystem hν C)),
      W.permitted (X := C) (Y := H) j ∧ W.permitted (X := X) (Y := C) inc' ∧
      inc'.comp j = inc ∧ ∀ i, j.mapOcc (val' i) = val i := by
  classical
  let xs := Sum.elim inc.mapOcc val
  have hb : #(Occurrence K S (W.asSystem hν X) ⊕ idx) ≤ ν := by
    rw [mk_sum, lift_id, lift_id]
    exact (add_le_add (General.cardOcc X) hidx).trans (add_eq_self (W.eligible_infinite _ hν)).le
  obtain ⟨C, j, hj, hjr⟩ := hW.2.1.downward hlv hν H _ xs hνl hb
  obtain ⟨inc', hinc', hc⟩ := infra_79s_factorImage inc j hinc hj (fun x => hjr (.inl x))
  have hv : ∀ i, ∃ y, j.mapOcc y = val i := fun i => by
    obtain ⟨y, hy⟩ := hjr (.inr i)
    exact ⟨y, hy.symm⟩
  choose val' hval' using hv
  exact ⟨C, j, inc', val', hj, hinc', hc, hval'⟩

/-- **Theorem 6.6 for a host above the base level.** At closed levels `ν ≤ l` of the tail and
for each bounded size `σ < ν` there is a bounded testing size `τ0 < ν`: a tuple `r1` over a
level-`ν` object hosted at level `l` and a tuple `r2` hosted at the base level `ν` whose diagrams
agree on every parameter query of size at most `τ0` have the same type over the base. Proof
(aec.tex 2802 "A type over an object at a smaller eligible level is computed in a section of that
level; Corollary 6.7 makes this independent of the section"): a level-`ν` section of the host of
`r1` (aec.tex 2916), same-level Theorem 6.6 on the section and `r2` (`infra_79s_testing_level`,
aec.tex 2643), and Corollary 6.7 (`infra_67s_realize_larger`, aec.tex 2664) to embed the level-`ν`
amalgam into the host of `r1` over the section. Interpretation, not a repair: only one host lies
above the base level, as in Corollary 6.7; no amalgamation of hosts above the base level is used
(aec.tex 457). -/
theorem infra_79s_id_testing {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν ≤ l →
      ∀ σ, σ < ν → ∃ τ0, τ0 < ν ∧
      ∀ (X : W.Object ν hν) (r1 r2 : GaloisTypeRep K S W hν X) (e : r1.idx ≃ r2.idx),
        r1.ν = l → r2.ν = ν → #r1.idx ≤ σ →
        (∀ {β : Type u} (Z0 : β → Occurrence K S (W.asSystem hν X)), #β ≤ τ0 →
          W.DiagramEq (X := r1.host) (Y := r2.host)
            (alignJoint e (typeJoint (p := r1) Z0)) (typeJoint (p := r2) Z0)) →
        SameGaloisType r1 r2 e (Equiv.refl _) := by
  classical
  obtain ⟨tail⟩ := infra_72_testing_tail W hW T5 hT5
  obtain ⟨Tc, hTc, hcor⟩ := infra_67s_realize_larger W hW T5 hT5
  refine ⟨tail.T ∩ Tc, tail.subclass.inter hTc, ?_⟩
  rintro ν l ⟨hνT, hνc⟩ ⟨hlT, hlc⟩ hν hl hνl σ hσν
  have hν0 : ℵ₀ < ν := (tail.mem hνT).2.1
  have hρν : max σ ℵ₀ < ν := max_lt hσν hν0
  refine ⟨tail.g (max σ ℵ₀), (tail.mem hνT).2.2 _ (le_max_right _ _) hρν, ?_⟩
  intro X r1 r2 e h1 h2 hσ htest
  have hσ2 : #r2.idx ≤ σ := (mk_congr e).symm.le.trans hσ
  obtain ⟨C1, j1, inc1, val1, hj1, hinc1, hc1, hv1⟩ := infra_79s_tuple_section hW r1.host r1.incl
    r1.incl_arrow r1.val (le_of_le_of_eq hνl h1.symm) (hσ.trans hσν.le)
  let s1 : GaloisTypeRep K S W hν X := ⟨ν, hν, C1, inc1, hinc1, r1.idx, val1⟩
  have hνinf := W.eligible_infinite ν hν
  have hagree : ∀ {β : Type u} (Z : β → Occurrence K S (W.asSystem hν X)),
      #β ≤ tail.g (max σ ℵ₀) →
      W.DiagramEq (X := s1.host) (Y := r2.host)
        (alignJoint e (typeJoint (p := s1) Z)) (typeJoint (p := r2) Z) := by
    intro β Z hβ
    have hβν : #β < ν := hβ.trans_lt ((tail.mem hνT).2.2 _ (le_max_right _ _) hρν)
    have hcν : #(r2.idx ⊕ β) < ν := by
      rw [mk_sum, lift_id, lift_id]
      exact add_lt_of_lt hνinf (hσ2.trans_lt hσν) hβν
    have hc1l : #(r2.idx ⊕ β) < r1.ν := lt_of_lt_of_le hcν (le_of_le_of_eq hνl h1.symm)
    have dA := W.diagram_preserved C1 r1.host j1 hj1 (alignJoint e (typeJoint (p := s1) Z)) hcν hc1l
    have eA : (fun t => (⟨(alignJoint e (typeJoint (p := s1) Z) t).1,
        j1.onVertex _ (alignJoint e (typeJoint (p := s1) Z) t).2⟩ :
          Occurrence K S (W.asSystem r1.hν r1.host))) =
        alignJoint e (typeJoint (p := r1) Z) := by
      funext t
      rcases t with i | k
      · exact hv1 (e.symm i)
      · show j1.mapOcc (inc1.mapOcc (Z k)) = r1.incl.mapOcc (Z k)
        rw [← SystemArrow.mapOcc_comp, hc1]
    rw [eA] at dA
    exact W.diagram_trans _ _ _ _ _ _ dA (htest Z hβ)
  obtain ⟨T0, g1, g2, hg1, hg2, hcomm, hvals⟩ :=
    infra_79s_testing_level hW tail hνT s1 r2 e rfl h2 (le_max_right _ _) hρν
      (hσ.trans (le_max_left _ _)) hagree
  rcases hνl.lt_or_eq with hlt | heq
  · -- Corollary 6.7: the level-`ν` amalgam embeds into the host of `r1` over the section.
    have hr1l : r1.ν ∈ Tc := h1 ▸ hlc
    obtain ⟨k, hk, hgk⟩ := hcor ν r1.ν hνc hr1l hν r1.hν (lt_of_lt_of_eq hlt h1.symm)
      C1 T0 r1.host g1 j1 hg1 hj1
    refine ⟨r1.ν, r1.hν, r1.host, SystemArrow.refl _, g2.comp k,
      W.structural_iso _ _ _ (W.isStructIso_refl _), W.comp _ _ hg2 hk, fun v => ?_, fun i => ?_⟩
    · ext x
      have k1 := DFunLike.congr_fun (hcomm v) x
      have k2 := DFunLike.congr_fun (congrArg (fun z => z.onVertex v) hgk) (inc1.onVertex v x)
      have k3 := DFunLike.congr_fun (congrArg (fun z => z.onVertex v) hc1) x
      change g1.onVertex v (inc1.onVertex v x) = g2.onVertex v (r2.incl.onVertex v x) at k1
      change k.onVertex v (g1.onVertex v (inc1.onVertex v x)) = j1.onVertex v (inc1.onVertex v x)
        at k2
      change j1.onVertex v (inc1.onVertex v x) = r1.incl.onVertex v x at k3
      change r1.incl.onVertex v x = k.onVertex v (g2.onVertex v (r2.incl.onVertex v x))
      rw [← k1, k2, k3]
    · have k1 := hvals i
      have k2 := congrArg (fun z => z.mapOcc (val1 (e.symm i))) hgk
      change g1.mapOcc (val1 (e.symm i)) = g2.mapOcc (r2.val i) at k1
      change k.mapOcc (g1.mapOcc (val1 (e.symm i))) = j1.mapOcc (val1 (e.symm i)) at k2
      change (⟨(r1.val (e.symm i)).1, (r1.val (e.symm i)).2⟩ : Occurrence K S _) =
        k.mapOcc (g2.mapOcc (r2.val i))
      rw [← k1, k2, hv1 (e.symm i)]
  · -- Same level: Theorem 6.6 directly on the two hosts.
    have h1' : r1.ν = ν := h1.trans heq.symm
    obtain ⟨T1, f1, f2, hf1, hf2, hc, hd⟩ :=
      infra_79s_testing_level hW tail hνT r1 r2 e h1' h2 (le_max_right _ _) hρν
        (hσ.trans (le_max_left _ _)) (fun Z hZ => htest Z hZ)
    exact ⟨ν, hν, T1, f1, f2, hf1, hf2, hc, fun i => hd i⟩


end
end AEC
end

/-! ### From infra_79s_m76_majority -/
section
/-!
- result: Lemma 7.6 (descent of isolation), mixed levels, arbitrary working scheme
- step: majority evaluation of a query from B against a tied-free lift
- excerpt: aec.tex 2920 "In either free coupling, symmetry identifies the joint diagram with w by the majority evaluation of tp(w/A) against the candidate tuple. Thus all but the prescribed bounded number of i < τ give the diagram of that candidate with w."
- note: piece of `infra_79s_m76_marginal` and `infra_79s_m76_approx`; scheme form of the single-model `infra_78_tied_majority_mixed`. The query `Y` of `B` is the tuple over `B` hosted at `B` itself; its type over `A` is its restriction along `f`. Interpretation, not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Majority evaluation (Lemma 7.6 proof, any scheme).** For a tied-free lift `qB` of `qA` along
`f`, a bounded query `Y` from `B` and an approximation sequence `S` of `tp(Y/A)` inside `A`, all but
a bounded set of members `S.family k` answer `qA` as `Y` answers `qB`. -/
theorem infra_79s_m76_majority {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W)
    {ν l : Cardinal.{u}} {hν : ν ∈ W.eligible} {hl : l ∈ W.eligible} (hνl : ν ≤ l)
    {A : W.Object ν hν} {B : W.Object l hl}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hl B))
    (hf : W.permitted (X := A) (Y := B) f)
    (qA : GaloisTypeRep K S W hν A) (qB : GaloisTypeRep K S W hl B) (e : qA.idx ≃ qB.idx)
    (hT : General.IsTiedFreeMixed f qA qB e)
    (seq : ApproximationSequence qA) (hlong : seq.τ + ℵ₀ < #seq.κIndex)
    {β : Type u} (Y : β → Occurrence K S (W.asSystem hl B)) (hβτ : #β ≤ seq.τ) (hβν : #β < ν)
    (Sq : ApproximationSequence ((⟨l, hl, B, SystemArrow.refl _,
      W.structural_iso B B (SystemArrow.refl _) (W.isStructIso_refl B), β, Y⟩ :
        GaloisTypeRep K S W hl B).restrict f hf))
    (hS : #(seq.κIndex × qA.idx) ≤ Sq.τ) :
    ∃ E : Set Sq.κIndex, #E ≤ #(seq.κIndex × qA.idx) + ℵ₀ ∧
      ∀ k, k ∉ E →
        W.DiagramEq (X := qA.host) (Y := qB.host)
          (typeJoint (p := qA) (Sq.family k))
          (infra_612_anchored e qB.incl qB.val Y) := by
  classical
  let Q : GaloisTypeRep K S W hl B := ⟨l, hl, B, SystemArrow.refl _,
    W.structural_iso B B (SystemArrow.refl _) (W.isStructIso_refl B), β, Y⟩
  let FAM : seq.κIndex × qA.idx → Occurrence K S (W.asSystem hν A) :=
    fun x => seq.family x.1 x.2
  obtain ⟨Y0, hmove0⟩ := infra_610s_ta_move hW f hf hνl seq Y hβν
  have hans := hT seq Y Y0 hlong hβτ hβν hmove0
  let E : Set Sq.κIndex := {k | ¬ W.DiagramEq (X := (Q.restrict f hf).host) (Y := A)
    (typeJoint (p := Q.restrict f hf) FAM) (seqJoint (Sq.family k) FAM)}
  refine ⟨E, Sq.few_exceptions FAM hS, fun k hk => ?_⟩
  have hk : W.DiagramEq (X := (Q.restrict f hf).host) (Y := A)
      (typeJoint (p := Q.restrict f hf) FAM) (seqJoint (Sq.family k) FAM) := not_not.mp hk
  have hmove1 : General.infra_78_isMoveMixed f seq Y (Sq.family k) := by
    intro i
    let ρ : qA.idx ⊕ β → β ⊕ (seq.κIndex × qA.idx) := Sum.elim (fun a => Sum.inr (i, a)) Sum.inl
    have hρ : Function.Injective ρ := by
      rintro (a | a) (c | c) h <;> simp_all [ρ]
    have h := W.diagram_symm _ _ _ _
      (WorkingScheme.diagramEq_precomp (W := W) _ _ _ _ ρ hρ hk)
    have hx : (fun j => seqJoint (Sq.family k) FAM (ρ j)) = seqJoint (seq.family i) (Sq.family k) := by
      funext t; rcases t with t | t <;> rfl
    have hy : (fun j => typeJoint (p := Q.restrict f hf) FAM (ρ j)) =
        seqJoint (fun j => (⟨(seq.family i j).1, f.onVertex (seq.family i j).1
          (seq.family i j).2⟩ : Occurrence K S (W.asSystem hl B))) Y := by
      funext t; rcases t with t | t <;> rfl
    rw [hx, hy] at h
    exact h
  have hβκ : #β + ℵ₀ < #seq.κIndex := (add_le_add hβτ le_rfl).trans_lt hlong
  have hagree := infra_72_moves_agree_scheme f seq Y Y0 (Sq.family k) hmove0 hmove1 hβτ hβκ
  exact W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ hagree) hans

end
end AEC
end

/-! ### From infra_79s_m76_restrict -/
section
/-!
- result: Lemma 7.6 (descent of isolation), mixed levels, arbitrary working scheme
- step: restriction to A of an identification of the lifts identifies the types over A
- excerpt: aec.tex 2922 "Isolation of q_B identifies the free lifts, and restriction identifies q_{A'} with q_A. Every approximation and comparison here has size below ν; no approximation to the whole of B is used."
- note: piece of `infra_79s_mixed_76`; single-model source `the closing block of infra_78_tied_descent_mixed (infra_78_sameGalois_of_diagramEq)`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- A Galois identification over `B` restricts along an arrow `A → B` (same witness). -/
theorem infra_79s_sameGalois_restrict {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {ν l : Cardinal.{u}} {hν : ν ∈ W.eligible} {hl : l ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object l hl}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hl B))
    (hf : W.permitted (X := A) (Y := B) f)
    {t1 t2 : GaloisTypeRep K S W hl B} {I : Type u} {e1 : t1.idx ≃ I} {e2 : t2.idx ≃ I}
    (h : SameGaloisType t1 t2 e1 e2) :
    SameGaloisType (t1.restrict f hf) (t2.restrict f hf) e1 e2 := by
  obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩ := h
  refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, fun v => ?_, hval⟩
  ext x
  exact DFunLike.congr_fun (hcomm v) (f.onVertex v x)

/-- Reindex both sides of a Galois identification along an equivalence of the common index. -/
theorem infra_79s_sameGalois_reindex {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {ν : Cardinal.{u}} {hν : ν ∈ W.eligible} {A : W.Object ν hν}
    {t1 t2 : GaloisTypeRep K S W hν A} {I J : Type u} {e1 : t1.idx ≃ I} {e2 : t2.idx ≃ I}
    (h : SameGaloisType t1 t2 e1 e2) (σ : I ≃ J) (e1' : t1.idx ≃ J) (e2' : t2.idx ≃ J)
    (h1 : ∀ j, e1'.symm j = e1.symm (σ.symm j)) (h2 : ∀ j, e2'.symm j = e2.symm (σ.symm j)) :
    SameGaloisType t1 t2 e1' e2' := by
  obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩ := h
  refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, fun j => ?_⟩
  rw [h1, h2]
  exact hval (σ.symm j)

/-- If two lifts along `f` have the same type over `B`, the types over `A` they extend are equal. -/
theorem infra_79s_m76_restrict {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν ≤ l →
      ∀ {A : W.Object ν hν} {B : W.Object l hl}
        (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hl B))
        (hf : W.permitted (X := A) (Y := B) f)
        (qA qA' : GaloisTypeRep K S W hν A) (qB qB' : GaloisTypeRep K S W hl B)
        (e : qA.idx ≃ qB.idx) (e' : qA'.idx ≃ qB'.idx) {uIdx cIdx : Type u}
        (eA : qA.idx ≃ uIdx ⊕ cIdx) (eA' : qA'.idx ≃ uIdx ⊕ cIdx),
        qA.ν = ν → qA'.ν = ν → qB.ν = l → qB'.ν = l → #qA.idx < ν →
        SameGaloisType qA (qB.restrict f hf) e (Equiv.refl qB.idx) →
        SameGaloisType qA' (qB'.restrict f hf) e' (Equiv.refl qB'.idx) →
        General.IsTiedFreeMixed f qA qB e → General.IsTiedFreeMixed f qA' qB' e' →
        SameGaloisType qB qB' (e.symm.trans eA) (e'.symm.trans eA') →
        SameGaloisType qA qA' eA eA' := by
  obtain ⟨T, hT, hA⟩ := infra_79s_amalgam_subclass W hW T5 hT5
  refine ⟨T, hT, ?_⟩
  intro ν l hνT hlT hν hl hνl A B f hf qA qA' qB qB' e e' uIdx cIdx eA eA' hAν hA'ν hBν hB'ν
    hlen hgal hgal' htied htied' hBB
  have hap := hA l hlT hl
  -- `tp(q_A/A) = tp(q_B/B) ↾ A`, read on the index `u ⊕ c`
  have A1 : SameGaloisType qA (qB.restrict f hf) eA (e.symm.trans eA) :=
    infra_79s_sameGalois_reindex hgal (e.symm.trans eA) _ _
      (fun j => by first | rfl | simp) (fun j => by first | rfl | simp)
  -- restriction of the identification of the lifts
  have A2 : SameGaloisType (qB.restrict f hf) (qB'.restrict f hf)
      (e.symm.trans eA) (e'.symm.trans eA') := infra_79s_sameGalois_restrict f hf hBB
  have A3 : SameGaloisType (qB'.restrict f hf) qA' (e'.symm.trans eA') eA' :=
    SameGaloisType.symm (infra_79s_sameGalois_reindex hgal' (e'.symm.trans eA') _ _
      (fun j => by first | rfl | simp) (fun j => by first | rfl | simp))
  have hqA : qA.ν ≤ l := hAν.trans_le hνl
  have hqA' : qA'.ν ≤ l := hA'ν.trans_le hνl
  have A4 := infra_79s_trans_at hW hap (r1 := qB.restrict f hf) hBν hqA hB'ν.le A1 A2
  exact infra_79s_trans_at hW hap (r1 := qB'.restrict f hf) hB'ν hqA hqA' A4 A3

end
end AEC
end

/-! ### From infra_79s_rp_family -/
section
/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- step: ν approximate retractions U → B from Corollary 6.16
- excerpt: aec.tex 3013 "Choose ν distinct indices from the family in Corollary 6.16, and write the corresponding approximate retractions as r_j : U → A (j < ν) such that each a ∈ A is fixed by all but finitely many of them."
- note: piece of `infra_79s_retraction_pair`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Corollary 6.16 at the larger level, restricted to `ν` indices. -/
theorem infra_79s_rp_family {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν ≤ l →
      ∀ (B U : W.Object l hl)
        (f : SystemArrow K S (W.asSystem hl B) (W.asSystem hl U))
        (hf : W.permitted (X := B) (Y := U) f),
      ∃ (ιs : Type u) (r : ιs → SystemArrow K S (W.asSystem hl U) (W.asSystem hl B)),
        (∀ i, W.permitted (X := U) (Y := B) (r i)) ∧ #ιs = ν ∧
        ∀ a : Occurrence K S (W.asSystem hl B),
          Finite {i : ιs // (r i).onVertex a.1 (f.onVertex a.1 a.2) ≠ a.2} := by
  classical
  obtain ⟨D⟩ := infra_72_testing_tail W hW T5 hT5
  refine ⟨D.T, D.subclass, ?_⟩
  intro ν l hνT hlT hν hl hνl B U f hf
  -- Corollary 6.16 at the level of `B` (the retraction field of the testing tail)
  obtain ⟨R⟩ := D.retract hlT B U f hf
  -- choose `ν` indices of the family
  obtain ⟨s, hs⟩ := Cardinal.le_mk_iff_exists_set.1 (hνl.trans_eq R.index_card.symm)
  refine ⟨s, fun i => R.retr i.1, fun i => R.retr_arrow i.1, hs, fun a => ?_⟩
  have hfin := R.almost_id a
  exact Finite.of_injective
    (fun i : {i : s // (R.retr i.1).onVertex a.1 (f.onVertex a.1 a.2) ≠ a.2} =>
      (⟨i.1.1, i.2⟩ : {j : R.index // (R.retr j).onVertex a.1 (f.onVertex a.1 a.2) ≠ a.2}))
    (fun x y h => by
      have h' := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext h'))

end
end AEC
end

/-! ### From infra_79s_tied_trans -/
section
/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- step: transitivity of mixed tied freeness along `X → A → B` at levels `ν ≤ l ≤ μ`
- excerpt: aec.tex 2938 "At a limit, local character for the finite tuple gives freeness from some earlier stage, and transitivity gives freeness from X_0. This is a direct application of Proposition 6.13"
- note: piece of `infra_79s_lift_continuity`; scheme form of the single-model `infra_78_tiedFreeMixed_trans_gen2` (the pushed approximation sequence of `p` is one for `m`; one index outside two exception sets). Interpretation, not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Mixed transitivity of tied freeness (any scheme).** If `m` is the mixed tied free lift of
`p` along `g` and `r` that of `m` along `f`, then `r` is the mixed tied free lift of `p` along
`g ≫ f`. -/
theorem infra_79s_tied_trans {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W)
    {ν l μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hl : l ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {X : W.Object ν hν} {A : W.Object l hl} {B : W.Object μ hμ}
    (g : SystemArrow K S (W.asSystem hν X) (W.asSystem hl A))
    (hg : W.permitted (X := X) (Y := A) g)
    (f : SystemArrow K S (W.asSystem hl A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f)
    (p : GaloisTypeRep K S W hν X) (m : GaloisTypeRep K S W hl A) (r : GaloisTypeRep K S W hμ B)
    (e1 : p.idx ≃ m.idx) (e2 : m.idx ≃ r.idx) (hνl : ν ≤ l) (hlμ : l ≤ μ)
    (hXA : General.IsTiedFreeMixed g p m e1) (hAB : General.IsTiedFreeMixed f m r e2) :
    General.IsTiedFreeMixed (SystemArrow.comp g f) p r (e1.trans e2) := by
  classical
  intro seq ι Z Z0 hκ hι hιν hmove
  let b : ApproximationSequence m :=
    { τ := #ι
      κIndex := seq.κIndex
      family := fun j k => g.mapOcc (seq.family j (e1.symm k))
      concat_bounded := by
        have h1 : #(seq.κIndex × m.idx) = #(seq.κIndex × p.idx) :=
          Cardinal.mk_congr (Equiv.prodCongr (Equiv.refl _) e1.symm)
        rw [h1]
        exact seq.concat_bounded.trans_le hνl
      few_exceptions := fun {β} Wq hWq => by
        have hWτ : #β ≤ seq.τ := hWq.trans hι
        obtain ⟨W0, hW0⟩ := infra_610s_ta_move hW g hg hνl seq Wq (hWq.trans_lt hιν)
        have ht := hXA seq Wq W0 hκ hWτ (hWq.trans_lt hιν) hW0
        refine le_trans ?_ (seq.few_exceptions W0 hWτ)
        refine Cardinal.mk_le_of_injective (f := fun j => ⟨j.1, fun hgood => j.2 ?_⟩)
          (fun j₁ j₂ hj => Subtype.ext (by simpa using congrArg Subtype.val hj))
        have c3 := W.diagram_trans _ _ _ _ _ _
          (W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ ht) hgood) (hW0 j.1)
        have c4 := WorkingScheme.diagramEq_precomp (W := W) _ _ _ _ (Sum.map e1.symm id)
          (Sum.map_injective.mpr ⟨e1.symm.injective, Function.injective_id⟩) c3
        have hx : (fun t => infra_612_anchored e1 m.incl m.val Wq
            (Sum.map e1.symm id t)) = typeJoint (p := m) Wq := by
          funext t
          rcases t with k | x
          · change m.val (e1 (e1.symm k)) = m.val k
            rw [Equiv.apply_symm_apply]
          · rfl
        have hy : (fun t => seqJoint (fun k => (⟨(seq.family j.1 k).1,
            g.onVertex (seq.family j.1 k).1 (seq.family j.1 k).2⟩ :
              Occurrence K S (W.asSystem hl A))) Wq (Sum.map e1.symm id t)) =
            seqJoint (fun k => g.mapOcc (seq.family j.1 (e1.symm k))) Wq := by
          funext t
          rcases t with k | x <;> rfl
        rw [hx, hy] at c4
        exact c4 }
  have hκb : b.τ + ℵ₀ < #b.κIndex := (add_le_add hι le_rfl).trans_lt hκ
  have hιl : #ι < l := hιν.trans_le hνl
  obtain ⟨Z1, hZ1⟩ := infra_610s_ta_move hW f hf hlμ b Z hιl
  have hq := hAB b Z Z1 hκb le_rfl hιl hZ1
  obtain ⟨k, hk1, hk2⟩ := infra_76_two_good
    {k | ¬ W.DiagramEq (X := p.host) (Y := X)
      (typeJoint (p := p) Z0) (seqJoint (seq.family k) Z0)}
    {k | ¬ W.DiagramEq (X := m.host) (Y := A)
      (typeJoint (p := m) Z1) (seqJoint (b.family k) Z1)}
    (c := #ι + ℵ₀) le_add_self (seq.few_exceptions Z0 hι) (b.few_exceptions Z1 le_rfl) hκb
  simp only [Set.mem_ofPred_eq, not_not] at hk1 hk2
  have a1 := W.diagram_trans _ _ _ _ _ _ hk1 (hmove k)
  have c1 := W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ (hZ1 k))
    (W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ hk2) hq)
  have c2 := WorkingScheme.diagramEq_precomp (W := W) _ _ _ _ (Sum.map e1 id)
    (Sum.map_injective.mpr ⟨e1.injective, Function.injective_id⟩) c1
  have hx : (fun t => seqJoint (fun k' => (⟨(b.family k k').1,
      f.onVertex (b.family k k').1 (b.family k k').2⟩ : Occurrence K S (W.asSystem hμ B))) Z
      (Sum.map e1 id t)) =
      seqJoint (fun k' => (⟨(seq.family k k').1, (SystemArrow.comp g f).onVertex
        (seq.family k k').1 (seq.family k k').2⟩ : Occurrence K S (W.asSystem hμ B))) Z := by
    funext t
    rcases t with k' | x
    · change f.mapOcc (g.mapOcc (seq.family k (e1.symm (e1 k')))) = _
      rw [Equiv.symm_apply_apply]
      rfl
    · rfl
  have hy : (fun t => infra_612_anchored e2 r.incl r.val Z (Sum.map e1 id t)) =
      infra_612_anchored (e1.trans e2) r.incl r.val Z := by
    funext t
    rcases t with k' | x <;> rfl
  rw [hx, hy] at c2
  exact W.diagram_trans _ _ _ _ _ _ a1 c2

end
end AEC
end

/-! ### From infra_79s_tied_type -/
section
/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- step: tied freeness over X of a realization at the larger level depends only on its type over B
- excerpt: aec.tex 3010 "Apply Proposition 7.8 at level λ with θ = ν. We obtain a pair A ≤ U of level λ such that every tuple of length at most ν in U, jointly with b, has isolation relative to b over A." (Proposition 7.8 realizes the lifted type itself.)
- note: piece of `infra_79s_transport`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Right congruence of mixed tied freeness along a Galois type (any working scheme; the
single-model form is `infra_79_tiedFreeMixed_right_congr`): the conclusion only reads bounded
diagrams of the upper tuple over its base. -/
theorem infra_79s_tiedFreeMixed_right_congr {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} {W : WorkingScheme K S} {ν μ : Cardinal.{u}}
    {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    {q : GaloisTypeRep K S W hν A}
    {qB qB' : GaloisTypeRep K S W hμ B} (eB : q.idx ≃ qB.idx)
    (e' : qB.idx ≃ qB'.idx) (H : General.IsTiedFreeMixed f q qB eB)
    (hS : SameGaloisType qB qB' e' (Equiv.refl _))
    (hidx : #q.idx < ν) (hν1 : ν ≤ qB.ν) (hν2 : ν ≤ qB'.ν) :
    General.IsTiedFreeMixed f q qB' (eB.trans e') := by
  classical
  intro seq ι Z Z0 hlen hιτ hιν hmove
  have d := H seq Z Z0 hlen hιτ hιν hmove
  have hsz : #(qB'.idx ⊕ ι) < ν := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id,
      ← Cardinal.mk_congr (eB.trans e')]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite ν hν) hidx hιν
  have D := infra_79s_diagramEq_of_sameGalois hS Z (hsz.trans_le hν1) (hsz.trans_le hν2)
  have D' := infra_79s_dEq_transport D (Equiv.sumCongr (eB.trans e') (Equiv.refl ι))
    (xs' := infra_612_anchored eB qB.incl qB.val Z)
    (ys' := infra_612_anchored (eB.trans e') qB'.incl qB'.val Z)
    (by
      rintro (k | x)
      · change qB.val (eB k) = qB.val (e'.symm (e' (eB k)))
        rw [Equiv.symm_apply_apply]
      · rfl)
    (by rintro (k | x) <;> rfl)
  exact W.diagram_trans _ _ _ _ _ _ d D'

/-- If a tuple over `B` is tied free over its restriction to `X`, so is every tuple with the same
type over `B`. -/
theorem infra_79s_tied_type {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν ≤ l →
      ∀ {X : W.Object ν hν} {B : W.Object l hl}
        (ι : SystemArrow K S (W.asSystem hν X) (W.asSystem hl B))
        (hι : W.permitted (X := X) (Y := B) ι)
        (t1 t2 : GaloisTypeRep K S W hl B) (e : t1.idx ≃ t2.idx),
        t1.ν = l → t2.ν = l → #t1.idx < ν →
        SameGaloisType t1 t2 e (Equiv.refl _) →
        General.IsTiedFreeMixed ι (t1.restrict ι hι) t1 (Equiv.refl _) →
        General.IsTiedFreeMixed ι (t2.restrict ι hι) t2 (Equiv.refl _) := by
  refine ⟨T5, ⟨subset_rfl, hT5.2.1, hT5.2.2⟩, ?_⟩
  intro ν l hνT hlT hν hl hνl X B ι hι t1 t2 e h1 h2 hlen hgal htied
  -- move the upper tuple: `tp(t₁/B) = tp(t₂/B)`
  have HR := infra_79s_tiedFreeMixed_right_congr ι (q := t1.restrict ι hι) (Equiv.refl _) e
    htied hgal hlen (le_of_le_of_eq hνl h1.symm) (le_of_le_of_eq hνl h2.symm)
  -- move the lower tuple: the restrictions to `X` have the same bounded diagrams
  have hres : SameGaloisType (t1.restrict ι hι) (t2.restrict ι hι) e (Equiv.refl _) := by
    obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩ := hgal
    refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, fun v => ?_, hval⟩
    ext x
    exact DFunLike.congr_fun (hcomm v) (ι.onVertex v x)
  have hlen2 : #(t2.restrict ι hι).idx < ν := (Cardinal.mk_congr e).symm.trans_lt hlen
  have HL := infra_79s_tiedFreeMixed_left_congr ι (q := t1.restrict ι hι)
    (q' := t2.restrict ι hι) (qB := t2) ((Equiv.refl t1.idx).trans e) e.symm HR
    (fun {β} Z hβ => by
      have hs : #(t2.idx ⊕ β) < ν := by
        rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
        exact Cardinal.add_lt_of_lt (W.eligible_infinite ν hν) hlen2 hβ
      have D := infra_79s_diagramEq_of_sameGalois hres Z
        (infra_79s_lt_host (t1.restrict ι hι) (alignJoint e (typeJoint (p := t1.restrict ι hι) Z)) hs)
        (infra_79s_lt_host (t2.restrict ι hι) (alignJoint (Equiv.refl _)
          (typeJoint (p := t2.restrict ι hι) Z)) hs)
      have D' := W.diagram_symm _ _ _ _ D
      refine infra_79s_dEq_transport D' (Equiv.sumCongr (Equiv.refl _) (Equiv.refl β)) ?_ ?_
      · rintro (k | x) <;> rfl
      · rintro (k | x)
        · change t1.val (e.symm k) = t1.val (e.symm k); rfl
        · rfl)
  have h1' : e.symm.trans ((Equiv.refl _).trans e) = Equiv.refl t2.idx := by
    ext k; simp
  have key : ∀ e' : t2.idx ≃ t2.idx, e' = Equiv.refl _ →
      General.IsTiedFreeMixed ι (t2.restrict ι hι) t2 e' →
      General.IsTiedFreeMixed ι (t2.restrict ι hι) t2 (Equiv.refl _) := by
    rintro e' rfl h; exact h
  exact key _ h1' HL

end
end AEC
end

/-! ### From infra_79s_identify -/
section
/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- source: source/openai-tex/build/sections/07-isolation.tex:577-580
- step: The retained anchors and bounded diagram homogeneity identify its marginal with the original p by an isomorphism A' ≃ X.
- note: general-scheme version of `infra_79_identify` / `infra_79_identify_bounded`
  (single-model). The anchors are retained because `A'` contains the image of `X`
  (aec.tex 3015: "choose level-ν subobjects A' ≤ U' of A ≤ U which contain I_p, b in their
  indicated places").
- excerpt: The retained anchors and bounded diagram homogeneity identify its marginal with the original p by an isomorphism A' ≃ X. Transport gives the required object over X.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Aligning along the identity does nothing. -/
theorem infra_79s_alignJoint_refl {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {idx ι : Type u} {X : SystemObject K S} (xs : idx ⊕ ι → Occurrence K S X) :
    alignJoint (Equiv.refl idx) xs = xs := by
  funext t
  rcases t with i | j <;> rfl

/-- **Theorem 7.9, identification (arbitrary scheme).** Let `bU` over `B` (level `λ`) realize
the tied-free lift along `ι : X → B` of a bounded `p` over `X` (level `ν ≤ λ`, sufficiently
closed), and let `A' ≤ U'` at level `ν` sit in `B ≤ U` with `A' ⊇ ι[X]` and the mark `b'` in
`U'`. Then a structural isomorphism `φ : X ≅ A'` carries `p` to `tp(b'/A')`. -/
theorem infra_79s_identify {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν ≤ l →
      ∀ (X : W.Object ν hν) (p : GaloisTypeRep K S W hν X), #p.idx < ν → p.ν = ν →
      ∀ {B U : W.Object l hl}
        (ι : SystemArrow K S (W.asSystem hν X) (W.asSystem hl B))
        (hι : W.permitted (X := X) (Y := B) ι)
        (f : SystemArrow K S (W.asSystem hl B) (W.asSystem hl U))
        (hf : W.permitted (X := B) (Y := U) f)
        (bU : p.idx → Occurrence K S (W.asSystem hl U)),
        SameGaloisType p ((asTuple f hf bU).restrict ι hι) (Equiv.refl _) (Equiv.refl _) →
        General.IsTiedFreeMixed ι ((asTuple f hf bU).restrict ι hι) (asTuple f hf bU)
          (Equiv.refl _) →
      ∀ {A' U' : W.Object ν hν}
        (toA : SystemArrow K S (W.asSystem hν A') (W.asSystem hl B))
        (toU : SystemArrow K S (W.asSystem hν U') (W.asSystem hl U))
        (incl' : SystemArrow K S (W.asSystem hν A') (W.asSystem hν U')),
        W.permitted (X := A') (Y := B) toA → W.permitted (X := U') (Y := U) toU →
        (hincl' : W.permitted (X := A') (Y := U') incl') →
        (∀ v, (f.onVertex v).comp (toA.onVertex v) = (toU.onVertex v).comp (incl'.onVertex v)) →
      ∀ (b' : p.idx → Occurrence K S (W.asSystem hν U')),
        (∀ k, bU k = ⟨(b' k).1, toU.onVertex (b' k).1 (b' k).2⟩) →
        (∀ v x, ∃ y, toA.onVertex v y = ι.onVertex v x) →
        ∃ (φ : SystemArrow K S (W.asSystem hν X) (W.asSystem hν A'))
          (hφ : W.IsStructIso (X := X) (Y := A') φ),
          SameGaloisType p
            (asTuple (SystemArrow.comp φ incl')
              (W.comp φ incl' (W.structural_iso X A' φ hφ) hincl') b')
            (Equiv.refl _) (Equiv.refl _) := by
  obtain ⟨T1, h1, Hseq⟩ := infra_79s_id_seq W hW T5 hT5
  obtain ⟨T2, h2, Htest⟩ := infra_79s_id_testing W hW T5 hT5
  obtain ⟨T3, h3, Htrans⟩ := infra_79s_galois_trans W hW T5 hT5
  refine ⟨T1 ∩ T2 ∩ T3, (h1.inter h2).inter h3, ?_⟩
  rintro ν l ⟨⟨n1, n2⟩, n3⟩ ⟨⟨l1, l2⟩, l3⟩ hν hl hνl X p hidx hpν B U ι hι f hf bU hgal hT
    A' U' toA toU incl' htoA htoU hincl' hsq b' hbU hX
  have hpl : p.ν ≤ l := hpν.le.trans hνl
  let q : GaloisTypeRep K S W hl B := asTuple f hf bU
  obtain ⟨τ0, hτ0, htest⟩ := Htest ν l n2 l2 hν hl hνl #p.idx hidx
  obtain ⟨seq, hτ, hlen⟩ := Hseq ν l n1 l1 hν hl hνl ι hι q rfl hidx τ0 hτ0
  obtain ⟨φ, hφ, hans⟩ :=
    infra_79s_anchor_transport ι toA hι htoA q hT seq hX hidx hνl hlen
  have hc := W.comp φ toA (W.structural_iso X A' φ hφ) htoA
  -- `final`: the mark `b'` over `X` through `φ` and `A' ≤ U'`, hosted at the base level `ν`.
  have h32 := infra_79s_id_section φ hφ toA toU incl' f hf htoA htoU hincl' hsq bU b' hbU
  -- Bounded diagram homogeneity (aec.tex 3026): the level-`l` restriction along `ι` and the
  -- level-`ν` tuple `b'` over `φ` agree on all small queries, so Theorem 6.6 with one host at the
  -- base level (`infra_79s_id_testing`, Corollary 6.7) identifies them.
  have h13 : SameGaloisType (q.restrict ι hι)
      (asTuple (SystemArrow.comp φ incl')
        (W.comp φ incl' (W.structural_iso X A' φ hφ) hincl') b')
      (Equiv.refl _) (Equiv.refl _) := by
    refine htest X (q.restrict ι hι)
      (asTuple (SystemArrow.comp φ incl')
        (W.comp φ incl' (W.structural_iso X A' φ hφ) hincl') b')
      (Equiv.refl _) rfl rfl le_rfl (fun {β} Z0 hβ => ?_)
    have hβν : #β < ν := hβ.trans_lt hτ0
    have d1 := hans Z0 (hβ.trans hτ) hβν
    have hsum : #(p.idx ⊕ β) < ν := by
      rw [mk_sum, lift_id, lift_id]
      exact add_lt_of_lt (W.eligible_infinite ν hν) hidx hβν
    have d2 := infra_79s_diagramEq_of_sameGalois h32 Z0 hsum (hsum.trans_le hνl)
    rw [infra_79s_alignJoint_refl] at d2
    have d2' := (infra_79s_alignJoint_refl _) ▸ d2
    have key := W.diagram_trans _ _ _ _ _ _ d1 (W.diagram_symm _ _ _ _ d2')
    exact (infra_79s_alignJoint_refl (typeJoint (p := q.restrict ι hι) Z0)).symm ▸ key
  exact ⟨φ, hφ, Htrans ν l n3 l3 hν hl hνl X p (q.restrict ι hι)
    (asTuple (SystemArrow.comp φ incl') (W.comp φ incl' (W.structural_iso X A' φ hφ) hincl') b')
    (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) rfl hpl hνl hidx hgal h13⟩

end
end AEC
end

/-! ### From infra_79s_m76_approx -/
section
/-!
- result: Lemma 7.6 (descent of isolation), mixed levels, arbitrary working scheme
- step: a bounded fragment Z of A controls the diagram of tied-free lifts with a bounded list of B
- excerpt: aec.tex 2916-2922 "Choose a sufficiently long bounded approximation list (w_i)_{i<τ} for this type inside A, where τ < ν. ... Put Z = ⋃_{i<τ} ran(w_i) ⊆ A. ... Thus all but the prescribed bounded number of i < τ give the diagram of that candidate with w. Choose one index outside the two exception sets. The candidates agree on w_i, because w_i lies in Z, so their free lifts agree on w."
- REPAIR OF STUB DECOMPOSITION: the fragment `Z` is chosen after a bound `σ < ν` on the length of the tuples `q_A` (`#qA.idx ≤ σ` instead of `#qA.idx < ν`), as in the paper, where the approximation list is chosen for the given `(u, c)`: aec.tex 2916 "Enlarge its testing bound to include the arities of w and (u, c)". The only user, `infra_79s_mixed_76`, has `q_A` in hand and takes `σ = |q_A|`.
- proof: `Z` is the concatenation of an approximation sequence of `tp(w/A)` inside `A` (`infra_79s_id_seq`) at query size above `(σ + |w| + ℵ₀)⁺`; approximation sequences of `q_A`, `q_A'` cut to that length (`infra_69s_exists_seq`, `infra_79s_seq_shrink`) give majority exception sets (`infra_79s_m76_majority`) below the length of the `w`-sequence; one index outside both (`infra_76_two_good`) reduces the answers on `w` to the agreement over `Z`.
- note: piece of `infra_79s_mixed_76`; single-model source `infra_78_sequence_mixed + infra_78_tied_majority_mixed + infra_76_two_good`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- For a list `w` from `B` of size below `ν`, a list `Z` from `A` of size below `ν` such that tied-free lifts of types agreeing over `Z` agree over `w`. -/
theorem infra_79s_m76_approx {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν ≤ l →
      ∀ {A : W.Object ν hν} {B : W.Object l hl}
        (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hl B))
        (hf : W.permitted (X := A) (Y := B) f)
        {ιW : Type u} (w : ιW → Occurrence K S (W.asSystem hl B)), #ιW < ν →
        ∀ σ, σ < ν →
        ∃ (ιZ : Type u) (Z : ιZ → Occurrence K S (W.asSystem hν A)), #ιZ < ν ∧
          ∀ (qA qA' : GaloisTypeRep K S W hν A) (qB qB' : GaloisTypeRep K S W hl B)
            (e : qA.idx ≃ qB.idx) (e' : qA'.idx ≃ qB'.idx) {uIdx cIdx : Type u}
            (eA : qA.idx ≃ uIdx ⊕ cIdx) (eA' : qA'.idx ≃ uIdx ⊕ cIdx),
            qA.ν = ν → qA'.ν = ν → qB.ν = l → qB'.ν = l → #qA.idx ≤ σ →
            SameGaloisType qA (qB.restrict f hf) e (Equiv.refl qB.idx) →
            SameGaloisType qA' (qB'.restrict f hf) e' (Equiv.refl qB'.idx) →
            General.IsTiedFreeMixed f qA qB e → General.IsTiedFreeMixed f qA' qB' e' →
            W.DiagramEq (X := qA.host) (Y := qA'.host)
              (alignJoint eA (typeJoint (p := qA) Z)) (alignJoint eA' (typeJoint (p := qA') Z)) →
            W.DiagramEq (X := qB.host) (Y := qB'.host)
              (alignJoint (e.symm.trans eA) (typeJoint (p := qB) w))
              (alignJoint (e'.symm.trans eA') (typeJoint (p := qB') w)) := by
  classical
  obtain ⟨tail⟩ := infra_72_testing_tail W hW T5 hT5
  obtain ⟨T9, h9, Hseq⟩ := infra_69s_exists_seq W hW T5 hT5
  obtain ⟨Ti, hi, Hid⟩ := infra_79s_id_seq W hW T5 hT5
  refine ⟨tail.T ∩ T9 ∩ Ti, (tail.subclass.inter h9).inter hi, ?_⟩
  rintro ν l ⟨⟨hνT, n9⟩, ni⟩ ⟨⟨hlT, l9⟩, li⟩ hν hl hνl A B f hf ιW w hw σ hσ
  have hν0 : ℵ₀ < ν := (tail.mem hνT).2.1
  let lam : Cardinal.{u} := max (max σ (#ιW)) ℵ₀
  have hlam : lam < ν := max_lt (max_lt hσ hw) hν0
  have hlam0 : ℵ₀ ≤ lam := le_max_right _ _
  have hsucc : Order.succ lam < ν := by
    obtain ⟨ℓ, -, hℓ, hℓν⟩ := (tail.mem hνT).1.2.2 lam hlam
    exact (Order.succ_le_of_lt hℓ).trans_lt hℓν
  let Q : GaloisTypeRep K S W hl B := ⟨l, hl, B, SystemArrow.refl _,
    W.structural_iso B B (SystemArrow.refl _) (W.isStructIso_refl B), ιW, w⟩
  obtain ⟨Sq, hSτ, hSl⟩ := Hid ν l ni li hν hl hνl f hf Q rfl hw _ hsucc
  refine ⟨Sq.κIndex × ιW, fun x => Sq.family x.1 x.2, Sq.concat_bounded, ?_⟩
  intro qA qA' qB qB' e e' uIdx cIdx eA eA' hAν hA'ν hBν hB'ν hlen hgal hgal' htied htied' hDE
  have hlen' : #qA'.idx ≤ σ := (Cardinal.mk_congr (eA.trans eA'.symm)).symm.le.trans hlen
  have hwl : #ιW ≤ lam := (le_max_right _ _).trans (le_max_left _ _)
  have hσl : σ ≤ lam := (le_max_left _ _).trans (le_max_left _ _)
  -- approximation sequences of `q_A`, `q_A'` of length `(lam)⁺`
  have hshort : ∀ (q : GaloisTypeRep K S W hν A), q.ν = ν → #q.idx ≤ σ →
      ∃ s : ApproximationSequence q, #ιW ≤ s.τ ∧ s.τ + ℵ₀ < #s.κIndex ∧
        #(s.κIndex × q.idx) ≤ Order.succ lam := by
    intro q hq hqσ
    obtain ⟨s0, hs0, hl0, -, hτ0⟩ := Hseq ν n9 hν q hq (hqσ.trans_lt hσ) lam hlam
    obtain ⟨s, hsτ, hsl, hsκ⟩ := infra_79s_seq_shrink s0 hl0
    have hτ : s.τ = lam := by rw [hsτ, hτ0]; exact max_eq_left hlam0
    refine ⟨s, hτ ▸ hwl, hsl, ?_⟩
    have hinf : ℵ₀ ≤ Order.succ lam := hlam0.trans (Order.le_succ _)
    have hqs : #q.idx ≤ Order.succ lam := hqσ.trans (hσl.trans (Order.le_succ _))
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, hsκ, hτ0, max_eq_left hlam0,
      Cardinal.add_eq_left hlam0 hlam0]
    exact (mul_le_mul' le_rfl hqs).trans (Cardinal.mul_eq_self hinf).le
  obtain ⟨s1, hs1w, hs1l, hs1c⟩ := hshort qA hAν hlen
  obtain ⟨s2, hs2w, hs2l, hs2c⟩ := hshort qA' hA'ν hlen'
  have hwν : #ιW < ν := hw
  obtain ⟨E1, hE1, hg1⟩ := infra_79s_m76_majority hW hνl f hf qA qB e htied s1 hs1l w hs1w hwν Sq
    (hs1c.trans hSτ)
  obtain ⟨E2, hE2, hg2⟩ := infra_79s_m76_majority hW hνl f hf qA' qB' e' htied' s2 hs2l w hs2w
    hwν Sq (hs2c.trans hSτ)
  obtain ⟨k, hk1, hk2⟩ := infra_76_two_good E1 E2 (c := Sq.τ + ℵ₀) le_add_self
    (hE1.trans (add_le_add (hs1c.trans hSτ) le_rfl))
    (hE2.trans (add_le_add (hs2c.trans hSτ) le_rfl)) hSl
  have d1 := WorkingScheme.diagramEq_precomp (W := W) _ _ _ _ (Sum.map eA.symm id)
    (Sum.map_injective.mpr ⟨eA.symm.injective, Function.injective_id⟩) (hg1 k hk1)
  have d2 := WorkingScheme.diagramEq_precomp (W := W) _ _ _ _ (Sum.map eA'.symm id)
    (Sum.map_injective.mpr ⟨eA'.symm.injective, Function.injective_id⟩) (hg2 k hk2)
  have dk := WorkingScheme.diagramEq_precomp (W := W) _ _ _ _
    (Sum.map id (fun b : ιW => (k, b)))
    (Sum.map_injective.mpr ⟨Function.injective_id, fun a b h => (Prod.ext_iff.mp h).2⟩) hDE
  have d1' : W.DiagramEq (X := qA.host) (Y := qB.host)
      (alignJoint eA (typeJoint (p := qA) (Sq.family k)))
      (alignJoint (e.symm.trans eA) (typeJoint (p := qB) w)) := by
    convert d1 using 1 <;> funext t <;> rcases t with t | t <;> rfl
  have d2' : W.DiagramEq (X := qA'.host) (Y := qB'.host)
      (alignJoint eA' (typeJoint (p := qA') (Sq.family k)))
      (alignJoint (e'.symm.trans eA') (typeJoint (p := qB') w)) := by
    convert d2 using 1 <;> funext t <;> rcases t with t | t <;> rfl
  have hx : (fun j => alignJoint eA (typeJoint (p := qA)
      (fun x : Sq.κIndex × ιW => Sq.family x.1 x.2)) (Sum.map id (fun b : ιW => (k, b)) j)) =
      alignJoint eA (typeJoint (p := qA) (Sq.family k)) := by
    funext t; rcases t with t | t <;> rfl
  have hy : (fun j => alignJoint eA' (typeJoint (p := qA')
      (fun x : Sq.κIndex × ιW => Sq.family x.1 x.2)) (Sum.map id (fun b : ιW => (k, b)) j)) =
      alignJoint eA' (typeJoint (p := qA') (Sq.family k)) := by
    funext t; rcases t with t | t <;> rfl
  rw [hx, hy] at dk
  have dk' : W.DiagramEq (X := qA.host) (Y := qA'.host)
      (alignJoint eA (typeJoint (p := qA) (Sq.family k)))
      (alignJoint eA' (typeJoint (p := qA') (Sq.family k))) := dk
  exact W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ d1')
    (W.diagram_trans _ _ _ _ _ _ dk' d2')

end
end AEC
end

/-! ### From infra_79s_retraction_pair -/
section
/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- source: source/openai-tex/build/sections/07-isolation.tex:534-545
- step: Here is the closure construction. Start with level-ν sections containing the desired entries. From the current top of size ν, adjoin to the next base all its images under the ν selected maps; there are at most ν · ν = ν coordinates. Enlarge the next top to contain that base and the old top. Iterate countably many times and take unions.
- note: general-scheme version of `infra_79_retraction_pair_statement` (single-model).
- excerpt: Same-level chain closure and the common upper bound clause into A, U give the pair and (6).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Theorem 7.9, retraction pair (arbitrary scheme).** For `ν ≤ λ` sufficiently closed, a
level-`λ` pair `B ≤ U`, a map `ι : X → B` from a level-`ν` object and a bounded mark `bU` in `U`:
a level-`ν` pair `A' ≤ U'` with a commuting square into `B ≤ U`, `A' ⊇ ι[X]`, the mark in `U'`,
and `ν` permitted arrows `r_j : U → B` (Corollary 6.16), each fixing all but finitely many
indices on every `a ∈ B`, with `r_j[U'] ⊆ A'` (display (6)). -/
theorem infra_79s_retraction_pair {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν ≤ l →
      ∀ (X : W.Object ν hν) (B U : W.Object l hl)
        (ι : SystemArrow K S (W.asSystem hν X) (W.asSystem hl B))
        (hι : W.permitted (X := X) (Y := B) ι)
        (f : SystemArrow K S (W.asSystem hl B) (W.asSystem hl U))
        (hf : W.permitted (X := B) (Y := U) f)
        {uIdx : Type u} (bU : uIdx → Occurrence K S (W.asSystem hl U)), #uIdx < ν →
      ∃ (A' U' : W.Object ν hν)
        (toA : SystemArrow K S (W.asSystem hν A') (W.asSystem hl B))
        (toU : SystemArrow K S (W.asSystem hν U') (W.asSystem hl U))
        (incl' : SystemArrow K S (W.asSystem hν A') (W.asSystem hν U'))
        (b' : uIdx → Occurrence K S (W.asSystem hν U'))
        (ιs : Type u) (r : ιs → SystemArrow K S (W.asSystem hl U) (W.asSystem hl B)),
        W.permitted (X := A') (Y := B) toA ∧ W.permitted (X := U') (Y := U) toU ∧
        W.permitted (X := A') (Y := U') incl' ∧ (∀ i, W.permitted (X := U) (Y := B) (r i)) ∧
        (∀ v, (f.onVertex v).comp (toA.onVertex v) = (toU.onVertex v).comp (incl'.onVertex v)) ∧
        (∀ k, bU k = ⟨(b' k).1, toU.onVertex (b' k).1 (b' k).2⟩) ∧
        (∀ v x, ∃ y, toA.onVertex v y = ι.onVertex v x) ∧
        #ιs = ν ∧
        (∀ a : Occurrence K S (W.asSystem hl B),
          Finite {i : ιs // (r i).onVertex a.1 (f.onVertex a.1 a.2) ≠ a.2}) ∧
        (∀ v i (x : ((W.asSystem hν U').obj v).carrier),
          ∃ y, toA.onVertex v y = (r i).onVertex v (toU.onVertex v x)) := by
  obtain ⟨T1, h1, H1⟩ := infra_79s_rp_family W hW T5 hT5
  obtain ⟨T2, h2, H2⟩ := infra_79s_rp_closure W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  rintro ν l ⟨n1, n2⟩ ⟨l1, l2⟩ hν hl hνl X B U ι hι f hf uIdx bU hu
  obtain ⟨ιs, r, hr, hcard, hfin⟩ := H1 ν l n1 l1 hν hl hνl B U f hf
  obtain ⟨A', U', toA, toU, incl', b', h1', h2', h3', hc, hb, hX, hR⟩ :=
    H2 ν l n2 l2 hν hl hνl X B U ι hι f hf bU hu ιs r hr hcard
  exact ⟨A', U', toA, toU, incl', b', ιs, r, h1', h2', h3', hr, hc, hb, hX, hcard, hfin, hR⟩

end
end AEC
end

/-! ### From infra_79s_lift_continuity -/
section
/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- step: the free lift keeps the continuity condition (Definition 7.7)
- excerpt: aec.tex 2928 "A bounded marginal type p satisfies the continuity condition used here if the following holds at every sufficiently closed eligible level to which p is freely lifted."
- proof: port of the single-model `infra_78_def77_transfer_lift`: on the same tail, a chain mark whose stage-0 restriction is the tied free lift of the lifted type along `B → X₀` is the tied free lift of `p` along `X → B → X₀` (transitivity, `infra_79s_tied_trans`), so Definition 7.7 for `p` applies. Interpretation, not a repair.
- note: piece of `infra_79s_lift`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The continuity condition of Definition 7.7 passes from `p` to its tied-free lift at a larger level. -/
theorem infra_79s_lift_continuity {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν < l →
      ∀ {X : W.Object ν hν} {B Y : W.Object l hl}
        (ι : SystemArrow K S (W.asSystem hν X) (W.asSystem hl B))
        (hι : W.permitted (X := X) (Y := B) ι)
        (g : SystemArrow K S (W.asSystem hl B) (W.asSystem hl Y))
        (hg : W.permitted (X := B) (Y := Y) g)
        (p : GaloisTypeRep K S W hν X) (bq : p.idx → Occurrence K S (W.asSystem hl Y)),
        #p.idx < ν → General.SatisfiesContinuityTied Cl p →
        SameGaloisType p ((asTuple g hg bq).restrict ι hι) (Equiv.refl _) (Equiv.refl _) →
        General.IsTiedFreeMixed ι p (asTuple g hg bq) (Equiv.refl _) →
        General.SatisfiesContinuityTied Cl (asTuple g hg bq) := by
  obtain ⟨tail⟩ := infra_72_testing_tail W hW T5 hT5
  refine ⟨tail.T, tail.subclass, ?_⟩
  intro ν l hνT hlT hν hl hνl X B Y ι hι g hg p bq hidx hp hgal hT0
  obtain ⟨T, hT, hTE, hTC, H⟩ := hp
  refine ⟨T, hT, hTE, hTC, fun μ' hμ' hle C g' hg' b e hbν hmix hst => ?_⟩
  have hm := infra_79s_tied_trans hW ι hι g' hg' p (asTuple g hg bq)
    (b.restrict (C.toUnion 0 C.hlim.1) (C.toUnion_arrow 0 C.hlim.1)) (Equiv.refl _) e hνl.le hle
    hT0 hmix
  exact H μ' hμ' (hνl.le.trans hle) C (SystemArrow.comp ι g') (W.comp ι g' hι hg') b
    ((Equiv.refl _).trans e) hbν hm hst

end
end AEC
end

/-! ### From infra_79s_transport -/
section
/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- source: source/openai-tex/build/sections/07-isolation.tex:528-531
- step: Proposition 7.8 realizes the lifted type itself, so a realization of the same Galois type
  over B has the same restriction to X and is tied-free over X (Galois types are determined by
  diagrams, Theorem 6.6, at sufficiently closed levels).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Theorem 7.9, transport to Proposition 7.8's realization (arbitrary scheme).** -/
theorem infra_79s_transport {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν < l →
      ∀ (X : W.Object ν hν) (p : GaloisTypeRep K S W hν X), #p.idx < ν → p.ν ≤ l →
      ∀ {B Y U : W.Object l hl}
        (ι : SystemArrow K S (W.asSystem hν X) (W.asSystem hl B))
        (hι : W.permitted (X := X) (Y := B) ι)
        (g : SystemArrow K S (W.asSystem hl B) (W.asSystem hl Y))
        (hg : W.permitted (X := B) (Y := Y) g)
        (f : SystemArrow K S (W.asSystem hl B) (W.asSystem hl U))
        (hf : W.permitted (X := B) (Y := U) f)
        (bq : p.idx → Occurrence K S (W.asSystem hl Y))
        (bU : p.idx → Occurrence K S (W.asSystem hl U)),
        SameGaloisType p ((asTuple g hg bq).restrict ι hι) (Equiv.refl _) (Equiv.refl _) →
        General.IsTiedFreeMixed ι ((asTuple g hg bq).restrict ι hι) (asTuple g hg bq)
          (Equiv.refl _) →
        SameGaloisType (asTuple g hg bq) (asTuple f hf bU) (Equiv.refl _) (Equiv.refl _) →
        SameGaloisType p ((asTuple f hf bU).restrict ι hι) (Equiv.refl _) (Equiv.refl _) ∧
        General.IsTiedFreeMixed ι ((asTuple f hf bU).restrict ι hι) (asTuple f hf bU)
          (Equiv.refl _) := by
  obtain ⟨T1, h1, H1⟩ := infra_79s_galois_trans W hW T5 hT5
  obtain ⟨T2, h2, H2⟩ := infra_79s_tied_type W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  rintro ν l ⟨n1, n2⟩ ⟨l1, l2⟩ hν hl hνl X p hsmall hpl B Y U ι hι g hg f hf bq bU hgal htied hBU
  refine ⟨H1 ν l n1 l1 hν hl hνl.le X p ((asTuple g hg bq).restrict ι hι)
    ((asTuple f hf bU).restrict ι hι) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) rfl hpl le_rfl
    hsmall hgal (infra_79s_restrict_type ι hι hBU), ?_⟩
  exact H2 ν l n2 l2 hν hl hνl.le ι hι (asTuple g hg bq) (asTuple f hf bU) (Equiv.refl _) rfl rfl
    hsmall hBU htied

end
end AEC
end
