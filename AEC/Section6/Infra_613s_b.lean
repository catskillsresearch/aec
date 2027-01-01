module

public import AEC.Section7.GeneralPackage
public import AEC.Section6.TiedFreeUpToScheme
public import AEC.Section6.infra_613s_trap
public import AEC.Section6.infra_613s_trans
public import AEC.Section6.infra_69s_exists_seq
public import AEC.Section7.Infra_72
public import AEC.Section7.ClosureLevelT
public import AEC.Section6.Infra_610s_b_b
public import AEC.Section7.Infra_79s_s0_a

@[expose] public section
/-! ### From infra_613s_bounded -/
section
/-!
- result: Proposition 6.13 (local character and continuity), arbitrary working scheme
- step: local character at a bounded query size: some stage is free on all queries of size at most τ₀
- excerpt: aec.tex 2746 "If p = tp(v/A) and either v is finite or |v| < cf(δ), then p is free from some A_i."
- note: any-scheme port of `infra_78_tied_local_bounded` (`AEC/Section7/TiedLocalCharacter.lean`): a Lemma 6.9 sequence at size `τ₀` with a regular length on one side of `cf δ` (`infra_69s_exists_seq`, shortened), trapped in a stage (`infra_613s_trap`); any sequence of `p ↾ A_i` with a move is compared with the trapped one through a common saturation move. Piece of `infra_613s_local`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Common move (any scheme): one query from `B` is a sequence-move over two approximation
sequences at once. Port of `infra_78_common_move_mixed` at one level. -/
theorem infra_613s_common_move {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f)
    {q : GaloisTypeRep K S W hμ A}
    (seq seq' : ApproximationSequence q) {ι : Type u}
    (Z : ι → Occurrence K S (W.asSystem hμ B)) (hι : #ι < μ) :
    ∃ Z1 : ι → Occurrence K S (W.asSystem hμ A),
      General.infra_73_isMove f seq Z Z1 ∧ General.infra_73_isMove f seq' Z Z1 := by
  classical
  let xs : (seq.κIndex × q.idx) ⊕ (seq'.κIndex × q.idx) →
      Occurrence K S (W.asSystem hμ A) :=
    Sum.elim (fun ij => seq.family ij.1 ij.2) (fun ij => seq'.family ij.1 ij.2)
  have hxs : #((seq.κIndex × q.idx) ⊕ (seq'.κIndex × q.idx)) < μ := by
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt (W.eligible_infinite μ hμ) seq.concat_bounded seq'.concat_bounded
  obtain ⟨Z1, hZ1⟩ := infra_610s_move_mixed hW f hf le_rfl xs Z hxs hι
  refine ⟨Z1, fun i => ?_, fun i => ?_⟩
  · let ρ : q.idx ⊕ ι → ((seq.κIndex × q.idx) ⊕ (seq'.κIndex × q.idx)) ⊕ ι := fun t =>
      match t with
      | Sum.inl j => Sum.inl (Sum.inl (i, j))
      | Sum.inr k => Sum.inr k
    have hρ : Function.Injective ρ := by
      intro x y hxy
      cases x <;> cases y <;> simp_all [ρ]
    have hpre := WorkingScheme.diagramEq_precomp (W := W) A B _ _ ρ hρ hZ1
    convert hpre using 1 <;> funext t <;> cases t <;> rfl
  · let ρ : q.idx ⊕ ι → ((seq.κIndex × q.idx) ⊕ (seq'.κIndex × q.idx)) ⊕ ι := fun t =>
      match t with
      | Sum.inl j => Sum.inl (Sum.inr (i, j))
      | Sum.inr k => Sum.inr k
    have hρ : Function.Injective ρ := by
      intro x y hxy
      cases x <;> cases y <;> simp_all [ρ]
    have hpre := WorkingScheme.diagramEq_precomp (W := W) A B _ _ ρ hρ hZ1
    convert hpre using 1 <;> funext t <;> cases t <;> rfl

/-- **Proposition 6.13, local character at a bounded query size (any scheme).** -/
theorem infra_613s_bounded {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (C : General.LevelKChain W hμ)
        (p : GaloisTypeRep K S W hμ C.unionObj),
        p.ν = μ → #p.idx < μ → #p.idx < C.δ.cof →
        ∀ τ₀ : Cardinal.{u}, ℵ₀ ≤ τ₀ → τ₀ < μ →
        ∃ (i : Ordinal.{u}) (hi : i < C.δ),
          General.IsTiedFreeUpTo (C.toUnion i hi)
            (p.restrict (C.toUnion i hi) (C.toUnion_arrow i hi)) p (Equiv.refl _) τ₀ := by
  classical
  obtain ⟨tail⟩ := infra_72_testing_tail W hW T5 hT5
  obtain ⟨T1, h1, Hseq⟩ := infra_69s_exists_seq W hW T5 hT5
  refine ⟨tail.T ∩ T1, tail.subclass.inter h1, ?_⟩
  rintro μ ⟨hμT, hμ1⟩ hμ C p hpν hidx hcof τ₀ hτ₀ hτ₀μ
  have hmemT := tail.mem hμT
  have hPel : μ ∈ tail.C.P.eligible := testingClosed_mem_eligible tail.C tail.g hmemT
  -- the length of the sequence: above `τ₀`, `|p|`, and `cf δ` when that is below `μ`
  let lam : Cardinal.{u} :=
    if C.δ.cof < μ then max τ₀ (max #p.idx C.δ.cof) else max τ₀ #p.idx
  have hlamμ : lam < μ := by
    simp only [lam]
    split_ifs with h
    · exact max_lt hτ₀μ (max_lt hidx h)
    · exact max_lt hτ₀μ hidx
  have hτ₀lam : τ₀ ≤ lam := by
    simp only [lam]
    split_ifs <;> exact le_max_left _ _
  obtain ⟨seq0, hlo, hlong0, hτμ0, hτeq⟩ := Hseq μ hμ1 hμ p hpν hidx lam hlamμ
  have hτinf : ℵ₀ ≤ seq0.τ := hτeq ▸ le_max_right _ _
  have hτ₀τ : τ₀ ≤ seq0.τ := hτ₀lam.trans hlo
  -- shorten to the regular length `κ = τ⁺`
  let κ : Cardinal.{u} := Order.succ seq0.τ
  have hκle : κ ≤ #seq0.κIndex :=
    Order.succ_le_of_lt ((le_self_add).trans_lt hlong0)
  have hκμ : κ < μ :=
    (Order.succ_le_of_lt (cantor seq0.τ)).trans_lt
      (hPel.1.working.strongLimit.isStrongPrelimit hτμ0)
  have hκinf : ℵ₀ ≤ κ := hτinf.trans (Order.le_succ _)
  have hreg : κ.IsRegular := Cardinal.isRegular_succ hτinf
  obtain ⟨T0, hT0⟩ := Cardinal.le_mk_iff_exists_set.mp hκle
  let seq : ApproximationSequence p :=
    { τ := seq0.τ
      κIndex := ↥T0
      family := fun s => seq0.family s.1
      concat_bounded := by
        refine lt_of_le_of_lt ?_ seq0.concat_bounded
        refine Cardinal.mk_le_of_injective (f := fun x : ↥T0 × p.idx => (x.1.1, x.2)) ?_
        rintro ⟨a, b⟩ ⟨c, d⟩ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Subtype.ext h.1) h.2
      few_exceptions := fun {β} Z hZ => by
        refine le_trans ?_ (seq0.few_exceptions Z hZ)
        refine Cardinal.mk_le_of_injective (f := fun s => ⟨s.1.1, s.2⟩) ?_
        intro s₁ s₂ hs
        have h := congrArg Subtype.val hs
        exact Subtype.ext (Subtype.ext h) }
  have hseqτ : seq.τ = seq0.τ := rfl
  have hseqκ : #seq.κIndex = κ := hT0
  have hprod : #seq.κIndex * #p.idx < μ := by
    rw [hseqκ]
    exact mul_lt_of_lt (W.eligible_infinite μ hμ) hκμ hidx
  have hlen : seq.τ + ℵ₀ < #seq.κIndex := by
    rw [hseqκ, hseqτ, add_eq_left hτinf hτinf]
    exact Order.lt_succ seq0.τ
  have hside : #seq.κIndex < C.δ.cof ∨ C.δ.cof < #seq.κIndex := by
    rw [hseqκ]
    by_cases hc : C.δ.cof < μ
    · right
      have hcl : C.δ.cof ≤ lam := by
        simp only [lam, hc, ↓reduceIte]
        exact (le_max_right _ _).trans (le_max_right _ _)
      exact (hcl.trans hlo).trans_lt (Order.lt_succ seq0.τ)
    · left
      exact hκμ.trans_le (not_lt.mp hc)
  obtain ⟨i, hi, seq', emb, hτeq', hlen', _, hpush⟩ :=
    infra_613s_trap C p seq hcof hidx hτμ0 hprod hlen (hseqκ ▸ hκμ) (hseqκ ▸ hreg) hside
  refine ⟨i, hi, ?_⟩
  intro seqA ι Z Z0 hκA hιA hιμ hι0 hmove
  have hιs : #ι ≤ seq.τ := hι0.trans hτ₀τ
  have hι' : #ι ≤ seq'.τ := by rw [hτeq']; exact hιs
  obtain ⟨Z1, hZ1a, hZ1b⟩ :=
    infra_613s_common_move hW (C.toUnion i hi) (C.toUnion_arrow i hi) seqA seq' Z hιμ
  have hcι : ℵ₀ ≤ #ι + ℵ₀ := le_add_self
  obtain ⟨a, ha1, ha2⟩ := infra_78_exists_outside_two
    {a | ¬ W.DiagramEq (X := p.host) (Y := C.obj i hi)
      (typeJoint (p := p.restrict (C.toUnion i hi) (C.toUnion_arrow i hi)) Z0)
      (seqJoint (seqA.family a) Z0)}
    {a | ¬ W.DiagramEq (X := p.host) (Y := C.obj i hi)
      (typeJoint (p := p.restrict (C.toUnion i hi) (C.toUnion_arrow i hi)) Z1)
      (seqJoint (seqA.family a) Z1)}
    hcι (seqA.few_exceptions Z0 hιA) (seqA.few_exceptions Z1 hιA)
    ((add_le_add hιA le_rfl).trans_lt hκA)
  simp only [Set.mem_ofPred_eq, not_not] at ha1 ha2
  have E1 := W.diagram_trans _ _ _ _ _ _
    (W.diagram_trans _ _ _ _ _ _
      (W.diagram_trans _ _ _ _ _ _ ha1 (hmove a))
      (W.diagram_symm _ _ _ _ (hZ1a a)))
    (W.diagram_symm _ _ _ _ ha2)
  have hexc : #{s : seq'.κIndex // ¬ W.DiagramEq (X := p.host) (Y := C.unionObj)
      (typeJoint (p := p) Z) (seqJoint (seq.family (emb s)) Z)} ≤ #ι + ℵ₀ := by
    refine le_trans ?_ (seq.few_exceptions Z hιs)
    refine Cardinal.mk_le_of_injective (f := fun s => ⟨emb s.1, s.2⟩) ?_
    intro s₁ s₂ hs
    apply Subtype.ext
    have := congrArg Subtype.val hs
    exact emb.injective this
  obtain ⟨s, hs1, hs2⟩ := infra_78_exists_outside_two
    {s | ¬ W.DiagramEq (X := p.host) (Y := C.obj i hi)
      (typeJoint (p := p.restrict (C.toUnion i hi) (C.toUnion_arrow i hi)) Z1)
      (seqJoint (seq'.family s) Z1)}
    {s | ¬ W.DiagramEq (X := p.host) (Y := C.unionObj)
      (typeJoint (p := p) Z) (seqJoint (seq.family (emb s)) Z)}
    hcι (seq'.few_exceptions Z1 hι') hexc
    ((add_le_add hιs le_rfl).trans_lt hlen')
  simp only [Set.mem_ofPred_eq, not_not] at hs1 hs2
  have hfam : (fun j => (⟨(seq'.family s j).1,
      (C.toUnion i hi).onVertex (seq'.family s j).1 (seq'.family s j).2⟩ :
        Occurrence K S (W.asSystem hμ C.unionObj))) =
      seq.family (emb s) := funext fun j => hpush s j
  have hmv := hZ1b s
  rw [hfam] at hmv
  have E2 := W.diagram_trans _ _ _ _ _ _
    (W.diagram_trans _ _ _ _ _ _ hs1 hmv) (W.diagram_symm _ _ _ _ hs2)
  have E := W.diagram_trans _ _ _ _ _ _ E1 E2
  exact infra_613s_diagramEq_of_eq E (fun t => rfl) (fun t => by cases t <;> rfl)

end
end AEC
end

/-! ### From infra_613s_upto -/
section
/-!
- result: Proposition 6.13 (local character and continuity), arbitrary working scheme
- step: testing reduction: freeness on all queries up to the testing size is freeness
- excerpt: aec.tex 2710 "There is a specified actual type p_B over B, called its free lift, extending p. At every desired query size whose approximation and testing costs are bounded at the originating level, it is computed by transporting sufficiently long approximations in A. At one level this includes every bounded query size"
- note: any-scheme port of `infra_78_tiedFree_of_upTo` (`AEC/Section7/TiedLocalCharacter.lean`): compare with the tied free lift (`infra_610s_exist`); on tests up to the testing bound both answer as `q ↾ A`, so Theorem 6.6 (`infra_72_differing_test`) makes them one Galois type. The test size `τ₀` depends only on the level and the arity `|v| = κ` (the testing bound of Theorem 6.6 is a function of the arity, not assumed monotone). Piece of `infra_613s_local`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

set_option maxHeartbeats 1600000 in
/-- **Testing reduction for tied freeness (any scheme).** -/
theorem infra_613s_upto {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (κ : Cardinal.{u}), κ < μ →
        ∃ τ₀ : Cardinal.{u}, ℵ₀ ≤ τ₀ ∧ τ₀ < μ ∧
          ∀ {A B : W.Object μ hμ}
            (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
            (hf : W.permitted (X := A) (Y := B) f) (q : GaloisTypeRep K S W hμ B),
            q.ν = μ → #q.idx = κ →
            General.IsTiedFreeUpTo f (q.restrict f hf) q (Equiv.refl _) τ₀ →
            General.IsTiedFree f (q.restrict f hf) q (Equiv.refl _) := by
  classical
  obtain ⟨tail⟩ := infra_72_testing_tail W hW T5 hT5
  obtain ⟨T1, h1, Hseq⟩ := infra_69s_exists_seq W hW T5 hT5
  obtain ⟨T2, h2, Hex⟩ := infra_610s_exist W hW T5 hT5
  refine ⟨(tail.T ∩ T1) ∩ T2, (tail.subclass.inter h1).inter h2, ?_⟩
  rintro μ ⟨⟨hμT, hμ1⟩, hμ2⟩ hμ κ hκ
  have hμ0 : ℵ₀ < μ := (tail.mem hμT).2.1
  have hg : tail.g (max κ ℵ₀) < μ :=
    (tail.mem hμT).2.2 _ (le_max_right _ _) (max_lt hκ hμ0)
  refine ⟨max (tail.g (max κ ℵ₀)) ℵ₀, le_max_right _ _, max_lt hg hμ0, ?_⟩
  intro A B f hf q hqν hidx hup
  have hidxμ : #q.idx < μ := hidx ▸ hκ
  obtain ⟨qB, eB, hBν, -, hTBM⟩ :=
    Hex μ μ hμ2 hμ2 hμ hμ le_rfl f hf (q.restrict f hf) hqν hidxμ
  have hTB : General.IsTiedFree f (q.restrict f hf) qB eB := hTBM
  have hS : SameGaloisType qB q eB.symm (Equiv.refl q.idx).symm := by
    by_contra hneq
    obtain ⟨β, Y, hβ, hnot⟩ := infra_72_differing_test hW tail hμT qB q eB.symm
      (Equiv.refl q.idx).symm hBν hqν hidxμ hneq
    apply hnot
    have hβ' : #β ≤ tail.g (max κ ℵ₀) := by rw [← hidx]; exact hβ
    obtain ⟨seq, hlo, hlong, -, -⟩ := Hseq μ hμ1 hμ (q.restrict f hf) hqν hidxμ _ hg
    have hβτ : #β ≤ seq.τ := hβ'.trans hlo
    have hβμ : #β < μ := hβ'.trans_lt hg
    obtain ⟨Y0, hmv⟩ := infra_610s_ta_move hW f hf le_rfl seq Y hβμ
    have d1 := hTB seq Y Y0 hlong hβτ hβμ hmv
    have d2 := hup seq Y Y0 hlong hβτ hβμ (hβ'.trans (le_max_left _ _)) hmv
    have d := W.diagram_trans qB.host q.host q.host _ _ _
      (W.diagram_symm q.host qB.host _ _ d1) d2
    exact infra_613s_diagramEq_of_eq d (fun t => by cases t <;> rfl) (fun t => by cases t <;> rfl)
  intro seq' ι Z Z0' hlong' hι' hιμ hmv
  have dL := hTB seq' Z Z0' hlong' hι' hιμ hmv
  have hsum : #(q.idx ⊕ ι) < μ := by
    simp only [mk_sum, lift_id]
    exact add_lt_of_lt hμ0.le hidxμ hιμ
  have hs1 : #(q.idx ⊕ ι) < qB.ν := by rw [hBν]; exact hsum
  have hs2 : #(q.idx ⊕ ι) < q.ν := by rw [hqν]; exact hsum
  have dS := infra_79s_diagramEq_of_sameGalois hS Z hs1 hs2
  have dS' : W.DiagramEq (X := qB.host) (Y := q.host)
      (infra_612_anchored eB qB.incl qB.val Z)
      (infra_612_anchored (Equiv.refl q.idx) q.incl q.val Z) :=
    infra_613s_diagramEq_of_eq dS (fun t => by cases t <;> rfl) (fun t => by cases t <;> rfl)
  exact W.diagram_trans _ qB.host q.host _ _ _ dL dS'

end
end AEC
end

/-! ### From infra_613s_local -/
section
/-!
- result: Proposition 6.13 (local character and continuity), arbitrary working scheme
- step: first clause: a type over the union of a same-level chain with `|v| < cf δ` is free from some stage
- excerpt: aec.tex 2746 "Proposition 6.13 (Local character and continuity). Let (A_i : i < δ) be an increasing chain of objects at one eligible level µ, whose union A has size µ, and let δ be a nonzero limit ordinal. If p = tp(v/A) and either v is finite or |v| < cf(δ), then p is free from some A_i."
- note: "free from A_i" is tied freeness `General.IsTiedFree (A_i → A) (p ↾ A_i) p` (Theorem 6.10's free lift, as in the single-model `proposition_6_13`); `|v| < µ` is the bounded arity of Section 6 ("|v| ≤ σ"); the finite case is included since `cf δ ≥ ℵ₀`. Any-scheme port of `infra_78_tied_local` (single model, `AEC/Section7/TiedLocalCharacter.lean`). The levels are an eligible subclass of `T5` (Convention 5.3). Piece of `infra_713s_cont_finite`.
- proof: local character at the testing size (`infra_613s_bounded`) and the testing reduction (`infra_613s_upto`), as `infra_78_tied_local`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Proposition 6.13, local character (any scheme).** -/
theorem infra_613s_local {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (C : General.LevelKChain W hμ)
        (p : GaloisTypeRep K S W hμ C.unionObj),
        p.ν = μ → #p.idx < μ → #p.idx < C.δ.cof →
        ∃ (i : Ordinal.{u}) (hi : i < C.δ),
          General.IsTiedFree (C.toUnion i hi)
            (p.restrict (C.toUnion i hi) (C.toUnion_arrow i hi)) p (Equiv.refl _) := by
  obtain ⟨T1, h1, Hb⟩ := infra_613s_bounded W hW T5 hT5
  obtain ⟨T2, h2, Hu⟩ := infra_613s_upto W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  rintro μ ⟨m1, m2⟩ hμ C p hpν hidx hcof
  obtain ⟨τ₀, hτ₀, hτ₀μ, Hred⟩ := Hu μ m2 hμ #p.idx hidx
  obtain ⟨i, hi, hup⟩ := Hb μ m1 hμ C p hpν hidx hcof τ₀ hτ₀ hτ₀μ
  exact ⟨i, hi, Hred (C.toUnion i hi) (C.toUnion_arrow i hi) p hpν rfl hup⟩

end
end AEC
end
