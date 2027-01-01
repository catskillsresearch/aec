module

public import AEC.Section7.GeneralPackage
public import AEC.Section6.infra_69s_exists_seq
public import AEC.Section6.Infra_610s_b_a
public import AEC.Section6.Infra_610s_a
public import AEC.Section7.Infra_72
public import AEC.Section7.Infra_79s_s0_a

@[expose] public section
/-! ### From infra_610s_tied_at -/
section
/-!
- result: Theorem 6.10 (stationary free extension), arbitrary working scheme, mixed levels
- step: a placement over `B` answering, on a move of every query it covers, as the majority of a long approximation sequence for `p`
- excerpt: aec.tex 2710 "There is a specified actual type p_B over B, called its free lift, extending p. At every desired query size whose approximation and testing costs are bounded at the originating level, it is computed by transporting sufficiently long approximations in A ... in a mixed-level use the costs must remain below the level of A." With Lemma 6.9 (aec.tex 2701 "At sufficiently closed levels there are approximation sequences for p = tp(v/A) at size τ, of every prescribed bounded infinite length κ").
- note: piece of `infra_610s_exist`; single-model source `infra_78_tied_at_mixed` (Lemma 6.9 sequences and the Proposition 4.9 chart placement). Interpretation, not a repair.
- proof: eventual.pdf p. 45 "Use τ = c(σ) and κ = τ⁺. In a well-ordered chart of B prescribe the majority answers on every query of size at most τ ... Lemma 6.4 gives a placement realizing all of them" and "For a larger desired bounded query size τ′, repeat with a power closed bound at least c(σ, τ′)": the size is the power-closed bound `τ = 2^(lam + ℵ₀ + b + σ)` below `ν` (a strong limit at closed levels), with a Lemma 6.9 sequence at exactly that size (`infra_69s_exists_seq`), then `infra_610s_ta_place`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Majority placement (any scheme, mixed levels).** At sufficiently closed levels `ν ≤ μ`, for
a bounded type `p` over a level-`ν` object `A` hosted at `ν`, an arrow `f : A → B` to level `μ`
and any `lam < ν`: an approximation sequence for `p` at a size `τ` with `lam ≤ τ < ν`, longer
than `τ + ℵ₀`, and a tuple `qB` over `B` hosted at `μ` whose answer on every query `Z` of size at
most `τ` from `B` is the majority value of the sequence on a move of `Z` into `A`. -/
theorem infra_610s_tied_at {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν μ, ν ∈ T → μ ∈ T → ∀ (hν : ν ∈ W.eligible) (hμ : μ ∈ W.eligible), ν ≤ μ →
      ∀ {A : W.Object ν hν} {B : W.Object μ hμ}
        (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
        (hf : W.permitted (X := A) (Y := B) f) (p : GaloisTypeRep K S W hν A),
        p.ν = ν → #p.idx < ν → ∀ lam, lam < ν →
        ∃ (seq : ApproximationSequence p) (qB : GaloisTypeRep K S W hμ B) (eB : p.idx ≃ qB.idx),
          qB.ν = μ ∧ lam ≤ seq.τ ∧ seq.τ + ℵ₀ < #(seq.κIndex) ∧ seq.τ < ν ∧
          ∀ {ι : Type u} (Z : ι → Occurrence K S (W.asSystem hμ B)), #ι ≤ seq.τ →
            ∃ Z0 : ι → Occurrence K S (W.asSystem hν A),
              General.infra_78_isMoveMixed f seq Z Z0 ∧
              IsMajorityValue seq Z0 qB.hν qB.host
                (infra_612_anchored eB qB.incl qB.val Z) := by
  classical
  obtain ⟨tail⟩ := infra_72_testing_tail W hW T5 hT5
  obtain ⟨T1, h1, Hseq⟩ := infra_69s_exists_seq W hW T5 hT5
  refine ⟨tail.T ∩ T1, tail.subclass.inter h1, ?_⟩
  rintro ν μ ⟨hνT, hν1⟩ ⟨hμT, hμ1⟩ hν hμ hνμ A B f hf p hpν hidx lam hlam
  have hν0 : ℵ₀ < ν := (tail.mem hνT).2.1
  have hνC : ν ∈ tail.C.tail := (tail.mem hνT).1
  have hel : ν ∈ tail.C.P.eligible := (hνC.2.1 ℵ₀ le_rfl hν0).1.1
  have hsl := hel.1.working.strongLimit
  have := S.vertexFinite
  let σ : Cardinal.{u} := max (#p.idx) ℵ₀
  let b : Cardinal.{u} := General.labelSup tail.fs
  have hσν : σ < ν := max_lt hidx hν0
  have hbν : b < ν := tail.lab hνT
  let lam' : Cardinal.{u} := max lam ℵ₀ + b + σ
  have hlam'ν : lam' < ν :=
    add_lt_of_lt hν0.le (add_lt_of_lt hν0.le (max_lt hlam hν0) hbν) hσν
  have hσlam' : σ ≤ lam' := le_add_self
  have hlam'0 : ℵ₀ ≤ lam' := (le_max_right _ _).trans (le_self_add.trans le_self_add)
  let χ : Cardinal.{u} := (2 : Cardinal.{u}) ^ lam'
  have hχν : χ < ν := hsl.isStrongPrelimit hlam'ν
  have hlam'χ : lam' < χ := cantor lam'
  have hχ0 : ℵ₀ ≤ χ := hlam'0.trans hlam'χ.le
  obtain ⟨seq, -, hlong, hτν, hτ⟩ := Hseq ν hν1 hν p hpν hidx χ hχν
  have hτχ : seq.τ = χ := hτ.trans (max_eq_left hχ0)
  have hστ : σ < seq.τ := hτχ ▸ hσlam'.trans_lt hlam'χ
  have hpow : seq.τ ^ σ = seq.τ := by
    rw [hτχ, ← power_mul, mul_eq_left hlam'0 hσlam' (ne_of_gt (aleph0_pos.trans_le (le_max_right _ _)))]
  have hlab : ∀ v, #(tail.fs.Lab v) < seq.τ := fun v =>
    hτχ ▸ ((le_ciSup (f := fun v => #(tail.fs.Lab v)) (Set.finite_range _).bddAbove v).trans
      ((le_add_self : b ≤ max lam ℵ₀ + b).trans le_self_add)).trans_lt hlam'χ
  obtain ⟨qB, eB, hq, H⟩ := infra_610s_ta_place hW tail hμT hνμ f hf p hpν seq hlong hτν hστ hpow hlab
  refine ⟨seq, qB, eB, hq, ?_, hlong, hτν, H⟩
  rw [hτχ]
  exact ((le_max_left lam ℵ₀).trans (le_self_add.trans le_self_add)).trans hlam'χ.le

end
end AEC
end

/-! ### From infra_610s_unique -/
section
/-!
- result: Theorem 6.10 (stationary free extension), arbitrary working scheme, mixed levels
- step: uniqueness: two tied free lifts of p have one type over B
- excerpt: aec.tex 2710 "Theorem 6.10 (Stationary free extension). Let A → B be an arrow at a sufficiently closed level and let p = tp(v/A), where |v| ≤ σ. There is a specified actual type p_B over B, called its free lift, extending p. At every desired query size whose approximation and testing costs are bounded at the originating level, it is computed by transporting sufficiently long approximations in A. At one level this includes every bounded query size; in a mixed-level use the costs must remain below the level of A."
- note: free lift = `General.IsTiedFreeMixed` (answers by transporting approximations, Def 6.8 / Lemma 6.9); "extending p" read as agreement of diagrams over queries in A below the level of A (2802 "A type over an object at a smaller eligible level is computed in a section of that level"); single-model sources `infra_78_tied_free_lift_mixed`, `theorem_6_10`. Interpretation, not a repair. The lift is "a specified actual type", so two tied free lifts have the same Galois type over B (Theorem 6.6 at the level of B).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Theorem 6.10, uniqueness (any scheme, mixed levels).** -/
theorem infra_610s_unique {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν μ, ν ∈ T → μ ∈ T → ∀ (hν : ν ∈ W.eligible) (hμ : μ ∈ W.eligible), ν ≤ μ →
      ∀ {A : W.Object ν hν} {B : W.Object μ hμ}
        (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
        (hf : W.permitted (X := A) (Y := B) f) (p : GaloisTypeRep K S W hν A)
        (qB qB' : GaloisTypeRep K S W hμ B) (eB : p.idx ≃ qB.idx) (eB' : p.idx ≃ qB'.idx),
        p.ν = ν → #p.idx < ν → qB.ν = μ → qB'.ν = μ →
        General.IsTiedFreeMixed f p qB eB → General.IsTiedFreeMixed f p qB' eB' →
        SameGaloisType qB qB' eB.symm eB'.symm := by
  classical
  obtain ⟨tail⟩ := infra_72_testing_tail W hW T5 hT5
  obtain ⟨T1, h1, Hseq⟩ := infra_69s_exists_seq W hW T5 hT5
  refine ⟨tail.T ∩ T1, tail.subclass.inter h1, ?_⟩
  rintro ν μ ⟨hνT, hν1⟩ ⟨hμT, hμ1⟩ hν hμ hνμ A B f hf p qB qB' eB eB' hpν hidx hq hq' hT hT'
  have hν0 : ℵ₀ < ν := (tail.mem hνT).2.1
  have hτ0 : tail.g (max (#p.idx) ℵ₀) < ν :=
    (tail.mem hνT).2.2 _ (le_max_right _ _) (max_lt hidx hν0)
  -- Theorem 6.6 at `μ` (aec.tex 2643): otherwise a query of size at most `g(|v| + ℵ₀)` in `B`
  -- separates the two lifts
  by_contra hneq
  obtain ⟨β, Y, hβ, hnot⟩ := infra_72_differing_test hW tail hμT qB qB' eB.symm eB'.symm hq hq'
    (hidx.trans_le hνμ) hneq
  apply hnot
  -- both lifts answer it as `p` on one move into `A` of a long approximation sequence
  obtain ⟨seq, hlo, hlong, -⟩ := Hseq ν hν1 hν p hpν hidx _ hτ0
  have hβτ : #β ≤ seq.τ := hβ.trans hlo
  have hβν : #β < ν := hβ.trans_lt hτ0
  let xs : seq.κIndex × p.idx → Occurrence K S (W.asSystem hν A) := fun ij => seq.family ij.1 ij.2
  obtain ⟨Y0, hY0⟩ := infra_610s_move_mixed hW f hf hνμ xs Y seq.concat_bounded hβν
  have hmv : General.infra_78_isMoveMixed f seq Y Y0 := by
    intro i
    let ρ : p.idx ⊕ β → (seq.κIndex × p.idx) ⊕ β := Sum.map (fun j => (i, j)) id
    have hρ : Function.Injective ρ := Sum.map_injective.mpr
      ⟨fun a b h => (Prod.ext_iff.mp h).2, Function.injective_id⟩
    have hpre := WorkingScheme.diagramEq_precomp (W := W) A B _ _ ρ hρ hY0
    convert hpre using 1 <;> funext t <;> cases t <;> rfl
  have d1 := hT seq Y Y0 hlong hβτ hβν hmv
  have d2 := hT' seq Y Y0 hlong hβτ hβν hmv
  exact W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ d1) d2

end
end AEC
end

/-! ### From infra_610s_exist -/
section
/-!
- result: Theorem 6.10 (stationary free extension), arbitrary working scheme, mixed levels
- step: existence of the tied free lift along a mixed-level arrow
- excerpt: aec.tex 2710 "Theorem 6.10 (Stationary free extension). Let A → B be an arrow at a sufficiently closed level and let p = tp(v/A), where |v| ≤ σ. There is a specified actual type p_B over B, called its free lift, extending p. At every desired query size whose approximation and testing costs are bounded at the originating level, it is computed by transporting sufficiently long approximations in A. At one level this includes every bounded query size; in a mixed-level use the costs must remain below the level of A."
- note: free lift = `General.IsTiedFreeMixed` (answers by transporting approximations, Def 6.8 / Lemma 6.9); "extending p" read as agreement of diagrams over queries in A below the level of A (2802 "A type over an object at a smaller eligible level is computed in a section of that level"); single-model sources `infra_78_tied_free_lift_mixed`, `theorem_6_10`. Interpretation, not a repair. Pre-decomposed along `infra_78_tied_free_lift_mixed`: `infra_610s_tied_at` (majority placement, Lemma 6.9 sequences) and `infra_610s_move_mixed` (moves of bounded queries into A); the differing test (`infra_72_differing_test`, Theorem 6.6) identifies two placements.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

set_option maxHeartbeats 1600000 in
/-- **Theorem 6.10, existence (any scheme, mixed levels).** -/
theorem infra_610s_exist {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν μ, ν ∈ T → μ ∈ T → ∀ (hν : ν ∈ W.eligible) (hμ : μ ∈ W.eligible), ν ≤ μ →
      ∀ {A : W.Object ν hν} {B : W.Object μ hμ}
        (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
        (hf : W.permitted (X := A) (Y := B) f) (p : GaloisTypeRep K S W hν A),
        p.ν = ν → #p.idx < ν →
        ∃ (qB : GaloisTypeRep K S W hμ B) (eB : p.idx ≃ qB.idx), qB.ν = μ ∧
          (∀ {β : Type u} (Z : β → Occurrence K S (W.asSystem hν A)), #β < ν →
            W.DiagramEq (X := p.host) (Y := qB.host) (typeJoint (p := p) Z)
              (alignJoint eB.symm (typeJoint (p := qB.restrict f hf) Z))) ∧
          General.IsTiedFreeMixed f p qB eB := by
  classical
  obtain ⟨tail⟩ := infra_72_testing_tail W hW T5 hT5
  obtain ⟨T1, h1, Hat⟩ := infra_610s_tied_at W hW T5 hT5
  refine ⟨tail.T ∩ T1, tail.subclass.inter h1, ?_⟩
  rintro ν μ ⟨hνT, hν1⟩ ⟨hμT, hμ1⟩ hν hμ hνμ A B f hf p hpν hidx
  have hν0 : ℵ₀ < ν := (tail.mem hνT).2.1
  have hidxμ : #p.idx < μ := hidx.trans_le hνμ
  -- the bounded testing size of Theorem 6.6 for `|v|` (aec.tex 2643), bounded at `ν`
  have hτ0 : tail.g (max (#p.idx) ℵ₀) < ν :=
    (tail.mem hνT).2.2 _ (le_max_right _ _) (max_lt hidx hν0)
  -- one move of a bounded query from `B` over two approximation sequences at once
  have hcommon : ∀ (s1 s2 : ApproximationSequence p) {ι : Type u}
      (Z : ι → Occurrence K S (W.asSystem hμ B)), #ι < ν →
      ∃ Z1 : ι → Occurrence K S (W.asSystem hν A),
        General.infra_78_isMoveMixed f s1 Z Z1 ∧ General.infra_78_isMoveMixed f s2 Z Z1 := by
    intro s1 s2 ι Z hι
    let xs : (s1.κIndex × p.idx) ⊕ (s2.κIndex × p.idx) → Occurrence K S (W.asSystem hν A) :=
      Sum.elim (fun ij => s1.family ij.1 ij.2) (fun ij => s2.family ij.1 ij.2)
    have hxs : #((s1.κIndex × p.idx) ⊕ (s2.κIndex × p.idx)) < ν := by
      rw [mk_sum, lift_id, lift_id]
      exact add_lt_of_lt (W.eligible_infinite ν hν) s1.concat_bounded s2.concat_bounded
    obtain ⟨Z1, hZ1⟩ := infra_610s_move_mixed hW f hf hνμ xs Z hxs hι
    refine ⟨Z1, fun i => ?_, fun i => ?_⟩
    · let ρ : p.idx ⊕ ι → ((s1.κIndex × p.idx) ⊕ (s2.κIndex × p.idx)) ⊕ ι :=
        Sum.map (fun j => Sum.inl (i, j)) id
      have hρ : Function.Injective ρ := Sum.map_injective.mpr
        ⟨fun a b h => (Prod.ext_iff.mp (Sum.inl_injective h)).2, Function.injective_id⟩
      have hpre := WorkingScheme.diagramEq_precomp (W := W) A B _ _ ρ hρ hZ1
      convert hpre using 1 <;> funext t <;> cases t <;> rfl
    · let ρ : p.idx ⊕ ι → ((s1.κIndex × p.idx) ⊕ (s2.κIndex × p.idx)) ⊕ ι :=
        Sum.map (fun j => Sum.inr (i, j)) id
      have hρ : Function.Injective ρ := Sum.map_injective.mpr
        ⟨fun a b h => (Prod.ext_iff.mp (Sum.inr_injective h)).2, Function.injective_id⟩
      have hpre := WorkingScheme.diagramEq_precomp (W := W) A B _ _ ρ hρ hZ1
      convert hpre using 1 <;> funext t <;> cases t <;> rfl
  -- a placement answers every covered query, on every move, as the type of `p`
  have hanswer : ∀ (seqX : ApproximationSequence p) (qX : GaloisTypeRep K S W hμ B)
      (eX : p.idx ≃ qX.idx), seqX.τ + ℵ₀ < #(seqX.κIndex) →
      (∀ {ι : Type u} (Z : ι → Occurrence K S (W.asSystem hμ B)),
        #ι ≤ seqX.τ → ∃ Z0 : ι → Occurrence K S (W.asSystem hν A),
          General.infra_78_isMoveMixed f seqX Z Z0 ∧
          IsMajorityValue seqX Z0 qX.hν qX.host (infra_612_anchored eX qX.incl qX.val Z)) →
      ∀ (seq' : ApproximationSequence p) {ι : Type u}
        (Z : ι → Occurrence K S (W.asSystem hμ B))
        (Z0' : ι → Occurrence K S (W.asSystem hν A)),
        seq'.τ + ℵ₀ < #(seq'.κIndex) → #ι ≤ seq'.τ → #ι ≤ seqX.τ → #ι < ν →
        General.infra_78_isMoveMixed f seq' Z Z0' →
        W.DiagramEq (X := p.host) (Y := qX.host)
          (typeJoint (p := p) Z0') (infra_612_anchored eX qX.incl qX.val Z) := by
    intro seqX qX eX hlongX hmajX seq' ι Z Z0' hlong' hι' hιX hιν hmv
    obtain ⟨Z0, hmv0, hmaj0⟩ := hmajX Z hιX
    have hκ : #ι + ℵ₀ < #(seqX.κIndex) := (add_le_add hιX le_rfl).trans_lt hlongX
    have hκ' : #ι + ℵ₀ < #(seq'.κIndex) := (add_le_add hι' le_rfl).trans_lt hlong'
    have hans := infra_72_majority_unique seqX Z0 _ _ (infra_72_majority_eq_type seqX Z0 hιX)
      hmaj0 hκ
    obtain ⟨Z1, hm1, hm1'⟩ := hcommon seqX seq' Z hιν
    have h01 := infra_72_moves_agree_scheme f seqX Z Z0 Z1 hmv0 hm1 hιX hκ
    have h01' := infra_72_moves_agree_scheme f seq' Z Z0' Z1 hmv hm1' hι' hκ'
    exact W.diagram_trans _ _ _ _ _ _ h01'
      (W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ h01) hans)
  -- two placements covering the testing size have one type over `B` (Theorem 6.6 at `μ`)
  have hsame : ∀ (seq1 seq2 : ApproximationSequence p)
      (q1 q2 : GaloisTypeRep K S W hμ B) (e1 : p.idx ≃ q1.idx) (e2 : p.idx ≃ q2.idx),
      q1.ν = μ → q2.ν = μ →
      tail.g (max (#p.idx) ℵ₀) ≤ seq1.τ → tail.g (max (#p.idx) ℵ₀) ≤ seq2.τ →
      seq1.τ + ℵ₀ < #(seq1.κIndex) → seq2.τ + ℵ₀ < #(seq2.κIndex) →
      (∀ {ι : Type u} (Z : ι → Occurrence K S (W.asSystem hμ B)),
        #ι ≤ seq1.τ → ∃ Z0 : ι → Occurrence K S (W.asSystem hν A),
          General.infra_78_isMoveMixed f seq1 Z Z0 ∧
          IsMajorityValue seq1 Z0 q1.hν q1.host (infra_612_anchored e1 q1.incl q1.val Z)) →
      (∀ {ι : Type u} (Z : ι → Occurrence K S (W.asSystem hμ B)),
        #ι ≤ seq2.τ → ∃ Z0 : ι → Occurrence K S (W.asSystem hν A),
          General.infra_78_isMoveMixed f seq2 Z Z0 ∧
          IsMajorityValue seq2 Z0 q2.hν q2.host (infra_612_anchored e2 q2.incl q2.val Z)) →
      SameGaloisType q1 q2 e1.symm e2.symm := by
    intro seq1 seq2 q1 q2 e1 e2 h1ν h2ν ht1 ht2 hl1 hl2 hm1 hm2
    by_contra hneq
    obtain ⟨β, Y, hβ, hnot⟩ :=
      infra_72_differing_test hW tail hμT q1 q2 e1.symm e2.symm h1ν h2ν hidxμ hneq
    apply hnot
    obtain ⟨seq, -, -, -, hτlo, hlong, -, -⟩ :=
      Hat ν μ hν1 hμ1 hν hμ hνμ f hf p hpν hidx _ hτ0
    have hβτ : #β ≤ seq.τ := hβ.trans hτlo
    have hβν : #β < ν := hβ.trans_lt hτ0
    obtain ⟨Y0, hmv, -⟩ := hcommon seq seq Y hβν
    have d1 := hanswer seq1 q1 e1 hl1 hm1 seq Y Y0 hlong hβτ (hβ.trans ht1) hβν hmv
    have d2 := hanswer seq2 q2 e2 hl2 hm2 seq Y Y0 hlong hβτ (hβ.trans ht2) hβν hmv
    exact W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ d1) d2
  obtain ⟨seqA, qA, eA, hAν, htA, hlA, -, hmA⟩ :=
    Hat ν μ hν1 hμ1 hν hμ hνμ f hf p hpν hidx _ hτ0
  -- the placement is tied free across levels (aec.tex 2710 "computed by transporting
  -- sufficiently long approximations in A")
  have hTied : General.IsTiedFreeMixed f p qA eA := by
    intro seq' ι Z Z0' hlong' hι' hιν hmv
    have hlam : max (#ι) (tail.g (max (#p.idx) ℵ₀)) < ν := max_lt hιν hτ0
    obtain ⟨seqL, qL, eL, hLν, hlo, hlL, -, hmL⟩ :=
      Hat ν μ hν1 hμ1 hν hμ hνμ f hf p hpν hidx _ hlam
    have hιL : #ι ≤ seqL.τ := (le_max_left _ _).trans hlo
    have htL : tail.g (max (#p.idx) ℵ₀) ≤ seqL.τ := (le_max_right _ _).trans hlo
    have dL := hanswer seqL qL eL hlL hmL seq' Z Z0' hlong' hι' hιL hιν hmv
    have hS := hsame seqA seqL qA qL eA eL hAν hLν htA htL hlA hlL hmA hmL
    have hc : #(p.idx ⊕ ι) < μ := by
      rw [mk_sum, lift_id, lift_id]
      exact add_lt_of_lt (W.eligible_infinite μ hμ) hidxμ (hιν.trans_le hνμ)
    have dAL := infra_79s_diagramEq_of_sameGalois hS Z (by rw [hAν]; exact hc)
      (by rw [hLν]; exact hc)
    exact W.diagram_trans _ _ _ _ _ _ dL (W.diagram_symm _ _ _ _ dAL)
  refine ⟨qA, eA, hAν, ?_, hTied⟩
  -- "extending p": tied freeness on the trivial move `f Z` of `Z`
  intro β Y hβν
  have hlam : max (#β) (tail.g (max (#p.idx) ℵ₀)) < ν := max_lt hβν hτ0
  obtain ⟨seqY, -, -, -, hlo, hlY, -, -⟩ := Hat ν μ hν1 hμ1 hν hμ hνμ f hf p hpν hidx _ hlam
  have hβτ : #β ≤ seqY.τ := (le_max_left _ _).trans hlo
  have hcard : #(p.idx ⊕ β) < ν := by
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt (W.eligible_infinite ν hν) hidx hβν
  have hmvY : General.infra_78_isMoveMixed f seqY (fun j => f.mapOcc (Y j)) Y := by
    intro i
    have h := W.diagram_preserved A B f hf (seqJoint (seqY.family i) Y) hcard
      (hcard.trans_le hνμ)
    convert h using 1
    funext t
    cases t <;> rfl
  exact hTied seqY (fun j => f.mapOcc (Y j)) Y hlY hβτ hβν hmvY

end
end AEC
end
