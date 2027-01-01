module

public import AEC.Section6.ProductTiedScheme
public import AEC.Section6.infra_69s_exists_seq
public import AEC.Section7.Infra_72
public import AEC.Section7.ClosureLevelT
public import AEC.Section6.Infra_610s_b_b
public import AEC.Section6.Infra_610s_a

@[expose] public section
/-! ### From infra_612s_indep -/
section
/-!
- result: Proposition 6.12 (products of bounded types), arbitrary working scheme
- step: independence of choices: the actual `μ`-types of any two products agree
- excerpt: aec.tex 2733 "The joint type of (x, y) over A, denoted p ⊗ q, is independent of all choices."; 2664 (Cor 6.7) "Types of tuples of length less than ν over A obtained in a larger object are actual ν-types"
- proof: for a bounded test list `Y` in `A` take a long Lemma 6.9 sequence for `q` (`infra_69s_exists_seq`) and a move `Z₀` of `(x₁, Y)` along `x₁` (`infra_612s_move`); since `x₁`, `x₂` both realize `p`, `Z₀` is a move of `(x₂, Y)` too; tied freeness gives both `(y_k, x_k, Y)` the type of `q` on `Z₀`, and Theorem 6.6 (`infra_72_differing_test`) closes. Joints above `µ` enter through their level-`µ` copies.
- note: any-scheme port of the single-model `infra_612_tied_indep_copies` (`AEC/Section6/ProductTied.lean`, clause of `proposition_6_12`); arities `< μ` (bounded at the smallest level, 2733), as in `general_theorem_6_10_scheme`. Piece of `general_proposition_6_12_scheme`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

set_option maxHeartbeats 1600000 in
/-- **Independence core (any scheme).** Joints `j₁, j₂` at the level `μ` of `A`; realizations `x_k`
of `p` and tied free lifts `y_k` of `q` at any eligible levels; each `j_k` agrees with `(x_k, y_k)` on
every bounded test list from `A`. Then `j₁` and `j₂` have one Galois type (port of
`infra_612_tied_indep_core`). -/
theorem infra_612s_indep_core {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {R : Set Cardinal.{u}}
    (tail : Infra72TestingTail W R)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (hμT : μ ∈ tail.T)
    (Hseq : ∀ {A : W.Object μ hμ} (q : GaloisTypeRep K S W hμ A),
        q.ν = μ → #q.idx < μ → ∀ lam, lam < μ →
        ∃ seq : ApproximationSequence q,
          lam ≤ seq.τ ∧ seq.τ + ℵ₀ < #(seq.κIndex) ∧ seq.τ < μ ∧ seq.τ = max lam ℵ₀)
    {A : W.Object μ hμ}
    (p q : GaloisTypeRep K S W hμ A)
    (hνq : q.ν = μ) (hpμ : #p.idx < μ) (hqμ : #q.idx < μ)
    (j₁ j₂ : GaloisTypeRep K S W hμ A)
    (e₁ : p.idx ⊕ q.idx ≃ j₁.idx) (e₂ : p.idx ⊕ q.idx ≃ j₂.idx)
    (x₁ x₂ : GaloisTypeRep K S W hμ A)
    (ex₁ : p.idx ≃ x₁.idx) (ex₂ : p.idx ≃ x₂.idx)
    (hS₁ : SameGaloisType p x₁ ex₁ (Equiv.refl x₁.idx))
    (hS₂ : SameGaloisType p x₂ ex₂ (Equiv.refl x₂.idx))
    (y₁ : GaloisTypeRep K S W x₁.hν x₁.host)
    (y₂ : GaloisTypeRep K S W x₂.hν x₂.host)
    (ey₁ : q.idx ≃ y₁.idx) (ey₂ : q.idx ≃ y₂.idx)
    (hT₁ : General.IsTiedFreeMixed x₁.incl q y₁ ey₁)
    (hT₂ : General.IsTiedFreeMixed x₂.incl q y₂ ey₂)
    (hD₁ : ∀ {β : Type u} (Y : β → Occurrence K S (W.asSystem hμ A)),
      #β < μ → W.DiagramEq (X := j₁.host) (Y := (x₁.join y₁).host)
        (alignJoint e₁.symm (typeJoint (p := j₁) Y))
        (alignJoint (Equiv.sumCongr ex₁ ey₁).symm (typeJoint (p := x₁.join y₁) Y)))
    (hD₂ : ∀ {β : Type u} (Y : β → Occurrence K S (W.asSystem hμ A)),
      #β < μ → W.DiagramEq (X := j₂.host) (Y := (x₂.join y₂).host)
        (alignJoint e₂.symm (typeJoint (p := j₂) Y))
        (alignJoint (Equiv.sumCongr ex₂ ey₂).symm (typeJoint (p := x₂.join y₂) Y)))
    (hj₁ : j₁.ν = μ) (hj₂ : j₂.ν = μ) :
    SameGaloisType j₁ j₂ e₁.symm e₂.symm := by
  classical
  have hμ0 : ℵ₀ < μ := (tail.mem hμT).2.1
  have hpqμ : #(p.idx ⊕ q.idx) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hμ0.le hpμ hqμ
  have hS'₁ : SameGaloisType p x₁ (Equiv.refl p.idx) ex₁.symm := by
    have h := infra_612s_sameGalois_trans_equiv hS₁ ex₁.symm
    rwa [Equiv.self_trans_symm, Equiv.refl_trans] at h
  have hS'₂ : SameGaloisType p x₂ (Equiv.refl p.idx) ex₂.symm := by
    have h := infra_612s_sameGalois_trans_equiv hS₂ ex₂.symm
    rwa [Equiv.self_trans_symm, Equiv.refl_trans] at h
  by_contra hneq
  obtain ⟨β, Y, hβ, hnot⟩ :=
    infra_72_differing_test hW tail hμT j₁ j₂ e₁.symm e₂.symm hj₁ hj₂ hpqμ hneq
  apply hnot
  have hβμ : #β < μ :=
    hβ.trans_lt ((tail.mem hμT).2.2 _ (le_max_right _ _) (max_lt hpqμ hμ0))
  have hpβμ : #(p.idx ⊕ β) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hμ0.le hpμ hβμ
  have hqβμ : #(q.idx ⊕ β) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hμ0.le hqμ hβμ
  obtain ⟨seq, hτlo, hlong, -, -⟩ := Hseq q hνq hqμ _ hpβμ
  let W₁ : p.idx ⊕ β → Occurrence K S (W.asSystem x₁.hν x₁.host) :=
    fun t => typeJoint (p := x₁) Y (Equiv.sumCongr ex₁ (Equiv.refl β) t)
  let W₂ : p.idx ⊕ β → Occurrence K S (W.asSystem x₂.hν x₂.host) :=
    fun t => typeJoint (p := x₂) Y (Equiv.sumCongr ex₂ (Equiv.refl β) t)
  obtain ⟨Z0, hZ0⟩ := infra_612s_move hW x₁.incl x₁.incl_arrow seq W₁ hpβμ
  have hmove₂ : General.infra_78_isMoveMixed x₂.incl seq W₂ Z0 := by
    intro i
    let Z' : q.idx ⊕ β → Occurrence K S (W.asSystem hμ A) :=
      Sum.elim (seq.family i) Y
    have D₁ := infra_612s_dEq_of_sameGalois hS'₁ Z' hpμ hqβμ
    have D₂ := infra_612s_dEq_of_sameGalois hS'₂ Z' hpμ hqβμ
    have M := W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ D₁) D₂
    have M' := infra_79s_dEq_transport M (infra_612s_swap3 q.idx p.idx β)
      (xs' := seqJoint (fun j => (⟨(seq.family i j).1,
        x₁.incl.onVertex (seq.family i j).1 (seq.family i j).2⟩ :
          Occurrence K S (W.asSystem x₁.hν x₁.host))) W₁)
      (ys' := seqJoint (fun j => (⟨(seq.family i j).1,
        x₂.incl.onVertex (seq.family i j).1 (seq.family i j).2⟩ :
          Occurrence K S (W.asSystem x₂.hν x₂.host))) W₂)
      (by rintro (j | k | b) <;> rfl) (by rintro (j | k | b) <;> rfl)
    exact W.diagram_trans _ _ _ _ _ _ (hZ0 i) M'
  have T₁ := hT₁ seq W₁ Z0 hlong hτlo hpβμ hZ0
  have T₂ := hT₂ seq W₂ Z0 hlong hτlo hpβμ hmove₂
  have N := W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ T₁) T₂
  have G := infra_79s_dEq_transport N (infra_612s_swap3' p.idx q.idx β)
    (xs' := alignJoint (Equiv.sumCongr ex₁ ey₁).symm (typeJoint (p := x₁.join y₁) Y))
    (ys' := alignJoint (Equiv.sumCongr ex₂ ey₂).symm (typeJoint (p := x₂.join y₂) Y))
    (by rintro ((k | j) | b) <;> rfl) (by rintro ((k | j) | b) <;> rfl)
  exact W.diagram_trans _ _ _ _ _ _ (hD₁ Y hβμ)
    (W.diagram_trans _ _ _ _ _ _ G (W.diagram_symm _ _ _ _ (hD₂ Y hβμ)))

/-- **Proposition 6.12 (any scheme): independence of choices: the actual `μ`-types of any two products agree.** -/
theorem infra_612s_indep {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (A : W.Object μ hμ)
        (p q : GaloisTypeRep K S W hμ A), p.ν = μ → q.ν = μ → #p.idx < μ → #q.idx < μ →
        (∀ (j₁ j₂ : GaloisTypeRep K S W hμ A) (e₁ : p.idx ⊕ q.idx ≃ j₁.idx) (e₂ : p.idx ⊕ q.idx ≃ j₂.idx),
          General.IsProductTied p q j₁ e₁ → General.IsProductTied p q j₂ e₂ →
          ∀ (j'₁ j'₂ : GaloisTypeRep K S W hμ A) (r₁ : j'₁.idx ≃ j₁.idx) (r₂ : j'₂.idx ≃ j₂.idx),
            SameGaloisType j₁ j'₁ (Equiv.refl j₁.idx) r₁ →
            SameGaloisType j₂ j'₂ (Equiv.refl j₂.idx) r₂ → j'₁.ν = μ → j'₂.ν = μ →
            SameGaloisType j'₁ j'₂ (r₁.trans e₁.symm) (r₂.trans e₂.symm)) := by
  obtain ⟨tail⟩ := infra_72_testing_tail W hW T5 hT5
  obtain ⟨T1, h1, Hseq⟩ := infra_69s_exists_seq W hW T5 hT5
  refine ⟨tail.T ∩ T1, tail.subclass.inter h1, ?_⟩
  rintro μ ⟨hμT, hμ1⟩ hμ A p q hp hq hpμ hqμ j₁ j₂ e₁ e₂ h₁ h₂ j'₁ j'₂ r₁ r₂ hR₁ hR₂ hj'₁ hj'₂
  have hμ0 : ℵ₀ < μ := (tail.mem hμT).2.1
  have hpqμ : #(p.idx ⊕ q.idx) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hμ0.le hpμ hqμ
  obtain ⟨x₁, ex₁, hS₁, y₁, ey₁, hT₁, hJ₁⟩ := h₁
  obtain ⟨x₂, ex₂, hS₂, y₂, ey₂, hT₂, hJ₂⟩ := h₂
  have hJ'₁ : SameGaloisType j₁ (x₁.join y₁) e₁.symm (Equiv.sumCongr ex₁ ey₁).symm := by
    have h := infra_612s_sameGalois_trans_equiv hJ₁ (Equiv.sumCongr ex₁ ey₁).symm
    rw [Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.trans_refl] at h
    exact h
  have hJ'₂ : SameGaloisType j₂ (x₂.join y₂) e₂.symm (Equiv.sumCongr ex₂ ey₂).symm := by
    have h := infra_612s_sameGalois_trans_equiv hJ₂ (Equiv.sumCongr ex₂ ey₂).symm
    rw [Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.trans_refl] at h
    exact h
  have hR'₁ : SameGaloisType j₁ j'₁ e₁.symm (r₁.trans e₁.symm) :=
    infra_612s_sameGalois_trans_equiv hR₁ e₁.symm
  have hR'₂ : SameGaloisType j₂ j'₂ e₂.symm (r₂.trans e₂.symm) :=
    infra_612s_sameGalois_trans_equiv hR₂ e₂.symm
  refine infra_612s_indep_core hW tail hμT (fun q hq hqμ lam hlam => Hseq μ hμ1 hμ q hq hqμ lam hlam)
    p q hq hpμ hqμ j'₁ j'₂ (r₁.trans e₁.symm).symm (r₂.trans e₂.symm).symm x₁ x₂
    ex₁ ex₂ hS₁ hS₂ y₁ y₂ ey₁ ey₂ hT₁ hT₂ ?_ ?_ hj'₁ hj'₂
  · intro β Y hβ
    rw [Equiv.symm_symm]
    exact W.diagram_trans _ _ _ _ _ _
      (W.diagram_symm _ _ _ _ (infra_612s_dEq_of_sameGalois hR'₁ Y hpqμ hβ))
      (infra_612s_dEq_of_sameGalois hJ'₁ Y hpqμ hβ)
  · intro β Y hβ
    rw [Equiv.symm_symm]
    exact W.diagram_trans _ _ _ _ _ _
      (W.diagram_symm _ _ _ _ (infra_612s_dEq_of_sameGalois hR'₂ Y hpqμ hβ))
      (infra_612s_dEq_of_sameGalois hJ'₂ Y hpqμ hβ)

end
end AEC
end

/-! ### From infra_612s_symm -/
section
/-!
- result: Proposition 6.12 (products of bounded types), arbitrary working scheme
- step: symmetry, for the actual `μ`-types
- excerpt: aec.tex 2733 "Binary products are symmetric, with the indicated permutation of coordinates."
- proof: the English array argument `D(aᵢ, bⱼ, Z)`: Lemma 6.9 sequences `a` for `p` (length `κ`) and `b` for `q` (length `λ > κ`), shortened to regular length below `µ`; realizing `x` then `y` agrees with the array entries off few columns and, in each, few rows; the reverse order off few rows and, in each, few columns; a common good entry and Theorem 6.6 (`infra_72_differing_test`) close.
- note: any-scheme port of the single-model `infra_612_tied_symm_copies` (`AEC/Section6/ProductTied.lean`, clause of `proposition_6_12`); arities `< μ` (bounded at the smallest level, 2733), as in `general_theorem_6_10_scheme`. Piece of `general_proposition_6_12_scheme`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- A Lemma 6.9 sequence of size at least `t`, shortened to the regular length `τ⁺ < µ`
(any scheme; port of `infra_612_exists_seq_small`; tail levels are strong limits). -/
theorem infra_612s_exists_seq_small {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {R : Set Cardinal.{u}}
    (tail : Infra72TestingTail W R)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (hμT : μ ∈ tail.T)
    (Hseq : ∀ {A : W.Object μ hμ} (q : GaloisTypeRep K S W hμ A),
        q.ν = μ → #q.idx < μ → ∀ lam, lam < μ →
        ∃ seq : ApproximationSequence q,
          lam ≤ seq.τ ∧ seq.τ + ℵ₀ < #(seq.κIndex) ∧ seq.τ < μ ∧ seq.τ = max lam ℵ₀)
    {A : W.Object μ hμ} (p : GaloisTypeRep K S W hμ A)
    (hνμ : p.ν = μ) (hidx : #p.idx < μ) {t : Cardinal.{u}} (ht : t < μ) :
    ∃ seq : ApproximationSequence p, t ≤ seq.τ ∧ seq.τ < μ ∧ seq.τ + ℵ₀ < #seq.κIndex ∧
      #seq.κIndex < μ := by
  obtain ⟨seq0, hlo, hlong0, hτμ0, hτeq⟩ := Hseq p hνμ hidx t ht
  have hPel : μ ∈ tail.C.P.eligible := testingClosed_mem_eligible tail.C tail.g (tail.mem hμT)
  have hτinf : ℵ₀ ≤ seq0.τ := hτeq ▸ le_max_right _ _
  let κ : Cardinal.{u} := Order.succ seq0.τ
  have hκle : κ ≤ #seq0.κIndex :=
    Order.succ_le_of_lt ((le_self_add).trans_lt hlong0)
  have hκμ : κ < μ :=
    (Order.succ_le_of_lt (cantor seq0.τ)).trans_lt
      (hPel.1.working.strongLimit.isStrongPrelimit hτμ0)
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
  refine ⟨seq, hlo, hτμ0, ?_, ?_⟩
  · show seq0.τ + ℵ₀ < #(↥T0)
    rw [hT0, Cardinal.add_eq_left hτinf hτinf]
    exact Order.lt_succ seq0.τ
  · show #(↥T0) < μ
    rw [hT0]
    exact hκμ

set_option maxHeartbeats 3200000 in


/-- **Symmetry of `p ⊗ q` for the actual `μ`-types (any scheme; port of
`infra_612_tied_symm_copies`).** Joints at any eligible levels; their level-`μ` copies have one
Galois type up to the coordinate swap. -/
theorem infra_612s_symm_copies
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {R : Set Cardinal.{u}}
    (tail : Infra72TestingTail W R)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (hμT : μ ∈ tail.T)
    (Hseq : ∀ {A : W.Object μ hμ} (q : GaloisTypeRep K S W hμ A),
        q.ν = μ → #q.idx < μ → ∀ lam, lam < μ →
        ∃ seq : ApproximationSequence q,
          lam ≤ seq.τ ∧ seq.τ + ℵ₀ < #(seq.κIndex) ∧ seq.τ < μ ∧ seq.τ = max lam ℵ₀)
    {A : W.Object μ hμ}
    (p q : GaloisTypeRep K S W hμ A)
    (hνp : p.ν = μ) (hνq : q.ν = μ) (hpμ : #p.idx < μ) (hqμ : #q.idx < μ)
    (j₁ j₂ : GaloisTypeRep K S W hμ A)
    (e₁ : p.idx ⊕ q.idx ≃ j₁.idx) (e₂ : q.idx ⊕ p.idx ≃ j₂.idx)
    (h₁ : General.IsProductTied p q j₁ e₁) (h₂ : General.IsProductTied q p j₂ e₂)
    (j'₁ j'₂ : GaloisTypeRep K S W hμ A)
    (r₁ : j'₁.idx ≃ j₁.idx) (r₂ : j'₂.idx ≃ j₂.idx)
    (hR₁ : SameGaloisType j₁ j'₁ (Equiv.refl j₁.idx) r₁)
    (hR₂ : SameGaloisType j₂ j'₂ (Equiv.refl j₂.idx) r₂)
    (hj'₁ : j'₁.ν = μ) (hj'₂ : j'₂.ν = μ) :
    SameGaloisType j'₁ j'₂ (r₁.trans e₁.symm)
      ((r₂.trans e₂.symm).trans (Equiv.sumComm _ _)) := by
  have infra_612s_symm_core
      {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
      {W : WorkingScheme K S} (hW : IsWorkingPackage W) {R : Set Cardinal.{u}}
      (tail : Infra72TestingTail W R)
      {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (hμT : μ ∈ tail.T)
      (Hseq : ∀ {A : W.Object μ hμ} (q : GaloisTypeRep K S W hμ A),
          q.ν = μ → #q.idx < μ → ∀ lam, lam < μ →
          ∃ seq : ApproximationSequence q,
            lam ≤ seq.τ ∧ seq.τ + ℵ₀ < #(seq.κIndex) ∧ seq.τ < μ ∧ seq.τ = max lam ℵ₀)
      {A : W.Object μ hμ}
      (p q : GaloisTypeRep K S W hμ A)
      (hνp : p.ν = μ) (hνq : q.ν = μ) (hpμ : #p.idx < μ) (hqμ : #q.idx < μ)
      (j₁ j₂ : GaloisTypeRep K S W hμ A)
      (e₁ : p.idx ⊕ q.idx ≃ j₁.idx) (e₂ : q.idx ⊕ p.idx ≃ j₂.idx)
      (x₁ x₂ : GaloisTypeRep K S W hμ A)
      (ex₁ : p.idx ≃ x₁.idx) (ex₂ : q.idx ≃ x₂.idx)
      (hS₁ : SameGaloisType p x₁ ex₁ (Equiv.refl x₁.idx))
      (hS₂ : SameGaloisType q x₂ ex₂ (Equiv.refl x₂.idx))
      (y₁ : GaloisTypeRep K S W x₁.hν x₁.host)
      (y₂ : GaloisTypeRep K S W x₂.hν x₂.host)
      (ey₁ : q.idx ≃ y₁.idx) (ey₂ : p.idx ≃ y₂.idx)
      (hT₁ : General.IsTiedFreeMixed x₁.incl q y₁ ey₁) (hT₂ : General.IsTiedFreeMixed x₂.incl p y₂ ey₂)
      (hD₁ : ∀ {β : Type u} (Y : β → Occurrence K S (W.asSystem hμ A)),
        #β < μ → W.DiagramEq (X := j₁.host) (Y := (x₁.join y₁).host)
          (alignJoint e₁.symm (typeJoint (p := j₁) Y))
          (alignJoint (Equiv.sumCongr ex₁ ey₁).symm (typeJoint (p := x₁.join y₁) Y)))
      (hD₂ : ∀ {β : Type u} (Y : β → Occurrence K S (W.asSystem hμ A)),
        #β < μ → W.DiagramEq (X := j₂.host) (Y := (x₂.join y₂).host)
          (alignJoint e₂.symm (typeJoint (p := j₂) Y))
          (alignJoint (Equiv.sumCongr ex₂ ey₂).symm (typeJoint (p := x₂.join y₂) Y)))
      (hj₁ : j₁.ν = μ) (hj₂ : j₂.ν = μ) :
      SameGaloisType j₁ j₂ e₁.symm (e₂.symm.trans (Equiv.sumComm _ _)) := by
    classical
    have hμ0 : ℵ₀ < μ := (tail.mem hμT).2.1
    have hpqμ : #(p.idx ⊕ q.idx) < μ := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      exact Cardinal.add_lt_of_lt hμ0.le hpμ hqμ
    have hqpμ : #(q.idx ⊕ p.idx) < μ :=
      (Cardinal.mk_congr (Equiv.sumComm _ _)).symm.trans_lt hpqμ
    have hS'₁ : SameGaloisType p x₁ (Equiv.refl p.idx) ex₁.symm := by
      have h := infra_612s_sameGalois_trans_equiv hS₁ ex₁.symm
      rwa [Equiv.self_trans_symm, Equiv.refl_trans] at h
    have hS'₂ : SameGaloisType q x₂ (Equiv.refl q.idx) ex₂.symm := by
      have h := infra_612s_sameGalois_trans_equiv hS₂ ex₂.symm
      rwa [Equiv.self_trans_symm, Equiv.refl_trans] at h
    by_contra hneq
    obtain ⟨β, Y, hβ, hnot⟩ :=
      infra_72_differing_test hW tail hμT j₁ j₂ e₁.symm
        (e₂.symm.trans (Equiv.sumComm _ _)) hj₁ hj₂ hpqμ hneq
    apply hnot
    have hβμ : #β < μ :=
      hβ.trans_lt ((tail.mem hμT).2.2 _ (le_max_right _ _) (max_lt hpqμ hμ0))
    have hpβμ : #(p.idx ⊕ β) < μ := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      exact Cardinal.add_lt_of_lt (hμ0.le) hpμ hβμ
    have hqβμ : #(q.idx ⊕ β) < μ := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      exact Cardinal.add_lt_of_lt (hμ0.le) hqμ hβμ
    have hallμ : #((p.idx ⊕ q.idx) ⊕ β) < μ := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      exact Cardinal.add_lt_of_lt (hμ0.le) hpqμ hβμ
    have hpβle : #(p.idx ⊕ β) ≤ #((p.idx ⊕ q.idx) ⊕ β) :=
      Cardinal.mk_le_of_injective (f := Sum.map Sum.inl id)
        (Sum.map_injective.mpr ⟨Sum.inl_injective, Function.injective_id⟩)
    have hqβle : #(q.idx ⊕ β) ≤ #((p.idx ⊕ q.idx) ⊕ β) :=
      Cardinal.mk_le_of_injective (f := Sum.map Sum.inr id)
        (Sum.map_injective.mpr ⟨Sum.inr_injective, Function.injective_id⟩)
    -- the two sequences: `a` for `p`, then a longer `b` for `q`
    obtain ⟨a, haτ, -, halong, haμ⟩ :=
      infra_612s_exists_seq_small tail hμT Hseq p hνp hpμ hallμ
    obtain ⟨b, hbτ, -, hblong, -⟩ :=
      infra_612s_exists_seq_small tail hμT Hseq q hνq hqμ
        (max_lt (hpβle.trans_lt hallμ) haμ)
    set E : Cardinal.{u} := a.τ + aleph0 with hEdef
    have hEinf : aleph0 ≤ E := le_add_left le_rfl
    have hpβa : #(p.idx ⊕ β) ≤ a.τ := hpβle.trans haτ
    have hqβa : #(q.idx ⊕ β) ≤ a.τ := hqβle.trans haτ
    have hpβb : #(p.idx ⊕ β) ≤ b.τ := (le_max_left _ _).trans hbτ
    have haκb : #a.κIndex ≤ b.τ := (le_max_right _ _).trans hbτ
    have hEa : E < #a.κIndex := halong
    have hainf : aleph0 ≤ #a.κIndex := hEinf.trans hEa.le
    have hab : #a.κIndex < #b.κIndex := (haκb.trans le_self_add).trans_lt hblong
    -- product 1: `x₁ ⊨ p`, `y₁` the tied free lift of `q`, moved over `b`
    let W₁ : p.idx ⊕ β → Occurrence K S (W.asSystem x₁.hν x₁.host) :=
      fun t => typeJoint (p := x₁) Y (Equiv.sumCongr ex₁ (Equiv.refl β) t)
    obtain ⟨Z0, hZ0⟩ :=
      infra_612s_move hW x₁.incl x₁.incl_arrow b W₁ hpβμ
    have T₁ := hT₁ b W₁ Z0 hblong hpβb hpβμ hZ0
    -- product 2: `x₂ ⊨ q`, `y₂` the tied free lift of `p`, moved over `a`
    let W₂ : q.idx ⊕ β → Occurrence K S (W.asSystem x₂.hν x₂.host) :=
      fun t => typeJoint (p := x₂) Y (Equiv.sumCongr ex₂ (Equiv.refl β) t)
    obtain ⟨Z0', hZ0'⟩ :=
      infra_612s_move hW x₂.incl x₂.incl_arrow a W₂ hqβμ
    have T₂ := hT₂ a W₂ Z0' halong hqβa hqβμ hZ0'
    -- exceptional sets
    let badCol : Set b.κIndex := {j | ¬ W.DiagramEq (X := q.host) (Y := A)
      (typeJoint (p := q) Z0) (seqJoint (b.family j) Z0)}
    let badRow1 : b.κIndex → Set a.κIndex := fun j => {i | ¬ W.DiagramEq (X := p.host)
      (Y := A) (typeJoint (p := p) (Sum.elim (b.family j) Y))
      (seqJoint (a.family i) (Sum.elim (b.family j) Y))}
    let badRow2 : Set a.κIndex := {i | ¬ W.DiagramEq (X := p.host) (Y := A)
      (typeJoint (p := p) Z0') (seqJoint (a.family i) Z0')}
    let badCol2 : a.κIndex → Set b.κIndex := fun i => {j | ¬ W.DiagramEq (X := q.host)
      (Y := A) (typeJoint (p := q) (Sum.elim (a.family i) Y))
      (seqJoint (b.family j) (Sum.elim (a.family i) Y))}
    have hbadCol : #badCol ≤ E :=
      (b.few_exceptions Z0 hpβb).trans (add_le_add hpβa le_rfl)
    have hbadRow1 : ∀ j, #(badRow1 j) ≤ E := fun j =>
      (a.few_exceptions (Sum.elim (b.family j) Y) hqβa).trans (add_le_add hqβa le_rfl)
    have hbadRow2 : #badRow2 ≤ E :=
      (a.few_exceptions Z0' hqβa).trans (add_le_add hqβa le_rfl)
    have hbadCol2 : ∀ i, #(badCol2 i) ≤ E := fun i =>
      (b.few_exceptions (Sum.elim (a.family i) Y) hpβb).trans (add_le_add hpβa le_rfl)
    -- a good column
    obtain ⟨j, hj⟩ : ∃ j, j ∉ badCol ∪ ⋃ i, badCol2 i := by
      by_contra hall
      push Not at hall
      have hU : #(⋃ i, badCol2 i) ≤ #a.κIndex := by
        refine (Cardinal.mk_iUnion_le _).trans ?_
        calc #a.κIndex * ⨆ i, #(badCol2 i) ≤ #a.κIndex * #a.κIndex :=
              mul_le_mul' le_rfl (ciSup_le' fun i => (hbadCol2 i).trans hEa.le)
          _ = #a.κIndex := Cardinal.mul_eq_self hainf
      have h1 : #b.κIndex ≤ #a.κIndex :=
        calc #b.κIndex = #(Set.univ : Set b.κIndex) := Cardinal.mk_univ.symm
          _ ≤ #(badCol ∪ ⋃ i, badCol2 i : Set b.κIndex) :=
              Cardinal.mk_le_mk_of_subset fun j _ => hall j
          _ ≤ #badCol + #(⋃ i, badCol2 i) := Cardinal.mk_union_le _ _
          _ ≤ #a.κIndex + #a.κIndex := add_le_add (hbadCol.trans hEa.le) hU
          _ = #a.κIndex := Cardinal.add_eq_self hainf
      exact absurd hab (not_lt.2 h1)
    -- a good row
    obtain ⟨i, hi⟩ : ∃ i, i ∉ badRow1 j ∪ badRow2 := by
      by_contra hall
      push Not at hall
      have h1 : #a.κIndex ≤ E :=
        calc #a.κIndex = #(Set.univ : Set a.κIndex) := Cardinal.mk_univ.symm
          _ ≤ #(badRow1 j ∪ badRow2 : Set a.κIndex) :=
              Cardinal.mk_le_mk_of_subset fun i _ => hall i
          _ ≤ #(badRow1 j) + #badRow2 := Cardinal.mk_union_le _ _
          _ ≤ E + E := add_le_add (hbadRow1 j) hbadRow2
          _ = E := Cardinal.add_eq_self hEinf
      exact absurd hEa (not_lt.2 h1)
    have hjc : j ∉ badCol := fun h => hj (Or.inl h)
    have hjc2 : j ∉ badCol2 i := fun h => hj (Or.inr (Set.mem_iUnion.2 ⟨i, h⟩))
    have hir1 : i ∉ badRow1 j := fun h => hi (Or.inl h)
    have hir2 : i ∉ badRow2 := fun h => hi (Or.inr h)
    have Fj : W.DiagramEq (X := q.host) (Y := A)
        (typeJoint (p := q) Z0) (seqJoint (b.family j) Z0) := not_not.1 hjc
    have Gij : W.DiagramEq (X := p.host) (Y := A)
        (typeJoint (p := p) (Sum.elim (b.family j) Y))
        (seqJoint (a.family i) (Sum.elim (b.family j) Y)) := not_not.1 hir1
    have Fi : W.DiagramEq (X := p.host) (Y := A)
        (typeJoint (p := p) Z0') (seqJoint (a.family i) Z0') := not_not.1 hir2
    have Gji : W.DiagramEq (X := q.host) (Y := A)
        (typeJoint (p := q) (Sum.elim (a.family i) Y))
        (seqJoint (b.family j) (Sum.elim (a.family i) Y)) := not_not.1 hjc2
    -- chain 1: `(y₁, x₁, Y)` agrees with the entry `D(aᵢ, bⱼ, Y)`
    have C1 := W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ T₁)
      (W.diagram_trans _ _ _ _ _ _ Fj (hZ0 j))
    have D₁ := infra_612s_dEq_of_sameGalois hS'₁ (Sum.elim (b.family j) Y) hpμ hqβμ
    have C1' := infra_79s_dEq_transport C1 (infra_612s_swap3 p.idx q.idx β)
      (xs' := fun s => infra_612_anchored ey₁ y₁.incl y₁.val W₁ (infra_612s_swap3 p.idx q.idx β s))
      (ys' := alignJoint ex₁.symm (typeJoint (p := x₁) (Sum.elim (b.family j) Y)))
      (fun _ => rfl) (by rintro (k | l | c) <;> rfl)
    have G1' := infra_79s_dEq_transport Gij (Equiv.refl _)
      (xs' := alignJoint (Equiv.refl p.idx) (typeJoint (p := p) (Sum.elim (b.family j) Y)))
      (ys' := seqJoint (a.family i) (Sum.elim (b.family j) Y))
      (by rintro (k | l | c) <;> rfl) (fun _ => rfl)
    have fin1 := W.diagram_trans _ _ _ _ _ _ C1'
      (W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ D₁) G1')
    -- chain 2: `(y₂, x₂, Y)` agrees with the same entry, read as `D(bⱼ, aᵢ, Y)`
    have C2 := W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ T₂)
      (W.diagram_trans _ _ _ _ _ _ Fi (hZ0' i))
    have D₂ := infra_612s_dEq_of_sameGalois hS'₂ (Sum.elim (a.family i) Y) hqμ hpβμ
    have C2' := infra_79s_dEq_transport C2 (infra_612s_swap3 q.idx p.idx β)
      (xs' := fun s => infra_612_anchored ey₂ y₂.incl y₂.val W₂ (infra_612s_swap3 q.idx p.idx β s))
      (ys' := alignJoint ex₂.symm (typeJoint (p := x₂) (Sum.elim (a.family i) Y)))
      (fun _ => rfl) (by rintro (k | l | c) <;> rfl)
    have G2' := infra_79s_dEq_transport Gji (Equiv.refl _)
      (xs' := alignJoint (Equiv.refl q.idx) (typeJoint (p := q) (Sum.elim (a.family i) Y)))
      (ys' := seqJoint (b.family j) (Sum.elim (a.family i) Y))
      (by rintro (k | l | c) <;> rfl) (fun _ => rfl)
    have fin2 := W.diagram_trans _ _ _ _ _ _ C2'
      (W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ D₂) G2')
    -- compare in the coordinates `q ⊕ (p ⊕ β)`
    have fin1' := infra_79s_dEq_transport fin1 (infra_612s_swap3 q.idx p.idx β)
      (xs' := infra_612_anchored ey₁ y₁.incl y₁.val W₁)
      (ys' := seqJoint (b.family j) (Sum.elim (a.family i) Y))
      (by rintro (k | l | c) <;> rfl) (by rintro (k | l | c) <;> rfl)
    have H := W.diagram_trans _ _ _ _ _ _ fin1' (W.diagram_symm _ _ _ _ fin2)
    have H' := infra_79s_dEq_transport H (infra_612s_swap3' p.idx q.idx β)
      (xs' := alignJoint (Equiv.sumCongr ex₁ ey₁).symm (typeJoint (p := x₁.join y₁) Y))
      (ys' := fun t => alignJoint (Equiv.sumCongr ex₂ ey₂).symm (typeJoint (p := x₂.join y₂) Y)
        (Equiv.sumCongr (Equiv.sumComm p.idx q.idx) (Equiv.refl β) t))
      (by rintro ((k | l) | c) <;> rfl) (by rintro ((k | l) | c) <;> rfl)
    have DJ₁ := hD₁ Y hβμ
    have DJ₂ := hD₂ Y hβμ
    have DJ₂' := infra_79s_dEq_transport (W.diagram_symm _ _ _ _ DJ₂)
      (Equiv.sumCongr (Equiv.sumComm p.idx q.idx) (Equiv.refl β))
      (xs' := fun t => alignJoint (Equiv.sumCongr ex₂ ey₂).symm (typeJoint (p := x₂.join y₂) Y)
        (Equiv.sumCongr (Equiv.sumComm p.idx q.idx) (Equiv.refl β) t))
      (ys' := alignJoint (e₂.symm.trans (Equiv.sumComm _ _)) (typeJoint (p := j₂) Y))
      (fun _ => rfl) (by rintro ((k | l) | c) <;> rfl)
    exact W.diagram_trans _ _ _ _ _ _ DJ₁
      (W.diagram_trans _ _ _ _ _ _ H' DJ₂')
  have hμ0 : ℵ₀ < μ := (tail.mem hμT).2.1
  have hpqμ : #(p.idx ⊕ q.idx) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hμ0.le hpμ hqμ
  have hqpμ : #(q.idx ⊕ p.idx) < μ :=
    (Cardinal.mk_congr (Equiv.sumComm _ _)).symm.trans_lt hpqμ
  obtain ⟨x₁, ex₁, hS₁, y₁, ey₁, hT₁, hJ₁⟩ := h₁
  obtain ⟨x₂, ex₂, hS₂, y₂, ey₂, hT₂, hJ₂⟩ := h₂
  have hJ'₁ : SameGaloisType j₁ (x₁.join y₁) e₁.symm (Equiv.sumCongr ex₁ ey₁).symm := by
    have h := infra_612s_sameGalois_trans_equiv hJ₁ (Equiv.sumCongr ex₁ ey₁).symm
    rw [Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.trans_refl] at h
    exact h
  have hJ'₂ : SameGaloisType j₂ (x₂.join y₂) e₂.symm (Equiv.sumCongr ex₂ ey₂).symm := by
    have h := infra_612s_sameGalois_trans_equiv hJ₂ (Equiv.sumCongr ex₂ ey₂).symm
    rw [Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.trans_refl] at h
    exact h
  have hR'₁ : SameGaloisType j₁ j'₁ e₁.symm (r₁.trans e₁.symm) :=
    infra_612s_sameGalois_trans_equiv hR₁ e₁.symm
  have hR'₂ : SameGaloisType j₂ j'₂ e₂.symm (r₂.trans e₂.symm) :=
    infra_612s_sameGalois_trans_equiv hR₂ e₂.symm
  have h := infra_612s_symm_core hW tail hμT Hseq p q hνp hνq hpμ hqμ j'₁ j'₂
    (r₁.trans e₁.symm).symm (r₂.trans e₂.symm).symm x₁ x₂
    ex₁ ex₂ hS₁ hS₂ y₁ y₂ ey₁ ey₂ hT₁ hT₂ ?_ ?_ hj'₁ hj'₂
  · simpa [Equiv.symm_symm] using h
  · intro β Y hβ
    rw [Equiv.symm_symm]
    exact W.diagram_trans _ _ _ _ _ _
      (W.diagram_symm _ _ _ _ (infra_612s_dEq_of_sameGalois hR'₁ Y hpqμ hβ))
      (infra_612s_dEq_of_sameGalois hJ'₁ Y hpqμ hβ)
  · intro β Y hβ
    rw [Equiv.symm_symm]
    exact W.diagram_trans _ _ _ _ _ _
      (W.diagram_symm _ _ _ _ (infra_612s_dEq_of_sameGalois hR'₂ Y hqpμ hβ))
      (infra_612s_dEq_of_sameGalois hJ'₂ Y hqpμ hβ)

/-- **Proposition 6.12 (any scheme): symmetry, for the actual `μ`-types.** -/
theorem infra_612s_symm {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (A : W.Object μ hμ)
        (p q : GaloisTypeRep K S W hμ A), p.ν = μ → q.ν = μ → #p.idx < μ → #q.idx < μ →
        (∀ (j₁ j₂ : GaloisTypeRep K S W hμ A) (e₁ : p.idx ⊕ q.idx ≃ j₁.idx) (e₂ : q.idx ⊕ p.idx ≃ j₂.idx),
          General.IsProductTied p q j₁ e₁ → General.IsProductTied q p j₂ e₂ →
          ∀ (j'₁ j'₂ : GaloisTypeRep K S W hμ A) (r₁ : j'₁.idx ≃ j₁.idx) (r₂ : j'₂.idx ≃ j₂.idx),
            SameGaloisType j₁ j'₁ (Equiv.refl j₁.idx) r₁ →
            SameGaloisType j₂ j'₂ (Equiv.refl j₂.idx) r₂ → j'₁.ν = μ → j'₂.ν = μ →
            SameGaloisType j'₁ j'₂ (r₁.trans e₁.symm)
              ((r₂.trans e₂.symm).trans (Equiv.sumComm _ _))) := by
  obtain ⟨tail⟩ := infra_72_testing_tail W hW T5 hT5
  obtain ⟨T1, h1, Hseq⟩ := infra_69s_exists_seq W hW T5 hT5
  refine ⟨tail.T ∩ T1, tail.subclass.inter h1, ?_⟩
  rintro μ ⟨hμT, hμ1⟩ hμ A p q hp hq hpμ hqμ j₁ j₂ e₁ e₂ h₁ h₂ j'₁ j'₂ r₁ r₂ hR₁ hR₂ hj'₁ hj'₂
  exact infra_612s_symm_copies hW tail hμT
    (fun q hq hqμ lam hlam => Hseq μ hμ1 hμ q hq hqμ lam hlam) p q hp hq hpμ hqμ
    j₁ j₂ e₁ e₂ h₁ h₂ j'₁ j'₂ r₁ r₂ hR₁ hR₂ hj'₁ hj'₂

end
end AEC
end

/-! ### From infra_612s_base_change -/
section
/-!
- result: Proposition 6.12 (products of bounded types), arbitrary working scheme
- step: base change `(p ⊗ q)^B = p_B ⊗ q^B`, across eligible levels
- excerpt: aec.tex 2733 "Furthermore (p ⊗ q)^B = p_B ⊗ q^B. These assertions hold across eligible levels when all originating arities and uniform testing costs are bounded at the smallest level."
- proof: Lemma 6.9 sequences `a` for `p`, `b` for `q` (pushed to `B` along the free lifts, `infra_612s_pushSeq`) and `K` for `p ⊗ q`; a test list `Y` in `B` is moved into `A` over all three (`infra_610s_move_mixed`); both sides are an entry of the array `D(aᵢ, bⱼ, ·)` (`infra_612s_product_entry` over `A` and over `B`), Theorem 6.6 closes; copies of free lifts and of products are free lifts and products.
- note: any-scheme port of the single-model `infra_612_tied_base_change_copies` (`AEC/Section6/ProductTied.lean`, clause of `proposition_6_12`); arities `< μ` (bounded at the smallest level, 2733), as in `general_theorem_6_10_scheme`. Piece of `general_proposition_6_12_scheme`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Restricting a diagram equality along an injective reindexing (any scheme). -/
theorem infra_612s_comp {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {X : W.Object μ hμ} {Y : W.Object ν hν} {α γ : Type u}
    {xs : α → Occurrence K S (W.asSystem hμ X)}
    {ys : α → Occurrence K S (W.asSystem hν Y)}
    (h : W.DiagramEq (X := X) (Y := Y) xs ys) (ι : γ → α) (hι : Function.Injective ι) :
    W.DiagramEq (X := X) (Y := Y) (fun c => xs (ι c)) (fun c => ys (ι c)) :=
  WorkingScheme.diagramEq_precomp X Y xs ys ι hι h

/-- `infra_612s_comp` with pointwise identifications. -/
theorem infra_612s_dEq_comp {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {X : W.Object μ hμ} {Y : W.Object ν hν} {α γ : Type u}
    {xs : α → Occurrence K S (W.asSystem hμ X)}
    {ys : α → Occurrence K S (W.asSystem hν Y)}
    (h : W.DiagramEq (X := X) (Y := Y) xs ys) (ι : γ → α) (hι : Function.Injective ι)
    {xs' : γ → Occurrence K S (W.asSystem hμ X)}
    {ys' : γ → Occurrence K S (W.asSystem hν Y)}
    (hx : ∀ c, xs' c = xs (ι c)) (hy : ∀ c, ys' c = ys (ι c)) :
    W.DiagramEq (X := X) (Y := Y) xs' ys' :=
  infra_613s_diagramEq_of_eq (infra_612s_comp h ι hι) (fun c => (hx c).symm)
    (fun c => (hy c).symm)

/-- A Lemma 6.9 sequence of size at least `t` below `µ` (the shape of `infra_78_exists_seq_ge`). -/
theorem infra_612s_exists_seq_ge {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    (Hseq : ∀ {A : W.Object μ hμ} (q : GaloisTypeRep K S W hμ A),
        q.ν = μ → #q.idx < μ → ∀ lam, lam < μ →
        ∃ seq : ApproximationSequence q,
          lam ≤ seq.τ ∧ seq.τ + ℵ₀ < #(seq.κIndex) ∧ seq.τ < μ ∧ seq.τ = max lam ℵ₀)
    {A : W.Object μ hμ} (p : GaloisTypeRep K S W hμ A) (hνp : p.ν = μ) (hpμ : #p.idx < μ)
    {t : Cardinal.{u}} (ht : t < μ) :
    ∃ seq : ApproximationSequence p, t ≤ seq.τ ∧ seq.τ < μ ∧ seq.τ + ℵ₀ < #seq.κIndex := by
  obtain ⟨s, h1, h2, h3, -⟩ := Hseq p hνp hpμ t ht
  exact ⟨s, h1, h3, h2⟩

noncomputable def infra_612s_pushSeq
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}
    (hW : IsWorkingPackage W)
    {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f) (hνμ : ν ≤ μ)
    (q : GaloisTypeRep K S W hν A)
    (qB : GaloisTypeRep K S W hμ B) (eQ : q.idx ≃ qB.idx)
    (hQ : General.IsTiedFreeMixed f q qB eQ) (b : ApproximationSequence q)
    (hb : b.τ + ℵ₀ < #b.κIndex) (hbν : b.τ < ν) : ApproximationSequence qB where
  τ := b.τ
  κIndex := b.κIndex
  family := fun j k => ⟨(b.family j (eQ.symm k)).1,
    f.onVertex (b.family j (eQ.symm k)).1 (b.family j (eQ.symm k)).2⟩
  concat_bounded := by
    rw [← Cardinal.mk_congr (Equiv.prodCongr (Equiv.refl b.κIndex) eQ)]
    exact b.concat_bounded.trans_le hνμ
  few_exceptions := fun {ι} Wl hWl => by
    classical
    obtain ⟨W0, hW0⟩ := infra_612s_move hW f hf b Wl (hWl.trans_lt hbν)
    have ht := hQ b Wl W0 hb hWl (hWl.trans_lt hbν) hW0
    refine le_trans ?_ (b.few_exceptions W0 hWl)
    refine Cardinal.mk_le_of_injective (f := fun j => ⟨j.1, fun hgood => j.2 ?_⟩)
      (by
        intro j₁ j₂ hj
        apply Subtype.ext
        have := congrArg Subtype.val hj
        exact this)
    have e3 := W.diagram_trans _ _ _ _ _ _
      (W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ ht) hgood) (hW0 j.1)
    refine infra_79s_dEq_transport e3 (Equiv.sumCongr eQ.symm (Equiv.refl ι)) ?_ ?_
    · rintro (k | c)
      · simp [typeJoint, infra_612_anchored]
      · rfl
    · rintro (k | c) <;> rfl

set_option maxHeartbeats 1600000 in
theorem infra_612s_product_entry
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {ν : Cardinal.{u}} {hν : ν ∈ W.eligible}
    {A : W.Object ν hν}
    (p q : GaloisTypeRep K S W hν A)
    (x : GaloisTypeRep K S W hν A) (ex : p.idx ≃ x.idx)
    (hS : SameGaloisType p x ex (Equiv.refl x.idx))
    (y : GaloisTypeRep K S W x.hν x.host) (ey : q.idx ≃ y.idx)
    (hT : General.IsTiedFreeMixed x.incl q y ey)
    (a : ApproximationSequence p) (b : ApproximationSequence q)
    {β : Type u} (Y : β → Occurrence K S (W.asSystem hν A))
    (hpν : #p.idx < ν) (hpβν : #(p.idx ⊕ β) < ν) (hqβν : #(q.idx ⊕ β) < ν)
    (hpβb : #(p.idx ⊕ β) ≤ b.τ) (hblong : b.τ + ℵ₀ < #b.κIndex) :
    ∃ C : Set b.κIndex, #C ≤ #(p.idx ⊕ β) + ℵ₀ ∧ ∀ j, j ∉ C → ∀ i,
      W.DiagramEq (X := p.host) (Y := A)
        (typeJoint (p := p) (Sum.elim (b.family j) Y))
        (seqJoint (a.family i) (Sum.elim (b.family j) Y)) →
      W.DiagramEq (X := y.host) (Y := A)
        (alignJoint (Equiv.sumCongr ex ey).symm (typeJoint (p := x.join y) Y))
        (fun t => seqJoint (a.family i) (Sum.elim (b.family j) Y) (Equiv.sumAssoc _ _ _ t)) := by
  classical
  have hS' : SameGaloisType p x (Equiv.refl p.idx) ex.symm := by
    have h := infra_612s_sameGalois_trans_equiv hS ex.symm
    rwa [Equiv.self_trans_symm, Equiv.refl_trans] at h
  let Wq : p.idx ⊕ β → Occurrence K S (W.asSystem x.hν x.host) :=
    fun t => typeJoint (p := x) Y (Equiv.sumCongr ex (Equiv.refl β) t)
  obtain ⟨Z0, hZ0⟩ :=
    infra_612s_move hW x.incl x.incl_arrow b Wq hpβν
  have T := hT b Wq Z0 hblong hpβb hpβν hZ0
  refine ⟨{j | ¬ W.DiagramEq (X := q.host) (Y := A)
    (typeJoint (p := q) Z0) (seqJoint (b.family j) Z0)}, b.few_exceptions Z0 hpβb, ?_⟩
  intro j hj i Gij
  have Fj : W.DiagramEq (X := q.host) (Y := A)
      (typeJoint (p := q) Z0) (seqJoint (b.family j) Z0) := not_not.1 hj
  have C1 := W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ T)
    (W.diagram_trans _ _ _ _ _ _ Fj (hZ0 j))
  have D₁ := infra_612s_dEq_of_sameGalois hS' (Sum.elim (b.family j) Y) hpν hqβν
  have C1' := infra_79s_dEq_transport C1 (infra_612s_swap3 p.idx q.idx β)
    (xs' := fun s => infra_612_anchored ey y.incl y.val Wq (infra_612s_swap3 p.idx q.idx β s))
    (ys' := alignJoint ex.symm (typeJoint (p := x) (Sum.elim (b.family j) Y)))
    (fun _ => rfl) (by rintro (k | l | c) <;> rfl)
  have G1' := infra_79s_dEq_transport Gij (Equiv.refl _)
    (xs' := alignJoint (Equiv.refl p.idx) (typeJoint (p := p) (Sum.elim (b.family j) Y)))
    (ys' := seqJoint (a.family i) (Sum.elim (b.family j) Y))
    (by rintro (k | l | c) <;> rfl) (fun _ => rfl)
  have fin1 := W.diagram_trans _ _ _ _ _ _ C1'
    (W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ D₁) G1')
  exact infra_79s_dEq_transport fin1 (Equiv.sumAssoc p.idx q.idx β)
    (by rintro ((k | l) | c) <;> rfl) (fun _ => rfl)


set_option maxHeartbeats 3200000 in
/-- **Base change `(p ⊗ q)^B = p_B ⊗ q^B`, joints at their base levels (proved).** For
`f : A → B` from the level `μ` of `A` to a closed level `μ' ≥ μ`, a tied product `joint` of
`p, q` over `A` with `joint` at `μ`, tied free lifts `pB, qB, jB` along `f`, and a tied product
`jB'` of `pB, qB` over `B`, with `jB, jB'` at `μ'`: `jB` and `jB'` have one Galois type.
English proof (Proposition 6.12, formula (4)): sequences `a` for `p`, `b` for `q` (pushed to
`B` by `infra_612s_pushSeq`) and `K` for `p ⊗ q`; a test list `Y` in `B` is moved into `A` over
all three; both sides are an entry of the array `D(aᵢ, bⱼ, ·)` (`infra_612s_product_entry` over
`A` and over `B`), identified by the move. Theorem 6.6 testing at `μ'` closes. -/
theorem infra_612s_base_change_level_joints
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {R : Set Cardinal.{u}}
    (tail : Infra72TestingTail W R)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (hμT : μ ∈ tail.T)
    (Hseq : ∀ {A : W.Object μ hμ} (q : GaloisTypeRep K S W hμ A),
        q.ν = μ → #q.idx < μ → ∀ lam, lam < μ →
        ∃ seq : ApproximationSequence q,
          lam ≤ seq.τ ∧ seq.τ + ℵ₀ < #(seq.κIndex) ∧ seq.τ < μ ∧ seq.τ = max lam ℵ₀)
    {A : W.Object μ hμ}
    (p q : GaloisTypeRep K S W hμ A)
    (hνp : p.ν = μ) (hνq : q.ν = μ) (hpμ : #p.idx < μ) (hqμ : #q.idx < μ)
    {μ' : Cardinal.{u}} (hμ' : μ' ∈ W.eligible) (hμ'T : μ' ∈ tail.T) (hμμ' : μ ≤ μ')
    (B : W.Object μ' hμ')
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ' B))
    (hf : W.permitted (X := A) (Y := B) f)
    (joint : GaloisTypeRep K S W hμ A) (e : p.idx ⊕ q.idx ≃ joint.idx)
    (pB qB jB jB' : GaloisTypeRep K S W hμ' B)
    (eP : p.idx ≃ pB.idx) (eQ : q.idx ≃ qB.idx) (eJ : joint.idx ≃ jB.idx)
    (e' : pB.idx ⊕ qB.idx ≃ jB'.idx)
    (hprod : General.IsProductTied p q joint e)
    (hP : General.IsTiedFreeMixed f p pB eP) (hQ : General.IsTiedFreeMixed f q qB eQ)
    (hJ : General.IsTiedFreeMixed f joint jB eJ)
    (hprodB : General.IsProductTied pB qB jB' e')
    (hjν : joint.ν = μ) (hjB : jB.ν = μ') (hjB' : jB'.ν = μ') :
    SameGaloisType jB jB' (eJ.symm.trans e.symm)
      (e'.symm.trans (Equiv.sumCongr eP.symm eQ.symm)) := by
  classical
  have hμ0 : ℵ₀ < μ := (tail.mem hμT).2.1
  have hpqμ : #(p.idx ⊕ q.idx) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hμ0.le hpμ hqμ
  have hjμ : #joint.idx < μ := (Cardinal.mk_congr e).symm.trans_lt hpqμ
  have hpqBμ' : #(pB.idx ⊕ qB.idx) < μ' :=
    (Cardinal.mk_congr (Equiv.sumCongr eP eQ)).symm.trans_lt (hpqμ.trans_le hμμ')
  obtain ⟨x, ex, hS, y, ey, hT, hJ0⟩ := hprod
  obtain ⟨xB, exB, hSB, yB, eyB, hTB, hJB0⟩ := hprodB
  have hJ' : SameGaloisType joint (x.join y) e.symm (Equiv.sumCongr ex ey).symm := by
    have h := infra_612s_sameGalois_trans_equiv hJ0 (Equiv.sumCongr ex ey).symm
    rw [Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.trans_refl] at h
    exact h
  have hJB' : SameGaloisType jB' (xB.join yB) e'.symm (Equiv.sumCongr exB eyB).symm := by
    have h := infra_612s_sameGalois_trans_equiv hJB0 (Equiv.sumCongr exB eyB).symm
    rw [Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.trans_refl] at h
    exact h
  by_contra hneq
  obtain ⟨β, Y, hβ, hnot⟩ :=
    infra_72_differing_test hW tail hμ'T jB jB' (eJ.symm.trans e.symm)
      (e'.symm.trans (Equiv.sumCongr eP.symm eQ.symm)) hjB hjB' (hpqμ.trans_le hμμ') hneq
  apply hnot
  have hβμ : #β < μ :=
    hβ.trans_lt ((tail.mem hμT).2.2 _ (le_max_right _ _) (max_lt hpqμ hμ0))
  have hpβμ : #(p.idx ⊕ β) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (hμ0.le) hpμ hβμ
  have hqβμ : #(q.idx ⊕ β) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (hμ0.le) hqμ hβμ
  have hallμ : #((p.idx ⊕ q.idx) ⊕ β) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (hμ0.le) hpqμ hβμ
  have hpβle : #(p.idx ⊕ β) ≤ #((p.idx ⊕ q.idx) ⊕ β) :=
    Cardinal.mk_le_of_injective (f := Sum.map Sum.inl id)
      (Sum.map_injective.mpr ⟨Sum.inl_injective, Function.injective_id⟩)
  have hqβle : #(q.idx ⊕ β) ≤ #((p.idx ⊕ q.idx) ⊕ β) :=
    Cardinal.mk_le_of_injective (f := Sum.map Sum.inr id)
      (Sum.map_injective.mpr ⟨Sum.inr_injective, Function.injective_id⟩)
  have hpBβ : #(pB.idx ⊕ β) = #(p.idx ⊕ β) :=
    (Cardinal.mk_congr (Equiv.sumCongr eP (Equiv.refl β))).symm
  have hqBβ : #(qB.idx ⊕ β) = #(q.idx ⊕ β) :=
    (Cardinal.mk_congr (Equiv.sumCongr eQ (Equiv.refl β))).symm
  have hpBμ' : #pB.idx < μ' := (Cardinal.mk_congr eP).symm.trans_lt (hpμ.trans_le hμμ')
  -- the three sequences in `A`
  obtain ⟨a, haτ, haτμ, halong⟩ :=
    infra_612s_exists_seq_ge Hseq p hνp hpμ hallμ
  obtain ⟨b, hbτ, hbτμ, hblong⟩ :=
    infra_612s_exists_seq_ge Hseq q hνq hqμ hallμ
  obtain ⟨Kq, hKτ, -, hKlong⟩ :=
    infra_612s_exists_seq_ge Hseq joint hjν hjμ hβμ
  -- move the test list `Y` into `A` over all three sequences at once
  let xs : ((a.κIndex × p.idx) ⊕ (b.κIndex × q.idx)) ⊕ (Kq.κIndex × joint.idx) →
      Occurrence K S (W.asSystem hμ A) :=
    Sum.elim (Sum.elim (fun ij => a.family ij.1 ij.2) (fun ij => b.family ij.1 ij.2))
      (fun ij => Kq.family ij.1 ij.2)
  have hxs : #(((a.κIndex × p.idx) ⊕ (b.κIndex × q.idx)) ⊕ (Kq.κIndex × joint.idx)) < μ := by
    rw [Cardinal.mk_sum, Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id,
      Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (hμ0.le)
      (Cardinal.add_lt_of_lt (hμ0.le) a.concat_bounded b.concat_bounded)
      Kq.concat_bounded
  obtain ⟨Y0, hY0⟩ := infra_610s_move_mixed hW f hf hμμ' xs Y hxs hβμ
  have hKmove : General.infra_78_isMoveMixed f Kq Y Y0 := fun k => by
    have h := infra_612s_comp hY0 (fun t : joint.idx ⊕ β => match t with
      | Sum.inl l => Sum.inl (Sum.inr (k, l))
      | Sum.inr c => Sum.inr c) (by rintro (l | c) (l' | c') h <;> simp_all)
    exact infra_613s_diagramEq_of_eq h (by rintro (l | c) <;> rfl) (by rintro (l | c) <;> rfl)
  -- left side: `jB` is the free lift of `p ⊗ q`
  have LJ := hJ Kq Y Y0 hKlong hKτ hβμ hKmove
  have L1 := infra_79s_dEq_transport LJ (Equiv.sumCongr e (Equiv.refl β))
    (xs' := alignJoint e.symm (typeJoint (p := joint) Y0))
    (ys' := alignJoint (eJ.symm.trans e.symm) (typeJoint (p := jB) Y))
    (by rintro (s | c) <;> rfl) (by rintro (s | c) <;> rfl)
  have DJ := infra_612s_dEq_of_sameGalois hJ' Y0 hpqμ hβμ
  -- the pushed sequences in `B`
  let aB := infra_612s_pushSeq hW f hf hμμ' p pB eP hP a halong haτμ
  let bB := infra_612s_pushSeq hW f hf hμμ' q qB eQ hQ b hblong hbτμ
  obtain ⟨CA, hCA, hEA⟩ := infra_612s_product_entry hW p q x ex hS y ey hT a b Y0 hpμ hpβμ hqβμ
    (hpβle.trans hbτ) hblong
  obtain ⟨CB, hCB, hEB⟩ := infra_612s_product_entry hW pB qB xB exB hSB yB eyB hTB aB bB Y hpBμ'
    (hpBβ ▸ hpβμ.trans_le hμμ') (hqBβ ▸ hqβμ.trans_le hμμ')
    (hpBβ ▸ hpβle.trans hbτ) hblong
  set E : Cardinal.{u} := #((p.idx ⊕ q.idx) ⊕ β) + aleph0 with hEdef
  have hEinf : aleph0 ≤ E := le_add_self
  have hEb : E < #b.κIndex := (add_le_add hbτ le_rfl).trans_lt hblong
  have hEa : E < #a.κIndex := (add_le_add haτ le_rfl).trans_lt halong
  obtain ⟨j, hjA, hjB⟩ := infra_78_exists_outside_two CA CB hEinf
    (hCA.trans (add_le_add hpβle le_rfl)) (hCB.trans (by rw [hpBβ]; exact add_le_add hpβle le_rfl))
    hEb
  obtain ⟨i, hiA, hiB⟩ := infra_78_exists_outside_two
    {i | ¬ W.DiagramEq (X := p.host) (Y := A)
      (typeJoint (p := p) (Sum.elim (b.family j) Y0))
      (seqJoint (a.family i) (Sum.elim (b.family j) Y0))}
    {i | ¬ W.DiagramEq (X := pB.host) (Y := B)
      (typeJoint (p := pB) (Sum.elim (bB.family j) Y))
      (seqJoint (aB.family i) (Sum.elim (bB.family j) Y))} hEinf
    ((a.few_exceptions _ (hqβle.trans haτ)).trans (add_le_add hqβle le_rfl))
    ((aB.few_exceptions _ (hqBβ ▸ hqβle.trans haτ)).trans
      (by rw [hqBβ]; exact add_le_add hqβle le_rfl))
    hEa
  have EA := hEA j hjA i (not_not.1 hiA)
  have EB := hEB j hjB i (not_not.1 hiB)
  -- the move identifies the two array entries
  let π : (p.idx ⊕ q.idx) ⊕ β ≃ (pB.idx ⊕ qB.idx) ⊕ β :=
    Equiv.sumCongr (Equiv.sumCongr eP eQ) (Equiv.refl β)
  have Mv : W.DiagramEq (X := A) (Y := B)
      (fun t => seqJoint (a.family i) (Sum.elim (b.family j) Y0) (Equiv.sumAssoc _ _ _ t))
      (fun t => seqJoint (aB.family i) (Sum.elim (bB.family j) Y)
        (Equiv.sumAssoc _ _ _ (π t))) := by
    have h := infra_612s_comp hY0 (fun t : (p.idx ⊕ q.idx) ⊕ β => match t with
      | Sum.inl (Sum.inl k) => Sum.inl (Sum.inl (Sum.inl (i, k)))
      | Sum.inl (Sum.inr l) => Sum.inl (Sum.inl (Sum.inr (j, l)))
      | Sum.inr c => Sum.inr c) (by rintro ((k | l) | c) ((k' | l') | c') h <;> simp_all)
    refine infra_613s_diagramEq_of_eq h (by rintro ((k | l) | c) <;> rfl) ?_
    rintro ((k | l) | c)
    · exact congrArg (fun k' => (⟨(a.family i k').1, f.onVertex (a.family i k').1
        (a.family i k').2⟩ : Occurrence K S (W.asSystem hμ' B)))
        (eP.symm_apply_apply k).symm
    · exact congrArg (fun l' => (⟨(b.family j l').1, f.onVertex (b.family j l').1
        (b.family j l').2⟩ : Occurrence K S (W.asSystem hμ' B)))
        (eQ.symm_apply_apply l).symm
    · rfl
  have EB' := infra_79s_dEq_transport EB π
    (xs' := fun t => alignJoint (Equiv.sumCongr exB eyB).symm
      (typeJoint (p := xB.join yB) Y) (π t))
    (ys' := fun t => seqJoint (aB.family i) (Sum.elim (bB.family j) Y)
      (Equiv.sumAssoc _ _ _ (π t)))
    (fun _ => rfl) (fun _ => rfl)
  have DJB := infra_612s_dEq_of_sameGalois hJB' Y hpqBμ' (hβμ.trans_le hμμ')
  have DJB' := infra_79s_dEq_transport (W.diagram_symm _ _ _ _ DJB) π
    (xs' := fun t => alignJoint (Equiv.sumCongr exB eyB).symm
      (typeJoint (p := xB.join yB) Y) (π t))
    (ys' := alignJoint (e'.symm.trans (Equiv.sumCongr eP.symm eQ.symm)) (typeJoint (p := jB') Y))
    (fun _ => rfl) (by rintro ((k | l) | c) <;> rfl)
  exact W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ L1)
    (W.diagram_trans _ _ _ _ _ _ DJ
      (W.diagram_trans _ _ _ _ _ _ EA
        (W.diagram_trans _ _ _ _ _ _ Mv
          (W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ EB') DJB'))))


/-- A set of size `≤ c` and an `ι`-indexed family of sets of size `≤ c` (with `c ≤ #ι`
infinite) do not cover a type of size `> #ι`. -/

theorem infra_612s_tiedFreeMixed_copy {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {ν μ' : Cardinal.{u}}
    {hν : ν ∈ W.eligible} {hμ' : μ' ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ' hμ'}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ' B))
    (q : GaloisTypeRep K S W hν A)
    (qB qB' : GaloisTypeRep K S W hμ' B)
    (eB : q.idx ≃ qB.idx) (r : qB'.idx ≃ qB.idx)
    (hR : SameGaloisType qB qB' (Equiv.refl qB.idx) r)
    (hνμ' : ν ≤ μ') (hq : #qB.idx < μ')
    (h : General.IsTiedFreeMixed f q qB eB) :
    General.IsTiedFreeMixed f q qB' (eB.trans r.symm) := by
  intro seq ι Z Z0 h1 h2 h3 hmove
  have D1 := h seq Z Z0 h1 h2 h3 hmove
  have D2 := infra_612s_dEq_of_sameGalois hR Z hq (h3.trans_le hνμ')
  have D3 := infra_612s_dEq_comp D2 (Sum.map eB id)
    (Sum.map_injective.mpr ⟨eB.injective, Function.injective_id⟩)
    (xs' := infra_612_anchored eB qB.incl qB.val Z)
    (ys' := infra_612_anchored (eB.trans r.symm) qB'.incl qB'.val Z)
    (by rintro (a | b) <;> rfl) (by rintro (a | b) <;> rfl)
  exact W.diagram_trans _ _ _ _ _ _ D1 D3

/-- **A level-`μ` copy of a tied product is a tied product (any scheme; port of
`infra_612_isProductTied_copy`).** Given a tied free lift of `q` to the host of `p` at the level
`μ` (Theorem 6.10) and independence (clause 2) for `p, q`. -/
theorem infra_612s_isProductTied_copy {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    (p q : GaloisTypeRep K S W hμ A)
    (hy : ∃ (y : GaloisTypeRep K S W p.hν p.host) (ey : q.idx ≃ y.idx),
      y.ν = μ ∧ General.IsTiedFreeMixed p.incl q y ey)
    (Hind : ∀ (j₁ j₂ : GaloisTypeRep K S W hμ A) (e₁ : p.idx ⊕ q.idx ≃ j₁.idx) (e₂ : p.idx ⊕ q.idx ≃ j₂.idx),
              General.IsProductTied p q j₁ e₁ → General.IsProductTied p q j₂ e₂ →
              ∀ (j'₁ j'₂ : GaloisTypeRep K S W hμ A) (r₁ : j'₁.idx ≃ j₁.idx) (r₂ : j'₂.idx ≃ j₂.idx),
                SameGaloisType j₁ j'₁ (Equiv.refl j₁.idx) r₁ →
                SameGaloisType j₂ j'₂ (Equiv.refl j₂.idx) r₂ → j'₁.ν = μ → j'₂.ν = μ →
                SameGaloisType j'₁ j'₂ (r₁.trans e₁.symm) (r₂.trans e₂.symm))
    (j : GaloisTypeRep K S W hμ A) (e : p.idx ⊕ q.idx ≃ j.idx)
    (h : General.IsProductTied p q j e)
    (j' : GaloisTypeRep K S W hμ A) (r : j'.idx ≃ j.idx)
    (hR : SameGaloisType j j' (Equiv.refl j.idx) r) (hj' : j'.ν = μ) :
    General.IsProductTied p q j' (e.trans r.symm) := by
  obtain ⟨y, ey, hyν, hT⟩ := hy
  have h0 : General.IsProductTied p q (p.join y) (Equiv.sumCongr (Equiv.refl p.idx) ey) := by
    refine ⟨p, Equiv.refl _, SameGaloisType.refl p, y, ey, hT, ?_⟩
    have h : (Equiv.sumCongr (Equiv.refl p.idx) ey).symm.trans
        (Equiv.sumCongr (Equiv.refl p.idx) ey) = Equiv.refl (p.idx ⊕ y.idx) :=
      Equiv.symm_trans_self _
    exact h ▸ SameGaloisType.refl (p.join y)
  have h01 := Hind j (p.join y) e (Equiv.sumCongr (Equiv.refl p.idx) ey) h h0 j' (p.join y) r
    (Equiv.refl _) hR (SameGaloisType.refl _) hj' hyν
  refine ⟨p, Equiv.refl _, SameGaloisType.refl p, y, ey, hT, ?_⟩
  · have h2 := infra_612s_sameGalois_trans_equiv h01 (Equiv.sumCongr (Equiv.refl p.idx) ey)
    have heq2 : ((Equiv.refl (p.join y).idx).trans
        (Equiv.sumCongr (Equiv.refl p.idx) ey).symm).trans
        (Equiv.sumCongr (Equiv.refl p.idx) ey) = Equiv.refl (p.idx ⊕ y.idx) := by
      ext t
      exact Equiv.apply_symm_apply (Equiv.sumCongr (Equiv.refl p.idx) ey) t
    have heq1 : (r.trans e.symm).trans (Equiv.sumCongr (Equiv.refl p.idx) ey) =
        (e.trans r.symm).symm.trans (Equiv.sumCongr (Equiv.refl p.idx) ey) := rfl
    erw [heq2, heq1] at h2
    exact h2

/-- **Proposition 6.12 (any scheme): base change `(p ⊗ q)^B = p_B ⊗ q^B`, across eligible levels.** -/
theorem infra_612s_base_change {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (A : W.Object μ hμ)
        (p q : GaloisTypeRep K S W hμ A), p.ν = μ → q.ν = μ → #p.idx < μ → #q.idx < μ →
        (∀ μ', μ' ∈ T → ∀ (hμ' : μ' ∈ W.eligible), μ ≤ μ' →
          ∀ (B : W.Object μ' hμ')
            (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ' B))
            (_hf : W.permitted (X := A) (Y := B) f)
            (joint : GaloisTypeRep K S W hμ A) (e : p.idx ⊕ q.idx ≃ joint.idx)
            (pB qB jB jB' : GaloisTypeRep K S W hμ' B)
            (eP : p.idx ≃ pB.idx) (eQ : q.idx ≃ qB.idx) (eJ : joint.idx ≃ jB.idx)
            (e' : pB.idx ⊕ qB.idx ≃ jB'.idx),
            General.IsProductTied p q joint e →
            General.IsTiedFreeMixed f p pB eP → General.IsTiedFreeMixed f q qB eQ →
            General.IsTiedFreeMixed f joint jB eJ →
            General.IsProductTied pB qB jB' e' →
            joint.ν = μ → pB.ν = μ' → qB.ν = μ' →
            ∀ (jC jC' : GaloisTypeRep K S W hμ' B)
              (rC : jC.idx ≃ jB.idx) (rC' : jC'.idx ≃ jB'.idx),
            SameGaloisType jB jC (Equiv.refl jB.idx) rC →
            SameGaloisType jB' jC' (Equiv.refl jB'.idx) rC' → jC.ν = μ' → jC'.ν = μ' →
            SameGaloisType jC jC' ((rC.trans eJ.symm).trans e.symm)
              ((rC'.trans e'.symm).trans (Equiv.sumCongr eP.symm eQ.symm))) := by
  obtain ⟨tail⟩ := infra_72_testing_tail W hW T5 hT5
  obtain ⟨T1, h1, Hseq⟩ := infra_69s_exists_seq W hW T5 hT5
  obtain ⟨T2, h2, Hex⟩ := infra_610s_exist W hW T5 hT5
  obtain ⟨T3, h3, Hind⟩ := infra_612s_indep W hW T5 hT5
  refine ⟨((tail.T ∩ T1) ∩ T2) ∩ T3, ((tail.subclass.inter h1).inter h2).inter h3, ?_⟩
  rintro μ ⟨⟨⟨hμT, hμ1⟩, hμ2⟩, hμ3⟩ hμ A p q hp hq hpμ hqμ μ' ⟨⟨⟨hμ'T, hμ'1⟩, hμ'2⟩, hμ'3⟩ hμ'
    hμμ' B f hf joint e pB qB jB jB' eP eQ eJ e' hprod hP hQ hJ hprodB hjν hpB hqB
    jC jC' rC rC' hRC hRC' hjC hjC'
  have hμ0 : ℵ₀ < μ := (tail.mem hμT).2.1
  have hpqμ : #(p.idx ⊕ q.idx) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hμ0.le hpμ hqμ
  have hpBμ' : #pB.idx < μ' := (Cardinal.mk_congr eP).symm.trans_lt (hpμ.trans_le hμμ')
  have hqBμ' : #qB.idx < μ' := (Cardinal.mk_congr eQ).symm.trans_lt (hqμ.trans_le hμμ')
  have hjBμ' : #jB.idx < μ' :=
    (Cardinal.mk_congr (e.trans eJ)).symm.trans_lt (hpqμ.trans_le hμμ')
  have hJC := infra_612s_tiedFreeMixed_copy f joint jB jC eJ rC hRC hμμ' hjBμ' hJ
  have hpBT : pB.ν ∈ T2 := by rw [hpB]; exact hμ'2
  obtain ⟨y, ey, hyν, -, hTy⟩ :=
    Hex μ' pB.ν hμ'2 hpBT hμ' pB.hν hpB.ge pB.incl pB.incl_arrow qB hqB hqBμ'
  have hprodC := infra_612s_isProductTied_copy pB qB ⟨y, ey, hyν.trans hpB, hTy⟩
    (Hind μ' hμ'3 hμ' B pB qB hpB hqB hpBμ' hqBμ') jB' e' hprodB jC' rC' hRC' hjC'
  exact infra_612s_base_change_level_joints hW tail hμT
    (fun q hq hqμ lam hlam => Hseq μ hμ1 hμ q hq hqμ lam hlam) p q hp hq hpμ hqμ hμ' hμ'T hμμ'
    B f hf joint e pB qB jC jC' eP eQ (eJ.trans rC.symm) (e'.trans rC'.symm)
    hprod hP hQ hJC hprodC hjν hjC hjC'

end
end AEC
end
