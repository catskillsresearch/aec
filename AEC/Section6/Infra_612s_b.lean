module

public import AEC.Section6.ProductTiedScheme
public import AEC.Section6.Infra_612s_a
public import AEC.Section6.Infra_610s_b_b

@[expose] public section
/-! ### From infra_612s_assoc -/
section
/-!
- result: Proposition 6.12 (products of bounded types), arbitrary working scheme
- step: associativity, for the actual `μ`-types (intermediate products `μ`-types)
- excerpt: aec.tex 2733 "Finite products associate"
- proof: the English three-dimensional array argument: a short sequence `a` for `p`, `K` for `p ⊗ q`, longer `b, c, L` for `q, r, q ⊗ r`; a test list `Y` from `A`; both bracketings agree with a common generic entry `D(aᵢ, bⱼ, c_k, Y)` (`infra_612s_product_entry` twice on each side), Theorem 6.6 closes. Joints and intermediate products compared on level-`µ` copies.
- note: any-scheme port of the single-model `infra_612_tied_assoc_copies` (`AEC/Section6/ProductTied.lean`, clause of `proposition_6_12`); arities `< μ` (bounded at the smallest level, 2733), as in `general_theorem_6_10_scheme`. Piece of `general_proposition_6_12_scheme`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_612s_exists_outside_union {κ ι : Type u} (S : Set κ) (F : ι → Set κ)
    {c : Cardinal.{u}} (hc : ℵ₀ ≤ c) (hcι : c ≤ #ι) (hS : #S ≤ c) (hF : ∀ i, #(F i) ≤ c)
    (hlt : #ι < #κ) : ∃ k, k ∉ S ∧ ∀ i, k ∉ F i := by
  classical
  by_contra hcon
  push Not at hcon
  have hι : ℵ₀ ≤ #ι := hc.trans hcι
  have hcov : (Set.univ : Set κ) ⊆ S ∪ ⋃ i, F i := fun k _ => by
    by_cases hk : k ∈ S
    · exact Or.inl hk
    · obtain ⟨i, hi⟩ := hcon k hk
      exact Or.inr (Set.mem_iUnion.2 ⟨i, hi⟩)
  have hU : #(⋃ i, F i) ≤ #ι := by
    refine (Cardinal.mk_iUnion_le _).trans ?_
    calc #ι * ⨆ i, #(F i) ≤ #ι * #ι :=
          mul_le_mul' le_rfl (ciSup_le' fun i => (hF i).trans hcι)
      _ = #ι := Cardinal.mul_eq_self hι
  have h1 : #κ ≤ #ι :=
    calc #κ = #(Set.univ : Set κ) := Cardinal.mk_univ.symm
      _ ≤ #(S ∪ ⋃ i, F i : Set κ) := Cardinal.mk_le_mk_of_subset hcov
      _ ≤ #S + #(⋃ i, F i) := Cardinal.mk_union_le _ _
      _ ≤ #ι + #ι := add_le_add (hS.trans hcι) hU
      _ = #ι := Cardinal.add_eq_self hι
  exact absurd hlt (not_lt.2 h1)

set_option maxHeartbeats 6400000 in
/-- **Associativity of `p ⊗ q ⊗ r`, intermediate products and joints at the level of `A` (any
scheme; port of `infra_612_tied_assoc_level_joints`).** The English three-dimensional array
argument; Theorem 6.6 testing closes. -/

theorem infra_612s_assoc_level_joints
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {R : Set Cardinal.{u}}
    (tail : Infra72TestingTail W R)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (hμT : μ ∈ tail.T)
    (Hseq : ∀ {A : W.Object μ hμ} (q : TupleOver K S W hμ A),
        q.ν = μ → #q.idx < μ → ∀ lam, lam < μ →
        ∃ seq : ApproximationSequence q,
          lam ≤ seq.τ ∧ seq.τ + ℵ₀ < #(seq.κIndex) ∧ seq.τ < μ ∧ seq.τ = max lam ℵ₀)
    (σ : Cardinal.{u}) (hσ : aleph0 ≤ σ) (hσlt : σ < μ)
    {A : W.Object μ hμ}
    (p q r : TupleOver K S W hμ A)
    (hνp : p.ν = μ) (hνq : q.ν = μ) (hνr : r.ν = μ)
    (hpσ : #p.idx ≤ σ) (hqσ : #q.idx ≤ σ) (hrσ : #r.idx ≤ σ)
    (pq qr j₁ j₂ : TupleOver K S W hμ A)
    (epq : p.idx ⊕ q.idx ≃ pq.idx) (eqr : q.idx ⊕ r.idx ≃ qr.idx)
    (e₁ : pq.idx ⊕ r.idx ≃ j₁.idx) (e₂ : p.idx ⊕ qr.idx ≃ j₂.idx)
    (hPQ : General.IsProductTied p q pq epq) (h₁ : General.IsProductTied pq r j₁ e₁)
    (hQR : General.IsProductTied q r qr eqr) (h₂ : General.IsProductTied p qr j₂ e₂)
    (hνpq : pq.ν = μ) (hνqr : qr.ν = μ) (hj₁ : j₁.ν = μ) (hj₂ : j₂.ν = μ) :
    SameGaloisType j₁ j₂
      (e₁.symm.trans ((Equiv.sumCongr epq.symm (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _)))
      (e₂.symm.trans (Equiv.sumCongr (Equiv.refl _) eqr.symm)) := by
  classical
  have hμ0 : ℵ₀ < μ := (tail.mem hμT).2.1
  have hsum2 : ∀ {U V : Type u}, #U ≤ σ → #V ≤ σ → #(U ⊕ V) ≤ σ := fun hU hV => by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_le_of_le hσ hU hV
  have hpqσ : #pq.idx ≤ σ := (Cardinal.mk_congr epq).symm.trans_le (hsum2 hpσ hqσ)
  have hqrσ : #qr.idx ≤ σ := (Cardinal.mk_congr eqr).symm.trans_le (hsum2 hqσ hrσ)
  have hj₁σ : #j₁.idx ≤ σ := (Cardinal.mk_congr e₁).symm.trans_le (hsum2 hpqσ hrσ)
  obtain ⟨x, ex, hSx, y, ey, hTy, hJpq⟩ := hPQ
  obtain ⟨X1, eX1, hSX1, Y1, eY1, hTY1, hJ1⟩ := h₁
  obtain ⟨x3, ex3, hSx3, y3, ey3, hTy3, hJqr⟩ := hQR
  obtain ⟨x2, ex2, hSx2, y2, ey2, hTy2, hJ2⟩ := h₂
  have hJpq' : SameGaloisType _ (x.join y) epq.symm (Equiv.sumCongr ex ey).symm := by
    have h := infra_612s_sameGalois_trans_equiv hJpq (Equiv.sumCongr ex ey).symm
    rw [Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.trans_refl] at h
    exact h
  have hJ1' : SameGaloisType _ (X1.join Y1) e₁.symm (Equiv.sumCongr eX1 eY1).symm := by
    have h := infra_612s_sameGalois_trans_equiv hJ1 (Equiv.sumCongr eX1 eY1).symm
    rw [Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.trans_refl] at h
    exact h
  have hJqr' : SameGaloisType _ (x3.join y3) eqr.symm (Equiv.sumCongr ex3 ey3).symm := by
    have h := infra_612s_sameGalois_trans_equiv hJqr (Equiv.sumCongr ex3 ey3).symm
    rw [Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.trans_refl] at h
    exact h
  have hJ2' : SameGaloisType _ (x2.join y2) e₂.symm (Equiv.sumCongr ex2 ey2).symm := by
    have h := infra_612s_sameGalois_trans_equiv hJ2 (Equiv.sumCongr ex2 ey2).symm
    rw [Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.trans_refl] at h
    exact h
  have hI : #(p.idx ⊕ (q.idx ⊕ r.idx)) < μ :=
    ((Cardinal.mk_congr (e₁.symm.trans ((Equiv.sumCongr epq.symm (Equiv.refl _)).trans
      (Equiv.sumAssoc _ _ _)))).symm.trans_le hj₁σ).trans_lt hσlt
  by_contra hneq
  obtain ⟨β, Y, hβ, hnot⟩ :=
    infra_72_differing_test hW tail hμT j₁ j₂
      (e₁.symm.trans ((Equiv.sumCongr epq.symm (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _)))
      (e₂.symm.trans (Equiv.sumCongr (Equiv.refl _) eqr.symm)) hj₁ hj₂ hI
      hneq
  apply hnot
  have hβμ : #β < μ := by
    exact hβ.trans_lt ((tail.mem hμT).2.2 _ (le_max_right _ _) (max_lt hI hμ0))
  -- the uniform query bound `s = σ + |β|`
  set s : Cardinal.{u} := σ + #β with hsdef
  have hsμ : s < μ := add_lt_of_lt (hμ0.le) hσlt hβμ
  have hβs : #β ≤ s := le_add_self
  have hsum : ∀ {U V : Type u}, #U ≤ σ → #V ≤ s → #(U ⊕ V) ≤ s := fun hU hV => by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    calc #_ + #_ ≤ σ + (σ + #β) := add_le_add hU hV
      _ = σ + #β := by rw [← add_assoc, Cardinal.add_eq_self hσ]
  have hlt : ∀ {U : Type u}, #U ≤ s → #U < μ := fun h => h.trans_lt hsμ
  have hpμ : #p.idx < μ := hpσ.trans_lt hσlt
  have hqμ : #q.idx < μ := hqσ.trans_lt hσlt
  have hpqμ : #pq.idx < μ := hpqσ.trans_lt hσlt
  set E : Cardinal.{u} := s + aleph0 with hEdef
  have hEinf : aleph0 ≤ E := le_add_self
  have hE : ∀ {U : Type u}, #U ≤ s → #U + aleph0 ≤ E := fun h => add_le_add h le_rfl
  -- sequences: `a` short; `K` for `p ⊗ q`; `b, c, L` longer than `a`
  obtain ⟨a, haτ, haτμ, halong, haμ⟩ :=
    infra_612s_exists_seq_small tail hμT Hseq p hνp (hpσ.trans_lt hσlt) hsμ
  obtain ⟨Kq, hKτ, -, hKlong⟩ :=
    infra_612s_exists_seq_ge Hseq pq hνpq (hpqσ.trans_lt hσlt) hsμ
  have hmax : max s #a.κIndex < μ := max_lt hsμ haμ
  obtain ⟨b, hbτ, -, hblong⟩ := infra_612s_exists_seq_ge Hseq q hνq (hqσ.trans_lt hσlt) hmax
  obtain ⟨c, hcτ, -, hclong⟩ := infra_612s_exists_seq_ge Hseq r hνr (hrσ.trans_lt hσlt) hmax
  obtain ⟨L, hLτ, -, hLlong⟩ :=
    infra_612s_exists_seq_ge Hseq qr hνqr (hqrσ.trans_lt hσlt) hmax
  have hsb : s ≤ b.τ := (le_max_left _ _).trans hbτ
  have hsc : s ≤ c.τ := (le_max_left _ _).trans hcτ
  have hsL : s ≤ L.τ := (le_max_left _ _).trans hLτ
  have hEa : E < #a.κIndex := (add_le_add haτ le_rfl).trans_lt halong
  have hEK : E < #Kq.κIndex := (add_le_add hKτ le_rfl).trans_lt hKlong
  have hlong : ∀ {τ' : Cardinal.{u}} {κ' : Type u}, max s #a.κIndex ≤ τ' →
      τ' + aleph0 < #κ' → #a.κIndex < #κ' := fun h1 h2 =>
    ((le_max_right _ _).trans (h1.trans le_self_add)).trans_lt h2
  have hab : #a.κIndex < #b.κIndex := hlong hbτ hblong
  have hac : #a.κIndex < #c.κIndex := hlong hcτ hclong
  have haL : #a.κIndex < #L.κIndex := hlong hLτ hLlong
  have hEa' : E ≤ #a.κIndex := hEa.le
  -- the test lists `Z'_k = c_k ⌢ Y` and `Z''_i = a_i ⌢ Y`
  let Z' : c.κIndex → r.idx ⊕ β → Occurrence K S (W.asSystem hμ A) :=
    fun k => Sum.elim (c.family k) Y
  let Z'' : a.κIndex → p.idx ⊕ β → Occurrence K S (W.asSystem hμ A) :=
    fun i => Sum.elim (a.family i) Y
  have hrβ : #(r.idx ⊕ β) ≤ s := hsum hrσ hβs
  have hpβ : #(p.idx ⊕ β) ≤ s := hsum hpσ hβs
  -- `(p ⊗ q) ⊗ r`: columns `k` of `c`
  obtain ⟨C1, hC1, hE1⟩ := infra_612s_product_entry hW pq r X1 eX1 hSX1 Y1 eY1 hTY1 Kq c Y hpqμ
    (hlt (hsum hpqσ hβs)) (hlt hrβ) ((hsum hpqσ hβs).trans hsc) hclong
  -- `q ⊗ r` inside `p ⊗ (q ⊗ r)`: for each row `i`, columns `k` of `c`
  have h4 : ∀ i, ∃ C : Set c.κIndex, #C ≤ #(q.idx ⊕ (p.idx ⊕ β)) + ℵ₀ ∧ ∀ k, k ∉ C → ∀ j,
      W.DiagramEq (X := q.host) (Y := A)
        (typeJoint (p := q) (Sum.elim (c.family k) (Z'' i)))
        (seqJoint (b.family j) (Sum.elim (c.family k) (Z'' i))) →
      W.DiagramEq (X := y3.host) (Y := A)
        (alignJoint (Equiv.sumCongr ex3 ey3).symm (typeJoint (p := x3.join y3) (Z'' i)))
        (fun t => seqJoint (b.family j) (Sum.elim (c.family k) (Z'' i))
          (Equiv.sumAssoc _ _ _ t)) := fun i =>
    infra_612s_product_entry hW q r x3 ex3 hSx3 y3 ey3 hTy3 b c (Z'' i) hqμ
      (hlt (hsum hqσ hpβ)) (hlt (hsum hrσ hpβ)) ((hsum hqσ hpβ).trans hsc) hclong
  choose C4 hC4 hE4 using h4
  obtain ⟨k, hk1, hk4⟩ := infra_612s_exists_outside_union C1 C4 hEinf hEa'
    (hC1.trans (hE (hsum hpqσ hβs))) (fun i => (hC4 i).trans (hE (hsum hqσ hpβ))) hac
  -- `p ⊗ q` on the list `Z'_k`: columns `j` of `b`
  obtain ⟨C2, hC2, hE2⟩ := infra_612s_product_entry hW p q x ex hSx y ey hTy a b (Z' k) hpμ
    (hlt (hsum hpσ hrβ)) (hlt (hsum hqσ hrβ)) ((hsum hpσ hrβ).trans hsb) hblong
  obtain ⟨j, hj2, hjb⟩ := infra_612s_exists_outside_union C2
    (fun i => {j | ¬ W.DiagramEq (X := q.host) (Y := A)
      (typeJoint (p := q) (Sum.elim (c.family k) (Z'' i)))
      (seqJoint (b.family j) (Sum.elim (c.family k) (Z'' i)))}) hEinf hEa'
    (hC2.trans (hE (hsum hpσ hrβ)))
    (fun i => (b.few_exceptions _ ((hsum hrσ hpβ).trans hsb)).trans (hE (hsum hrσ hpβ))) hab
  -- `p ⊗ (q ⊗ r)`: columns `n` of `L`
  obtain ⟨C3, hC3, hE3⟩ := infra_612s_product_entry hW p qr x2 ex2 hSx2 y2 ey2 hTy2 a L Y hpμ
    (hlt hpβ) (hlt (hsum hqrσ hβs)) (hpβ.trans hsL) hLlong
  obtain ⟨n, hn3, hnX⟩ := infra_612s_exists_outside_union C3
    (fun i => {n | ¬ W.DiagramEq (X := qr.host) (Y := A)
      (typeJoint (p := qr) (Z'' i)) (seqJoint (L.family n) (Z'' i))}) hEinf hEa'
    (hC3.trans (hE hpβ)) (fun i => (L.few_exceptions _ (hpβ.trans hsL)).trans (hE hpβ)) haL
  -- the row `i`
  obtain ⟨i, hiA, hiB⟩ := infra_78_exists_outside_two
    {i | ¬ W.DiagramEq (X := p.host) (Y := A)
      (typeJoint (p := p) (Sum.elim (b.family j) (Z' k)))
      (seqJoint (a.family i) (Sum.elim (b.family j) (Z' k)))}
    {i | ¬ W.DiagramEq (X := p.host) (Y := A)
      (typeJoint (p := p) (Sum.elim (L.family n) Y))
      (seqJoint (a.family i) (Sum.elim (L.family n) Y))} hEinf
    ((a.few_exceptions _ ((hsum hqσ hrβ).trans haτ)).trans (hE (hsum hqσ hrβ)))
    ((a.few_exceptions _ ((hsum hqrσ hβs).trans haτ)).trans (hE (hsum hqrσ hβs))) hEa
  -- the row `m` of `K`
  obtain ⟨m, hm, -⟩ := infra_78_exists_outside_two
    {m | ¬ W.DiagramEq (X := pq.host) (Y := A)
      (typeJoint (p := pq) (Z' k)) (seqJoint (Kq.family m) (Z' k))}
    {m | ¬ W.DiagramEq (X := pq.host) (Y := A)
      (typeJoint (p := pq) (Z' k)) (seqJoint (Kq.family m) (Z' k))} hEinf
    ((Kq.few_exceptions _ (hrβ.trans hKτ)).trans (hE hrβ))
    ((Kq.few_exceptions _ (hrβ.trans hKτ)).trans (hE hrβ)) hEK
  have Gm : W.DiagramEq (X := pq.host) (Y := A)
      (typeJoint (p := pq) (Z' k)) (seqJoint (Kq.family m) (Z' k)) := not_not.1 hm
  have E1 := hE1 k hk1 m Gm
  have E2 := hE2 j hj2 i (not_not.1 hiA)
  have E3 := hE3 n hn3 i (not_not.1 hiB)
  have Xn : W.DiagramEq (X := qr.host) (Y := A)
      (typeJoint (p := qr) (Z'' i)) (seqJoint (L.family n) (Z'' i)) := not_not.1 (hnX i)
  have E4 := hE4 i k (hk4 i) j (not_not.1 (hjb i))
  -- the common entry
  let M : p.idx ⊕ (q.idx ⊕ (r.idx ⊕ β)) → Occurrence K S (W.asSystem hμ A) :=
    seqJoint (a.family i) (Sum.elim (b.family j) (Sum.elim (c.family k) Y))
  let Φ : (p.idx ⊕ (q.idx ⊕ r.idx)) ⊕ β → p.idx ⊕ (q.idx ⊕ (r.idx ⊕ β)) := fun t =>
    match t with
    | Sum.inl (Sum.inl u) => Sum.inl u
    | Sum.inl (Sum.inr (Sum.inl u)) => Sum.inr (Sum.inl u)
    | Sum.inl (Sum.inr (Sum.inr u)) => Sum.inr (Sum.inr (Sum.inl u))
    | Sum.inr d => Sum.inr (Sum.inr (Sum.inr d))
  -- side 1: `(p ⊗ q) ⊗ r`
  let ψ : (p.idx ⊕ (q.idx ⊕ r.idx)) ⊕ β → (pq.idx ⊕ r.idx) ⊕ β := fun t =>
    match t with
    | Sum.inl (Sum.inl u) => Sum.inl (Sum.inl (epq (Sum.inl u)))
    | Sum.inl (Sum.inr (Sum.inl u)) => Sum.inl (Sum.inl (epq (Sum.inr u)))
    | Sum.inl (Sum.inr (Sum.inr u)) => Sum.inl (Sum.inr u)
    | Sum.inr d => Sum.inr d
  let φ : (p.idx ⊕ (q.idx ⊕ r.idx)) ⊕ β → (p.idx ⊕ q.idx) ⊕ (r.idx ⊕ β) := fun t =>
    match t with
    | Sum.inl (Sum.inl u) => Sum.inl (Sum.inl u)
    | Sum.inl (Sum.inr (Sum.inl u)) => Sum.inl (Sum.inr u)
    | Sum.inl (Sum.inr (Sum.inr u)) => Sum.inr (Sum.inl u)
    | Sum.inr d => Sum.inr (Sum.inr d)
  have DJ1 := infra_612s_dEq_of_sameGalois hJ1' Y ((hsum2 hpqσ hrσ).trans_lt hσlt) hβμ
  have Gm' := infra_612s_dEq_comp (W.diagram_symm _ _ _ _ Gm)
    (Equiv.sumAssoc pq.idx r.idx β) (Equiv.sumAssoc pq.idx r.idx β).injective
    (xs' := fun t => seqJoint (Kq.family m) (Z' k) (Equiv.sumAssoc _ _ _ t))
    (ys' := fun t => typeJoint (p := pq) (Z' k) (Equiv.sumAssoc _ _ _ t))
    (fun _ => rfl) (fun _ => rfl)
  have A1 := W.diagram_trans _ _ _ _ _ _ DJ1 (W.diagram_trans _ _ _ _ _ _ E1 Gm')
  have A1' := infra_612s_dEq_comp A1 ψ
    (by intro a b h; rcases a with ((a | a | a) | a) <;> rcases b with ((b | b | b) | b) <;> simp_all [ψ])
    (xs' := alignJoint (e₁.symm.trans ((Equiv.sumCongr epq.symm (Equiv.refl _)).trans
      (Equiv.sumAssoc _ _ _))) (typeJoint (p := j₁) Y))
    (ys' := fun t => typeJoint (p := pq) (Z' k) (Equiv.sumAssoc _ _ _ (ψ t)))
    (by rintro ((u | u | u) | d) <;> rfl) (fun _ => rfl)
  have DJpq := infra_612s_dEq_of_sameGalois hJpq' (Z' k) ((hsum2 hpσ hqσ).trans_lt hσlt)
    (hlt hrβ)
  have D' := infra_612s_dEq_comp DJpq φ
    (by intro a b h; rcases a with ((a | a | a) | a) <;> rcases b with ((b | b | b) | b) <;> simp_all [φ])
    (xs' := fun t => typeJoint (p := pq) (Z' k) (Equiv.sumAssoc _ _ _ (ψ t)))
    (ys' := fun t => alignJoint (Equiv.sumCongr ex ey).symm
      (typeJoint (p := x.join y) (Z' k)) (φ t))
    (by rintro ((u | u | u) | d) <;> rfl) (fun _ => rfl)
  have E2' := infra_612s_dEq_comp E2 φ
    (by intro a b h; rcases a with ((a | a | a) | a) <;> rcases b with ((b | b | b) | b) <;> simp_all [φ])
    (xs' := fun t => alignJoint (Equiv.sumCongr ex ey).symm
      (typeJoint (p := x.join y) (Z' k)) (φ t))
    (ys' := fun t => M (Φ t))
    (fun _ => rfl) (by rintro ((u | u | u) | d) <;> rfl)
  have S1 := W.diagram_trans _ _ _ _ _ _ A1'
    (W.diagram_trans _ _ _ _ _ _ D' E2')
  -- side 2: `p ⊗ (q ⊗ r)`
  let χ : (p.idx ⊕ (q.idx ⊕ r.idx)) ⊕ β → (p.idx ⊕ qr.idx) ⊕ β := fun t =>
    match t with
    | Sum.inl (Sum.inl u) => Sum.inl (Sum.inl u)
    | Sum.inl (Sum.inr u) => Sum.inl (Sum.inr (eqr u))
    | Sum.inr d => Sum.inr d
  let ω : (p.idx ⊕ (q.idx ⊕ r.idx)) ⊕ β → qr.idx ⊕ (p.idx ⊕ β) := fun t =>
    match t with
    | Sum.inl (Sum.inl u) => Sum.inr (Sum.inl u)
    | Sum.inl (Sum.inr u) => Sum.inl (eqr u)
    | Sum.inr d => Sum.inr (Sum.inr d)
  let ω' : (p.idx ⊕ (q.idx ⊕ r.idx)) ⊕ β → (q.idx ⊕ r.idx) ⊕ (p.idx ⊕ β) := fun t =>
    match t with
    | Sum.inl (Sum.inl u) => Sum.inr (Sum.inl u)
    | Sum.inl (Sum.inr u) => Sum.inl u
    | Sum.inr d => Sum.inr (Sum.inr d)
  have DJ2 := infra_612s_dEq_of_sameGalois hJ2' Y ((hsum2 hpσ hqrσ).trans_lt hσlt) hβμ
  have T1 := infra_612s_dEq_comp (W.diagram_trans _ _ _ _ _ _ DJ2 E3) χ
    (by intro a b h; rcases a with ((a | a | a) | a) <;> rcases b with ((b | b | b) | b) <;> simp_all [χ])
    (xs' := alignJoint (e₂.symm.trans (Equiv.sumCongr (Equiv.refl _) eqr.symm))
      (typeJoint (p := j₂) Y))
    (ys' := fun t => seqJoint (a.family i) (Sum.elim (L.family n) Y)
      (Equiv.sumAssoc _ _ _ (χ t)))
    (by rintro ((u | u) | d) <;> rfl) (fun _ => rfl)
  have T3 := infra_612s_dEq_comp (W.diagram_symm _ _ _ _ Xn) ω
    (by intro a b h; rcases a with ((a | a | a) | a) <;> rcases b with ((b | b | b) | b) <;> simp_all [ω])
    (xs' := fun t => seqJoint (a.family i) (Sum.elim (L.family n) Y)
      (Equiv.sumAssoc _ _ _ (χ t)))
    (ys' := fun t => typeJoint (p := qr) (Z'' i) (ω t))
    (by rintro ((u | u) | d) <;> rfl) (fun _ => rfl)
  have DJqr := infra_612s_dEq_of_sameGalois hJqr' (Z'' i) ((hsum2 hqσ hrσ).trans_lt hσlt)
    (hlt hpβ)
  have T4 := infra_612s_dEq_comp (W.diagram_trans _ _ _ _ _ _ DJqr E4) ω'
    (by intro a b h; rcases a with ((a | a | a) | a) <;> rcases b with ((b | b | b) | b) <;> simp_all [ω'])
    (xs' := fun t => typeJoint (p := qr) (Z'' i) (ω t))
    (ys' := fun t => M (Φ t))
    (by rintro ((u | u) | d) <;> rfl) (by rintro ((u | u | u) | d) <;> rfl)
  have S2 := W.diagram_trans _ _ _ _ _ _ T1 (W.diagram_trans _ _ _ _ _ _ T3 T4)
  exact W.diagram_trans _ _ _ _ _ _ S1 (W.diagram_symm _ _ _ _ S2)

/-- **Proposition 6.12 (any scheme): associativity, for the actual `μ`-types (intermediate products `μ`-types).** -/
theorem infra_612s_assoc {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (A : W.Object μ hμ)
        (p q : TupleOver K S W hμ A), p.ν = μ → q.ν = μ → #p.idx < μ → #q.idx < μ →
        (∀ (r : TupleOver K S W hμ A), r.ν = μ → #r.idx < μ →
          ∀ (pq qr j₁ j₂ : TupleOver K S W hμ A) (epq : p.idx ⊕ q.idx ≃ pq.idx) (eqr : q.idx ⊕ r.idx ≃ qr.idx)
            (e₁ : pq.idx ⊕ r.idx ≃ j₁.idx) (e₂ : p.idx ⊕ qr.idx ≃ j₂.idx),
            General.IsProductTied p q pq epq → General.IsProductTied pq r j₁ e₁ →
            General.IsProductTied q r qr eqr → General.IsProductTied p qr j₂ e₂ →
            pq.ν = μ → qr.ν = μ →
            ∀ (j'₁ j'₂ : TupleOver K S W hμ A) (r₁ : j'₁.idx ≃ j₁.idx) (r₂ : j'₂.idx ≃ j₂.idx),
            SameGaloisType j₁ j'₁ (Equiv.refl j₁.idx) r₁ →
            SameGaloisType j₂ j'₂ (Equiv.refl j₂.idx) r₂ → j'₁.ν = μ → j'₂.ν = μ →
            SameGaloisType j'₁ j'₂
              ((r₁.trans e₁.symm).trans ((Equiv.sumCongr epq.symm (Equiv.refl _)).trans
                (Equiv.sumAssoc _ _ _)))
              ((r₂.trans e₂.symm).trans (Equiv.sumCongr (Equiv.refl _) eqr.symm))) := by
  obtain ⟨tail⟩ := infra_72_testing_tail W hW T5 hT5
  obtain ⟨T1, h1, Hseq⟩ := infra_69s_exists_seq W hW T5 hT5
  obtain ⟨T2, h2, Hex⟩ := infra_610s_exist W hW T5 hT5
  obtain ⟨T3, h3, Hind⟩ := infra_612s_indep W hW T5 hT5
  refine ⟨((tail.T ∩ T1) ∩ T2) ∩ T3, ((tail.subclass.inter h1).inter h2).inter h3, ?_⟩
  rintro μ ⟨⟨⟨hμT, hμ1⟩, hμ2⟩, hμ3⟩ hμ A p q hp hq hpμ hqμ r hr hrμ pq qr j₁ j₂ epq eqr e₁ e₂
    hPQ h₁ hQR h₂ hνpq hνqr j'₁ j'₂ r₁ r₂ hR₁ hR₂ hj₁ hj₂
  have hμ0 : ℵ₀ < μ := (tail.mem hμT).2.1
  have hsum : ∀ {U V : Type u}, #U < μ → #V < μ → #(U ⊕ V) < μ := fun hU hV => by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hμ0.le hU hV
  have hpqμ : #pq.idx < μ := (Cardinal.mk_congr epq).symm.trans_lt (hsum hpμ hqμ)
  have hqrμ : #qr.idx < μ := (Cardinal.mk_congr eqr).symm.trans_lt (hsum hqμ hrμ)
  have hwit : ∀ (x y : TupleOver K S W hμ A), x.ν = μ → y.ν = μ → #y.idx < μ →
      ∃ (z : TupleOver K S W x.hν x.host) (ez : y.idx ≃ z.idx),
        z.ν = μ ∧ General.IsTiedFreeMixed x.incl y z ez := by
    intro x y hx hy hyμ
    have hxT : x.ν ∈ T2 := by rw [hx]; exact hμ2
    obtain ⟨z, ez, hzν, -, hTz⟩ := Hex μ x.ν hμ2 hxT hμ x.hν hx.ge x.incl x.incl_arrow y hy hyμ
    exact ⟨z, ez, hzν.trans hx, hTz⟩
  have h₁' := infra_612s_isProductTied_copy pq r (hwit pq r hνpq hr hrμ)
    (Hind μ hμ3 hμ A pq r hνpq hr hpqμ hrμ) j₁ e₁ h₁ j'₁ r₁ hR₁ hj₁
  have h₂' := infra_612s_isProductTied_copy p qr (hwit p qr hp hνqr hqrμ)
    (Hind μ hμ3 hμ A p qr hp hνqr hpμ hqrμ) j₂ e₂ h₂ j'₂ r₂ hR₂ hj₂
  let σ : Cardinal.{u} := max (max #p.idx (max #q.idx #r.idx)) ℵ₀
  have hσ : ℵ₀ ≤ σ := le_max_right _ _
  have hσlt : σ < μ := max_lt (max_lt hpμ (max_lt hqμ hrμ)) hμ0
  have hpσ : #p.idx ≤ σ := (le_max_left _ _).trans (le_max_left _ _)
  have hqσ : #q.idx ≤ σ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hrσ : #r.idx ≤ σ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  exact infra_612s_assoc_level_joints hW tail hμT
    (fun q hq hqμ lam hlam => Hseq μ hμ1 hμ q hq hqμ lam hlam) σ hσ hσlt p q r hp hq hr
    hpσ hqσ hrσ pq qr j'₁ j'₂ epq eqr _ _ hPQ h₁' hQR h₂' hνpq hνqr hj₁ hj₂

end
end AEC
end

/-! ### From infra_612s_exist -/
section
/-!
- result: Proposition 6.12 (products of bounded types), arbitrary working scheme
- step: existence of `p ⊗ q`
- excerpt: aec.tex 2733 "For bounded types p(x), q(y) over A, realize p in an extension B ≥ A and then realize q^B in a further extension."
- proof: realize p by itself and q^B by its tied free lift along `p.incl` (`infra_610s_exist`, Theorem 6.10); the joint is `p.join y`.
- note: any-scheme port of the single-model `infra_612_tied_exists` (`AEC/Section6/ProductTied.lean`, clause of `proposition_6_12`); arities `< μ` (bounded at the smallest level, 2733), as in `general_theorem_6_10_scheme`. Piece of `general_proposition_6_12_scheme`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Proposition 6.12 (any scheme): existence of `p ⊗ q`.** -/
theorem infra_612s_exist {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (A : W.Object μ hμ)
        (p q : TupleOver K S W hμ A), p.ν = μ → q.ν = μ → #p.idx < μ → #q.idx < μ →
        (∃ (joint : TupleOver K S W hμ A) (e : p.idx ⊕ q.idx ≃ joint.idx), General.IsProductTied p q joint e) := by
  obtain ⟨U, hU, Hex⟩ := infra_610s_exist W hW T5 hT5
  refine ⟨U, hU, ?_⟩
  intro μ hμT hμ A p q hp hq hpμ hqμ
  have hpT : p.ν ∈ U := by rw [hp]; exact hμT
  obtain ⟨y, ey, -, -, hT⟩ :=
    Hex μ p.ν hμT hpT hμ p.hν hp.ge p.incl p.incl_arrow q hq hqμ
  refine ⟨p.join y, Equiv.sumCongr (Equiv.refl p.idx) ey, p, Equiv.refl _,
    SameGaloisType.refl p, y, ey, hT, ?_⟩
  have h : (Equiv.sumCongr (Equiv.refl p.idx) ey).symm.trans
      (Equiv.sumCongr (Equiv.refl p.idx) ey) = Equiv.refl (p.idx ⊕ y.idx) :=
    Equiv.symm_trans_self _
  exact h ▸ SameGaloisType.refl (p.join y)

end
end AEC
end

/-! ### From infra_612s_perm -/
section
/-!
- result: Proposition 6.12 (products of bounded types), arbitrary working scheme
- step: permutation invariance of finite products, for the actual `μ`-types
- excerpt: aec.tex 2733 "Finite products associate, are permutation invariant, and commute with coordinate projections."
- proof: the English array argument in `n` dimensions: increasing Lemma 6.9 sequences for the factors; generic entries of a finite product (`infra_612s_finite_generic`, built one factor at a time with `infra_612s_product_entry`); a tuple of indices avoiding all bad sets for both orders (`infra_612s_comb`); Theorem 6.6 (`infra_72_differing_test`) closes. Copies at the level of `A` of finite products are finite products (`infra_612s_finiteLevel_copy`).
- note: any-scheme port of the single-model `infra_612_tied_finite_perm_level (via copies)` (`AEC/Section6/ProductTied.lean`, clause of `proposition_6_12`); arities `< μ` (bounded at the smallest level, 2733), as in `general_theorem_6_10_scheme`. Piece of `general_proposition_6_12_scheme`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_612s_card_sigma_fin {n : ℕ} (α : Fin n → Type u) {σ : Cardinal.{u}}
    (hσ : ℵ₀ ≤ σ) (h : ∀ i, #(α i) ≤ σ) : #(Σ i, α i) ≤ σ := by
  rw [Cardinal.mk_sigma]
  refine (Cardinal.sum_le_sum _ (fun _ => σ) h).trans ?_
  rw [Cardinal.sum_const]
  simp only [Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_uzero]
  exact (mul_le_mul' (Cardinal.natCast_lt_aleph0 (n := n)).le le_rfl).trans (Cardinal.aleph0_mul_eq hσ).le

theorem infra_612s_card_pi_fin {n : ℕ} (α : Fin n → Type u) {σ : Cardinal.{u}}
    (hσ : ℵ₀ ≤ σ) (h : ∀ i, #(α i) ≤ σ) : #((i : Fin n) → α i) ≤ σ := by
  rw [Cardinal.mk_pi]
  refine (Cardinal.prod_le_prod _ (fun _ => σ) h).trans ?_
  rw [Cardinal.prod_const]
  simp only [Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_uzero, Cardinal.power_natCast]
  exact Cardinal.power_nat_le hσ

/-- **Generic tuples.** For index types of strictly increasing infinite sizes above `c`, and
bad sets `G i k ⊆ κ i` of size `≤ c` not depending on the `i`-th coordinate of `k`, some tuple
avoids all its bad sets (choose coordinates from the longest down). -/
theorem infra_612s_comb : ∀ (n : ℕ) (κ : Fin n → Type u) {c : Cardinal.{u}}, ℵ₀ ≤ c →
    (∀ i, c < #(κ i)) → (∀ i j : Fin n, i < j → #(κ i) < #(κ j)) →
    ∀ (G : (i : Fin n) → ((j : Fin n) → κ j) → Set (κ i)),
    (∀ i k, #(G i k) ≤ c) →
    (∀ i k k', (∀ j, j ≠ i → k j = k' j) → G i k = G i k') →
    ∃ k : (j : Fin n) → κ j, ∀ i, k i ∉ G i k
  | 0, κ, c, _, _, _, G, _, _ => ⟨fun i => i.elim0, fun i => i.elim0⟩
  | n + 1, κ, c, hc, hlen, hmono, G, hG, hind => by
    classical
    have hne : Nonempty (κ (Fin.last n)) := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      have h2 := hlen (Fin.last n)
      rw [Cardinal.mk_eq_zero] at h2
      exact absurd h2 (not_lt.2 bot_le)
    obtain ⟨w0⟩ := hne
    let κ' : Fin n → Type u := fun j => κ j.castSucc
    -- a bound `M` for the shorter coordinates
    obtain ⟨M, hcM, hM, hMlt⟩ : ∃ M : Cardinal.{u}, c ≤ M ∧ (∀ j, #(κ' j) ≤ M) ∧
        M < #(κ (Fin.last n)) := by
      rcases n with _ | m
      · exact ⟨c, le_rfl, fun j => j.elim0, hlen _⟩
      · refine ⟨#(κ (Fin.last m).castSucc), (hlen _).le, fun j => ?_, hmono _ _ ?_⟩
        · rcases (Fin.le_last j).lt_or_eq with hj | hj
          · exact (hmono _ _ (Fin.castSucc_lt_castSucc_iff.2 hj)).le
          · rw [hj]
        · exact Fin.castSucc_lt_last _
    have hMinf : ℵ₀ ≤ M := hc.trans hcM
    let U : Set (κ (Fin.last n)) :=
      ⋃ k' : ((j : Fin n) → κ' j), G (Fin.last n) (Fin.snoc (α := κ) k' w0)
    have hU : #U ≤ M := by
      refine (Cardinal.mk_iUnion_le _).trans ?_
      calc #((j : Fin n) → κ' j) * ⨆ k', #(G (Fin.last n) (Fin.snoc (α := κ) k' w0))
          ≤ M * M := mul_le_mul' (infra_612s_card_pi_fin κ' hMinf hM)
            (ciSup_le' fun k' => (hG _ _).trans hcM)
        _ = M := Cardinal.mul_eq_self hMinf
    obtain ⟨v, hv⟩ : ∃ v, v ∉ U := by
      by_contra hall
      push Not at hall
      have : #(κ (Fin.last n)) ≤ M :=
        (Cardinal.mk_le_mk_of_subset (s := Set.univ) (fun v _ => hall v)).trans' 
          Cardinal.mk_univ.ge |>.trans hU
      exact absurd hMlt (not_lt.2 this)
    let G' : (j : Fin n) → ((j' : Fin n) → κ' j') → Set (κ' j) :=
      fun j k' => G j.castSucc (Fin.snoc (α := κ) k' v)
    obtain ⟨k', hk'⟩ := infra_612s_comb n κ' hc (fun j => hlen _)
      (fun i j hij => hmono _ _ (Fin.castSucc_lt_castSucc_iff.2 hij)) G'
      (fun j k' => hG _ _)
      (fun j k₁ k₂ h => hind _ _ _ (by
        intro i hi
        induction i using Fin.lastCases with
        | last => simp
        | cast i =>
          simp only [Fin.snoc_castSucc]
          exact h i (fun hh => hi (by rw [hh]))))
    refine ⟨Fin.snoc (α := κ) k' v, fun i => ?_⟩
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      intro hmem
      apply hv
      refine Set.mem_iUnion.2 ⟨k', ?_⟩
      rwa [hind (Fin.last n) (Fin.snoc (α := κ) k' w0) (Fin.snoc (α := κ) k' v) (by
        intro j hj
        induction j using Fin.lastCases with
        | last => exact absurd rfl hj
        | cast j => simp)]
    | cast j =>
      rw [Fin.snoc_castSucc]
      exact hk' j



/-- Split the last factor off a `Fin (n+1)`-indexed sigma (with a parameter summand). -/
def infra_612s_finSplit {n : ℕ} {α : Fin (n + 1) → Type u} {β : Type u} :
    (Σ i, α i) ⊕ β → (Σ j : Fin n, α j.castSucc) ⊕ (α (Fin.last n) ⊕ β)
  | Sum.inl ⟨i, l⟩ =>
    Fin.lastCases (motive := fun i => α i → (Σ j : Fin n, α j.castSucc) ⊕ (α (Fin.last n) ⊕ β))
      (fun l => Sum.inr (Sum.inl l)) (fun j l => Sum.inl ⟨j, l⟩) i l
  | Sum.inr d => Sum.inr (Sum.inr d)

theorem infra_612s_finSplit_castSucc {n : ℕ} {α : Fin (n + 1) → Type u} {β : Type u}
    (j : Fin n) (l : α j.castSucc) :
    infra_612s_finSplit (β := β) (Sum.inl ⟨j.castSucc, l⟩) = Sum.inl ⟨j, l⟩ := by
  simp [infra_612s_finSplit]

theorem infra_612s_finSplit_last {n : ℕ} {α : Fin (n + 1) → Type u} {β : Type u}
    (l : α (Fin.last n)) :
    infra_612s_finSplit (β := β) (Sum.inl ⟨Fin.last n, l⟩) = Sum.inr (Sum.inl l) := by
  simp [infra_612s_finSplit]

theorem infra_612s_finSplit_injective {n : ℕ} {α : Fin (n + 1) → Type u} {β : Type u} :
    Function.Injective (infra_612s_finSplit (α := α) (β := β)) := by
  rintro (⟨i, l⟩ | d) (⟨i', l'⟩ | d') h
  · induction i using Fin.lastCases with
    | last =>
      induction i' using Fin.lastCases with
      | last =>
        simp only [infra_612s_finSplit_last, Sum.inr.injEq, Sum.inl.injEq] at h
        rw [h]
      | cast j' =>
        simp [infra_612s_finSplit_last, infra_612s_finSplit_castSucc] at h
    | cast j =>
      induction i' using Fin.lastCases with
      | last =>
        simp [infra_612s_finSplit_last, infra_612s_finSplit_castSucc] at h
      | cast j' =>
        simp only [infra_612s_finSplit_castSucc, Sum.inl.injEq, Sigma.mk.inj_iff] at h
        obtain ⟨rfl, h⟩ := h
        rw [eq_of_heq h]
  · induction i using Fin.lastCases with
    | last => simp [infra_612s_finSplit] at h
    | cast j => simp [infra_612s_finSplit] at h
  · induction i' using Fin.lastCases with
    | last => simp [infra_612s_finSplit] at h
    | cast j' => simp [infra_612s_finSplit] at h
  · simp only [infra_612s_finSplit, Sum.inr.injEq] at h
    rw [h]

theorem infra_612s_glue_injective {γ L M β : Type u} (El : γ ≃ L) :
    Function.Injective (fun u : γ ⊕ (M ⊕ β) => Sum.elim (fun jl => Sum.inl (Sum.inl (El jl)))
      (Sum.elim (fun l => Sum.inl (Sum.inr l)) (fun d => Sum.inr d)) u :
        γ ⊕ (M ⊕ β) → (L ⊕ M) ⊕ β) := by
  rintro (a | a | a) (b | b | b) h <;> simp_all

set_option maxHeartbeats 3200000 in
/-- **Generic entries of a finite tied product (levels at `A`).** -/
theorem infra_612s_finite_generic
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {R : Set Cardinal.{u}}
    (tail : Infra72TestingTail W R)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (hμT : μ ∈ tail.T)
    (Hseq : ∀ {A : W.Object μ hμ} (q : TupleOver K S W hμ A),
        q.ν = μ → #q.idx < μ → ∀ lam, lam < μ →
        ∃ seq : ApproximationSequence q,
          lam ≤ seq.τ ∧ seq.τ + ℵ₀ < #(seq.κIndex) ∧ seq.τ < μ ∧ seq.τ = max lam ℵ₀)
    (σ : Cardinal.{u}) (hσ : aleph0 ≤ σ) (hσlt : σ < μ)
    {A : W.Object μ hμ} {t : Cardinal.{u}} (ht : σ + t < μ) :
    ∀ (n : ℕ) (b : Fin n → TupleOver K S W hμ A)
      (joint : TupleOver K S W hμ A) (E : (Σ i, (b i).idx) ≃ joint.idx),
      General.IsFiniteProductTiedLevel n b joint E →
      (∀ i, (b i).ν = μ ∧ #(b i).idx ≤ σ) →
      ∀ (s : (i : Fin n) → ApproximationSequence (b i)),
      (∀ i, σ + t ≤ (s i).τ ∧ (s i).τ + ℵ₀ < #(s i).κIndex) →
      ∀ {β : Type u} (Y : β → Occurrence K S (W.asSystem hμ A)),
      #β ≤ σ + t →
      ∃ F : (i : Fin n) → ((j : Fin n) → (s j).κIndex) → Set (s i).κIndex,
        (∀ i k, #(F i k) ≤ σ + t) ∧
        (∀ i k k', (∀ j, j ≠ i → k j = k' j) → F i k = F i k') ∧
        ∀ k : (j : Fin n) → (s j).κIndex, (∀ i, k i ∉ F i k) →
          W.DiagramEq (X := joint.host) (Y := A)
            (alignJoint E.symm (typeJoint (p := joint) Y))
            (Sum.elim (fun u : Σ i, (b i).idx => (s u.1).family (k u.1) u.2) Y)
  | 0, b, joint, E, h, hb, s, hs, β, Y, hβ => by
    refine ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun k _ => ?_⟩
    have hc : #((Σ i : Fin 0, (b i).idx) ⊕ β) < μ := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      have : #(Σ i : Fin 0, (b i).idx) = 0 := Cardinal.mk_eq_zero _
      rw [this, zero_add]
      exact hβ.trans_lt ht
    have hp := W.diagram_preserved A joint.host joint.incl joint.incl_arrow
      (Sum.elim (fun u : Σ i : Fin 0, (b i).idx => (s u.1).family (k u.1) u.2) Y) hc
      (infra_79s_lt_host joint (alignJoint E.symm (typeJoint (p := joint) Y)) hc)
    refine infra_612s_dEq_comp (W.diagram_symm _ _ _ _ hp) id Function.injective_id ?_ (fun _ => rfl)
    rintro (u | d)
    · exact u.1.elim0
    · rfl
  | n + 1, b, joint, E, h, hb, s, hs, β, Y, hβ => by
    classical
    obtain ⟨left, El, hlν, hL, e, hP, hc1, hc2⟩ := h
    have hcinf : ℵ₀ ≤ σ + t := hσ.trans le_self_add
    have hsum : ∀ {U V : Type u}, #U ≤ σ → #V ≤ σ + t → #(U ⊕ V) ≤ σ + t := fun hU hV => by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      calc #_ + #_ ≤ σ + (σ + t) := add_le_add hU hV
        _ = σ + t := by rw [← add_assoc, Cardinal.add_eq_self hσ]
    have hsum2 : ∀ {U V : Type u}, #U ≤ σ → #V ≤ σ → #(U ⊕ V) ≤ σ := fun hU hV => by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      exact Cardinal.add_le_of_le hσ hU hV
    have hlt : ∀ {U : Type u}, #U ≤ σ + t → #U < μ := fun h => h.trans_lt ht
    have hleftσ : #left.idx ≤ σ := (Cardinal.mk_congr El).symm.trans_le
      (infra_612s_card_sigma_fin _ hσ (fun i => (hb _).2))
    have hlastσ : #(b (Fin.last n)).idx ≤ σ := (hb _).2
    have IH := infra_612s_finite_generic hW tail hμT Hseq σ hσ hσlt ht n (fun i => b i.castSucc) left El
      hL (fun i => hb _) (fun i => s i.castSucc) (fun i => hs _) (β := (b (Fin.last n)).idx ⊕ β)
    obtain ⟨Kq, hKτ, -, hKlong⟩ :=
      infra_612s_exists_seq_ge Hseq left hlν (hleftσ.trans_lt hσlt) ht
    obtain ⟨x, ex, hS, y, ey, hT, hJ⟩ := hP
    have hJ' : SameGaloisType _ (x.join y) e.symm (Equiv.sumCongr ex ey).symm := by
      have h := infra_612s_sameGalois_trans_equiv hJ (Equiv.sumCongr ex ey).symm
      rw [Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.trans_refl] at h
      exact h
    obtain ⟨C, hC, hEnt⟩ := infra_612s_product_entry hW left (b (Fin.last n)) x ex hS y ey hT Kq
      (s (Fin.last n)) Y (hleftσ.trans_lt hσlt) (hlt (hsum hleftσ hβ))
      (hlt (hsum hlastσ hβ)) ((hsum hleftσ hβ).trans (hs _).1) (hs _).2
    choose F' hF'c hF'i hF' using fun v : (s (Fin.last n)).κIndex =>
      IH (Sum.elim ((s (Fin.last n)).family v) Y) (hsum hlastσ hβ)
    refine ⟨fun i k => Fin.lastCases (motive := fun i => Set (s i).κIndex) C
      (fun j => F' (k (Fin.last n)) j (fun j' => k j'.castSucc)) i, ?_, ?_, ?_⟩
    · intro i k
      induction i using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last]
        refine hC.trans ?_
        calc #(left.idx ⊕ β) + ℵ₀ ≤ (σ + t) + (σ + t) := add_le_add (hsum hleftσ hβ) hcinf
          _ = σ + t := Cardinal.add_eq_self hcinf
      | cast j =>
        simp only [Fin.lastCases_castSucc]
        exact hF'c _ _ _
    · intro i k k' hkk
      induction i using Fin.lastCases with
      | last => simp only [Fin.lastCases_last]
      | cast j =>
        simp only [Fin.lastCases_castSucc]
        rw [hkk (Fin.last n) (Fin.castSucc_lt_last j).ne']
        exact hF'i _ _ _ _ (fun j' hj' => hkk _ (fun hh => hj' (Fin.castSucc_injective _ hh)))
    · intro k hk
      have hv : k (Fin.last n) ∉ C := by
        have := hk (Fin.last n)
        simpa only [Fin.lastCases_last] using this
      have hkj : ∀ j, k j.castSucc ∉ F' (k (Fin.last n)) j (fun j' => k j'.castSucc) := by
        intro j
        have := hk j.castSucc
        simpa only [Fin.lastCases_castSucc] using this
      have I1 := hF' (k (Fin.last n)) (fun j' => k j'.castSucc) hkj
      set v := k (Fin.last n) with hvdef
      let Y' : (b (Fin.last n)).idx ⊕ β → Occurrence K S (W.asSystem hμ A) :=
        Sum.elim ((s (Fin.last n)).family v) Y
      have hY' : #((b (Fin.last n)).idx ⊕ β) ≤ σ + t := hsum hlastσ hβ
      have hKE : σ + t + ℵ₀ < #Kq.κIndex := by
        rw [Cardinal.add_eq_left hcinf hcinf]
        exact hKτ.trans_lt (le_self_add.trans_lt hKlong)
      obtain ⟨m, hm, -⟩ := infra_78_exists_outside_two
        {m | ¬ W.DiagramEq (X := left.host) (Y := A)
          (typeJoint (p := left) Y') (seqJoint (Kq.family m) Y')}
        {m | ¬ W.DiagramEq (X := left.host) (Y := A)
          (typeJoint (p := left) Y') (seqJoint (Kq.family m) Y')} (hcinf.trans le_self_add)
        ((Kq.few_exceptions _ (hY'.trans hKτ)).trans (add_le_add hY' le_rfl))
        ((Kq.few_exceptions _ (hY'.trans hKτ)).trans (add_le_add hY' le_rfl)) hKE
      have Gm : W.DiagramEq (X := left.host) (Y := A)
          (typeJoint (p := left) Y') (seqJoint (Kq.family m) Y') := not_not.1 hm
      have E1 := hEnt v hv m Gm
      have DJ := infra_612s_dEq_of_sameGalois hJ' Y ((hsum2 hleftσ hlastσ).trans_lt hσlt)
        (hlt (hβ))
      have Gm' := infra_612s_dEq_comp (W.diagram_symm _ _ _ _ Gm)
        (Equiv.sumAssoc left.idx (b (Fin.last n)).idx β) (Equiv.injective _)
        (xs' := fun t => seqJoint (Kq.family m) Y' (Equiv.sumAssoc _ _ _ t))
        (ys' := fun t => typeJoint (p := left) Y' (Equiv.sumAssoc _ _ _ t))
        (fun _ => rfl) (fun _ => rfl)
      have A1 := W.diagram_trans _ _ _ _ _ _ DJ (W.diagram_trans _ _ _ _ _ _ E1 Gm')
      have A1' := infra_612s_dEq_comp A1
        (fun u => Sum.elim (fun jl => Sum.inl (Sum.inl (El jl)))
          (Sum.elim (fun l => Sum.inl (Sum.inr l)) (fun d => Sum.inr d))
          (infra_612s_finSplit (α := fun i => (b i).idx) (β := β) u))
        ((infra_612s_glue_injective El).comp infra_612s_finSplit_injective)
        (xs' := alignJoint E.symm (typeJoint (p := joint) Y))
        (ys' := fun u => alignJoint El.symm (typeJoint (p := left) Y')
          (infra_612s_finSplit (α := fun i => (b i).idx) (β := β) u))
        (by
          rintro (⟨i, l⟩ | d)
          · induction i using Fin.lastCases with
            | last =>
              simp only [infra_612s_finSplit_last]
              exact congrArg (fun z => typeJoint (p := joint) Y (Sum.inl z)) (hc2 l)
            | cast j =>
              simp only [infra_612s_finSplit_castSucc]
              exact congrArg (fun z => typeJoint (p := joint) Y (Sum.inl z)) (hc1 j l)
          · rfl)
        (by
          rintro (⟨i, l⟩ | d)
          · induction i using Fin.lastCases with
            | last => simp only [infra_612s_finSplit_last]; rfl
            | cast j => simp only [infra_612s_finSplit_castSucc]; rfl
          · rfl)
      have I1' := infra_612s_dEq_comp I1 (infra_612s_finSplit (α := fun i => (b i).idx) (β := β))
        infra_612s_finSplit_injective
        (xs' := fun u => alignJoint El.symm (typeJoint (p := left) Y')
          (infra_612s_finSplit (α := fun i => (b i).idx) (β := β) u))
        (ys' := Sum.elim (fun u : Σ i, (b i).idx => (s u.1).family (k u.1) u.2) Y)
        (fun _ => rfl)
        (by
          rintro (⟨i, l⟩ | d)
          · induction i using Fin.lastCases with
            | last => simp only [infra_612s_finSplit_last]; rfl
            | cast j => simp only [infra_612s_finSplit_castSucc]; rfl
          · rfl)
      exact W.diagram_trans _ _ _ _ _ _ A1' I1'


/-- Approximation sequences for finitely many factors, with strictly increasing lengths (the
single model's `infra_612_increasing_seqs`; lengths are bounded by a finite supremum of chosen
lengths instead of by successors). -/
theorem infra_612s_increasing_seqs
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {R : Set Cardinal.{u}}
    (tail : Infra72TestingTail W R)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (hμT : μ ∈ tail.T)
    (Hseq : ∀ {A : W.Object μ hμ} (q : TupleOver K S W hμ A),
        q.ν = μ → #q.idx < μ → ∀ lam, lam < μ →
        ∃ seq : ApproximationSequence q,
          lam ≤ seq.τ ∧ seq.τ + ℵ₀ < #(seq.κIndex) ∧ seq.τ < μ ∧ seq.τ = max lam ℵ₀)
    (σ : Cardinal.{u}) (hσ : aleph0 ≤ σ) (hσlt : σ < μ)
    {A : W.Object μ hμ} {n : ℕ} (b : Fin n → TupleOver K S W hμ A)
    (hb : ∀ i, (b i).ν = μ ∧ #(b i).idx ≤ σ) {t0 : Cardinal.{u}} (ht0 : t0 < μ)
    (hσt0 : σ ≤ t0) :
    ∃ s : (i : Fin n) → ApproximationSequence (b i),
      (∀ i, t0 ≤ (s i).τ ∧ (s i).τ + ℵ₀ < #(s i).κIndex) ∧
      ∀ i j, i < j → #(s i).κIndex < #(s j).κIndex := by
  classical
  have hsel : ∀ (i : Fin n) (t : Cardinal.{u}), t < μ → ∃ seq : ApproximationSequence (b i),
      t ≤ seq.τ ∧ seq.τ < μ ∧ seq.τ + ℵ₀ < #seq.κIndex ∧ #seq.κIndex < μ :=
    fun i t ht => infra_612s_exists_seq_small tail hμT Hseq (b i) (hb i).1
      ((hb i).2.trans_lt hσlt) ht
  choose sel hsel1 hsel2 hsel3 hsel4 using hsel
  let bd : Cardinal.{u} → Cardinal.{u} := fun t =>
    if h : t < μ then Finset.univ.sup (fun i : Fin n => #(sel i t h).κIndex) else t
  have hbdμ : ∀ t, t < μ → bd t < μ := by
    intro t ht
    simp only [bd, dite_eq_left ht]
    exact (Finset.sup_lt_iff (bot_le.trans_lt ht)).2 (fun i _ => hsel4 i t ht)
  have hbd_ge : ∀ t (ht : t < μ) i, #(sel i t ht).κIndex ≤ bd t := by
    intro t ht i
    simp only [bd, dite_eq_left ht]
    exact Finset.le_sup (f := fun i : Fin n => #(sel i t ht).κIndex) (Finset.mem_univ i)
  let T : ℕ → Cardinal.{u} := fun m => Nat.rec t0 (fun _ x => max x (bd x)) m
  have hTsucc : ∀ m, T (m + 1) = max (T m) (bd (T m)) := fun m => rfl
  have hTμ : ∀ m, T m < μ := by
    intro m
    induction m with
    | zero => exact ht0
    | succ m ih => rw [hTsucc]; exact max_lt ih (hbdμ _ ih)
  have hTmono : Monotone T :=
    monotone_nat_of_le_succ (fun m => by rw [hTsucc]; exact le_max_left _ _)
  have hT0 : ∀ m, t0 ≤ T m := fun m => hTmono (Nat.zero_le m)
  refine ⟨fun i => sel i (T i.val) (hTμ i.val),
    fun i => ⟨(hT0 _).trans (hsel1 _ _ _), hsel3 _ _ _⟩, fun i j hij => ?_⟩
  calc #(sel i (T i.val) (hTμ i.val)).κIndex ≤ T (i.val + 1) := by
        rw [hTsucc]; exact (hbd_ge _ _ i).trans (le_max_right _ _)
    _ ≤ T j.val := hTmono (Nat.succ_le_of_lt hij)
    _ ≤ (sel j (T j.val) (hTμ j.val)).τ := hsel1 _ _ _
    _ < _ := le_self_add.trans_lt (hsel3 _ _ _)

set_option maxHeartbeats 3200000 in
/-- **Finite tied products are invariant under permuting the factors, all partial products at
the level of `A` (proved).** -/
theorem infra_612s_tied_finite_perm_level
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {R : Set Cardinal.{u}}
    (tail : Infra72TestingTail W R)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (hμT : μ ∈ tail.T)
    (Hseq : ∀ {A : W.Object μ hμ} (q : TupleOver K S W hμ A),
        q.ν = μ → #q.idx < μ → ∀ lam, lam < μ →
        ∃ seq : ApproximationSequence q,
          lam ≤ seq.τ ∧ seq.τ + ℵ₀ < #(seq.κIndex) ∧ seq.τ < μ ∧ seq.τ = max lam ℵ₀)
    (σ : Cardinal.{u}) (hσ : aleph0 ≤ σ) (hσlt : σ < μ)
    {A : W.Object μ hμ} (n : ℕ)
    (b : Fin n → TupleOver K S W hμ A)
    (hb : ∀ i, (b i).ν = μ ∧ #(b i).idx ≤ σ) (π : Equiv.Perm (Fin n))
    (j₁ j₂ : TupleOver K S W hμ A)
    (E₁ : (Σ i, (b i).idx) ≃ j₁.idx) (E₂ : (Σ i, (b (π i)).idx) ≃ j₂.idx)
    (h₁ : General.IsFiniteProductTiedLevel n b j₁ E₁)
    (h₂ : General.IsFiniteProductTiedLevel n (fun i => b (π i)) j₂ E₂)
    (hj₁ : j₁.ν = μ) (hj₂ : j₂.ν = μ) :
    SameGaloisType j₁ j₂ E₁.symm
      (E₂.symm.trans (Equiv.sigmaCongrLeft (β := fun i => (b i).idx) π)) := by
  classical
  have hμ0 : ℵ₀ < μ := (tail.mem hμT).2.1
  have hj₁σ : #j₁.idx ≤ σ := (Cardinal.mk_congr E₁).symm.trans_le
    (infra_612s_card_sigma_fin _ hσ (fun i => (hb i).2))
  have hsigσ : #(Σ i, (b i).idx) ≤ σ := infra_612s_card_sigma_fin _ hσ (fun i => (hb i).2)
  by_contra hneq
  obtain ⟨β, Y, hβ, hnot⟩ :=
    infra_72_differing_test hW tail hμT j₁ j₂ E₁.symm
      (E₂.symm.trans (Equiv.sigmaCongrLeft (β := fun i => (b i).idx) π)) hj₁ hj₂
      (hsigσ.trans_lt hσlt) hneq
  apply hnot
  have hβμ : #β < μ :=
    hβ.trans_lt ((tail.mem hμT).2.2 _ (le_max_right _ _) (max_lt (hsigσ.trans_lt hσlt) hμ0))
  have ht : σ + #β < μ := add_lt_of_lt (hμ0.le) hσlt hβμ
  have hcinf : ℵ₀ ≤ σ + #β := hσ.trans le_self_add
  obtain ⟨s, hs, hsmono⟩ := infra_612s_increasing_seqs tail hμT Hseq σ hσ hσlt b hb ht le_self_add
  obtain ⟨F, hFc, hFi, hF⟩ := infra_612s_finite_generic hW tail hμT Hseq σ hσ hσlt ht n b j₁ E₁ h₁ hb s
    hs Y le_add_self
  obtain ⟨F', hF'c, hF'i, hF'⟩ := infra_612s_finite_generic hW tail hμT Hseq σ hσ hσlt ht n
    (fun i => b (π i)) j₂ E₂ h₂ (fun i => hb (π i)) (fun i => s (π i)) (fun i => hs (π i)) Y
    le_add_self
  let κ : Fin n → Type u := fun i => (s i).κIndex
  let G : (i : Fin n) → ((j : Fin n) → κ j) → Set (κ i) := fun i k =>
    F i k ∪ (fun v : κ i => cast (congrArg κ (π.apply_symm_apply i).symm) v) ⁻¹'
      F' (π.symm i) (fun j => k (π j))
  obtain ⟨k, hk⟩ := infra_612s_comb n κ hcinf
    (fun i => ((hs i).1.trans le_self_add).trans_lt (hs i).2) hsmono G
    (fun i k => by
      refine (Cardinal.mk_union_le _ _).trans ?_
      calc _ ≤ (σ + #β) + (σ + #β) := add_le_add (hFc i k)
            ((Cardinal.mk_preimage_of_injective _ _ (fun _ _ hh => (cast_inj _).1 hh)).trans (hF'c _ _))
        _ = σ + #β := Cardinal.add_eq_self hcinf)
    (fun i k k' hkk => by
      show F i k ∪ _ = F i k' ∪ _
      rw [hFi i k k' hkk, hF'i (π.symm i) (fun j => k (π j)) (fun j => k' (π j)) (fun j hj =>
        hkk (π j) (fun hh => hj (by rw [← hh, Equiv.symm_apply_apply])))])
  have hk1 : ∀ i, k i ∉ F i k := fun i hi => hk i (Or.inl hi)
  have h3 : ∀ (j a : Fin n) (ha : a = j) (h' : κ (π j) = κ (π a)),
      k (π j) ∈ F' j (fun j => k (π j)) → cast h' (k (π j)) ∈ F' a (fun j => k (π j)) := by
    intro j a ha h' hm; subst ha; simpa using hm
  have hk2 : ∀ j, k (π j) ∉ F' j (fun j => k (π j)) := fun j hj =>
    hk (π j) (Or.inr (h3 j (π.symm (π j)) (π.symm_apply_apply j) _ hj))
  have D1 := hF k hk1
  have D2 := hF' (fun j => k (π j)) hk2
  let σπ := Equiv.sigmaCongrLeft (β := fun i => (b i).idx) π
  have D2' := infra_612s_dEq_comp D2 (Sum.map σπ.symm id)
    (Sum.map_injective.2 ⟨σπ.symm.injective, Function.injective_id⟩)
    (xs' := alignJoint (E₂.symm.trans σπ) (typeJoint (p := j₂) Y))
    (ys' := Sum.elim (fun u : Σ i, (b i).idx => (s u.1).family (k u.1) u.2) Y)
    (by rintro (u | d) <;> rfl)
    (by
      rintro (u | d)
      · exact (congrArg (fun w : Σ i, (b i).idx => (s w.1).family (k w.1) w.2)
          (σπ.apply_symm_apply u)).symm
      · rfl)
  exact W.diagram_trans _ _ _ _ _ _ D1 (W.diagram_symm _ _ _ _ D2')



/-- **A level copy of a finite product (partial products `μ`-types) is one** (any scheme; port of
`infra_612_finiteLevel_copy`). Only the last binary step changes (`infra_612s_isProductTied_copy`,
from Theorem 6.10's free lifts `Hwit` and `infra_612s_indep`). -/
theorem infra_612s_finiteLevel_copy {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    (σ : Cardinal.{u}) (hσ : aleph0 ≤ σ) (hσlt : σ < μ) {A : W.Object μ hμ}
    (Hwit : ∀ (x y : TupleOver K S W hμ A), x.ν = μ → y.ν = μ → #y.idx < μ →
        ∃ (z : TupleOver K S W x.hν x.host) (ez : y.idx ≃ z.idx),
          z.ν = μ ∧ General.IsTiedFreeMixed x.incl y z ez)
    (HindAll : ∀ (p q : TupleOver K S W hμ A), p.ν = μ → q.ν = μ → #p.idx < μ → #q.idx < μ →
        ∀ (j₁ j₂ : TupleOver K S W hμ A) (e₁ : p.idx ⊕ q.idx ≃ j₁.idx) (e₂ : p.idx ⊕ q.idx ≃ j₂.idx),
              General.IsProductTied p q j₁ e₁ → General.IsProductTied p q j₂ e₂ →
              ∀ (j'₁ j'₂ : TupleOver K S W hμ A) (r₁ : j'₁.idx ≃ j₁.idx) (r₂ : j'₂.idx ≃ j₂.idx),
                SameGaloisType j₁ j'₁ (Equiv.refl j₁.idx) r₁ →
                SameGaloisType j₂ j'₂ (Equiv.refl j₂.idx) r₂ → j'₁.ν = μ → j'₂.ν = μ →
                SameGaloisType j'₁ j'₂ (r₁.trans e₁.symm) (r₂.trans e₂.symm)) :
    ∀ (n : ℕ) (b : Fin n → TupleOver K S W hμ A),
      (∀ i, (b i).ν = μ ∧ #(b i).idx ≤ σ) →
      ∀ (j : TupleOver K S W hμ A) (E : (Σ i, (b i).idx) ≃ j.idx),
      General.IsFiniteProductTiedLevel n b j E →
      ∀ (j' : TupleOver K S W hμ A) (r : j'.idx ≃ j.idx),
      SameGaloisType j j' (Equiv.refl j.idx) r → j'.ν = μ →
      General.IsFiniteProductTiedLevel n b j' (E.trans r.symm)
  | 0, _, _, _, _, h, _, r, _, _ => by
      have : IsEmpty _ := h
      exact r.isEmpty
  | n + 1, b, hb, j, E, h, j', r, hR, hj' => by
      obtain ⟨left, El, hlν, hL, e, hprod, hE1, hE2⟩ := h
      have hlσ : #left.idx ≤ σ := (Cardinal.mk_congr El).symm.trans_le
        (infra_612s_card_sigma_fin _ hσ (fun i => (hb i.castSucc).2))
      refine ⟨left, El, hlν, hL, e.trans r.symm, ?_, ?_, ?_⟩
      · exact infra_612s_isProductTied_copy left (b (Fin.last n))
          (Hwit left _ hlν (hb _).1 ((hb _).2.trans_lt hσlt))
          (HindAll left _ hlν (hb _).1 (hlσ.trans_lt hσlt) ((hb _).2.trans_lt hσlt))
          j e hprod j' r hR hj'
      · intro i k
        simp only [Equiv.trans_apply, hE1 i k]
      · intro k
        simp only [Equiv.trans_apply, hE2 k]

/-- **Proposition 6.12 (any scheme): permutation invariance of finite products, for the actual `μ`-types.** -/
theorem infra_612s_perm {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (A : W.Object μ hμ)
        (p q : TupleOver K S W hμ A), p.ν = μ → q.ν = μ → #p.idx < μ → #q.idx < μ →
        (∀ (n : ℕ) (b : Fin n → TupleOver K S W hμ A), (∀ i, (b i).ν = μ ∧ #(b i).idx < μ) →
          ∀ (π : Equiv.Perm (Fin n)) (j₁ j₂ : TupleOver K S W hμ A)
            (E₁ : (Σ i, (b i).idx) ≃ j₁.idx) (E₂ : (Σ i, (b (π i)).idx) ≃ j₂.idx),
            General.IsFiniteProductTiedLevel n b j₁ E₁ →
            General.IsFiniteProductTiedLevel n (fun i => b (π i)) j₂ E₂ →
            ∀ (j'₁ j'₂ : TupleOver K S W hμ A) (r₁ : j'₁.idx ≃ j₁.idx) (r₂ : j'₂.idx ≃ j₂.idx),
            SameGaloisType j₁ j'₁ (Equiv.refl j₁.idx) r₁ →
            SameGaloisType j₂ j'₂ (Equiv.refl j₂.idx) r₂ → j'₁.ν = μ → j'₂.ν = μ →
            SameGaloisType j'₁ j'₂ (r₁.trans E₁.symm)
              ((r₂.trans E₂.symm).trans (Equiv.sigmaCongrLeft (β := fun i => (b i).idx) π))) := by
  obtain ⟨tail⟩ := infra_72_testing_tail W hW T5 hT5
  obtain ⟨T1, h1, Hseq⟩ := infra_69s_exists_seq W hW T5 hT5
  obtain ⟨T2, h2, Hex⟩ := infra_610s_exist W hW T5 hT5
  obtain ⟨T3, h3, Hind⟩ := infra_612s_indep W hW T5 hT5
  refine ⟨((tail.T ∩ T1) ∩ T2) ∩ T3, ((tail.subclass.inter h1).inter h2).inter h3, ?_⟩
  rintro μ ⟨⟨⟨hμT, hμ1⟩, hμ2⟩, hμ3⟩ hμ A p q hp hq hpμ hqμ n b hb π j₁ j₂ E₁ E₂ h₁ h₂
    j'₁ j'₂ r₁ r₂ hR₁ hR₂ hj₁ hj₂
  classical
  have hμ0 : ℵ₀ < μ := (tail.mem hμT).2.1
  have hwit : ∀ (x y : TupleOver K S W hμ A), x.ν = μ → y.ν = μ → #y.idx < μ →
      ∃ (z : TupleOver K S W x.hν x.host) (ez : y.idx ≃ z.idx),
        z.ν = μ ∧ General.IsTiedFreeMixed x.incl y z ez := by
    intro x y hx hy hyμ
    have hxT : x.ν ∈ T2 := by rw [hx]; exact hμ2
    obtain ⟨z, ez, hzν, -, hTz⟩ := Hex μ x.ν hμ2 hxT hμ x.hν hx.ge x.incl x.incl_arrow y hy hyμ
    exact ⟨z, ez, hzν.trans hx, hTz⟩
  let σ : Cardinal.{u} := max (Finset.univ.sup fun i : Fin n => #(b i).idx) ℵ₀
  have hσ : ℵ₀ ≤ σ := le_max_right _ _
  have hσlt : σ < μ :=
    max_lt ((Finset.sup_lt_iff (bot_le.trans_lt hμ0)).2 (fun i _ => (hb i).2)) hμ0
  have hbσ : ∀ i, (b i).ν = μ ∧ #(b i).idx ≤ σ := fun i => ⟨(hb i).1,
    (Finset.le_sup (f := fun i : Fin n => #(b i).idx) (Finset.mem_univ i)).trans (le_max_left _ _)⟩
  exact infra_612s_tied_finite_perm_level hW tail hμT
    (fun q hq hqμ lam hlam => Hseq μ hμ1 hμ q hq hqμ lam hlam) σ hσ hσlt n b hbσ π j'₁ j'₂
    (E₁.trans r₁.symm) (E₂.trans r₂.symm)
    (infra_612s_finiteLevel_copy σ hσ hσlt hwit
      (fun p q hp hq hpμ hqμ => Hind μ hμ3 hμ A p q hp hq hpμ hqμ) n b hbσ j₁ E₁ h₁ j'₁ r₁ hR₁ hj₁)
    (infra_612s_finiteLevel_copy σ hσ hσlt hwit
      (fun p q hp hq hpμ hqμ => Hind μ hμ3 hμ A p q hp hq hpμ hqμ) n (fun i => b (π i))
      (fun i => hbσ (π i)) j₂ E₂ h₂ j'₂ r₂ hR₂ hj₂) hj₁ hj₂

end
end AEC
end

/-! ### From infra_612s_proj -/
section
/-!
- result: Proposition 6.12 (products of bounded types), arbitrary working scheme
- step: finite products commute with coordinate projections
- excerpt: aec.tex 2733 "Finite products associate, are permutation invariant, and commute with coordinate projections."
- proof: the English array argument in `n` dimensions as for permutations (`infra_612s_finite_generic` for `j` and for the subproduct `j'`, `infra_612s_comb`, Theorem 6.6 closes), restricting the generic entries of `j` to the chosen factors; level copies by `infra_612s_finiteLevel_copy`.
- note: any-scheme port of the single-model `infra_612_tied_finite_proj_level (via copies)` (`AEC/Section6/ProductTied.lean`, clause of `proposition_6_12`); arities `< μ` (bounded at the smallest level, 2733), as in `general_theorem_6_10_scheme`. Piece of `general_proposition_6_12_scheme`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

set_option maxHeartbeats 3200000 in
/-- **Restricting a finite tied product to a subfamily of factors, all partial products at the
level of `A` (proved).** -/
theorem infra_612s_tied_finite_proj_level
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {R : Set Cardinal.{u}}
    (tail : Infra72TestingTail W R)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (hμT : μ ∈ tail.T)
    (Hseq : ∀ {A : W.Object μ hμ} (q : TupleOver K S W hμ A),
        q.ν = μ → #q.idx < μ → ∀ lam, lam < μ →
        ∃ seq : ApproximationSequence q,
          lam ≤ seq.τ ∧ seq.τ + ℵ₀ < #(seq.κIndex) ∧ seq.τ < μ ∧ seq.τ = max lam ℵ₀)
    (σ : Cardinal.{u}) (hσ : aleph0 ≤ σ) (hσlt : σ < μ)
    {A : W.Object μ hμ} (n m : ℕ)
    (b : Fin n → TupleOver K S W hμ A)
    (hb : ∀ i, (b i).ν = μ ∧ #(b i).idx ≤ σ) (sf : Fin m ↪ Fin n)
    (j j' : TupleOver K S W hμ A)
    (E : (Σ i, (b i).idx) ≃ j.idx) (E' : (Σ i, (b (sf i)).idx) ≃ j'.idx)
    (h : General.IsFiniteProductTiedLevel n b j E)
    (h' : General.IsFiniteProductTiedLevel m (fun i => b (sf i)) j' E')
    (hj : j.ν = μ) (hj' : j'.ν = μ) :
    SameGaloisType (j.reindex (fun t : (Σ i, (b (sf i)).idx) => E ⟨sf t.1, t.2⟩)) j'
      (Equiv.refl _) E'.symm := by
  classical
  have hμ0 : ℵ₀ < μ := (tail.mem hμT).2.1
  have hqσ : #(Σ i, (b (sf i)).idx) ≤ σ := infra_612s_card_sigma_fin _ hσ (fun i => (hb _).2)
  by_contra hneq
  obtain ⟨β, Y, hβ, hnot⟩ :=
    infra_72_differing_test hW tail hμT
      (j.reindex (fun t : (Σ i, (b (sf i)).idx) => E ⟨sf t.1, t.2⟩)) j'
      (Equiv.refl _) E'.symm hj hj' (hqσ.trans_lt hσlt) hneq
  apply hnot
  have hβμ : #β < μ :=
    hβ.trans_lt ((tail.mem hμT).2.2 _ (le_max_right _ _) (max_lt (hqσ.trans_lt hσlt) hμ0))
  have ht : σ + #β < μ := add_lt_of_lt (hμ0.le) hσlt hβμ
  have hcinf : ℵ₀ ≤ σ + #β := hσ.trans le_self_add
  obtain ⟨s, hs, hsmono⟩ := infra_612s_increasing_seqs tail hμT Hseq σ hσ hσlt b hb ht le_self_add
  obtain ⟨F, hFc, hFi, hF⟩ := infra_612s_finite_generic hW tail hμT Hseq σ hσ hσlt ht n b j E h hb s
    hs Y le_add_self
  obtain ⟨F', hF'c, hF'i, hF'⟩ := infra_612s_finite_generic hW tail hμT Hseq σ hσ hσlt ht m
    (fun i => b (sf i)) j' E' h' (fun i => hb (sf i)) (fun i => s (sf i)) (fun i => hs (sf i)) Y
    le_add_self
  let κ : Fin n → Type u := fun i => (s i).κIndex
  let G : (i : Fin n) → ((l : Fin n) → κ l) → Set (κ i) := fun i k =>
    F i k ∪ (if hi : ∃ a, sf a = i then
      (fun v : κ i => cast (congrArg κ (Classical.choose_spec hi).symm) v) ⁻¹'
        F' (Classical.choose hi) (fun a => k (sf a)) else ∅)
  obtain ⟨k, hk⟩ := infra_612s_comb n κ hcinf
    (fun i => ((hs i).1.trans le_self_add).trans_lt (hs i).2) hsmono G
    (fun i k => by
      refine (Cardinal.mk_union_le _ _).trans ?_
      have h2 : #((if hi : ∃ a, sf a = i then
          (fun v : κ i => cast (congrArg κ (Classical.choose_spec hi).symm) v) ⁻¹'
            F' (Classical.choose hi) (fun a => k (sf a)) else ∅ : Set (κ i))) ≤ σ + #β := by
        split_ifs with hi
        · exact (Cardinal.mk_preimage_of_injective _ _ (fun _ _ hh => (cast_inj _).1 hh)).trans
            (hF'c _ _)
        · simp
      calc _ ≤ (σ + #β) + (σ + #β) := add_le_add (hFc i k) h2
        _ = σ + #β := Cardinal.add_eq_self hcinf)
    (fun i k k' hkk => by
      show F i k ∪ _ = F i k' ∪ _
      rw [hFi i k k' hkk]
      congr 1
      by_cases hi : ∃ a, sf a = i
      · simp only [dite_eq_left hi]
        rw [hF'i (Classical.choose hi) (fun a => k (sf a)) (fun a => k' (sf a)) (fun a ha =>
          hkk (sf a) (fun hh => ha (sf.injective (hh.trans (Classical.choose_spec hi).symm))))]
      · simp only [dite_eq_right hi])
  have hk1 : ∀ i, k i ∉ F i k := fun i hi => hk i (Or.inl hi)
  have h3 : ∀ (a c : Fin m) (hc : c = a) (h' : κ (sf a) = κ (sf c)),
      k (sf a) ∈ F' a (fun a => k (sf a)) → cast h' (k (sf a)) ∈ F' c (fun a => k (sf a)) := by
    intro a c hc h' hm; subst hc; simpa using hm
  have hk2 : ∀ a, k (sf a) ∉ F' a (fun a => k (sf a)) := fun a ha => by
    have h0 : ∃ a', sf a' = sf a := ⟨a, rfl⟩
    apply hk (sf a)
    refine Or.inr ?_
    show k (sf a) ∈ (if hi : ∃ a', sf a' = sf a then
      (fun v : κ (sf a) => cast (congrArg κ (Classical.choose_spec hi).symm) v) ⁻¹'
        F' (Classical.choose hi) (fun a => k (sf a)) else ∅)
    rw [dite_eq_left h0]
    exact h3 a _ (sf.injective (Classical.choose_spec h0)) _ ha
  have D1 := hF k hk1
  have D2 := hF' (fun a => k (sf a)) hk2
  have D1' := infra_612s_dEq_comp D1
    (Sum.map (fun t : (Σ a, (b (sf a)).idx) => (⟨sf t.1, t.2⟩ : Σ i, (b i).idx)) id)
    (Sum.map_injective.2 ⟨fun t t' htt => by
      obtain ⟨a, x⟩ := t
      obtain ⟨a', x'⟩ := t'
      simp only [Sigma.mk.inj_iff] at htt
      obtain ⟨h1, h2⟩ := htt
      obtain rfl := sf.injective h1
      rw [eq_of_heq h2], Function.injective_id⟩)
    (xs' := alignJoint (Equiv.refl _)
      (typeJoint (p := j.reindex (fun t : (Σ i, (b (sf i)).idx) => E ⟨sf t.1, t.2⟩)) Y))
    (ys' := Sum.elim (fun u : Σ a, (b (sf a)).idx => (s (sf u.1)).family (k (sf u.1)) u.2) Y)
    (by rintro (u | d) <;> rfl) (by rintro (u | d) <;> rfl)
  exact W.diagram_trans _ _ _ _ _ _ D1' (W.diagram_symm _ _ _ _ D2)


/-- **Proposition 6.12 (any scheme): finite products commute with coordinate projections.** -/
theorem infra_612s_proj {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (A : W.Object μ hμ)
        (p q : TupleOver K S W hμ A), p.ν = μ → q.ν = μ → #p.idx < μ → #q.idx < μ →
        (∀ (n m : ℕ) (b : Fin n → TupleOver K S W hμ A), (∀ i, (b i).ν = μ ∧ #(b i).idx < μ) →
          ∀ (s : Fin m ↪ Fin n) (j j' : TupleOver K S W hμ A)
            (E : (Σ i, (b i).idx) ≃ j.idx) (E' : (Σ i, (b (s i)).idx) ≃ j'.idx),
            General.IsFiniteProductTiedLevel n b j E →
            General.IsFiniteProductTiedLevel m (fun i => b (s i)) j' E' →
            ∀ (jc jc' : TupleOver K S W hμ A) (r : jc.idx ≃ j.idx) (r' : jc'.idx ≃ j'.idx),
            SameGaloisType j jc (Equiv.refl j.idx) r →
            SameGaloisType j' jc' (Equiv.refl j'.idx) r' → jc.ν = μ → jc'.ν = μ →
            SameGaloisType
              (jc.reindex (fun t : (Σ i, (b (s i)).idx) => r.symm (E ⟨s t.1, t.2⟩))) jc'
              (Equiv.refl _) (r'.trans E'.symm)) := by
  obtain ⟨tail⟩ := infra_72_testing_tail W hW T5 hT5
  obtain ⟨T1, h1, Hseq⟩ := infra_69s_exists_seq W hW T5 hT5
  obtain ⟨T2, h2, Hex⟩ := infra_610s_exist W hW T5 hT5
  obtain ⟨T3, h3, Hind⟩ := infra_612s_indep W hW T5 hT5
  refine ⟨((tail.T ∩ T1) ∩ T2) ∩ T3, ((tail.subclass.inter h1).inter h2).inter h3, ?_⟩
  rintro μ ⟨⟨⟨hμT, hμ1⟩, hμ2⟩, hμ3⟩ hμ A p q hp hq hpμ hqμ n m b hb sf j j' E E' h h'
    jc jc' r r' hR hR' hjc hjc'
  classical
  have hμ0 : ℵ₀ < μ := (tail.mem hμT).2.1
  have hwit : ∀ (x y : TupleOver K S W hμ A), x.ν = μ → y.ν = μ → #y.idx < μ →
      ∃ (z : TupleOver K S W x.hν x.host) (ez : y.idx ≃ z.idx),
        z.ν = μ ∧ General.IsTiedFreeMixed x.incl y z ez := by
    intro x y hx hy hyμ
    have hxT : x.ν ∈ T2 := by rw [hx]; exact hμ2
    obtain ⟨z, ez, hzν, -, hTz⟩ := Hex μ x.ν hμ2 hxT hμ x.hν hx.ge x.incl x.incl_arrow y hy hyμ
    exact ⟨z, ez, hzν.trans hx, hTz⟩
  let σ : Cardinal.{u} := max (Finset.univ.sup fun i : Fin n => #(b i).idx) ℵ₀
  have hσ : ℵ₀ ≤ σ := le_max_right _ _
  have hσlt : σ < μ :=
    max_lt ((Finset.sup_lt_iff (bot_le.trans_lt hμ0)).2 (fun i _ => (hb i).2)) hμ0
  have hbσ : ∀ i, (b i).ν = μ ∧ #(b i).idx ≤ σ := fun i => ⟨(hb i).1,
    (Finset.le_sup (f := fun i : Fin n => #(b i).idx) (Finset.mem_univ i)).trans (le_max_left _ _)⟩
  exact infra_612s_tied_finite_proj_level hW tail hμT
    (fun q hq hqμ lam hlam => Hseq μ hμ1 hμ q hq hqμ lam hlam) σ hσ hσlt n m b hbσ sf jc jc'
    (E.trans r.symm) (E'.trans r'.symm)
    (infra_612s_finiteLevel_copy σ hσ hσlt hwit
      (fun p q hp hq hpμ hqμ => Hind μ hμ3 hμ A p q hp hq hpμ hqμ) n b hbσ j E h jc r hR hjc)
    (infra_612s_finiteLevel_copy σ hσ hσlt hwit
      (fun p q hp hq hpμ hqμ => Hind μ hμ3 hμ A p q hp hq hpμ hqμ) m (fun i => b (sf i))
      (fun i => hbσ (sf i)) j' E' h' jc' r' hR' hjc') hjc hjc'

end
end AEC
end
