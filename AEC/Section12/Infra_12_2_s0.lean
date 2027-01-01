module

public import AEC.Section12.BoundaryMatch
public import AEC.Section4.Prop43BAF
public import AEC.Section10.ResultsSupport
public import AEC.Section11.Infra_11_9
public import AEC.Section10.Results
public import AEC.Section5.EligibleSubclass
public import AEC.Section12.ResultsSupport
public import AEC.Section4.StableDiagram
public import AEC.Section12.TopOnlyTile
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.SetTheory.Cardinal.Rat
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Field.Basic
public import AEC.Section11.TiledPresentation
public import AEC.Section11.PointedSystem
public import AEC.Section2.DirectedLimit
public import AEC.Section12.OrderPlacementRel
public import AEC.Section12.PlacedMatch
public import AEC.Section10.Infra_10_5_b
public import AEC.Section10.PointMatroid
public import AEC.Section11.Infra_11_12
public import AEC.Section11.LargestActiveLabel
public import AEC.Section6.PaddedPlacement
public import AEC.Section12.PrescribedBoundaryIso
public import AEC.Section11.Proposition116
public import AEC.Section11.Results
public import AEC.Section12.Infra_12_5
public import AEC.Section12.LayoutTestingBound
public import AEC.Section12.Infra_12_6

@[expose] public section
/-! ### From infra_12_2_act_atomic -/
section
/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:499-501
- step: equal bounded K-diagrams preserve every atomic formula and its negation (equalities, function values, relations) on the matched tuples.
- excerpt: aec.tex 4786 "The union map is onto and preserves every atomic formula and its negation, because any finite tuple occurs in a stage."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_succ_active` (fewer-axis lifting on one common class `infra_12_2_act_fewer`, top cardinality `infra_12_2_act_card`, the empty match `infra_12_2_act_match_empty`, the forward step `infra_12_2_act_forward`, the backward step `infra_12_2_act_backward`, the alternating chain `infra_12_2_act_chain`, the union map `infra_12_2_act_unionmap` with atomic preservation `infra_12_2_act_atomic`, and the assembly); no hypothesis beyond `infra_12_2_succ_active`'s own.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_12_2_act_card -/
section
/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:495-496
- step: the top of a pointed system uniform at a sufficiently closed level µ has cardinality µ.
- excerpt: aec.tex 4258 "At an eligible uniform level µ, all vertices have size µ."; 4786 "Since cf(µ) = ℵ0, choose countable bounded exhaustions of both tops"
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_succ_active` (fewer-axis lifting on one common class `infra_12_2_act_fewer`, top cardinality `infra_12_2_act_card`, the empty match `infra_12_2_act_match_empty`, the forward step `infra_12_2_act_forward`, the backward step `infra_12_2_act_backward`, the alternating chain `infra_12_2_act_chain`, the union map `infra_12_2_act_unionmap` with atomic preservation `infra_12_2_act_atomic`, and the assembly); no hypothesis beyond `infra_12_2_succ_active`'s own. INTERPRETATION: `GeometricSystem.UniformAt` records the level and the piece ranks; the vertex size µ of 4258 is derived here at the refined levels.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_2_act_card (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin (n + 1)))} (hL : Admissible (n + 1) L) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, ∀ (X : GeometricSystem K (n + 1) L), X.IsPointed D → X.UniformAt μ →
        #(X.vertex Finset.univ).carrier = μ := by
  classical
  obtain ⟨lam, hlam, -, -, hrank⟩ := corollary_10_10 K D hD hD0 hls0
  have hU : EligibleSubclass Set.univ (Set.univ : Set Cardinal.{u}) :=
    ⟨subset_rfl, fun κ => ⟨κ, le_rfl, trivial⟩, ⟨fun _ _ _ => trivial⟩⟩
  refine ⟨_, hU.tail (Order.succ lam ⊔ aleph0), fun μ hμ X PX hXu => ?_⟩
  have hμlam : lam < μ := (Order.lt_succ lam).trans_le (le_sup_left.trans hμ.2)
  have hμ0 : aleph0 ≤ μ := le_sup_right.trans hμ.2
  let M : PointedModel K D := ⟨X.vertex Finset.univ, PX.copy Finset.univ,
    PX.copy_strong _, PX.copy_delta _⟩
  let Q : Set (X.vertex Finset.univ).carrier :=
    {y | ∃ s, ∃ hs : s ∈ L, ∃ z, z ∈ X.piece s hs ∧ X.le (Finset.subset_univ s) z = y}
  have hQind : ∀ F : Set M.M.carrier, F.Finite → F ⊆ Q → pointIndep D M.M M.copy F :=
    fun F hF hFQ => PX.piece_indep F hF hFQ
  have hQcl : {x | InPointSet D M.M M.copy x} = PointClosureOf (pointIndep D M.M M.copy) Q := by
    have hind : X.indep Finset.univ = pointIndep D (X.vertex Finset.univ) (PX.copy Finset.univ) :=
      funext fun S => propext (PX.indep_eq Finset.univ S)
    have hQ' : {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ Finset.univ, ∃ z, z ∈ X.piece s hs ∧
        X.le hst z = y} = Q := by
      ext y
      constructor
      · rintro ⟨s, hs, hst, z, hz, rfl⟩; exact ⟨s, hs, z, hz, rfl⟩
      · rintro ⟨s, hs, z, hz, rfl⟩; exact ⟨s, hs, Finset.subset_univ s, z, hz, rfl⟩
    show {x | InPointSet D (X.vertex Finset.univ) (PX.copy Finset.univ) x} = _
    rw [← PX.inP_eq Finset.univ, X.span Finset.univ, hQ', hind]
  -- the top has at least µ elements: the root piece embeds
  have h0 : (∅ : Finset (Fin (n + 1))) ∈ L := hL.empty_mem
  have hge : μ ≤ #(X.vertex Finset.univ).carrier := by
    rw [← hXu.2 ∅ h0, ← X.piece_card ∅ h0]
    exact Cardinal.mk_le_of_injective (f := fun z : X.piece ∅ h0 => X.le (Finset.subset_univ ∅) z.1)
      fun z w hzw => Subtype.ext ((X.le (Finset.subset_univ ∅)).injective hzw)
  have hcardQ := hrank M (X.inK _) (hμlam.trans_le hge) Q hQind hQcl
  -- the union of the finitely many pieces has at most µ elements
  have hQle : #Q ≤ μ := by
    let P := Σ s : ULift.{u} {s : Finset (Fin (n + 1)) // s ∈ L}, X.piece s.down.1 s.down.2
    have hsurj : Function.Surjective (fun p : P => (⟨X.le (Finset.subset_univ p.1.down.1) p.2.1,
        ⟨p.1.down.1, p.1.down.2, p.2.1, p.2.2, rfl⟩⟩ : Q)) := by
      rintro ⟨y, s, hs, z, hz, rfl⟩
      exact ⟨⟨⟨⟨s, hs⟩⟩, ⟨z, hz⟩⟩, rfl⟩
    refine (Cardinal.mk_le_of_surjective hsurj).trans ?_
    have hfin : #(ULift.{u} {s : Finset (Fin (n + 1)) // s ∈ L}) ≤ μ :=
      (Cardinal.mk_lt_aleph0 (α := ULift.{u} {s : Finset (Fin (n + 1)) // s ∈ L})).le.trans hμ0
    rw [Cardinal.mk_sigma]
    calc Cardinal.sum (fun s : ULift.{u} {s : Finset (Fin (n + 1)) // s ∈ L} =>
          #(X.piece s.down.1 s.down.2))
        = Cardinal.sum (fun _ : ULift.{u} {s : Finset (Fin (n + 1)) // s ∈ L} => μ) := by
          congr 1; funext s; rw [X.piece_card, hXu.2]
      _ = #(ULift.{u} {s : Finset (Fin (n + 1)) // s ∈ L}) * μ := Cardinal.sum_const' _ _
      _ ≤ μ * μ := mul_le_mul' hfin le_rfl
      _ = μ := Cardinal.mul_eq_self hμ0
  have hc : #(X.vertex Finset.univ).carrier = #Q := hcardQ.symm
  exact le_antisymm (hc ▸ hQle) hge

end
end AEC
end

/-! ### From infra_12_2_act_chain -/
section
/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:495-497
- step: (g) the alternating chain: at a level of countable cofinality, countable bounded exhaustions of both tops and alternating forward and backward steps give one matched family covering both tops, every finite part of which satisfies (15).
- excerpt: aec.tex 4786 "Since cf(µ) = ℵ0, choose countable bounded exhaustions of both tops and alternate these two steps so that both are covered."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION (refined Dec 15: the level hypotheses ls K + ℵ₀ < µ and t(κ) < µ for κ < µ were added, "sufficiently closed", so that diagrams of bounded stages and their finite parts are computed in the tops): piece of `infra_12_2_succ_active` (fewer-axis lifting on one common class `infra_12_2_act_fewer`, top cardinality `infra_12_2_act_card`, the empty match `infra_12_2_act_match_empty`, the forward step `infra_12_2_act_forward`, the backward step `infra_12_2_act_backward`, the alternating chain `infra_12_2_act_chain`, the union map `infra_12_2_act_unionmap` with atomic preservation `infra_12_2_act_atomic`, and the assembly); no hypothesis beyond `infra_12_2_succ_active`'s own.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_2_act_chain {K : AbstractElementaryClass.{u}} (SD : StableDiagram K) {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L} (h : PrescribedBoundaryIso K X Y)
    (μ : Cardinal.{u}) (hcof : Ordinal.cof μ.ord = ℵ₀) (hls : ls K + aleph0 < μ)
    (hclosed : ∀ κ < μ, SD.t κ < μ)
    (hX : #(X.vertex Finset.univ).carrier = μ) (hY : #(Y.vertex Finset.univ).carrier = μ)
    (h0 : BoundaryMatch SD h μ (PEmpty.elim : PEmpty.{u + 1} → _) PEmpty.elim)
    (hfwd : ∀ {α β : Type u} (a : α → (X.vertex Finset.univ).carrier)
      (b : α → (Y.vertex Finset.univ).carrier), #α < μ → BoundaryMatch SD h μ a b →
      ∀ v : β → (X.vertex Finset.univ).carrier, #β < μ →
        ∃ w : β → (Y.vertex Finset.univ).carrier,
          BoundaryMatch SD h μ (Sum.elim a v) (Sum.elim b w))
    (hbwd : ∀ {α β : Type u} (a : α → (X.vertex Finset.univ).carrier)
      (b : α → (Y.vertex Finset.univ).carrier), #α < μ → BoundaryMatch SD h μ a b →
      ∀ w : β → (Y.vertex Finset.univ).carrier, #β < μ →
        ∃ v : β → (X.vertex Finset.univ).carrier,
          BoundaryMatch SD h μ (Sum.elim a v) (Sum.elim b w)) :
    ∃ (ι : Type u) (a : ι → (X.vertex Finset.univ).carrier)
      (b : ι → (Y.vertex Finset.univ).carrier),
      Function.Surjective a ∧ Function.Surjective b ∧
        ∀ F : Set ι, F.Finite → BoundaryMatch SD h μ (fun i : F => a i) (fun i : F => b i) := by
  classical
  have hμ0 : aleph0 ≤ μ := (le_add_left le_rfl).trans hls.le
  -- t of a maximum is at most the maximum of the t's (t is monotone)
  have tmax : ∀ c d : Cardinal.{u}, SD.t (c ⊔ d) ≤ SD.t c ⊔ SD.t d := by
    intro c d
    rcases le_total c d with hcd | hcd
    · rw [sup_eq_right.2 hcd]; exact le_sup_right
    · rw [sup_eq_left.2 hcd]; exact le_sup_left
  -- restriction of the invariant (15) along a reindexing of a bounded match
  have restrict : ∀ {α α' : Type u} (a : α → (X.vertex Finset.univ).carrier)
      (b : α → (Y.vertex Finset.univ).carrier), #α < μ → BoundaryMatch SD h μ a b →
      ∀ ρ : α' → α, BoundaryMatch SD h μ (fun i => a (ρ i)) (fun i => b (ρ i)) := by
    intro α α' a b hα hab ρ γ occ hlt σ hσ hσinf hXσ hYσ
    have hγ : #γ < μ := (Cardinal.mk_le_of_injective Sum.inr_injective).trans_lt hlt
    have hαγ : #(α ⊕ γ) < μ := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]; exact add_lt_of_lt hμ0 hα hγ
    set σ1 := σ ⊔ #(α ⊕ γ) ⊔ (ls K + aleph0) with hσ1
    have h1σ : σ ≤ σ1 := le_sup_left.trans le_sup_left
    have h1αγ : #(α ⊕ γ) ≤ σ1 := le_sup_right.trans le_sup_left
    have h1ls : ls K + aleph0 ≤ σ1 := le_sup_right
    have ht1 : SD.t σ1 ≤ μ := by
      refine (tmax _ _).trans (sup_le ((tmax _ _).trans (sup_le ?_ (hclosed _ hαγ).le))
        (hclosed _ hls).le)
      rw [← hX]; exact hXσ
    have hX1 : SD.t σ1 ≤ Model.card (X.vertex Finset.univ) := by rw [Model.card, hX]; exact ht1
    have hY1 : SD.t σ1 ≤ Model.card (Y.vertex Finset.univ) := by rw [Model.card, hY]; exact ht1
    have H := hab occ hαγ σ1 h1αγ (hσinf.trans h1σ) hX1 hY1
    have H' := SD.same_relevel h1αγ (hσinf.trans h1σ) hσinf le_rfl h1σ
      ((le_add_right le_rfl).trans h1ls) (X.inK _) (Y.inK _) hX1 hY1 hX1 hY1 hXσ hYσ _ _ H hσ
      (Sum.map ρ id)
    convert H' using 2 <;> rename_i i <;> rcases i with i | i <;> rfl
  -- countable bounded exhaustions (cf µ = ℵ₀)
  have exhaust : ∀ (A : Type u), #A = μ →
      ∃ S : ℕ → Set A, (∀ k, #(S k) < μ) ∧ ∀ x, ∃ k, x ∈ S k := by
    intro A hA
    have hW : #(μ.ord.ToType) = μ := by simp
    obtain ⟨eA⟩ : Nonempty (A ≃ μ.ord.ToType) := Cardinal.eq.1 (hA.trans hW.symm)
    obtain ⟨s, hs, hscard⟩ := Order.exists_cof_eq μ.ord.ToType
    rw [Ordinal.cof_toType, hcof] at hscard
    have hsne : s.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      rintro rfl
      rw [Cardinal.mk_eq_zero] at hscard
      exact Cardinal.aleph0_ne_zero hscard.symm
    have hsc : s.Countable := Set.countable_coe_iff.1 (Cardinal.mk_le_aleph0_iff.1 hscard.le)
    obtain ⟨g, rfl⟩ := hsc.exists_eq_range hsne
    have htype : Ordinal.type (α := μ.ord.ToType) (· < ·) = (#(μ.ord.ToType)).ord := by
      rw [hW, Ordinal.type_toType]
    refine ⟨fun k => {x | eA x ≤ g k}, fun k => ?_, fun x => ?_⟩
    · have hIio : #(Set.Iio (g k)) < μ := by
        have := Cardinal.mk_Iio_lt (g k) htype.symm
        rwa [hW] at this
      have hIic : #(Set.Iic (g k)) < μ := by
        rw [← Set.Iio_insert]
        exact (Cardinal.mk_insert_le).trans_lt
          (add_lt_of_lt hμ0 hIio (Cardinal.one_lt_aleph0.trans_le hμ0))
      refine (Cardinal.mk_le_of_injective (f := fun x : {x | eA x ≤ g k} =>
        (⟨eA x.1, x.2⟩ : Set.Iic (g k))) ?_).trans_lt hIic
      intro x y hxy
      exact Subtype.ext (eA.injective (congrArg Subtype.val hxy))
    · obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hs (eA x)
      exact ⟨k, hk⟩
  obtain ⟨SX, hSX, hSXc⟩ := exhaust _ hX
  obtain ⟨SY, hSY, hSYc⟩ := exhaust _ hY
  -- the stages of the alternating chain
  let St := Σ α : Type u, {p : (α → (X.vertex Finset.univ).carrier) ×
    (α → (Y.vertex Finset.univ).carrier) // #α < μ ∧ BoundaryMatch SD h μ p.1 p.2}
  let fw : ∀ (s : St) (k : ℕ), SX k → (Y.vertex Finset.univ).carrier := fun s k =>
    Classical.choose (hfwd s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 (fun x : SX k => x.1) (hSX k))
  have hfw : ∀ (s : St) (k : ℕ), BoundaryMatch SD h μ (Sum.elim s.2.1.1 (fun x : SX k => x.1))
      (Sum.elim s.2.1.2 (fw s k)) := fun s k =>
    Classical.choose_spec (hfwd s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 (fun x : SX k => x.1) (hSX k))
  have hsz1 : ∀ (s : St) (k : ℕ), #(s.1 ⊕ SX k) < μ := fun s k => by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]; exact add_lt_of_lt hμ0 s.2.2.1 (hSX k)
  let bw : ∀ (s : St) (k : ℕ), SY k → (X.vertex Finset.univ).carrier := fun s k =>
    Classical.choose (hbwd _ _ (hsz1 s k) (hfw s k) (fun y : SY k => y.1) (hSY k))
  have hbw : ∀ (s : St) (k : ℕ), BoundaryMatch SD h μ
      (Sum.elim (Sum.elim s.2.1.1 (fun x : SX k => x.1)) (bw s k))
      (Sum.elim (Sum.elim s.2.1.2 (fw s k)) (fun y : SY k => y.1)) := fun s k =>
    Classical.choose_spec (hbwd _ _ (hsz1 s k) (hfw s k) (fun y : SY k => y.1) (hSY k))
  have hsz2 : ∀ (s : St) (k : ℕ), #((s.1 ⊕ SX k) ⊕ SY k) < μ := fun s k => by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]; exact add_lt_of_lt hμ0 (hsz1 s k) (hSY k)
  let next : St → ℕ → St := fun s k =>
    ⟨(s.1 ⊕ SX k) ⊕ SY k, ⟨(Sum.elim (Sum.elim s.2.1.1 (fun x : SX k => x.1)) (bw s k),
      Sum.elim (Sum.elim s.2.1.2 (fw s k)) (fun y : SY k => y.1)), hsz2 s k, hbw s k⟩⟩
  let s0 : St := ⟨PEmpty, ⟨(PEmpty.elim, PEmpty.elim), by rw [Cardinal.mk_eq_zero]; exact Cardinal.aleph0_pos.trans_le hμ0, h0⟩⟩
  let stage : ℕ → St := fun k => Nat.rec s0 (fun k s => next s k) k
  have hstage : ∀ k, stage (k + 1) = next (stage k) k := fun k => rfl
  -- lifting a coordinate to a later stage
  let up : ∀ {k m : ℕ}, k ≤ m → (stage k).1 → (stage m).1 := fun {k m} hkm =>
    Nat.leRecOn hkm (fun {j} x => (Sum.inl (Sum.inl x) : (stage (j + 1)).1))
  have hup : ∀ {k m : ℕ} (hkm : k ≤ m) (x : (stage k).1),
      (stage m).2.1.1 (up hkm x) = (stage k).2.1.1 x ∧
        (stage m).2.1.2 (up hkm x) = (stage k).2.1.2 x := by
    intro k m hkm
    induction m, hkm using Nat.le_induction with
    | base => intro x; simp [up, Nat.leRecOn_self]
    | succ m hkm ihm =>
      intro x
      have : up (Nat.le_succ_of_le hkm) x = (Sum.inl (Sum.inl (up hkm x)) : (stage (m + 1)).1) :=
        Nat.leRecOn_succ hkm _
      rw [this]
      exact ihm x
  let ι := Σ k : ℕ, (stage k).1
  refine ⟨ι, fun p => (stage p.1).2.1.1 p.2, fun p => (stage p.1).2.1.2 p.2, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨k, hk⟩ := hSXc x
    exact ⟨⟨k + 1, (Sum.inl (Sum.inr ⟨x, hk⟩) : (stage (k + 1)).1)⟩, rfl⟩
  · intro y
    obtain ⟨k, hk⟩ := hSYc y
    exact ⟨⟨k + 1, (Sum.inr ⟨y, hk⟩ : (stage (k + 1)).1)⟩, rfl⟩
  · intro F hF
    obtain ⟨M, hM⟩ : ∃ M, ∀ p ∈ F, p.1 ≤ M :=
      ⟨hF.toFinset.sup Sigma.fst, fun p hp => Finset.le_sup (f := Sigma.fst) (hF.mem_toFinset.2 hp)⟩
    have H : BoundaryMatch SD h μ (fun p : F => (stage M).2.1.1 (up (hM p.1 p.2) p.1.2))
        (fun p : F => (stage M).2.1.2 (up (hM p.1 p.2) p.1.2)) :=
      restrict (stage M).2.1.1 (stage M).2.1.2 (stage M).2.2.1 (stage M).2.2.2
        (fun p : F => up (hM p.1 p.2) p.1.2)
    have ha : (fun p : F => (stage p.1.1).2.1.1 p.1.2) =
        fun p : F => (stage M).2.1.1 (up (hM p.1 p.2) p.1.2) :=
      funext fun p => ((hup (hM p.1 p.2) p.1.2).1).symm
    have hb : (fun p : F => (stage p.1.1).2.1.2 p.1.2) =
        fun p : F => (stage M).2.1.2 (up (hM p.1 p.2) p.1.2) :=
      funext fun p => ((hup (hM p.1 p.2) p.1.2).2).symm
    show BoundaryMatch SD h μ (fun p : F => (stage p.1.1).2.1.1 p.1.2)
      (fun p : F => (stage p.1.1).2.1.2 p.1.2)
    rw [ha, hb]
    exact H

end
end AEC
end

/-! ### From infra_12_2_act_fewer -/
section
/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:424-427
- step: (a) the fewer-axis lifting classes, finitely many shapes, refined to one common eligible class.
- excerpt: aec.tex 4768 "Suppose the top is active and exact lifting is available on fewer axes. Refine the uniform levels for Lemma 12.3, the working packages, and the indicated one-dimensional layout bounds."; 4815 "For a fixed finite shape the dimension induction used only its finitely many proper restrictions."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_succ_active` (fewer-axis lifting on one common class `infra_12_2_act_fewer`, top cardinality `infra_12_2_act_card`, the empty match `infra_12_2_act_match_empty`, the forward step `infra_12_2_act_forward`, the backward step `infra_12_2_act_backward`, the alternating chain `infra_12_2_act_chain`, the union map `infra_12_2_act_unionmap` with atomic preservation `infra_12_2_act_atomic`, and the assembly); no hypothesis beyond `infra_12_2_succ_active`'s own.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_2_act_fewer {K : AbstractElementaryClass.{u}} (D : MinimalData K) (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ {L : Set (Finset (Fin m))}, Admissible m L →
      ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
        ∀ μ ∈ T, ExactBoundaryLiftingAt D m L μ) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, (∀ m < n + 1, ∀ L' : Set (Finset (Fin m)), Admissible m L' →
          ExactBoundaryLiftingAt D m L' μ) := by
  classical
  let P := Σ m : Fin (n + 1), {L' : Set (Finset (Fin m)) // Admissible m L'}
  choose T hT hlift using fun p : P => ih p.1.1 p.1.2 (L := p.2.1) p.2.2
  have key : ∀ s : Finset P, EligibleSubclass Set.univ (⋂ p ∈ s, T p) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · have hU : EligibleSubclass Set.univ (Set.univ : Set Cardinal.{u}) :=
        ⟨subset_rfl, fun κ => ⟨κ, le_rfl, trivial⟩, ⟨fun _ _ _ => trivial⟩⟩
      convert hU using 1
      simp
    · intro p s hp ihs
      rw [Finset.set_biInter_insert]
      exact (hT p).inter ihs
  haveI : Fintype P := Fintype.ofFinite P
  refine ⟨_, key Finset.univ, fun μ hμ m hm L' hL' => ?_⟩
  have hp := Set.mem_iInter₂.mp hμ ⟨⟨m, hm⟩, ⟨L', hL'⟩⟩ (Finset.mem_univ _)
  exact hlift _ μ hp

end
end AEC
end

/-! ### From infra_12_2_act_tclosed -/
section
/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:425-427
- step: the levels closed under the stable-diagram threshold t (every bounded tuple's diagram is computed below µ) form an eligible class.
- excerpt: aec.tex 4768 "Refine the uniform levels for Lemma 12.3, the working packages, and the indicated one-dimensional layout bounds."; 2773 "We retain the eligible-subclass hypothesis of Convention 5.3; every larger auxiliary sufficiently closed level below is chosen in its unbounded refined subclass"
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: added to the split of `infra_12_2_succ_active` because the alternating chain compares diagrams of bounded stages, which needs t(κ) < µ for every κ < µ ("sufficiently closed"); no hypothesis beyond `infra_12_2_succ_active`'s own.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_2_act_tclosed {K : AbstractElementaryClass.{u}} (SD : StableDiagram K) :
    EligibleSubclass Set.univ {μ : Cardinal.{u} | ∀ κ < μ, SD.t κ < μ} := by
  refine ⟨Set.subset_univ _, fun κ => ?_, ⟨fun f hf hmono => ?_⟩⟩
  · let g : ℕ → Cardinal.{u} := fun k => Nat.rec κ (fun _ c => Order.succ (c ⊔ SD.t c)) k
    have hg : ∀ k, g (k + 1) = Order.succ (g k ⊔ SD.t (g k)) := fun k => rfl
    refine ⟨⨆ k, g k, le_ciSup (f := g) bddAbove_of_small 0, ?_⟩
    intro c hc
    obtain ⟨k, hk⟩ := (lt_ciSup_iff bddAbove_of_small).1 hc
    calc SD.t c ≤ SD.t (g k) := SD.mono _ _ hk.le
      _ < g (k + 1) := by rw [hg]; exact le_sup_right.trans_lt (Order.lt_succ _)
      _ ≤ ⨆ k, g k := le_ciSup (f := g) bddAbove_of_small (k + 1)
  · intro c hc
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := (lt_csSup_iff bddAbove_of_small (Set.range_nonempty f)).1 hc
    exact (hf k c hk).trans_le (le_csSup bddAbove_of_small (Set.mem_range_self k))

end
end AEC
end

/-! ### From infra_12_2_fw_datum -/
section
/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:432-436
- step: (f1) the tiled datum: over the initial order J₀ there are tiles and buffers H_i × ℚ with H_i a well-order of cardinality µ, dense of size µ, the top-only tile of order type µ·µ, and the whole order of cardinality µ.
- excerpt: aec.tex 4770 "Choose each tile and buffer as H_i × Q, where H_i is a well-order of cardinality µ. In the top-only tile choose H_i of order type µ . µ; its µ consecutive intervals of order type µ give pairwise disjoint convex substrips of cardinality µ."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_act_forward` (tiled datum `infra_12_2_fw_datum`, presentation `infra_12_2_fw_present` with `infra_12_2_fw_present_transport`, unoccupied strip `infra_12_2_fw_strip`, local possibility `infra_12_2_fw_local`, padded placement at one test size `infra_12_2_fw_pad`, identification at the Lemma 12.5 bound `infra_12_2_fw_ident`, realization by Lemma 12.6 `infra_12_2_fw_realize`, and the assembly); no hypothesis beyond the forward step's own, except the outputs of the earlier steps of the same proof.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open Cardinal


end
end AEC
end

/-! ### From infra_12_2_fw_present_transport -/
section
/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:431-432
- step: (f2a) a tiled presentation transports along a pointed system isomorphism (bijective on every vertex) to the target system.
- excerpt: aec.tex 4770 "Use Proposition 11.6 and geometric categoricity to present the two systems by tiled presentations."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_act_forward` (tiled datum `infra_12_2_fw_datum`, presentation `infra_12_2_fw_present` with `infra_12_2_fw_present_transport`, unoccupied strip `infra_12_2_fw_strip`, local possibility `infra_12_2_fw_local`, padded placement at one test size `infra_12_2_fw_pad`, identification at the Lemma 12.5 bound `infra_12_2_fw_ident`, realization by Lemma 12.6 `infra_12_2_fw_realize`, and the assembly); no hypothesis beyond the forward step's own, except the outputs of the earlier steps of the same proof.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_2_fw_present_transport {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    (Tm : PointedOrderTemplate D) {n : ℕ} {L : Set (Finset (Fin n))} {σ : ActiveLabel L ↪ ℕ}
    (d : TiledOrders Tm.J₀ σ) {X Y : GeometricSystem K n L} {PX : X.IsPointed D}
    {PY : Y.IsPointed D} (f : PointedSystemMap PX PY) (hf : ∀ t, Function.Bijective (f.onVertex t))
    (pX : TiledPresentation Tm d PX) : Nonempty (TiledPresentation Tm d PY) := by
  classical
  let e : ∀ t, (X.vertex t).carrier ≃[K.τ] (Y.vertex t).carrier :=
    fun t => embeddingEquivOfSurjective (f.onVertex t) (hf t).2
  have he : ∀ t x, e t x = f.onVertex t x := fun t x => rfl
  have hsymm : ∀ t y, f.onVertex t ((e t).symm y) = y := fun t y => by
    rw [← he]; exact (e t).apply_symm_apply y
  refine ⟨{ iso := fun t => (pX.iso t).comp (e t).symm, comm := ?_, pointed := ?_ }⟩
  · intro s t hst y
    simp only [Language.Equiv.comp_apply]
    rw [← pX.comm hst]
    congr 1
    apply (hf t).1
    rw [hsymm]
    have H := congrArg (fun g => g ((e s).symm y)) (f.comm hst)
    simp only [Language.Embedding.comp_apply] at H
    rw [H, hsymm]
  · intro s a
    simp only [Language.Equiv.comp_apply]
    rw [← pX.pointed s a]
    congr 1
    apply (hf s).1
    rw [hsymm]
    have H := congrArg (fun g => g a) (f.pointed s)
    simp only [Language.Embedding.comp_apply] at H
    exact H.symm

end
end AEC
end

/-! ### From infra_12_2_fw_strip -/
section
/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:435-436
- step: (f3) unoccupied strip: in the top-only tile (order type µ·µ times ℚ) some convex substrip of cardinality µ avoids any given set of fewer than µ positions.
- excerpt: aec.tex 4770 "its µ consecutive intervals of order type µ give pairwise disjoint convex substrips of cardinality µ"; 4784 "All boundary supports avoid the top-only tile, and the old matched tuple has boundedly many supporting positions. Some convex substrip of cardinality µ in that tile avoids those positions as well."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_act_forward` (tiled datum `infra_12_2_fw_datum`, presentation `infra_12_2_fw_present` with `infra_12_2_fw_present_transport`, unoccupied strip `infra_12_2_fw_strip`, local possibility `infra_12_2_fw_local`, padded placement at one test size `infra_12_2_fw_pad`, identification at the Lemma 12.5 bound `infra_12_2_fw_ident`, realization by Lemma 12.6 `infra_12_2_fw_realize`, and the assembly); no hypothesis beyond the forward step's own, except the outputs of the earlier steps of the same proof.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open Cardinal Ordinal

theorem infra_12_2_fw_strip {J₀ : Type u} [LinearOrder J₀] {n : ℕ} {L : Set (Finset (Fin n))}
    {σ : ActiveLabel L ↪ ℕ} (d : TiledOrders J₀ σ) (htop : (Finset.univ : Finset (Fin n)) ∈ L)
    (μ : Cardinal.{u}) (hμ : aleph0 ≤ μ) (hd : d.HasTopOnlyTile htop μ)
    (P : Set (d.Vertex Finset.univ)) (hP : #P < μ) :
    ∃ V : Set (d.Vertex Finset.univ), V.OrdConnected ∧ #V = μ ∧ Disjoint V P ∧
      ∀ p ∈ V, d.tileOf p.1 = some (topSlot σ htop) := by
  classical
  obtain ⟨H, _, _, hty, ⟨φ⟩⟩ := hd
  -- the µ consecutive intervals of order type µ: H ≃ A ×ₗ A with A of order type µ (aec.tex 4770)
  let A : Type u := μ.ord.ToType
  have hA : #A = μ := Cardinal.mk_ord_toType μ
  have hAA : typeLT H = typeLT (A ×ₗ A) := by
    rw [hty, Ordinal.type_lt_prod_lex, Ordinal.type_toType]
  let θ : H ≃o A ×ₗ A := OrderIso.ofRelIsoLT (Ordinal.type_eq.1 hAA).some
  let i := topSlot σ htop
  let k : d.tile i → A := fun x => (ofLex (θ (ofLex (φ x)).1)).1
  have hk : Monotone k := by
    intro x y hxy
    have h1 : (ofLex (φ x)).1 ≤ (ofLex (φ y)).1 := Prod.Lex.monotone_fst _ _ (φ.monotone hxy)
    exact Prod.Lex.monotone_fst _ _ (θ.monotone h1)
  -- tile positions inside the whole order
  let g : d.tile i → d.Vertex Finset.univ :=
    fun x => ⟨TiledOrders.Pos.til i x, fun _ _ => Finset.subset_univ _⟩
  have hgle : ∀ x y, g x ≤ g y ↔ x ≤ y := by
    intro x y
    change @LE.le (J₀ ⊕ₗ Σₗ (j : SlotLabel σ), d.buffer j ⊕ₗ d.tile j) _
      (toLex (Sum.inr (toLex ⟨i, toLex (Sum.inr x)⟩)))
      (toLex (Sum.inr (toLex ⟨i, toLex (Sum.inr y)⟩))) ↔ x ≤ y
    rw [Sum.Lex.inr_le_inr_iff, Sigma.Lex.le_def]
    constructor
    · rintro (h | ⟨_, h⟩)
      · exact absurd h (lt_irrefl _)
      · exact Sum.Lex.inr_le_inr_iff.1 h
    · intro h
      exact Or.inr ⟨rfl, Sum.Lex.inr_le_inr_iff.2 h⟩
  have hginj : Function.Injective g := fun x y h =>
    le_antisymm ((hgle x y).1 h.le) ((hgle y x).1 h.ge)
  have hbet : ∀ (x y : d.tile i) (p : J₀ ⊕ₗ Σₗ (j : SlotLabel σ), d.buffer j ⊕ₗ d.tile j),
      toLex (Sum.inr (toLex ⟨i, toLex (Sum.inr x)⟩)) ≤ p →
      p ≤ toLex (Sum.inr (toLex ⟨i, toLex (Sum.inr y)⟩)) →
      ∃ z, p = toLex (Sum.inr (toLex ⟨i, toLex (Sum.inr z)⟩)) := by
    intro x y p hxp hpy
    obtain ⟨p, rfl⟩ := toLex.surjective p
    rcases p with j | q
    · exact absurd hxp Sum.Lex.not_inr_le_inl
    rw [Sum.Lex.inr_le_inr_iff] at hxp hpy
    obtain ⟨q, rfl⟩ := toLex.surjective q
    obtain ⟨j, s⟩ := q
    rw [Sigma.Lex.le_def] at hxp hpy
    have hji : j = i := by
      rcases hxp with h1 | ⟨h1, -⟩
      · rcases hpy with h2 | ⟨h2, -⟩
        · exact absurd (h1.trans h2) (lt_irrefl _)
        · exact h2
      · exact h1.symm
    subst hji
    rcases hxp with h1 | ⟨_, h1⟩
    · exact absurd h1 (lt_irrefl _)
    obtain ⟨s, rfl⟩ := toLex.surjective s
    rcases s with b | z
    · exact absurd h1 Sum.Lex.not_inr_le_inl
    · exact ⟨z, rfl⟩
  have hbetween : ∀ x y (r : d.Vertex Finset.univ), g x ≤ r → r ≤ g y → ∃ z, r = g z := by
    intro x y r hxr hry
    obtain ⟨z, hz⟩ := hbet x y r.1 hxr hry
    exact ⟨z, Subtype.ext hz⟩
  -- fewer than µ intervals are hit by the given positions
  let hit : Set A := k '' (g ⁻¹' P)
  have hhit : #hit < μ :=
    (Cardinal.mk_image_le.trans (Cardinal.mk_preimage_of_injective g P hginj)).trans_lt hP
  obtain ⟨a, ha⟩ : ∃ a, a ∉ hit := by
    by_contra hall
    have : hit = Set.univ := Set.eq_univ_of_forall fun x => not_not.1 fun h => hall ⟨x, h⟩
    rw [this, Cardinal.mk_univ, hA] at hhit
    exact lt_irrefl _ hhit
  let B : Set (d.tile i) := {x | k x = a}
  refine ⟨g '' B, ⟨?_⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ r ⟨hxr, hry⟩
    obtain ⟨z, rfl⟩ := hbetween x y r hxr hry
    refine ⟨z, ?_, rfl⟩
    have hx' : k x = a := hx
    have hy' : k y = a := hy
    have h1 := hk ((hgle z y).1 hry)
    have h2 := hk ((hgle x z).1 hxr)
    rw [hy'] at h1
    rw [hx'] at h2
    exact le_antisymm h1 h2
  · rw [Cardinal.mk_image_eq hginj]
    refine le_antisymm ?_ ?_
    · have hT : #(d.tile i) = μ := by
        rw [Cardinal.mk_congr φ.toEquiv]
        change #(H × ℚ) = μ
        rw [Cardinal.mk_prod, Cardinal.lift_uzero, Cardinal.mkRat, Cardinal.lift_aleph0]
        have hH : #H = μ := by
          have := congrArg Ordinal.card hty
          rw [Ordinal.card_type, Ordinal.card_mul, Cardinal.card_ord] at this
          rw [this]; exact Cardinal.mul_eq_self hμ
        rw [hH]; exact Cardinal.mul_aleph0_eq hμ
      exact hT ▸ Cardinal.mk_set_le B
    · rw [← hA]
      refine Cardinal.mk_le_of_injective (f := fun b : A => (⟨φ.symm (toLex (θ.symm (toLex (a, b)), 0)), ?_⟩ : B)) ?_
      · change k _ = a
        simp [k]
      · intro b b' hbb
        have := congrArg (fun x : B => (ofLex (θ (ofLex (φ x.1)).1)).2) hbb
        simpa using this
  · rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hxP
    exact ha ⟨x, hxP, hx⟩
  · rintro _ ⟨x, -, rfl⟩
    rfl

end
end AEC
end

/-! ### From infra_12_2_id_agree -/
section
/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:473-476
- step: (i5) two outputs with the placed comparison through a test size have the same natural diagram jointly with every boundary query of that size (they both have the joint K-diagram of the source tuple with the query).
- excerpt: aec.tex 4782 "Choose the test size at least the bound from Lemma 12.5, including the old tuple as fixed data. Any two such outputs agree on that bound, so the lemma identifies their full placed comparisons."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_fw_ident` (levels closed under the Lemma 12.5 bound `infra_12_2_id_levels`, the tiled order as Lemma 12.5's rationally tiled order `infra_12_2_id_bridge`, boundary occurrences as designated-part terms `infra_12_2_id_query_out`, designated-part terms as boundary occurrences `infra_12_2_id_query_in`, agreement of two outputs on a bounded query `infra_12_2_id_agree`, transfer of the prescribed value `infra_12_2_id_back`, and the assembly, which amalgamates the two enlargements over J and applies Lemma 12.5); no hypothesis beyond `infra_12_2_fw_ident`'s own, except the outputs of the earlier steps of the same proof.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_12_2_id_back -/
section
/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:476-479
- step: (i6) transfer of the prescribed value: if a second output has the placed comparison at a boundary query and the same natural diagram as the first jointly with it, the first output has the prescribed joint K-diagram there.
- excerpt: aec.tex 4782 "Fix one output. For any bounded query choose another output at a test size including that query; their equality proves that the fixed output also has the prescribed value there."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_fw_ident` (levels closed under the Lemma 12.5 bound `infra_12_2_id_levels`, the tiled order as Lemma 12.5's rationally tiled order `infra_12_2_id_bridge`, boundary occurrences as designated-part terms `infra_12_2_id_query_out`, designated-part terms as boundary occurrences `infra_12_2_id_query_in`, agreement of two outputs on a bounded query `infra_12_2_id_agree`, transfer of the prescribed value `infra_12_2_id_back`, and the assembly, which amalgamates the two enlargements over J and applies Lemma 12.5); no hypothesis beyond `infra_12_2_fw_ident`'s own, except the outputs of the earlier steps of the same proof.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_12_2_id_bridge -/
section
/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:434-441
- step: (i2) the top order of a rationally tiled datum is Lemma 12.5's order J₀ + Σ_{i<m} (H_i × ℚ) (tiles and buffers are the m tile labels), and the vertex orders of the proper faces are exactly its designated parts J_A for a finite family 𝒜.
- excerpt: aec.tex 4770 "Choose each tile and buffer as H_i × Q, where H_i is a well-order of cardinality µ. ... Every proper face is generated on the fixed point positions, all buffers, and its designated tiles, so its chosen representations omit the top-only tile. The finite family of these designated parts is exactly a parameter layout covered by Lemma 12.5."; 4726 "For well-orders H_i, put J = J_0 + Σ_{i<m} (H_i × Q), with lexicographic order on each product. For A ∈ A, let J_A consist of J_0 and the tiles whose labels belong to A."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_fw_ident` (levels closed under the Lemma 12.5 bound `infra_12_2_id_levels`, the tiled order as Lemma 12.5's rationally tiled order `infra_12_2_id_bridge`, boundary occurrences as designated-part terms `infra_12_2_id_query_out`, designated-part terms as boundary occurrences `infra_12_2_id_query_in`, agreement of two outputs on a bounded query `infra_12_2_id_agree`, transfer of the prescribed value `infra_12_2_id_back`, and the assembly, which amalgamates the two enlargements over J and applies Lemma 12.5); no hypothesis beyond `infra_12_2_fw_ident`'s own, except the outputs of the earlier steps of the same proof.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

namespace IdBridge

/-- Reindexing a lexicographic sigma along an order isomorphism of the index orders. -/
def reidx {ι ι' : Type*} [LinearOrder ι] [LinearOrder ι'] (e : ι ≃o ι') (C : ι' → Type u)
    [∀ i, LinearOrder (C i)] (z : Σₗ i, C (e i)) : Σₗ i', C i' :=
  toLex ⟨e (ofLex z).1, (ofLex z).2⟩

theorem reidx_strictMono {ι ι' : Type*} [LinearOrder ι] [LinearOrder ι'] (e : ι ≃o ι')
    (C : ι' → Type u) [∀ i, LinearOrder (C i)] : StrictMono (reidx e C) := by
  rintro ⟨i, x⟩ ⟨j, y⟩ (⟨_, _, h⟩ | ⟨_, _, h⟩)
  · exact Sigma.Lex.left _ _ (e.lt_iff_lt.mpr h)
  · exact Sigma.Lex.right _ _ h

theorem reidx_surjective {ι ι' : Type*} [LinearOrder ι] [LinearOrder ι'] (e : ι ≃o ι')
    (C : ι' → Type u) [∀ i, LinearOrder (C i)] : Function.Surjective (reidx e C) := by
  rintro ⟨i', y⟩
  obtain ⟨i, rfl⟩ := e.surjective i'
  exact ⟨toLex ⟨i, y⟩, rfl⟩

/-- The order isomorphism given by a strictly monotone surjection of linear orders. -/
noncomputable def isoOf {α β : Type*} [LinearOrder α] [Preorder β] (f : α → β) (hf : StrictMono f)
    (hs : Function.Surjective f) : α ≃o β :=
  { Equiv.ofBijective f ⟨hf.injective, hs⟩ with map_rel_iff' := hf.le_iff_le }

/-- `A ×ₗ ULift ℚ` read as `A × ℚ` (lexicographic). -/
def fiber {A : Type u} (x : A ×ₗ ULift.{u} ℚ) : Lex (A × ℚ) := toLex ((ofLex x).1, (ofLex x).2.down)

theorem fiber_strictMono {A : Type u} [LinearOrder A] : StrictMono (fiber (A := A)) := by
  intro x y h
  have h' : (ofLex x).1 < (ofLex y).1 ∨ (ofLex x).1 = (ofLex y).1 ∧ (ofLex x).2 < (ofLex y).2 :=
    Prod.Lex.lt_iff.mp h
  exact Prod.Lex.toLex_lt_toLex.mpr h'

theorem fiber_surjective {A : Type u} : Function.Surjective (fiber (A := A)) := by
  intro w
  exact ⟨toLex ((ofLex w).1, ULift.up (ofLex w).2), rfl⟩

variable {J₀ : Type u} [LinearOrder J₀] {n : ℕ} {L : Set (Finset (Fin n))} {σ' : ActiveLabel L ↪ ℕ}

/-- The well-order of the buffer (`false`) or of the tile (`true`) of a slot. -/
def HH (HB HT : SlotLabel σ' → Type u) (p : SlotLabel σ' × Bool) : Type u :=
  cond p.2 (HT p.1) (HB p.1)

instance instLinearOrderHH (HB HT : SlotLabel σ' → Type u) [∀ i, LinearOrder (HB i)]
    [∀ i, LinearOrder (HT i)] : ∀ p, LinearOrder (HH HB HT p)
  | (i, false) => inferInstanceAs (LinearOrder (HB i))
  | (i, true) => inferInstanceAs (LinearOrder (HT i))

instance instWellFoundedLTHH (HB HT : SlotLabel σ' → Type u) [∀ i, LinearOrder (HB i)]
    [∀ i, LinearOrder (HT i)] [∀ i, WellFoundedLT (HB i)] [∀ i, WellFoundedLT (HT i)] :
    ∀ p, WellFoundedLT (HH HB HT p)
  | (i, false) => inferInstanceAs (WellFoundedLT (HB i))
  | (i, true) => inferInstanceAs (WellFoundedLT (HT i))

/-- A position of the buffer or of the tile of a slot, from its `H × ℚ` coordinates. -/
def slotAux (d : TiledOrders J₀ σ') {HB HT : SlotLabel σ' → Type u} [∀ i, LinearOrder (HB i)]
    [∀ i, LinearOrder (HT i)] (eB : ∀ i, Lex (HB i × ℚ) ≃o d.buffer i)
    (eT : ∀ i, Lex (HT i × ℚ) ≃o d.tile i) :
    (q : SlotLabel σ' × Bool) → HH HB HT q ×ₗ ULift.{u} ℚ → Σₗ i : SlotLabel σ', (d.buffer i ⊕ₗ d.tile i)
  | (i, false), x => toLex ⟨i, toLex (Sum.inl (eB i (fiber (A := HB i) x)))⟩
  | (i, true), x => toLex ⟨i, toLex (Sum.inr (eT i (fiber (A := HT i) x)))⟩

/-- The slots `(label, buffer/tile)` in lexicographic order, read as positions. -/
def slotMap (d : TiledOrders J₀ σ') {HB HT : SlotLabel σ' → Type u} [∀ i, LinearOrder (HB i)]
    [∀ i, LinearOrder (HT i)] (eB : ∀ i, Lex (HB i × ℚ) ≃o d.buffer i)
    (eT : ∀ i, Lex (HT i × ℚ) ≃o d.tile i)
    (z : Σₗ p : Lex (SlotLabel σ' × Bool), HH HB HT (ofLex p) ×ₗ ULift.{u} ℚ) :
    Σₗ i : SlotLabel σ', (d.buffer i ⊕ₗ d.tile i) :=
  slotAux d eB eT (ofLex (ofLex z).1) (ofLex z).2

theorem slotMap_strictMono (d : TiledOrders J₀ σ') {HB HT : SlotLabel σ' → Type u}
    [∀ i, LinearOrder (HB i)] [∀ i, LinearOrder (HT i)] (eB : ∀ i, Lex (HB i × ℚ) ≃o d.buffer i)
    (eT : ∀ i, Lex (HT i × ℚ) ≃o d.tile i) : StrictMono (slotMap d eB eT) := by
  rintro ⟨⟨i, b⟩, x⟩ ⟨⟨i', b'⟩, x'⟩ (⟨_, _, hp⟩ | ⟨_, _, hx⟩)
  · rcases Prod.Lex.toLex_lt_toLex.mp hp with hi | ⟨hii, hb⟩
    · cases b <;> cases b' <;> exact Sigma.Lex.left _ _ hi
    · obtain rfl : i = i' := hii
      cases b <;> cases b'
      · exact absurd hb (lt_irrefl _)
      · exact Sigma.Lex.right _ _ (Sum.Lex.inl_lt_inr _ _)
      · exact absurd (show true < false from hb) (by decide)
      · exact absurd hb (lt_irrefl _)
  · cases b
    · exact Sigma.Lex.right _ _ (Sum.Lex.inl_lt_inl_iff.mpr
        ((eB i).lt_iff_lt.mpr (fiber_strictMono (A := HB i) hx)))
    · exact Sigma.Lex.right _ _ (Sum.Lex.inr_lt_inr_iff.mpr
        ((eT i).lt_iff_lt.mpr (fiber_strictMono (A := HT i) hx)))

theorem slotMap_surjective (d : TiledOrders J₀ σ') {HB HT : SlotLabel σ' → Type u}
    [∀ i, LinearOrder (HB i)] [∀ i, LinearOrder (HT i)] (eB : ∀ i, Lex (HB i × ℚ) ≃o d.buffer i)
    (eT : ∀ i, Lex (HT i × ℚ) ≃o d.tile i) : Function.Surjective (slotMap d eB eT) := by
  rintro ⟨i, y | y⟩
  · obtain ⟨w, hw⟩ := fiber_surjective (A := HB i) ((eB i).symm y)
    refine ⟨toLex ⟨toLex (i, false), w⟩, ?_⟩
    change toLex (⟨i, toLex (Sum.inl (eB i (fiber (A := HB i) w)))⟩ :
      Σ i : SlotLabel σ', (d.buffer i ⊕ₗ d.tile i)) = _
    rw [hw, OrderIso.apply_symm_apply]
    rfl
  · obtain ⟨w, hw⟩ := fiber_surjective (A := HT i) ((eT i).symm y)
    refine ⟨toLex ⟨toLex (i, true), w⟩, ?_⟩
    change toLex (⟨i, toLex (Sum.inr (eT i (fiber (A := HT i) w)))⟩ :
      Σ i : SlotLabel σ', (d.buffer i ⊕ₗ d.tile i)) = _
    rw [hw, OrderIso.apply_symm_apply]
    rfl

theorem tileOf_slotAux (d : TiledOrders J₀ σ') {HB HT : SlotLabel σ' → Type u}
    [∀ i, LinearOrder (HB i)] [∀ i, LinearOrder (HT i)] (eB : ∀ i, Lex (HB i × ℚ) ≃o d.buffer i)
    (eT : ∀ i, Lex (HT i × ℚ) ≃o d.tile i) (q : SlotLabel σ' × Bool)
    (y : HH HB HT q ×ₗ ULift.{u} ℚ) :
    d.tileOf (toLex (Sum.inr (slotAux d eB eT q y))) = if q.2 then some q.1 else none := by
  rcases q with ⟨i, b⟩
  cases b <;> rfl

end IdBridge

theorem infra_12_2_id_bridge {J₀ : Type u} [LinearOrder J₀] {n : ℕ} {L : Set (Finset (Fin n))}
    {σ' : ActiveLabel L ↪ ℕ} (d : TiledOrders J₀ σ') (μ : Cardinal.{u})
    (hd : d.IsRationallyTiledAt μ) :
    ∃ (m : ℕ) (𝒜 : Finset (Finset (Fin m))) (H : Fin m → Type u) (_ : ∀ i, LinearOrder (H i))
      (_ : ∀ i, WellFoundedLT (H i)) (φ : d.Vertex Finset.univ ≃o TiledOrder J₀ H),
      (∀ s : Finset (Fin n), s ≠ Finset.univ → ∃ A ∈ 𝒜,
        ∀ p : d.Vertex s, φ (d.incl (Finset.subset_univ s) p) ∈ TiledOrder.part A) ∧
      (∀ A ∈ 𝒜, ∃ s : Finset (Fin n), s ≠ Finset.univ ∧
        ∀ x ∈ TiledOrder.part A, ∃ p : d.Vertex s, φ (d.incl (Finset.subset_univ s) p) = x) := by
  classical
  choose HB linB wfB hB using fun i => (hd i).2
  choose HT linT wfT hT using fun i => (hd i).1
  let eB : ∀ i, Lex (HB i × ℚ) ≃o d.buffer i := fun i => (hB i).2.some.symm
  let eT : ∀ i, Lex (HT i × ℚ) ≃o d.tile i := fun i => (hT i).2.some.symm
  haveI : Finite (SlotLabel σ') := Subtype.finite
  haveI : Fintype (SlotLabel σ') := Fintype.ofFinite _
  let idx := Fintype.orderIsoFinOfCardEq (Lex (SlotLabel σ' × Bool)) rfl
  let m := Fintype.card (Lex (SlotLabel σ' × Bool))
  let H : Fin m → Type u := fun j => IdBridge.HH HB HT (ofLex (idx j))
  let C : Lex (SlotLabel σ' × Bool) → Type u := fun p => IdBridge.HH HB HT (ofLex p) ×ₗ ULift.{u} ℚ
  let S : (Σₗ j : Fin m, H j ×ₗ ULift.{u} ℚ) ≃o (Σₗ i : SlotLabel σ', (d.buffer i ⊕ₗ d.tile i)) :=
    (IdBridge.isoOf _ (IdBridge.reidx_strictMono idx C)
      (IdBridge.reidx_surjective idx C)).trans
    (IdBridge.isoOf _ (IdBridge.slotMap_strictMono d eB eT)
      (IdBridge.slotMap_surjective d eB eT))
  let Ψ : TiledOrder J₀ H ≃o d.Pos := OrderIso.sumLexCongr (OrderIso.refl J₀) S
  let V : d.Pos ≃o d.Vertex Finset.univ :=
    IdBridge.isoOf (fun p => (⟨p, fun i _ => Finset.subset_univ _⟩ : d.Vertex _))
      (fun a b h => h) (fun q => ⟨q.1, rfl⟩)
  let φ : d.Vertex Finset.univ ≃o TiledOrder J₀ H := (Ψ.trans V).symm
  have hφs : ∀ x, ((φ.symm x : d.Vertex Finset.univ)).1 = Ψ x := fun x => rfl
  have htile0 : ∀ j0 : J₀, d.tileOf (Ψ (toLex (Sum.inl j0))) = none := fun j0 => rfl
  have htile1 : ∀ w : Σₗ j : Fin m, H j ×ₗ ULift.{u} ℚ, d.tileOf (Ψ (toLex (Sum.inr w))) =
      if (ofLex (idx (ofLex w).1)).2 then some (ofLex (idx (ofLex w).1)).1 else none := fun w =>
    IdBridge.tileOf_slotAux d eB eT (ofLex (idx (ofLex w).1)) (ofLex w).2
  let A : Finset (Fin n) → Finset (Fin m) := fun s =>
    Finset.univ.filter (fun j : Fin m => (ofLex (idx j)).2 = true → (ofLex (idx j)).1.1 ⊆ s)
  have hR : ∀ s x, d.Retained s (Ψ x) ↔ x ∈ TiledOrder.part (J₀ := J₀) (H := H) (A s) := by
    intro s x
    unfold TiledOrders.Retained TiledOrder.part
    simp only [Set.mem_ofPred_eq]
    induction x using Lex.rec with | h x => ?_
    rcases x with j0 | w
    · rw [htile0]
      constructor
      · intro _ p hp
        exact absurd hp Sum.inl_ne_inr
      · intro _ i hi
        cases hi
    · rw [htile1]
      constructor
      · intro hL p hp
        obtain rfl : w = p := Sum.inr_injective hp
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hc => hL _ ?_⟩
        rw [ite_eq_left hc]
      · intro hR i hi
        have hm := (Finset.mem_filter.1 (hR w rfl)).2
        by_cases hc : (ofLex (idx (ofLex w).1)).2 = true
        · rw [ite_eq_left hc] at hi
          obtain rfl := Option.some_injective _ hi
          exact hm hc
        · rw [ite_eq_right hc] at hi
          cases hi
  refine ⟨m, (Finset.univ.filter (fun s : Finset (Fin n) => s ≠ Finset.univ)).image A, H,
    fun j => IdBridge.instLinearOrderHH HB HT _, fun j => IdBridge.instWellFoundedLTHH HB HT _, φ,
    ?_, ?_⟩
  · intro s hs
    refine ⟨A s, Finset.mem_image_of_mem _ (by simpa using hs), fun p => ?_⟩
    have e : Ψ (φ (d.incl (Finset.subset_univ s) p)) = p.1 := by
      rw [← hφs, OrderIso.symm_apply_apply]
      rfl
    exact (hR s _).1 (e ▸ p.2)
  · intro A' hA'
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hA'
    refine ⟨s, by simpa using hs, fun x hx => ⟨⟨Ψ x, (hR s x).2 hx⟩, ?_⟩⟩
    have e : d.incl (Finset.subset_univ s) ⟨Ψ x, (hR s x).2 hx⟩ = φ.symm x :=
      Subtype.ext (hφs x).symm
    rw [e, OrderIso.apply_symm_apply]

end
end AEC
end

/-! ### From infra_12_2_id_levels -/
section
/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:231-234
- step: (i1) levels: an eligible class of levels above a given cardinal, closed under the diagram threshold and under a given cardinal bound in two arguments (the testing bound of Lemma 12.5).
- excerpt: aec.tex 4728 "There is a monotone cardinal bound g_A(σ, τ), depending also on E and J_0, with the following property whenever |J| = µ and µ is a sufficiently closed level above the input cardinals, |J_0|, and this bound."; 4770 "Use its testing bound for this layout in the following placement and realization arguments."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_fw_ident` (levels closed under the Lemma 12.5 bound `infra_12_2_id_levels`, the tiled order as Lemma 12.5's rationally tiled order `infra_12_2_id_bridge`, boundary occurrences as designated-part terms `infra_12_2_id_query_out`, designated-part terms as boundary occurrences `infra_12_2_id_query_in`, agreement of two outputs on a bounded query `infra_12_2_id_agree`, transfer of the prescribed value `infra_12_2_id_back`, and the assembly, which amalgamates the two enlargements over J and applies Lemma 12.5); no hypothesis beyond `infra_12_2_fw_ident`'s own, except the outputs of the earlier steps of the same proof.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_2_id_levels (K : AbstractElementaryClass.{u}) (SD : StableDiagram K)
    (g : Cardinal.{u} → Cardinal.{u} → Cardinal.{u}) (c : Cardinal.{u}) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧ ∀ μ ∈ T, c < μ ∧
      (∀ σ, σ < μ → SD.t σ < μ) ∧ ∀ σ τ, σ < μ → τ < μ → g σ τ < μ := by
  classical
  let rr : Cardinal.{u} → Cardinal.{u} := fun c' => ⨆ p : Set.Iic c' × Set.Iic c', g p.1.1 p.2.1
  have hrr : ∀ {c' σ τ : Cardinal.{u}}, σ ≤ c' → τ ≤ c' → g σ τ ≤ rr c' := fun {c' σ τ} hσ hτ =>
    le_ciSup (f := fun p : Set.Iic c' × Set.Iic c' => g p.1.1 p.2.1) bddAbove_of_small
      (⟨σ, hσ⟩, ⟨τ, hτ⟩)
  refine ⟨{μ | c < μ ∧ (∀ σ, σ < μ → SD.t σ < μ) ∧ ∀ σ τ, σ < μ → τ < μ → g σ τ < μ},
    ⟨Set.subset_univ _, fun κ => ?_, ⟨fun f hf hmono => ?_⟩⟩, fun μ hμ => hμ⟩
  · let G : ℕ → Cardinal.{u} := fun k =>
      Nat.rec (Order.succ (max κ c)) (fun _ x => Order.succ (max (max x (SD.t x)) (rr x))) k
    have hG : ∀ k, G (k + 1) = Order.succ (max (max (G k) (SD.t (G k))) (rr (G k))) :=
      fun k => rfl
    have hGmono : Monotone G := monotone_nat_of_le_succ fun k => by
      rw [hG]; exact (le_max_left _ _).trans ((le_max_left _ _).trans (Order.le_succ _))
    have hle : ∀ k, G k ≤ ⨆ k, G k := fun k => le_ciSup (f := G) bddAbove_of_small k
    have hex : ∀ x, x < ⨆ k, G k → ∃ k, x < G k := fun x hx =>
      (lt_ciSup_iff bddAbove_of_small).1 hx
    refine ⟨⨆ k, G k, ((le_max_left κ c).trans (Order.le_succ _)).trans (hle 0),
      ((le_max_right κ c).trans_lt (Order.lt_succ _)).trans_le (hle 0), fun x hx => ?_,
      fun σ τ hσμ hτμ => ?_⟩
    · obtain ⟨k, hk⟩ := hex x hx
      calc SD.t x ≤ SD.t (G k) := SD.mono _ _ hk.le
        _ < G (k + 1) := by
          rw [hG]; exact ((le_max_right _ _).trans (le_max_left _ _)).trans_lt (Order.lt_succ _)
        _ ≤ _ := hle (k + 1)
    · obtain ⟨k1, hk1⟩ := hex σ hσμ
      obtain ⟨k2, hk2⟩ := hex τ hτμ
      have h1 : σ ≤ G (max k1 k2) := hk1.le.trans (hGmono (le_max_left _ _))
      have h2 : τ ≤ G (max k1 k2) := hk2.le.trans (hGmono (le_max_right _ _))
      calc g σ τ ≤ rr (G (max k1 k2)) := hrr h1 h2
        _ < G (max k1 k2 + 1) := by
          rw [hG]; exact (le_max_right _ _).trans_lt (Order.lt_succ _)
        _ ≤ _ := hle (max k1 k2 + 1)
  · have hle : ∀ k, f k ≤ sSup (Set.range f) := fun k =>
      le_csSup bddAbove_of_small (Set.mem_range_self k)
    have hex : ∀ x, x < sSup (Set.range f) → ∃ k, x < f k := fun x hx => by
      obtain ⟨_, ⟨k, rfl⟩, hk⟩ := (lt_csSup_iff bddAbove_of_small (Set.range_nonempty f)).1 hx
      exact ⟨k, hk⟩
    refine ⟨(hf 0).1.trans_le (hle 0), fun x hx => ?_, fun σ τ hσμ hτμ => ?_⟩
    · obtain ⟨k, hk⟩ := hex x hx
      exact ((hf k).2.1 x hk).trans_le (hle k)
    · obtain ⟨k1, hk1⟩ := hex σ hσμ
      obtain ⟨k2, hk2⟩ := hex τ hτμ
      have hm : Monotone f := hmono.monotone
      exact ((hf (max k1 k2)).2.2 σ τ (hk1.trans_le (hm (le_max_left _ _)))
        (hk2.trans_le (hm (le_max_right _ _)))).trans_le (hle _)

end
end AEC
end

/-! ### From infra_12_2_id_query_in -/
section
/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:439-441
- step: (i4) every term of a designated part J_A that is the vertex order of a proper face, read in the top, is the transport along h of a boundary occurrence.
- excerpt: aec.tex 4770 "The finite family of these designated parts is exactly a parameter layout covered by Lemma 12.5."; 4778 "Prescribe its joint comparisons with B⁺ by transport along h"
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_fw_ident` (levels closed under the Lemma 12.5 bound `infra_12_2_id_levels`, the tiled order as Lemma 12.5's rationally tiled order `infra_12_2_id_bridge`, boundary occurrences as designated-part terms `infra_12_2_id_query_out`, designated-part terms as boundary occurrences `infra_12_2_id_query_in`, agreement of two outputs on a bounded query `infra_12_2_id_agree`, transfer of the prescribed value `infra_12_2_id_back`, and the assembly, which amalgamates the two enlargements over J and applies Lemma 12.5); no hypothesis beyond `infra_12_2_fw_ident`'s own, except the outputs of the earlier steps of the same proof.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_2_id_query_in {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    (Tm : PointedOrderTemplate D) {n : ℕ} {L : Set (Finset (Fin n))} {σ' : ActiveLabel L ↪ ℕ}
    (d : TiledOrders Tm.J₀ σ') {X Y : GeometricSystem K n L} {PY : Y.IsPointed D}
    (h : PrescribedBoundaryIso K X Y) (pY : TiledPresentation Tm d PY) {m : ℕ}
    {H : Fin m → Type u} [∀ i, LinearOrder (H i)] (φ : d.Vertex Finset.univ ≃o TiledOrder Tm.J₀ H)
    (s : Finset (Fin n)) (hs : s ≠ Finset.univ) (A : Finset (Fin m))
    (hA : ∀ x ∈ TiledOrder.part A, ∃ p : d.Vertex s, φ (d.incl (Finset.subset_univ s) p) = x)
    (r : SupportTerm Tm.E.lab Tm.E.arity ↥(TiledOrder.part (J₀ := Tm.J₀) (H := H) A)) :
    ∃ x : (X.vertex s).carrier,
      Tm.E.realize (SupportTerm.along
          ((OrderEmbedding.subtype _).trans φ.symm.toOrderEmbedding) r) =
        pY.iso Finset.univ (Y.le (Finset.subset_univ s) (h.onFace s hs x)) := by
  classical
  have hpos : ∀ k, ∃ p : d.Vertex s, φ (d.incl (Finset.subset_univ s) p) = (r.pos k).1 :=
    fun k => hA _ (r.pos k).2
  choose P hP using hpos
  have hPmono : StrictMono P := by
    intro k l hkl
    have h1 := r.increasing hkl
    have h2 : φ (d.incl (Finset.subset_univ s) (P k)) < φ (d.incl (Finset.subset_univ s) (P l)) := by
      rw [hP, hP]; exact h1
    exact (d.incl (Finset.subset_univ s)).lt_iff_lt.mp (φ.lt_iff_lt.mp h2)
  let r' : SupportTerm Tm.E.lab Tm.E.arity (d.Vertex s) := ⟨r.label, P, hPmono⟩
  obtain ⟨y, hy⟩ : ∃ y, pY.iso s y = Tm.E.realize r' :=
    ⟨(pY.iso s).symm (Tm.E.realize r'), by simp⟩
  obtain ⟨x, hx⟩ : ∃ x, h.onFace s hs x = y := ⟨(h.onFace s hs).symm y, by simp⟩
  refine ⟨x, ?_⟩
  have e : SupportTerm.along ((OrderEmbedding.subtype _).trans φ.symm.toOrderEmbedding) r =
      SupportTerm.along (d.incl (Finset.subset_univ s)) r' := by
    refine SupportTerm.ext_of_label_eq rfl (fun a => ?_)
    show φ.symm (r.pos a).1 = d.incl (Finset.subset_univ s) (P a)
    rw [← hP a]
    simp
  rw [e, ← Tm.E.realize_along, ← hy, ← hx]
  exact (pY.comm _ _).symm

end
end AEC
end

/-! ### From infra_12_2_id_query_out -/
section
/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:437-439
- step: (i3) every boundary occurrence of the target, read in the top through the tiled presentation, is represented by a term of a designated part J_A whose vertex order contains the face's.
- excerpt: aec.tex 4770 "Every proper face is generated on the fixed point positions, all buffers, and its designated tiles, so its chosen representations omit the top-only tile."; 4728 "Let B be the union of the designated term sets E(J_A), with the term representations inherited from E. Occurrences may retain their designated-part tags."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_fw_ident` (levels closed under the Lemma 12.5 bound `infra_12_2_id_levels`, the tiled order as Lemma 12.5's rationally tiled order `infra_12_2_id_bridge`, boundary occurrences as designated-part terms `infra_12_2_id_query_out`, designated-part terms as boundary occurrences `infra_12_2_id_query_in`, agreement of two outputs on a bounded query `infra_12_2_id_agree`, transfer of the prescribed value `infra_12_2_id_back`, and the assembly, which amalgamates the two enlargements over J and applies Lemma 12.5); no hypothesis beyond `infra_12_2_fw_ident`'s own, except the outputs of the earlier steps of the same proof.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_2_id_query_out {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    (Tm : PointedOrderTemplate D) {n : ℕ} {L : Set (Finset (Fin n))} {σ' : ActiveLabel L ↪ ℕ}
    (d : TiledOrders Tm.J₀ σ') {X Y : GeometricSystem K n L} {PY : Y.IsPointed D}
    (h : PrescribedBoundaryIso K X Y) (pY : TiledPresentation Tm d PY) {m : ℕ}
    {H : Fin m → Type u} [∀ i, LinearOrder (H i)] (φ : d.Vertex Finset.univ ≃o TiledOrder Tm.J₀ H)
    (s : Finset (Fin n)) (hs : s ≠ Finset.univ) (A : Finset (Fin m))
    (hA : ∀ p : d.Vertex s, φ (d.incl (Finset.subset_univ s) p) ∈ TiledOrder.part A)
    (x : (X.vertex s).carrier) :
    ∃ r : SupportTerm Tm.E.lab Tm.E.arity ↥(TiledOrder.part (J₀ := Tm.J₀) (H := H) A),
      Tm.E.realize (SupportTerm.along
          ((OrderEmbedding.subtype _).trans φ.symm.toOrderEmbedding) r) =
        pY.iso Finset.univ (Y.le (Finset.subset_univ s) (h.onFace s hs x)) := by
  classical
  obtain ⟨r', hr'⟩ := Tm.E.realize_surjective (pY.iso s (h.onFace s hs x))
  let f : d.Vertex s ↪o ↥(TiledOrder.part (J₀ := Tm.J₀) (H := H) A) :=
    { toFun := fun p => ⟨φ (d.incl (Finset.subset_univ s) p), hA p⟩
      inj' := fun p q hpq => (d.incl _).injective (φ.injective (congrArg Subtype.val hpq))
      map_rel_iff' := by
        intro p q
        show φ (d.incl _ p) ≤ φ (d.incl _ q) ↔ p ≤ q
        exact φ.le_iff_le.trans (d.incl _).le_iff_le }
  refine ⟨SupportTerm.along f r', ?_⟩
  have e : SupportTerm.along ((OrderEmbedding.subtype _).trans φ.symm.toOrderEmbedding)
      (SupportTerm.along f r') = SupportTerm.along (d.incl (Finset.subset_univ s)) r' := by
    rw [SupportTerm.along_trans]
    congr 1
    ext p
    exact φ.symm_apply_apply _
  rw [e, ← Tm.E.realize_along, hr']
  exact (pY.comm _ _).symm

end
end AEC
end

/-! ### From infra_12_2_inactive_points -/
section
/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:66-70
- step: the point set of a vertex is the image of the point set of the vertex at its largest active lower label (pieces below t lie below that label; relative closedness, Theorem 10.5).
- excerpt: aec.tex 4680 "If the top label is inactive, let u be the largest active label. It is a proper subset of the axis set, and the top vertex is $ X_{u}.$ Every vertex is the vertex at its largest active lower label, which is contained in u. Thus the map at u already gives all the comparisons in question."; 5196 "All these ranks are at least $\gamma $, so Corollary 10.10 shows that the same formula gives \(\|X_t\|\). It also shows that an inactive vertex equals $ X\_{a\_L(t)}$."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): the point-set hypothesis of Corollary 10.10's no-growth clause for the inclusion of the vertex at the largest active lower label.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal



end
end AEC
end

/-! ### From infra_12_2_pad_compact -/
section
/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:466-473
- step: (p3) Lemma 6.4's padded clause over a parameter set of an order presentation: if every bounded list of parameters has a locally possible prescription (realized in E(I) itself), coherently given by fixed terms, one placement over I realizes all prescriptions through the test size κ.
- excerpt: aec.tex 4782 "Apply Lemma 6.4 to the chosen boundary parameter set, keeping the old tuple fixed. The underlying E-order need not be well-ordered, so use its padded-order clause with the coherent locally possible prescriptions on every bounded subset. For each bounded desired test size, closure under the full profile-count recursion in that lemma supplies a placement in an enlargement of this E-order realizing all prescriptions through that size."; aec.tex 2593 "Let P be any chosen parameter set in a well-ordered presentation, with one fixed term representation for each parameter. ... For a padded order that need not be well-ordered, it suffices instead to have locally possible coherent prescriptions on every bounded subset and closure under the profile-count growth used in the proof. The conclusion then holds simultaneously at any one specified bounded test size."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_fw_pad` (levels closed under the profile-count recursion `infra_12_2_pad_levels`, local possibility read as natural diagrams over the target's E-order `infra_12_2_pad_local`, Lemma 6.4's padded clause over the boundary parameter set `infra_12_2_pad_compact`, the placed comparison from natural diagrams `infra_12_2_pad_match`, and the assembly); no hypothesis beyond `infra_12_2_fw_pad`'s own.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_2_pad_compact {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    (E : OrderPresentation K) (D : StableDiagram K)
    {I : Type u} [LinearOrder I] [Nonempty I] {A ζ : Type u}
    (rep r : A → SupportTerm E.lab E.arity I) (x0 : ζ → SupportTerm E.lab E.arity I)
    (σ b κ : Cardinal.{u}) (hσinf : aleph0 ≤ σ) (hζ : #ζ ≤ σ) (hb : aleph0 ≤ b)
    (hσκ : σ ≤ κ) (hbκ : b ≤ κ) (hlab : #E.lab ≤ κ)
    (hloc : ∀ {β : Type u}, #β ≤ infra_69_pad_recursion σ b κ (Order.succ σ).ord →
      ∀ p : β → A, ∃ c : ζ → SupportTerm E.lab E.arity I,
        E.NatDiagAll D (Sum.elim x0 (fun j => r (p j))) (Sum.elim c (fun j => rep (p j)))) :
    ∃ P : Placement E.lab E.arity I ζ, ∀ {β : Type u}, #β ≤ κ → ∀ p : β → A,
      E.NatDiagAll D (P.joint (fun j => rep (p j))) (Sum.elim x0 (fun j => r (p j))) := by
  classical
  let R := E.natPlacementRel D
  let q : ∀ {β : Type u}, #β ≤ infra_69_pad_recursion σ b κ (Order.succ σ).ord → (β → A) →
      ζ ⊕ β → SupportTerm E.lab E.arity I :=
    fun hβ p => Sum.elim (Classical.choose (hloc hβ p)) (fun j => rep (p j))
  have hq : ∀ {β : Type u} (hβ : #β ≤ infra_69_pad_recursion σ b κ (Order.succ σ).ord) (p : β → A),
      R.R (Sum.elim x0 (fun j => r (p j))) (q hβ p) := fun hβ p => Classical.choose_spec (hloc hβ p)
  obtain ⟨P, hP⟩ := R.padded_compact_placement rep σ b κ hσinf hζ hb hσκ hbκ hlab q
    (fun {β β'} hβ hβ' p ι => by
      have h1 : R.R (Sum.elim x0 (fun j => r (p (ι j)))) (fun i => q hβ p (Sum.map id ι i)) :=
        R.trans _ _ _ (OrderPresentation.NatDiagAll.of_realize_eq _ _ (by rintro (i | i) <;> rfl))
          (R.reindex _ _ (Sum.map id ι) (hq hβ p))
      exact R.trans _ _ _ (R.symm _ _ h1) (hq hβ' (fun j => p (ι j))))
    (fun {β} hβ p => by
      let P0 : Placement E.lab E.arity I ζ :=
        { J := I, f := (OrderIso.refl I).toOrderEmbedding, z := Classical.choose (hloc hβ p) }
      refine ⟨P0, ?_⟩
      refine OrderPresentation.NatDiagAll.of_realize_eq _ _ ?_
      rintro (i | j)
      · rfl
      · show E.realize (SupportTerm.along (OrderIso.refl I).toOrderEmbedding (rep (p j))) = _
        rw [SupportTerm.along_refl]; rfl)
  exact ⟨P, fun {β} hβ p => R.trans _ _ _ (hP hβ p) (R.symm _ _ (hq (hβ.trans (infra_69_pad_recursion_ge_start σ b κ _)) p))⟩

end
end AEC
end

/-! ### From infra_12_2_pad_levels -/
section
/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:466-473
- step: (p1) levels: an eligible class of levels µ > LS(K), ℵ₀ closed under the diagram threshold t and under the σ⁺ profile-count recursion of Lemma 6.4 at every bounded σ and test size.
- excerpt: aec.tex 4782 "Apply Lemma 6.4 to the chosen boundary parameter set, keeping the old tuple fixed. The underlying E-order need not be well-ordered, so use its padded-order clause with the coherent locally possible prescriptions on every bounded subset. For each bounded desired test size, closure under the full profile-count recursion in that lemma supplies a placement in an enlargement of this E-order realizing all prescriptions through that size."; aec.tex 2593 "For a padded order that need not be well-ordered, it suffices instead to have locally possible coherent prescriptions on every bounded subset and closure under the profile-count growth used in the proof."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_fw_pad` (levels closed under the profile-count recursion `infra_12_2_pad_levels`, local possibility read as natural diagrams over the target's E-order `infra_12_2_pad_local`, Lemma 6.4's padded clause over the boundary parameter set `infra_12_2_pad_compact`, the placed comparison from natural diagrams `infra_12_2_pad_match`, and the assembly); no hypothesis beyond `infra_12_2_fw_pad`'s own.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_2_pad_levels (K : AbstractElementaryClass.{u}) (SD : StableDiagram K) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧ ∀ μ ∈ T, ls K < μ ∧ aleph0 < μ ∧
      (∀ σ, σ < μ → SD.t σ < μ) ∧
      ∀ σ κ, aleph0 ≤ σ → σ < μ → κ < μ →
        infra_69_pad_recursion_closed σ (max (ls K) aleph0) κ μ := by
  classical
  let bb : Cardinal.{u} := max (ls K) aleph0
  let rr : Cardinal.{u} → Cardinal.{u} := fun c =>
    ⨆ p : Set.Iic c × Set.Iic c, infra_69_pad_recursion p.1.1 bb p.2.1 (Order.succ p.1.1).ord
  have hrr : ∀ {c σ κ : Cardinal.{u}}, σ ≤ c → κ ≤ c →
      infra_69_pad_recursion σ bb κ (Order.succ σ).ord ≤ rr c := fun {c σ κ} hσ hκ =>
    le_ciSup (f := fun p : Set.Iic c × Set.Iic c =>
      infra_69_pad_recursion p.1.1 bb p.2.1 (Order.succ p.1.1).ord) bddAbove_of_small (⟨σ, hσ⟩, ⟨κ, hκ⟩)
  refine ⟨{μ | ls K < μ ∧ aleph0 < μ ∧ (∀ σ, σ < μ → SD.t σ < μ) ∧
      ∀ σ κ, aleph0 ≤ σ → σ < μ → κ < μ → infra_69_pad_recursion_closed σ bb κ μ},
    ⟨Set.subset_univ _, fun κ => ?_, ⟨fun f hf hmono => ?_⟩⟩, fun μ hμ => hμ⟩
  · let g : ℕ → Cardinal.{u} := fun k =>
      Nat.rec (Order.succ (max κ bb)) (fun _ c => Order.succ (max (max c (SD.t c)) (rr c))) k
    have hg : ∀ k, g (k + 1) = Order.succ (max (max (g k) (SD.t (g k))) (rr (g k))) := fun k => rfl
    have hgmono : Monotone g := monotone_nat_of_le_succ fun k => by
      rw [hg]; exact (le_max_left _ _).trans ((le_max_left _ _).trans (Order.le_succ _))
    have hle : ∀ k, g k ≤ ⨆ k, g k := fun k => le_ciSup (f := g) bddAbove_of_small k
    have hex : ∀ c, c < ⨆ k, g k → ∃ k, c < g k := fun c hc => (lt_ciSup_iff bddAbove_of_small).1 hc
    have h0 : bb < ⨆ k, g k := ((le_max_right κ bb).trans_lt (Order.lt_succ _)).trans_le (hle 0)
    refine ⟨⨆ k, g k, ((le_max_left κ bb).trans (Order.le_succ _)).trans (hle 0), ?_⟩
    refine ⟨(le_max_left _ _).trans_lt h0, (le_max_right _ _).trans_lt h0, fun c hc => ?_,
      fun σ κ' hσ hσμ hκμ => ?_⟩
    · obtain ⟨k, hk⟩ := hex c hc
      calc SD.t c ≤ SD.t (g k) := SD.mono _ _ hk.le
        _ < g (k + 1) := by
          rw [hg]; exact ((le_max_right _ _).trans (le_max_left _ _)).trans_lt (Order.lt_succ _)
        _ ≤ _ := hle (k + 1)
    · obtain ⟨k1, hk1⟩ := hex σ hσμ
      obtain ⟨k2, hk2⟩ := hex κ' hκμ
      have h1 : σ ≤ g (max k1 k2) := hk1.le.trans (hgmono (le_max_left _ _))
      have h2 : κ' ≤ g (max k1 k2) := hk2.le.trans (hgmono (le_max_right _ _))
      show infra_69_pad_recursion σ bb κ' (Order.succ σ).ord < _
      calc infra_69_pad_recursion σ bb κ' (Order.succ σ).ord ≤ rr (g (max k1 k2)) := hrr h1 h2
        _ < g (max k1 k2 + 1) := by rw [hg]; exact (le_max_right _ _).trans_lt (Order.lt_succ _)
        _ ≤ _ := hle (max k1 k2 + 1)
  · have hle : ∀ k, f k ≤ sSup (Set.range f) := fun k =>
      le_csSup bddAbove_of_small (Set.mem_range_self k)
    have hex : ∀ c, c < sSup (Set.range f) → ∃ k, c < f k := fun c hc => by
      obtain ⟨_, ⟨k, rfl⟩, hk⟩ := (lt_csSup_iff bddAbove_of_small (Set.range_nonempty f)).1 hc
      exact ⟨k, hk⟩
    refine ⟨(hf 0).1.trans_le (hle 0), (hf 0).2.1.trans_le (hle 0), fun c hc => ?_,
      fun σ κ' hσ hσμ hκμ => ?_⟩
    · obtain ⟨k, hk⟩ := hex c hc
      exact ((hf k).2.2.1 c hk).trans_le (hle k)
    · obtain ⟨k1, hk1⟩ := hex σ hσμ
      obtain ⟨k2, hk2⟩ := hex κ' hκμ
      have hm : Monotone f := hmono.monotone
      exact ((hf (max k1 k2)).2.2.2 σ κ' hσ (hk1.trans_le (hm (le_max_left _ _)))
        (hk2.trans_le (hm (le_max_right _ _)))).trans_le (hle _)

end
end AEC
end

/-! ### From infra_12_2_pad_local -/
section
/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:457-459
- step: (p2) local possibility read in the E-order: for each bounded list of boundary parameters and old coordinates, the local possibility hypothesis gives terms over J whose joint natural diagram with the parameters' representing terms equals that of the representing terms of the source tuple with the source parameters.
- excerpt: aec.tex 4778 "Prescribe its joint comparisons with B⁺ by transport along h, and prescribe the actual values a⁺ for the old coordinates."; aec.tex 4782 "Apply Lemma 6.4 to the chosen boundary parameter set, keeping the old tuple fixed. The underlying E-order need not be well-ordered, so use its padded-order clause with the coherent locally possible prescriptions on every bounded subset. For each bounded desired test size, closure under the full profile-count recursion in that lemma supplies a placement in an enlargement of this E-order realizing all prescriptions through that size."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_fw_pad` (levels closed under the profile-count recursion `infra_12_2_pad_levels`, local possibility read as natural diagrams over the target's E-order `infra_12_2_pad_local`, Lemma 6.4's padded clause over the boundary parameter set `infra_12_2_pad_compact`, the placed comparison from natural diagrams `infra_12_2_pad_match`, and the assembly); no hypothesis beyond `infra_12_2_fw_pad`'s own.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_2_pad_local (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (SD : StableDiagram K) (Tm : PointedOrderTemplate D) {n : ℕ}
    {L : Set (Finset (Fin n))} {σ' : ActiveLabel L ↪ ℕ} (d : TiledOrders Tm.J₀ σ')
    (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
    (h : PrescribedBoundaryIso K X Y) (pX : TiledPresentation Tm d PX) (pY : TiledPresentation Tm d PY)
    {α β : Type u} (a : α → (X.vertex Finset.univ).carrier) (v : β → (X.vertex Finset.univ).carrier)
    (repX : (X.vertex Finset.univ).carrier → SupportTerm Tm.E.lab Tm.E.arity (d.Vertex Finset.univ))
    (hrepX : ∀ x, Tm.E.realize (repX x) = pX.iso Finset.univ x)
    (rep : (Σ s : {s : Finset (Fin n) // s ≠ Finset.univ}, (X.vertex s.1).carrier) ⊕ α → SupportTerm Tm.E.lab Tm.E.arity (d.Vertex Finset.univ))
    (hrep : ∀ o, Tm.E.realize (rep (Sum.inl o)) =
      pY.iso Finset.univ (Y.le (Finset.subset_univ _) (h.onFace o.1.1 o.1.2 o.2)))
    (b : α → (Y.vertex Finset.univ).carrier) (rb : α → SupportTerm Tm.E.lab Tm.E.arity (d.Vertex Finset.univ))
    (hrb : ∀ i, Tm.E.realize (rb i) = pY.iso Finset.univ (b i)) (hrepr : ∀ i, rep (Sum.inr i) = rb i)
    (μ : Cardinal.{u}) (hμ0 : aleph0 < μ) (ht : ∀ σ, σ < μ → SD.t σ < μ)
    (hls : ls K < μ) (hcard : #(d.Vertex Finset.univ) = μ)
    (hloc : ∀ {γ : Type u} (occ : γ → (Σ s : {s : Finset (Fin n) // s ≠ Finset.univ}, (X.vertex s.1).carrier)), #((α ⊕ β) ⊕ γ) < μ →
          ∃ c : β → (Y.vertex Finset.univ).carrier,
            ∀ (σ : Cardinal.{u}) (hσ : #((α ⊕ β) ⊕ γ) ≤ σ) (hσinf : aleph0 ≤ σ)
              (hX : SD.t σ ≤ Model.card (X.vertex Finset.univ))
              (hY : SD.t σ ≤ Model.card (Y.vertex Finset.univ)),
              SD.same hσ (X.inK Finset.univ) (Y.inK Finset.univ) hX hY
                (Sum.elim (Sum.elim a v) (fun i => X.le (Finset.subset_univ _) (occ i).2))
                (Sum.elim (Sum.elim b c) (fun i => Y.le (Finset.subset_univ _) (h.onFace (occ i).1.1 (occ i).1.2 (occ i).2)))) :
    ∀ {γ : Type u} (p : γ → (Σ s : {s : Finset (Fin n) // s ≠ Finset.univ}, (X.vertex s.1).carrier) ⊕ α), #((α ⊕ β) ⊕ γ) < μ →
      ∃ c : α ⊕ β → SupportTerm Tm.E.lab Tm.E.arity (d.Vertex Finset.univ),
        Tm.E.NatDiagAll SD
          (Sum.elim (fun i => repX (Sum.elim a v i))
            (fun j => repX (Sum.elim (fun o => X.le (Finset.subset_univ _) o.2) a (p j))))
          (Sum.elim c (fun j => rep (p j))) := by
  classical
  intro γ p hp
  let I := d.Vertex Finset.univ
  -- the boundary entries of the list
  let γ₀ := {j : γ // (p j).isLeft = true}
  let occ : γ₀ → (Σ s : {s : Finset (Fin n) // s ≠ Finset.univ}, (X.vertex s.1).carrier) :=
    fun j => Sum.getLeft (p j.1) j.2
  have hγ₀ : #((α ⊕ β) ⊕ γ₀) < μ :=
    (mk_le_of_injective (f := Sum.map id Subtype.val)
      (Sum.map_injective.2 ⟨Function.injective_id, Subtype.val_injective⟩)).trans_lt hp
  obtain ⟨c, hc⟩ := hloc occ hγ₀
  -- cardinalities: both tops are presented by E(J), of size µ
  have hEc : Model.card (Tm.E.obj I) = μ := orderPresentation_obj_card Tm.E hcard hls.le hμ0.le
  have hXc : Model.card (X.vertex Finset.univ) = μ :=
    (Cardinal.mk_congr (pX.iso Finset.univ).toEquiv).trans hEc
  have hYc : Model.card (Y.vertex Finset.univ) = μ :=
    (Cardinal.mk_congr (pY.iso Finset.univ).toEquiv).trans hEc
  let σ₀ : Cardinal.{u} := max #((α ⊕ β) ⊕ γ₀) aleph0
  have hσ₀μ : σ₀ < μ := max_lt hγ₀ hμ0
  have htσ : SD.t σ₀ ≤ μ := (ht σ₀ hσ₀μ).le
  have hs := hc σ₀ (le_max_left _ _) (le_max_right _ _) (hXc ▸ htσ) (hYc ▸ htσ)
  have hME : K.Mem (Tm.E.obj I) := orderPresentation_obj_mem Tm.E I
  have hEt : SD.t σ₀ ≤ Model.card (Tm.E.obj I) := hEc ▸ htσ
  -- transport both lists into E(J)
  let XL := Sum.elim (Sum.elim a v) (fun i => X.le (Finset.subset_univ _) (occ i).2)
  let YL := Sum.elim (Sum.elim b c) (fun i => Y.le (Finset.subset_univ _)
    (h.onFace (occ i).1.1 (occ i).1.2 (occ i).2))
  have hsX := SD.of_strong (le_max_left _ _) (X.inK _) hME (hXc ▸ htσ) hEt XL
    (fun k => (pX.iso Finset.univ).toEmbedding (XL k)) (pX.iso Finset.univ).toEmbedding (le_max_right _ _) (strong_of_equiv K _ (X.inK _))
    (fun _ => rfl)
  have hsY := SD.of_strong (le_max_left _ _) (Y.inK _) hME (hYc ▸ htσ) hEt YL
    (fun k => (pY.iso Finset.univ).toEmbedding (YL k)) (pY.iso Finset.univ).toEmbedding (le_max_right _ _) (strong_of_equiv K _ (Y.inK _))
    (fun _ => rfl)
  have hsE := SD.trans _ hME (X.inK _) hME hEt (hXc ▸ htσ) hEt _ _ _
    (SD.symm _ (X.inK _) hME _ _ _ _ hsX) (SD.trans _ (X.inK _) (Y.inK _) hME _ _ hEt _ _ _ hs hsY)
  choose cT hcT using fun j => Tm.E.realize_surjective (pY.iso Finset.univ (c j))
  let L1 : (α ⊕ β) ⊕ γ₀ → SupportTerm Tm.E.lab Tm.E.arity I :=
    Sum.elim (fun i => repX (Sum.elim a v i)) (fun j => repX (X.le (Finset.subset_univ _) (occ j).2))
  let L2 : (α ⊕ β) ⊕ γ₀ → SupportTerm Tm.E.lab Tm.E.arity I :=
    Sum.elim (Sum.elim rb cT) (fun j => rep (Sum.inl (occ j)))
  have hL : SD.same (le_max_left _ _) hME hME hEt hEt (fun k => Tm.E.realize (L1 k))
      (fun k => Tm.E.realize (L2 k)) := by
    have e1 : (fun k => Tm.E.realize (L1 k)) = fun k => (pX.iso Finset.univ).toEmbedding
        ((Sum.elim (Sum.elim a v) (fun i => X.le (Finset.subset_univ _) (occ i).2)) k) := by
      funext k; rcases k with (i | i) | j <;> simp [L1, hrepX]
    have e2 : (fun k => Tm.E.realize (L2 k)) = fun k => (pY.iso Finset.univ).toEmbedding
        ((Sum.elim (Sum.elim b c) (fun i => Y.le (Finset.subset_univ _)
          (h.onFace (occ i).1.1 (occ i).1.2 (occ i).2))) k) := by
      funext k; rcases k with (i | i) | j <;> simp [L2, hrb, hcT, hrep]
    rw [e1, e2]; exact hsE
  have hN : Tm.E.NatDiagAll SD L1 L2 :=
    OrderPresentation.NatDiagAll.of_one (le_max_right _ _)
      (sameNaturalDiagram_of_D_same Tm.E SD (le_max_left _ _) L1 L2 hEt hME hL)
  -- reindex: old coordinates among the parameters point to the old tuple
  let ι : (α ⊕ β) ⊕ γ → (α ⊕ β) ⊕ γ₀ := Sum.elim Sum.inl (fun j =>
    if hj : (p j).isLeft = true then Sum.inr ⟨j, hj⟩
    else Sum.inl (Sum.inl (Sum.getRight (p j) (by cases hq : p j <;> simp_all))))
  have hN' := (Tm.E.natPlacementRel SD).reindex L1 L2 ι hN
  refine ⟨Sum.elim rb cT, ?_⟩
  have h1 : ∀ k, Tm.E.realize (Sum.elim (fun i => repX (Sum.elim a v i))
      (fun j => repX (Sum.elim (fun o => X.le (Finset.subset_univ _) o.2) a (p j))) k) =
      Tm.E.realize (L1 (ι k)) := by
    rintro (i | j)
    · rfl
    · by_cases hj : (p j).isLeft = true
      · have hpj : p j = Sum.inl (Sum.getLeft (p j) hj) := (Sum.inl_getLeft _ hj).symm
        simp only [ι, Sum.elim_inr, hj, ↓reduceDIte, L1]
        exact congrArg (fun x => Tm.E.realize (repX (Sum.elim (fun o => X.le (Finset.subset_univ _) o.2) a x))) hpj
      · have hr : (p j).isRight = true := by cases hq : p j <;> simp_all
        have hpj : p j = Sum.inr (Sum.getRight (p j) hr) := (Sum.inr_getRight _ hr).symm
        simp only [ι, Sum.elim_inr, hj, ↓reduceDIte, L1]
        exact congrArg (fun x => Tm.E.realize (repX (Sum.elim (fun o => X.le (Finset.subset_univ _) o.2) a x))) hpj
  have h2 : ∀ k, Tm.E.realize (L2 (ι k)) =
      Tm.E.realize (Sum.elim (Sum.elim rb cT) (fun j => rep (p j)) k) := by
    rintro (i | j)
    · rfl
    · by_cases hj : (p j).isLeft = true
      · have hpj : p j = Sum.inl (Sum.getLeft (p j) hj) := (Sum.inl_getLeft _ hj).symm
        simp only [ι, Sum.elim_inr, hj, ↓reduceDIte, L2]
        exact (congrArg (fun x => Tm.E.realize (rep x)) hpj).symm
      · have hr : (p j).isRight = true := by cases hq : p j <;> simp_all
        have hpj : p j = Sum.inr (Sum.getRight (p j) hr) := (Sum.inr_getRight _ hr).symm
        simp only [ι, Sum.elim_inr, hj, ↓reduceDIte, L2]
        show Tm.E.realize (rb _) = _
        rw [← hrepr]
        exact congrArg (fun x => Tm.E.realize (rep x)) hpj.symm
  exact (Tm.E.natPlacementRel SD).trans _ _ _ (OrderPresentation.NatDiagAll.of_realize_eq _ _ h1)
    ((Tm.E.natPlacementRel SD).trans _ _ _ hN' (OrderPresentation.NatDiagAll.of_realize_eq _ _ h2))

end
end AEC
end

/-! ### From infra_12_2_pad_match -/
section
/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:466-473
- step: (p4) the placed comparison from natural diagrams: if, for every boundary query of size at most κ, the placed tuple with the query's representing terms has the natural diagram of the representing terms of the source tuple with the source query, then the placed tuple has the prescribed placed comparison through κ.
- excerpt: aec.tex 4782 "Apply Lemma 6.4 to the chosen boundary parameter set, keeping the old tuple fixed. The underlying E-order need not be well-ordered, so use its padded-order clause with the coherent locally possible prescriptions on every bounded subset. For each bounded desired test size, closure under the full profile-count recursion in that lemma supplies a placement in an enlargement of this E-order realizing all prescriptions through that size."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_fw_pad` (levels closed under the profile-count recursion `infra_12_2_pad_levels`, local possibility read as natural diagrams over the target's E-order `infra_12_2_pad_local`, Lemma 6.4's padded clause over the boundary parameter set `infra_12_2_pad_compact`, the placed comparison from natural diagrams `infra_12_2_pad_match`, and the assembly); no hypothesis beyond `infra_12_2_fw_pad`'s own.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_2_pad_match (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (SD : StableDiagram K) (Tm : PointedOrderTemplate D) {n : ℕ}
    {L : Set (Finset (Fin n))} {σ' : ActiveLabel L ↪ ℕ} (d : TiledOrders Tm.J₀ σ')
    (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
    (h : PrescribedBoundaryIso K X Y) (pX : TiledPresentation Tm d PX) (pY : TiledPresentation Tm d PY)
    {α β : Type u} (a : α → (X.vertex Finset.univ).carrier) (v : β → (X.vertex Finset.univ).carrier)
    (repX : (X.vertex Finset.univ).carrier → SupportTerm Tm.E.lab Tm.E.arity (d.Vertex Finset.univ))
    (hrepX : ∀ x, Tm.E.realize (repX x) = pX.iso Finset.univ x)
    (rep : (Σ s : {s : Finset (Fin n) // s ≠ Finset.univ}, (X.vertex s.1).carrier) ⊕ α → SupportTerm Tm.E.lab Tm.E.arity (d.Vertex Finset.univ))
    (hrep : ∀ o, Tm.E.realize (rep (Sum.inl o)) =
      pY.iso Finset.univ (Y.le (Finset.subset_univ _) (h.onFace o.1.1 o.1.2 o.2)))
    (μ : Cardinal.{u}) {Jstar : Type u} [LinearOrder Jstar] [Nonempty Jstar]
    (incl : d.Vertex Finset.univ ↪o Jstar)
    (zStar : α ⊕ β → SupportTerm Tm.E.lab Tm.E.arity Jstar) (κ : Cardinal.{u})
    (H : ∀ {γ : Type u} (occ : γ → (Σ s : {s : Finset (Fin n) // s ≠ Finset.univ}, (X.vertex s.1).carrier)), #γ ≤ κ → #((α ⊕ β) ⊕ γ) < μ →
      Tm.E.NatDiagAll SD
        (Sum.elim zStar (fun j => SupportTerm.along incl (rep (Sum.inl (occ j)))))
        (Sum.elim (fun i => repX (Sum.elim a v i))
          (fun j => repX (X.le (Finset.subset_univ _) (occ j).2)))) :
    PlacedMatch SD h μ Tm.E incl (pY.iso Finset.univ) (Sum.elim a v) zStar κ := by
  intro γ occ rq hrq hγ hlt σ hσ hσinf hX hJ
  have N0 := H occ hγ hlt
  have N1 : Tm.E.NatDiagAll SD (Sum.elim zStar (fun j => SupportTerm.along incl (rq j)))
      (Sum.elim (fun i => repX (Sum.elim a v i))
        (fun j => repX (X.le (Finset.subset_univ _) (occ j).2))) :=
    (Tm.E.natPlacementRel SD).trans _ _ _ (OrderPresentation.NatDiagAll.of_realize_eq _ _ (by
      rintro (i | j)
      · rfl
      · show Tm.E.realize (SupportTerm.along incl (rq j)) =
          Tm.E.realize (SupportTerm.along incl (rep (Sum.inl (occ j))))
        rw [← Tm.E.realize_along, ← Tm.E.realize_along, hrq j, hrep])) N0
  have hEc : Model.card (Tm.E.obj (d.Vertex Finset.univ)) = Model.card (X.vertex Finset.univ) :=
    (Cardinal.mk_congr (pX.iso Finset.univ).toEquiv).symm
  have hEt : SD.t σ ≤ Model.card (Tm.E.obj (d.Vertex Finset.univ)) := hEc ▸ hX
  have hME := orderPresentation_obj_mem Tm.E (d.Vertex Finset.univ)
  have S1 := (N1 σ hσinf hσ).same hσinf hJ hEt (orderPresentation_obj_mem Tm.E Jstar) hME
  let xs := Sum.elim (Sum.elim a v) (fun i => X.le (Finset.subset_univ _) (occ i).2)
  have S2 := SD.of_strong hσ (X.inK _) hME hX hEt xs
    (fun k => (pX.iso Finset.univ).toEmbedding (xs k)) (pX.iso Finset.univ).toEmbedding hσinf
    (strong_of_equiv K _ (X.inK _)) (fun _ => rfl)
  have e : (fun k => (pX.iso Finset.univ).toEmbedding (xs k)) = fun k => Tm.E.realize
      (Sum.elim (fun i => repX (Sum.elim a v i))
        (fun j => repX (X.le (Finset.subset_univ _) (occ j).2)) k) := by
    funext k; rcases k with i | j <;> simp [xs, hrepX]
  rw [e] at S2
  exact SD.trans hσ (X.inK _) hME _ hX hEt hJ _ _ _ S2 (SD.symm hσ _ hME hJ hEt _ _ S1)

end
end AEC
end

/-! ### From infra_12_2_rl_layout -/
section
/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:437-439
- step: (r1) the boundary layout: every boundary occurrence, read in the target top, has a representing term whose positions lie in its face's vertex order, hence outside the top-only tile.
- excerpt: aec.tex 4770 "Every proper face is generated on the fixed point positions, all buffers, and its designated tiles, so its chosen representations omit the top-only tile."; 4784 "All boundary supports avoid the top-only tile"
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_fw_realize` (representing terms of the boundary occurrences avoiding the top-only tile `infra_12_2_rl_layout`, the testing bound of Lemma 12.5 for this layout `infra_12_2_rl_bound`, the K-diagram match (15) from the realized placement `infra_12_2_rl_match`, and the assembly, which applies Lemma 12.6 to the strip); no hypothesis beyond `infra_12_2_fw_realize`'s own, except the outputs of the earlier steps of the same proof.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_2_rl_layout {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    (Tm : PointedOrderTemplate D) {n : ℕ} {L : Set (Finset (Fin n))} {σ' : ActiveLabel L ↪ ℕ}
    (htop : (Finset.univ : Finset (Fin n)) ∈ L) (d : TiledOrders Tm.J₀ σ')
    {X Y : GeometricSystem K n L} {PY : Y.IsPointed D} (h : PrescribedBoundaryIso K X Y)
    (pY : TiledPresentation Tm d PY) :
    ∃ q0 : (Σ s : {s : Finset (Fin n) // s ≠ Finset.univ}, (X.vertex s.1).carrier) → SupportTerm Tm.E.lab Tm.E.arity (d.Vertex Finset.univ),
      (∀ o, Tm.E.realize (q0 o) =
        pY.iso Finset.univ (Y.le (Finset.subset_univ _) (h.onFace o.1.1 o.1.2 o.2))) ∧
      ∀ o k, d.tileOf ((q0 o).pos k).1 ≠ some (topSlot σ' htop) := by
  classical
  have hrep : ∀ o : (Σ s : {s : Finset (Fin n) // s ≠ Finset.univ}, (X.vertex s.1).carrier),
      ∃ r : SupportTerm Tm.E.lab Tm.E.arity (d.Vertex o.1.1),
        Tm.E.realize r = pY.iso o.1.1 (h.onFace o.1.1 o.1.2 o.2) :=
    fun o => Tm.E.realize_surjective _
  choose r hr using hrep
  refine ⟨fun o => SupportTerm.along (d.incl (Finset.subset_univ o.1.1)) (r o), fun o => ?_,
    fun o k hk => ?_⟩
  · rw [← Tm.E.realize_along, hr]
    exact (pY.comm _ _).symm
  · have hret : (topSlot σ' htop).1 ⊆ o.1.1 := ((r o).pos k).2 (topSlot σ' htop) hk
    exact o.1.2 (Finset.univ_subset_iff.mp hret)

end
end AEC
end

/-! ### From infra_12_2_rl_match -/
section
/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:489-491
- step: (r3) the realized tuple satisfies (15): a tuple of E(J) retaining the old representations and having the natural diagram of the placement jointly with every bounded boundary query, read in the target top through the tiled presentation, satisfies (15) for the larger tuple.
- excerpt: aec.tex 4784 "It realizes the placed comparison by a tuple v⁺ inside the actual target, retaining a⁺ and satisfying (15) for the larger tuple."; 4776 "D^K(a⁻, b) = D^K(a⁺, h(b)) for every bounded occurrence-tagged b in B⁻. (15)"
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_fw_realize` (representing terms of the boundary occurrences avoiding the top-only tile `infra_12_2_rl_layout`, the testing bound of Lemma 12.5 for this layout `infra_12_2_rl_bound`, the K-diagram match (15) from the realized placement `infra_12_2_rl_match`, and the assembly, which applies Lemma 12.6 to the strip); no hypothesis beyond `infra_12_2_fw_realize`'s own, except the outputs of the earlier steps of the same proof.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_2_rl_match {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    {D : MinimalData K} (SD : StableDiagram K) (Tm : PointedOrderTemplate D) {n : ℕ}
    {L : Set (Finset (Fin n))} {σ' : ActiveLabel L ↪ ℕ} (d : TiledOrders Tm.J₀ σ')
    {X Y : GeometricSystem K n L} {PY : Y.IsPointed D} (h : PrescribedBoundaryIso K X Y)
    (pY : TiledPresentation Tm d PY) (μ : Cardinal.{u}) (hω : aleph0 < μ) {α β : Type u}
    (a : α → (X.vertex Finset.univ).carrier) (b : α → (Y.vertex Finset.univ).carrier)
    (v : β → (X.vertex Finset.univ).carrier)
    (rb : α → SupportTerm Tm.E.lab Tm.E.arity (d.Vertex Finset.univ))
    (hrb : ∀ i, Tm.E.realize (rb i) = pY.iso Finset.univ (b i))
    {Jstar : Type u} [LinearOrder Jstar] [Nonempty Jstar] (incl : d.Vertex Finset.univ ↪o Jstar)
    (zStar : α ⊕ β → SupportTerm Tm.E.lab Tm.E.arity Jstar)
    (hpl : PlacedMatch SD h μ Tm.E incl (pY.iso Finset.univ) (Sum.elim a v) zStar μ)
    (q0 : (Σ s : {s : Finset (Fin n) // s ≠ Finset.univ}, (X.vertex s.1).carrier) → SupportTerm Tm.E.lab Tm.E.arity (d.Vertex Finset.univ))
    (hq0 : ∀ o, Tm.E.realize (q0 o) =
      pY.iso Finset.univ (Y.le (Finset.subset_univ _) (h.onFace o.1.1 o.1.2 o.2)))
    (z : α ⊕ β → SupportTerm Tm.E.lab Tm.E.arity (d.Vertex Finset.univ))
    (hzold : ∀ i, SupportTerm.along incl (z (Sum.inl i)) = SupportTerm.along incl (rb i))
    (hz : ∀ {ι : Type u} (q : ι → (Σ s : {s : Finset (Fin n) // s ≠ Finset.univ}, (X.vertex s.1).carrier)) (κ : Cardinal.{u})
      (hq : #((α ⊕ β) ⊕ ι) ≤ κ), aleph0 ≤ κ → κ < μ →
        SameNaturalDiagram K Tm.E SD κ hq (Sum.elim z (fun k => q0 (q k)))
          (Sum.elim zStar (fun k => SupportTerm.along incl (q0 (q k))))) :
    BoundaryMatch SD h μ (Sum.elim a v)
      (Sum.elim b (fun j => (pY.iso Finset.univ).symm (Tm.E.realize (z (Sum.inr j))))) := by
  intro γ occ hlt σ hσ hσinf hX hY
  have hMJ := orderPresentation_obj_mem Tm.E (d.Vertex Finset.univ)
  have hMJs := orderPresentation_obj_mem Tm.E Jstar
  have hEc : Model.card (Tm.E.obj (d.Vertex Finset.univ)) = Model.card (Y.vertex Finset.univ) :=
    (Cardinal.mk_congr (pY.iso Finset.univ).toEquiv).symm
  have hJ : SD.t σ ≤ Model.card (Tm.E.obj (d.Vertex Finset.univ)) := hEc ▸ hY
  have hJs : SD.t σ ≤ Model.card (Tm.E.obj Jstar) :=
    hJ.trans (Cardinal.mk_le_of_injective (Tm.E.map incl).injective)
  have hγ : #γ ≤ μ := ((Cardinal.mk_le_of_injective Sum.inr_injective).trans_lt hlt).le
  have S1 := hpl occ (fun i => q0 (occ i)) (fun i => hq0 (occ i)) hγ hlt σ hσ hσinf hX hJs
  have hκ : #((α ⊕ β) ⊕ γ) ⊔ aleph0 < μ := max_lt hlt hω
  have N0 := hz occ _ le_sup_left le_sup_right hκ
  have N1 := OrderPresentation.NatDiagAll.of_one le_sup_right N0
  have S2 := (N1 σ hσinf hσ).same hσinf hJ hJs hMJ hMJs
  have S3 := SD.trans hσ (X.inK _) hMJs hMJ hX hJs hJ _ _ _ S1 (SD.symm hσ hMJ hMJs hJ hJs _ _ S2)
  have hzr : ∀ i, Tm.E.realize (z (Sum.inl i)) = Tm.E.realize (rb i) := fun i =>
    (Tm.E.map incl).injective (by rw [Tm.E.realize_along, Tm.E.realize_along, hzold i])
  have S4 := SD.of_strong hσ hMJ (Y.inK _) hJ hY
    (fun k => Tm.E.realize (Sum.elim z (fun k => q0 (occ k)) k))
    (Sum.elim (Sum.elim b (fun j => (pY.iso Finset.univ).symm (Tm.E.realize (z (Sum.inr j)))))
      (fun i => Y.le (Finset.subset_univ _) (h.onFace (occ i).1.1 (occ i).1.2 (occ i).2)))
    (pY.iso Finset.univ).symm.toEmbedding hσinf (strong_of_equiv K _ hMJ) (by
      rintro ((i | j) | i)
      · show (pY.iso Finset.univ).symm (Tm.E.realize (z (Sum.inl i))) = b i
        rw [hzr, hrb]
        simp
      · rfl
      · show (pY.iso Finset.univ).symm (Tm.E.realize (q0 (occ i))) = _
        rw [hq0]
        simp)
  exact SD.trans hσ (X.inK _) hMJ (Y.inK _) hX hJ hY _ _ _ S3 S4

end
end AEC
end

/-! ### From infra_12_2_step_zero -/
section
/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:49-50
- step: At zero axes it is pointed categoricity.
- excerpt: aec.tex 4676 "We prove the theorem by induction on the number of axes. At zero axes it is pointed categoricity."; 3657 "For n = 0 the boundary is empty."; 4420 "On no axes, the first assertion is exactly the assertion that a prescribed isomorphism of the root models is an isomorphism of the systems."
- note: REPAIR OF STUB DECOMPOSITION: zero-axis case of `infra_12_2_step` (Dec 15). On no axes the only face is `∅ = univ`, there is no proper boundary, and an exact lift is a pointed root isomorphism, supplied by `infra_11_9_sc_root_iso` (pointed categoricity, Proposition 10.6 with the fixed diagram ∆), moved to every face along the identity inclusions of `∅ = univ`. Proved Dec 15.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_2_step_zero (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    {L : Set (Finset (Fin 0))} (hL : Admissible 0 L) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, ExactBoundaryLiftingAt D 0 L μ := by
  obtain ⟨T, hT, hiso⟩ := infra_11_9_sc_root_iso K D hD hD0 hls0 hL
  refine ⟨T, hT, ?_⟩
  intro μ hμ X Y PX PY hX hY h hh
  obtain ⟨e0, he0⟩ := hiso μ hμ X Y PX PY hX hY
  have hz : ∀ t : Finset (Fin 0), t = ∅ := fun t => Subsingleton.elim _ _
  have hsX : ∀ t, Function.Surjective (X.le (Finset.empty_subset t)) := by
    intro t
    obtain rfl := hz t
    rw [X.le_refl]
    exact fun x => ⟨x, rfl⟩
  have hsY : ∀ t, Function.Surjective (Y.le (Finset.empty_subset t)) := by
    intro t
    obtain rfl := hz t
    rw [Y.le_refl]
    exact fun x => ⟨x, rfl⟩
  let eX : ∀ t, (X.vertex ∅).carrier ≃[K.τ] (X.vertex t).carrier := fun t =>
    embeddingEquivOfSurjective (X.le (Finset.empty_subset t)) (hsX t)
  let eY : ∀ t, (Y.vertex ∅).carrier ≃[K.τ] (Y.vertex t).carrier := fun t =>
    embeddingEquivOfSurjective (Y.le (Finset.empty_subset t)) (hsY t)
  have heX : ∀ t y, eX t y = X.le (Finset.empty_subset t) y := fun _ _ => rfl
  have heY : ∀ t y, eY t y = Y.le (Finset.empty_subset t) y := fun _ _ => rfl
  let e : ∀ t, (X.vertex t).carrier ≃[K.τ] (Y.vertex t).carrier := fun t =>
    (eY t).comp (e0.comp (eX t).symm)
  have he : ∀ t y, e t (X.le (Finset.empty_subset t) y) = Y.le (Finset.empty_subset t) (e0 y) := by
    intro t y
    show eY t (e0 ((eX t).symm (X.le (Finset.empty_subset t) y))) = _
    rw [← heX t y, Language.Equiv.symm_apply_apply, heY]
  refine ⟨e, fun t => strong_of_equiv K (e t) (X.inK t), ?_, ?_, ?_⟩
  · intro t a
    have hX' := congrArg (fun f => f a) (PX.copy_comm (Finset.empty_subset t))
    have hY' := congrArg (fun f => f a) (PY.copy_comm (Finset.empty_subset t))
    simp only [Language.Embedding.comp_apply] at hX' hY'
    rw [← hX', he, he0, hY']
  · intro s hs x
    exact absurd (Subsingleton.elim s Finset.univ) hs
  · intro s t hst x
    obtain rfl := hz s
    obtain rfl := hz t
    rw [X.le_refl, Y.le_refl]
    rfl

end
end AEC
end

/-! ### From infra_12_2_act_unionmap -/
section
/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:499-504
- step: (g') the union map: a matched family covering both tops whose finite parts satisfy (15) is a K-isomorphism of the tops restricting to the prescribed h_s on every proper face.
- excerpt: aec.tex 4786 "The union map is onto and preserves every atomic formula and its negation, because any finite tuple occurs in a stage. It is therefore a K-isomorphism of the tops; the same map criterion also supplies strongness directly. Equality tests in (15) show that its restriction to each proper face is the prescribed h_s."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_succ_active` (fewer-axis lifting on one common class `infra_12_2_act_fewer`, top cardinality `infra_12_2_act_card`, the empty match `infra_12_2_act_match_empty`, the forward step `infra_12_2_act_forward`, the backward step `infra_12_2_act_backward`, the alternating chain `infra_12_2_act_chain`, the union map `infra_12_2_act_unionmap` with atomic preservation `infra_12_2_act_atomic`, and the assembly); no hypothesis beyond `infra_12_2_succ_active`'s own.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_2_act_unionmap {K : AbstractElementaryClass.{u}} (SD : StableDiagram K) {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L} (h : PrescribedBoundaryIso K X Y)
    (μ : Cardinal.{u}) (hμ : ls K + aleph0 < μ)
    (hXc : SD.t (ls K + aleph0) ≤ Model.card (X.vertex Finset.univ))
    (hYc : SD.t (ls K + aleph0) ≤ Model.card (Y.vertex Finset.univ))
    {ι : Type u} (a : ι → (X.vertex Finset.univ).carrier) (b : ι → (Y.vertex Finset.univ).carrier)
    (ha : Function.Surjective a) (hb : Function.Surjective b)
    (hm : ∀ F : Set ι, F.Finite → BoundaryMatch SD h μ (fun i : F => a i) (fun i : F => b i)) :
    ∃ e : (X.vertex Finset.univ).carrier ≃[K.τ] (Y.vertex Finset.univ).carrier,
      ∀ (s : Finset (Fin n)) (hs : s ≠ Finset.univ) (x : (X.vertex s).carrier),
        e (X.le (Finset.subset_univ s) x) = Y.le (Finset.subset_univ s) (h.onFace s hs x) := by
  have infra_12_2_act_atomic {K : AbstractElementaryClass.{u}} (SD : StableDiagram K)
      {σ : Cardinal.{u}} {α : Type u} {M N : Model K.τ} (hα : #α ≤ σ) (hσ : aleph0 ≤ σ)
      (hls : ls K ≤ σ) (hM : K.Mem M) (hN : K.Mem N)
      (hMc : SD.t σ ≤ Model.card M) (hNc : SD.t σ ≤ Model.card N)
      (xs : α → M.carrier) (ys : α → N.carrier) (hs : SD.same hα hM hN hMc hNc xs ys) :
      (∀ {k : ℕ} (f : K.τ.Functions k) (is : Fin k → α) (j : α),
        Language.Structure.funMap f (fun i => xs (is i)) = xs j ↔
          Language.Structure.funMap f (fun i => ys (is i)) = ys j) ∧
      ∀ {k : ℕ} (R : K.τ.Relations k) (is : Fin k → α),
        Language.Structure.RelMap R (fun i => xs (is i)) ↔ Language.Structure.RelMap R (fun i => ys (is i)) := by
    obtain ⟨A, ι, ρ, hA, hAc, hι, hρ, hhit, -⟩ :=
      SD.exists_common_hull hα hσ le_rfl hls hM hN hMc hNc hMc hNc xs ys hs ∅ (by simp)
    choose c hc using hhit
    have hxs : ∀ i, xs i = ι (c i) := fun i => (hc i).1.symm
    have hys : ∀ i, ys i = ρ (c i) := fun i => (hc i).2.symm
    refine ⟨fun f is j => ?_, fun R is => ?_⟩
    · have h1 := ι.map_fun f (fun i => c (is i))
      have h2 := ρ.map_fun f (fun i => c (is i))
      simp only [Function.comp_def] at h1 h2
      simp only [hxs, hys]
      rw [← h1, ← h2, ι.injective.eq_iff, ρ.injective.eq_iff]
    · have h1 := ι.map_rel R (fun i => c (is i))
      have h2 := ρ.map_rel R (fun i => c (is i))
      simp only [Function.comp_def] at h1 h2
      simp only [hxs, hys]
      rw [h1, h2]
  classical
  have hσ0 : aleph0 ≤ ls K + aleph0 := le_add_left le_rfl
  have hls : ls K ≤ ls K + aleph0 := le_add_right le_rfl
  -- the joint diagram of a finite part of the family with a finite occurrence list
  have hS : ∀ (F : Set ι) (hF : F.Finite) {γ : Type u} [Finite γ]
      (occ : γ → Σ s : {s : Finset (Fin n) // s ≠ Finset.univ}, (X.vertex s.1).carrier),
      ∃ hc : #(↥F ⊕ γ) ≤ ls K + aleph0,
        SD.same hc (X.inK Finset.univ) (Y.inK Finset.univ) hXc hYc
          (Sum.elim (fun i : F => a i) (fun i => X.le (Finset.subset_univ _) (occ i).2))
          (Sum.elim (fun i : F => b i) (fun i => Y.le (Finset.subset_univ _)
            (h.onFace (occ i).1.1 (occ i).1.2 (occ i).2))) := by
    intro F hF γ _ occ
    haveI := hF.to_subtype
    have hfin : #(↥F ⊕ γ) < aleph0 := Cardinal.mk_lt_aleph0
    exact ⟨hfin.le.trans hσ0, hm F hF occ (hfin.trans_le (hσ0.trans hμ.le)) _ _ hσ0 hXc hYc⟩
  -- equality tests in (15)
  have heq : ∀ i j, a i = a j ↔ b i = b j := by
    intro i j
    obtain ⟨hc, H⟩ := hS {i, j} (Set.toFinite _) (γ := PEmpty.{u + 1}) PEmpty.elim
    have := SD.preserves_atomic hc _ _ hXc hYc _ _ H (Sum.inl ⟨i, by simp⟩) (Sum.inl ⟨j, by simp⟩)
    simpa using this
  let ia : (X.vertex Finset.univ).carrier → ι := fun x => Classical.choose (ha x)
  have hia : ∀ x, a (ia x) = x := fun x => Classical.choose_spec (ha x)
  let e0 : (X.vertex Finset.univ).carrier → (Y.vertex Finset.univ).carrier := fun x => b (ia x)
  have he0 : ∀ i, e0 (a i) = b i := fun i => (heq _ _).1 (hia (a i))
  have hinj : Function.Injective e0 := by
    intro x x' hxx'
    rw [← hia x, ← hia x']
    exact (heq _ _).2 hxx'
  have hsurj : Function.Surjective e0 := by
    intro y
    obtain ⟨i, rfl⟩ := hb y
    exact ⟨a i, he0 i⟩
  have hfun : ∀ {k : ℕ} (f : K.τ.Functions k) (xs : Fin k → (X.vertex Finset.univ).carrier),
      e0 (Language.Structure.funMap f xs) = Language.Structure.funMap f (fun l => e0 (xs l)) := by
    intro k f xs
    let is : Fin k → ι := fun l => ia (xs l)
    let j := ia (Language.Structure.funMap f xs)
    let F : Set ι := Set.range is ∪ {j}
    obtain ⟨hc, H⟩ := hS F ((Set.finite_range is).union (Set.finite_singleton j))
      (γ := PEmpty.{u + 1}) PEmpty.elim
    have hA := (infra_12_2_act_atomic SD hc hσ0 hls _ _ hXc hYc _ _ H).1 f
      (fun l => Sum.inl ⟨is l, by simp [F]⟩) (Sum.inl ⟨j, by simp [F]⟩)
    simp only [Sum.elim_inl] at hA
    have hxs : (fun l => a (is l)) = xs := funext fun l => hia (xs l)
    rw [hxs, hia] at hA
    exact (hA.1 rfl).symm
  have hrel : ∀ {k : ℕ} (R : K.τ.Relations k) (xs : Fin k → (X.vertex Finset.univ).carrier),
      Language.Structure.RelMap R (fun l => e0 (xs l)) ↔ Language.Structure.RelMap R xs := by
    intro k R xs
    let is : Fin k → ι := fun l => ia (xs l)
    obtain ⟨hc, H⟩ := hS (Set.range is) (Set.finite_range is) (γ := PEmpty.{u + 1}) PEmpty.elim
    have hA := (infra_12_2_act_atomic SD hc hσ0 hls _ _ hXc hYc _ _ H).2 R
      (fun l => Sum.inl ⟨is l, by simp⟩)
    simp only [Sum.elim_inl] at hA
    have hxs : (fun l => a (is l)) = xs := funext fun l => hia (xs l)
    rw [hxs] at hA
    exact hA.symm
  let φ : (X.vertex Finset.univ).carrier ↪[K.τ] (Y.vertex Finset.univ).carrier :=
    { toFun := e0
      inj' := hinj
      map_fun' := fun {k} f xs => hfun f xs
      map_rel' := fun {k} R xs => hrel R xs }
  refine ⟨embeddingEquivOfSurjective φ hsurj, fun s hs x => ?_⟩
  show e0 _ = _
  -- the equality test between a family member and a boundary occurrence
  obtain ⟨i, hi⟩ := ha (X.le (Finset.subset_univ s) x)
  obtain ⟨hc, H⟩ := hS {i} (Set.finite_singleton i) (γ := PUnit.{u + 1})
    (fun _ => ⟨⟨s, hs⟩, x⟩)
  have := SD.preserves_atomic hc _ _ hXc hYc _ _ H (Sum.inl ⟨i, rfl⟩) (Sum.inr PUnit.unit)
  simp only [Sum.elim_inl, Sum.elim_inr] at this
  rw [← hi, he0]
  exact this.1 hi

end
end AEC
end

/-! ### From infra_12_2_fw_local -/
section
/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:459-464
- step: (f4) local possibility: for a match satisfying (15), a bounded request v and one bounded boundary list, some tuple of the actual target top realizes the transported joint comparison over the list and the old tuple.
- excerpt: aec.tex 4778–4780 "Every bounded local request is possible in the target top. To see this, collect all its boundary parameters into one bounded list. The invariant matches that list jointly with a⁻. Bounded diagram homogeneity, or the equivalent saturation clause, then realizes the requested extension v⁻ over its target copy and the actual old tuple."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_act_forward` (tiled datum `infra_12_2_fw_datum`, presentation `infra_12_2_fw_present` with `infra_12_2_fw_present_transport`, unoccupied strip `infra_12_2_fw_strip`, local possibility `infra_12_2_fw_local`, padded placement at one test size `infra_12_2_fw_pad`, identification at the Lemma 12.5 bound `infra_12_2_fw_ident`, realization by Lemma 12.6 `infra_12_2_fw_realize`, and the assembly); no hypothesis beyond the forward step's own, except the outputs of the earlier steps of the same proof. INTERPRETATION: "possible in the target top" is realization by a tuple of the target top for that one list (the witness may depend on the list).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_12_2_fw_present -/
section
/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:431-432
- step: (f2) presentation: at a sufficiently closed level every pointed system uniform at µ has a tiled presentation over every tiled datum at µ of one fixed pointed template (Proposition 11.6 and Theorem 11.9(1)), and the template's initial order is below µ.
- excerpt: aec.tex 4770 "Use Proposition 11.6 and geometric categoricity to present the two systems by tiled presentations."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_act_forward` (tiled datum `infra_12_2_fw_datum`, presentation `infra_12_2_fw_present` with `infra_12_2_fw_present_transport`, unoccupied strip `infra_12_2_fw_strip`, local possibility `infra_12_2_fw_local`, padded placement at one test size `infra_12_2_fw_pad`, identification at the Lemma 12.5 bound `infra_12_2_fw_ident`, realization by Lemma 12.6 `infra_12_2_fw_realize`, and the assembly); no hypothesis beyond the forward step's own, except the outputs of the earlier steps of the same proof.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_12_2_fw_ident -/
section
/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:473-481
- step: (f6) identification at the Lemma 12.5 bound: if placements exist at every bounded test size, one placement has the prescribed comparison on every bounded query (Lemma 12.5 with the old tuple as fixed data).
- excerpt: aec.tex 4782 "Choose the test size at least the bound from Lemma 12.5, including the old tuple as fixed data. Any two such outputs agree on that bound, so the lemma identifies their full placed comparisons. Fix one output. For any bounded query choose another output at a test size including that query; their equality proves that the fixed output also has the prescribed value there. Thus a bounded tuple v* has the required placed comparison on every bounded query, with the previous coordinate equalities included."
- note: Split (Dec 15, REPAIR OF STUB DECOMPOSITION) into `infra_12_2_id_levels`, `infra_12_2_id_bridge`, `infra_12_2_id_query_out`, `infra_12_2_id_query_in`, `infra_12_2_id_agree`, `infra_12_2_id_back`; the assembly below is proved: take the Lemma 12.5 bound g at J₀, fix an output at test size g(σ, τ) (σ = |β| + ℵ₀ new coordinates, τ = |α| old coordinates as fixed data), and for a bounded query take a second output at a test size including it, amalgamate the two enlargements over J, read the boundary queries as designated-part queries through the tiled order, and apply Lemma 12.5. REPAIR OF STUB DECOMPOSITION (Dec 15): the top cardinalities |X_top| = |Y_top| = µ (output of `infra_12_2_act_card` in the same proof) are taken as hypotheses. Original note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_act_forward` (tiled datum `infra_12_2_fw_datum`, presentation `infra_12_2_fw_present` with `infra_12_2_fw_present_transport`, unoccupied strip `infra_12_2_fw_strip`, local possibility `infra_12_2_fw_local`, padded placement at one test size `infra_12_2_fw_pad`, identification at the Lemma 12.5 bound `infra_12_2_fw_ident`, realization by Lemma 12.6 `infra_12_2_fw_realize`, and the assembly); no hypothesis beyond the forward step's own, except the outputs of the earlier steps of the same proof. The placements of `infra_12_2_fw_pad` are taken as the hypothesis (that step's output).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_2_fw_ident (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (SD : StableDiagram K) (Tm : PointedOrderTemplate D) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) (htop : (Finset.univ : Finset (Fin n)) ∈ L) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, ∀ (σ' : ActiveLabel L ↪ ℕ) (d : TiledOrders Tm.J₀ σ'), d.IsAt μ →
        d.IsRationallyTiledAt μ → d.HasTopOnlyTile htop μ → #(d.Vertex Finset.univ) = μ →
      ∀ (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
        X.UniformAt μ → Y.UniformAt μ →
        #(X.vertex Finset.univ).carrier = μ → #(Y.vertex Finset.univ).carrier = μ →
        ∀ h : PrescribedBoundaryIso K X Y, h.IsPointed PX PY →
        ∀ (pY : TiledPresentation Tm d PY)
          {α β : Type u} (a : α → (X.vertex Finset.univ).carrier)
          (b : α → (Y.vertex Finset.univ).carrier), #α < μ → BoundaryMatch SD h μ a b →
        ∀ v : β → (X.vertex Finset.univ).carrier, #β < μ →
        ∀ rb : α → SupportTerm Tm.E.lab Tm.E.arity (d.Vertex Finset.univ),
          (∀ i, Tm.E.realize (rb i) = pY.iso Finset.univ (b i)) →
        (∀ κ < μ, ∃ (Jstar : Type u) (_ : LinearOrder Jstar) (_ : Nonempty Jstar)
            (incl : d.Vertex Finset.univ ↪o Jstar)
            (zStar : α ⊕ β → SupportTerm Tm.E.lab Tm.E.arity Jstar),
            (∀ i, zStar (Sum.inl i) = SupportTerm.along incl (rb i)) ∧
            PlacedMatch SD h μ Tm.E incl (pY.iso Finset.univ) (Sum.elim a v) zStar κ) →
        ∃ (Jstar : Type u) (_ : LinearOrder Jstar) (_ : Nonempty Jstar)
            (incl : d.Vertex Finset.univ ↪o Jstar)
            (zStar : α ⊕ β → SupportTerm Tm.E.lab Tm.E.arity Jstar),
            (∀ i, zStar (Sum.inl i) = SupportTerm.along incl (rb i)) ∧
            PlacedMatch SD h μ Tm.E incl (pY.iso Finset.univ) (Sum.elim a v) zStar μ := by
  have infra_12_2_id_agree {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
      {D : MinimalData K} (SD : StableDiagram K) (Tm : PointedOrderTemplate D) {n : ℕ}
      {L : Set (Finset (Fin n))} {σ' : ActiveLabel L ↪ ℕ} (d : TiledOrders Tm.J₀ σ')
      {X Y : GeometricSystem K n L} {PY : Y.IsPointed D} (h : PrescribedBoundaryIso K X Y)
      (pY : TiledPresentation Tm d PY) (μ : Cardinal.{u}) {ζ : Type u}
      (x : ζ → (X.vertex Finset.univ).carrier) {J₁ J₂ : Type u} [LinearOrder J₁] [Nonempty J₁]
      [LinearOrder J₂] [Nonempty J₂] (incl₁ : d.Vertex Finset.univ ↪o J₁)
      (incl₂ : d.Vertex Finset.univ ↪o J₂) (z₁ : ζ → SupportTerm Tm.E.lab Tm.E.arity J₁)
      (z₂ : ζ → SupportTerm Tm.E.lab Tm.E.arity J₂) (κ : Cardinal.{u})
      (h₁ : PlacedMatch SD h μ Tm.E incl₁ (pY.iso Finset.univ) x z₁ κ)
      (h₂ : PlacedMatch SD h μ Tm.E incl₂ (pY.iso Finset.univ) x z₂ κ)
      {γ : Type u} (occ : γ → Σ s : {s : Finset (Fin n) // s ≠ Finset.univ}, (X.vertex s.1).carrier)
      (rq : γ → SupportTerm Tm.E.lab Tm.E.arity (d.Vertex Finset.univ))
      (hrq : ∀ i, Tm.E.realize (rq i) = pY.iso Finset.univ
        (Y.le (Finset.subset_univ _) (h.onFace (occ i).1.1 (occ i).1.2 (occ i).2)))
      (hγ : #γ ≤ κ) (hlt : #(ζ ⊕ γ) < μ)
      (hX : SD.t (#(ζ ⊕ γ) ⊔ aleph0) ≤ Model.card (X.vertex Finset.univ))
      (hJ : SD.t (#(ζ ⊕ γ) ⊔ aleph0) ≤ Model.card (Tm.E.obj (d.Vertex Finset.univ))) :
      Tm.E.NatDiagAll SD (Sum.elim z₁ (fun i => SupportTerm.along incl₁ (rq i)))
        (Sum.elim z₂ (fun i => SupportTerm.along incl₂ (rq i))) := by
    have hσinf : aleph0 ≤ #(ζ ⊕ γ) ⊔ aleph0 := le_sup_right
    have hσ : #(ζ ⊕ γ) ≤ #(ζ ⊕ γ) ⊔ aleph0 := le_sup_left
    have hJ₁ : SD.t (#(ζ ⊕ γ) ⊔ aleph0) ≤ Model.card (Tm.E.obj J₁) :=
      hJ.trans (Cardinal.mk_le_of_injective (Tm.E.map incl₁).injective)
    have hJ₂ : SD.t (#(ζ ⊕ γ) ⊔ aleph0) ≤ Model.card (Tm.E.obj J₂) :=
      hJ.trans (Cardinal.mk_le_of_injective (Tm.E.map incl₂).injective)
    have hM₁ := orderPresentation_obj_mem Tm.E J₁
    have hM₂ := orderPresentation_obj_mem Tm.E J₂
    have S1 := h₁ occ rq hrq hγ hlt _ hσ hσinf hX hJ₁
    have S2 := h₂ occ rq hrq hγ hlt _ hσ hσinf hX hJ₂
    have S12 := SD.trans hσ hM₁ (X.inK _) hM₂ hJ₁ hX hJ₂ _ _ _
      (SD.symm hσ (X.inK _) hM₁ hX hJ₁ _ _ S1) S2
    exact OrderPresentation.NatDiagAll.of_one hσinf
      (sameNaturalDiagram_of_same_realize (E := Tm.E) (D := SD) hσinf incl₁ incl₂ _ _ hJ₁ hJ₂ hM₁ hM₂
        S12)
  have infra_12_2_id_back {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
      {D : MinimalData K} (SD : StableDiagram K) (Tm : PointedOrderTemplate D) {n : ℕ}
      {L : Set (Finset (Fin n))} {σ' : ActiveLabel L ↪ ℕ} (d : TiledOrders Tm.J₀ σ')
      {X Y : GeometricSystem K n L} {PY : Y.IsPointed D} (h : PrescribedBoundaryIso K X Y)
      (pY : TiledPresentation Tm d PY) (μ : Cardinal.{u}) {ζ : Type u}
      (x : ζ → (X.vertex Finset.univ).carrier) {J₁ J₂ : Type u} [LinearOrder J₁] [Nonempty J₁]
      [LinearOrder J₂] [Nonempty J₂] (incl₁ : d.Vertex Finset.univ ↪o J₁)
      (incl₂ : d.Vertex Finset.univ ↪o J₂) (z₁ : ζ → SupportTerm Tm.E.lab Tm.E.arity J₁)
      (z₂ : ζ → SupportTerm Tm.E.lab Tm.E.arity J₂) (κ : Cardinal.{u})
      (h₂ : PlacedMatch SD h μ Tm.E incl₂ (pY.iso Finset.univ) x z₂ κ)
      (hXJ : Model.card (X.vertex Finset.univ) ≤ Model.card (Tm.E.obj (d.Vertex Finset.univ)))
      {γ : Type u} (occ : γ → Σ s : {s : Finset (Fin n) // s ≠ Finset.univ}, (X.vertex s.1).carrier)
      (rq : γ → SupportTerm Tm.E.lab Tm.E.arity (d.Vertex Finset.univ))
      (hrq : ∀ i, Tm.E.realize (rq i) = pY.iso Finset.univ
        (Y.le (Finset.subset_univ _) (h.onFace (occ i).1.1 (occ i).1.2 (occ i).2)))
      (hγ : #γ ≤ κ) (hlt : #(ζ ⊕ γ) < μ)
      (hN : Tm.E.NatDiagAll SD (Sum.elim z₁ (fun i => SupportTerm.along incl₁ (rq i)))
        (Sum.elim z₂ (fun i => SupportTerm.along incl₂ (rq i))))
      (σ : Cardinal.{u}) (hσ : #(ζ ⊕ γ) ≤ σ) (hσinf : aleph0 ≤ σ)
      (hX : SD.t σ ≤ Model.card (X.vertex Finset.univ)) (hJ : SD.t σ ≤ Model.card (Tm.E.obj J₁)) :
      SD.same hσ (X.inK Finset.univ) (orderPresentation_obj_mem Tm.E J₁) hX hJ
        (Sum.elim x (fun i => X.le (Finset.subset_univ _) (occ i).2))
        (fun k => Tm.E.realize (Sum.elim z₁ (fun i => SupportTerm.along incl₁ (rq i)) k)) := by
    have hJJ : Model.card (Tm.E.obj (d.Vertex Finset.univ)) ≤ Model.card (Tm.E.obj J₂) :=
      Cardinal.mk_le_of_injective (Tm.E.map incl₂).injective
    have hJ₂ : SD.t σ ≤ Model.card (Tm.E.obj J₂) := hX.trans (hXJ.trans hJJ)
    have hM₁ := orderPresentation_obj_mem Tm.E J₁
    have hM₂ := orderPresentation_obj_mem Tm.E J₂
    have S2 := h₂ occ rq hrq hγ hlt σ hσ hσinf hX hJ₂
    have S1 := (hN σ hσinf hσ).same hσinf hJ hJ₂ hM₁ hM₂
    exact SD.trans hσ (X.inK _) hM₂ hM₁ hX hJ₂ hJ _ _ _ S2 (SD.symm hσ hM₁ hM₂ hJ hJ₂ _ _ S1)
  classical
  obtain ⟨g, -, T5, hT5, h125⟩ := infra_12_5_remaining K Tm.E SD Tm.J₀
  obtain ⟨T6, hT6, hlev⟩ := infra_12_2_id_levels K SD g (#Tm.J₀ ⊔ aleph0)
  refine ⟨T5 ∩ T6, hT5.inter hT6, ?_⟩
  rintro μ ⟨hμ5, hμ6⟩ σ' d hdAt hdRat hdTop hdcard X Y PX PY hXu hYu hXc hYc h hPt pY α β a b ha
    hab v hv rb hrb hpl
  obtain ⟨hcμ, htμ, hgμ⟩ := hlev μ hμ6
  have hJ0 : #Tm.J₀ < μ := le_sup_left.trans_lt hcμ
  have hω : aleph0 < μ := le_sup_right.trans_lt hcμ
  obtain ⟨m, 𝒜, H, _, _, φ, hface, hpart⟩ := infra_12_2_id_bridge d μ hdRat
  have hTcard : #(TiledOrder Tm.J₀ H) = μ := (Cardinal.mk_congr φ.toEquiv).symm.trans hdcard
  have hEJ : Model.card (Tm.E.obj (d.Vertex Finset.univ)) = μ :=
    (Cardinal.mk_congr (pY.iso Finset.univ).toEquiv).symm.trans hYc
  have hXJ : Model.card (X.vertex Finset.univ) ≤ Model.card (Tm.E.obj (d.Vertex Finset.univ)) :=
    le_of_eq (hXc.trans hEJ.symm)
  have hsum3 : ∀ {A B C : Type u}, #A < μ → #B < μ → #C < μ → #((A ⊕ B) ⊕ C) < μ := by
    intro A B C hA hB hC
    rw [Cardinal.mk_sum, Cardinal.mk_sum]
    simp only [Cardinal.lift_id]
    exact add_lt_of_lt hω.le (add_lt_of_lt hω.le hA hB) hC
  set σ : Cardinal.{u} := #β ⊔ aleph0 with hσdef
  set τ : Cardinal.{u} := #α with hτdef
  have hσμ : σ < μ := max_lt hv hω
  have hgστ : g σ τ < μ := hgμ σ τ hσμ ha
  obtain ⟨J0s, _, _, incl0, z0, hold0, hpl0⟩ := hpl (g σ τ) hgστ
  refine ⟨J0s, inferInstance, inferInstance, incl0, z0, hold0, ?_⟩
  intro γ occ rq hrq hγμ hlt σ₁ hσ₁ hσ₁inf hX hJ
  have hγlt : #γ < μ := (Cardinal.mk_le_of_injective Sum.inr_injective).trans_lt hlt
  obtain ⟨J1s, _, _, incl1, z1, hold1, hpl1⟩ := hpl (max (g σ τ) #γ) (max_lt hgστ hγlt)
  obtain ⟨Is, _, F0, F1, hF⟩ := exists_linearOrder_amalgam incl0 incl1
  haveI : Nonempty Is := ⟨F0 (Classical.arbitrary _)⟩
  let incl : d.Vertex Finset.univ ↪o Is := incl0.trans F0
  have hincl1 : incl1.trans F1 = incl := by
    ext x; exact (hF x).symm
  let incl' : TiledOrder Tm.J₀ H ↪o Is := φ.symm.toOrderEmbedding.trans incl
  let c : α → SupportTerm Tm.E.lab Tm.E.arity (TiledOrder Tm.J₀ H) :=
    fun i => SupportTerm.along φ.toOrderEmbedding (rb i)
  have hφ : φ.toOrderEmbedding.trans incl' = incl := by
    ext x; simp [incl']
  have hc : ∀ i, SupportTerm.along incl' (c i) = SupportTerm.along incl (rb i) := by
    intro i
    show SupportTerm.along (φ.toOrderEmbedding.trans incl') (rb i) = _
    rw [hφ]
  have hz0 : ∀ i, SupportTerm.along F0 (z0 (Sum.inl i)) = SupportTerm.along incl (rb i) := by
    intro i; rw [hold0 i]; rfl
  have hz1 : ∀ i, SupportTerm.along F1 (z1 (Sum.inl i)) = SupportTerm.along incl (rb i) := by
    intro i; rw [hold1 i, SupportTerm.along_trans, hincl1]
  let t : β → SupportTerm Tm.E.lab Tm.E.arity Is := fun j => SupportTerm.along F0 (z0 (Sum.inr j))
  let s : β → SupportTerm Tm.E.lab Tm.E.arity Is := fun j => SupportTerm.along F1 (z1 (Sum.inr j))
  let N := Tm.E.natPlacementRel SD
  let ρ : ∀ {ι : Type u}, (β ⊕ α) ⊕ ι → (α ⊕ β) ⊕ ι := fun k => Sum.map Sum.swap id k
  have key := h125 μ hμ5 m 𝒜 H hTcard incl' σ τ (le_max_left _ _) le_rfl (le_max_right _ _) hσμ
    ha hJ0 hgστ t s c ?hyp
  case hyp =>
    intro ι q hq hquery
    -- each designated-part query term is the transport of a boundary occurrence
    have hocc : ∀ i : ι, ∃ o : Σ s : {s : Finset (Fin n) // s ≠ Finset.univ}, (X.vertex s.1).carrier,
        Tm.E.realize (SupportTerm.along
          ((OrderEmbedding.subtype _).trans φ.symm.toOrderEmbedding) (q i).2) =
        pY.iso Finset.univ (Y.le (Finset.subset_univ _) (h.onFace o.1.1 o.1.2 o.2)) := by
      intro i
      obtain ⟨s0, hs0, hA⟩ := hpart (q i).1.1 (q i).1.2
      obtain ⟨x, hx⟩ := infra_12_2_id_query_in Tm d h pY φ s0 hs0 (q i).1.1 hA (q i).2
      exact ⟨⟨⟨s0, hs0⟩, x⟩, hx⟩
    choose occ' hocc' using hocc
    let rq' : ι → SupportTerm Tm.E.lab Tm.E.arity (d.Vertex Finset.univ) := fun i =>
      SupportTerm.along ((OrderEmbedding.subtype _).trans φ.symm.toOrderEmbedding) (q i).2
    have hιμ : #ι < μ := hq.trans_lt hgστ
    have hlt' : #((α ⊕ β) ⊕ ι) < μ := hsum3 ha hv hιμ
    have hlt'' : #((α ⊕ β) ⊕ ι) ⊔ aleph0 < μ := max_lt hlt' hω
    have ht' : SD.t (#((α ⊕ β) ⊕ ι) ⊔ aleph0) < μ := htμ _ hlt''
    have N1 := infra_12_2_id_agree SD Tm d h pY μ (Sum.elim a v) incl0 incl1 z0 z1 (g σ τ) hpl0
      (fun {γ'} occ'' rq'' hrq'' hγ'' => hpl1 occ'' rq'' hrq'' (hγ''.trans (le_max_left _ _)))
      occ' rq' hocc' hq hlt' (by rw [Model.card, hXc]; exact ht'.le)
      (by rw [hEJ]; exact ht'.le)
    have N2 := N.along _ _ F0 F1 N1
    have N3 := N.reindex _ _ (fun k => ρ k) N2
    have e1 : (Sum.elim (Sum.elim t (fun b => SupportTerm.along incl' (c b)))
        (fun i => SupportTerm.along (((OrderEmbedding.subtype _).trans incl' : _ ↪o Is)) (q i).2)) =
        fun k => SupportTerm.along F0
          (Sum.elim z0 (fun i => SupportTerm.along incl0 (rq' i)) (ρ k)) := by
      funext k
      rcases k with (j | i) | i
      · rfl
      · exact (hc i).trans (hz0 i).symm
      · rfl
    have e2 : (Sum.elim (Sum.elim s (fun b => SupportTerm.along incl' (c b)))
        (fun i => SupportTerm.along (((OrderEmbedding.subtype _).trans incl' : _ ↪o Is)) (q i).2)) =
        fun k => SupportTerm.along F1
          (Sum.elim z1 (fun i => SupportTerm.along incl1 (rq' i)) (ρ k)) := by
      funext k
      rcases k with (j | i) | i
      · rfl
      · exact (hc i).trans (hz1 i).symm
      · show _ = SupportTerm.along (incl1.trans F1) (rq' i)
        rw [hincl1]; rfl
    rw [e1, e2]
    exact N3 _ ((le_max_right _ _).trans (le_self_add.trans le_self_add)) hquery
  -- the query of the goal, represented in designated parts
  have hout : ∀ i : γ, ∃ q : Σ A : 𝒜, SupportTerm Tm.E.lab Tm.E.arity
      ↥(TiledOrder.part (J₀ := Tm.J₀) (H := H) A.1),
      Tm.E.realize (SupportTerm.along
          ((OrderEmbedding.subtype _).trans φ.symm.toOrderEmbedding) q.2) =
        pY.iso Finset.univ (Y.le (Finset.subset_univ _)
          (h.onFace (occ i).1.1 (occ i).1.2 (occ i).2)) := by
    intro i
    obtain ⟨A, hA𝒜, hA⟩ := hface (occ i).1.1 (occ i).1.2
    obtain ⟨r, hr⟩ := infra_12_2_id_query_out Tm d h pY φ (occ i).1.1 (occ i).1.2 A hA (occ i).2
    exact ⟨⟨⟨A, hA𝒜⟩, r⟩, hr⟩
  choose q hq using hout
  have hquery : #((β ⊕ α) ⊕ γ) ≤ σ + τ + #γ := by
    rw [Cardinal.mk_sum, Cardinal.mk_sum]
    simp only [Cardinal.lift_id]
    exact add_le_add (add_le_add (le_max_left _ _) le_rfl) le_rfl
  have K1 := key #γ γ q hquery hγlt
  have K2 : N.R _ _ := OrderPresentation.NatDiagAll.of_one
    ((le_max_right _ _).trans (le_self_add.trans le_self_add)) K1
  have K3 := N.reindex _ _ (fun k : (α ⊕ β) ⊕ γ => Sum.map Sum.swap id k) K2
  have hreal : ∀ i, Tm.E.realize (SupportTerm.along
      (((OrderEmbedding.subtype _).trans incl' : _ ↪o Is)) (q i).2) =
      Tm.E.realize (SupportTerm.along incl (rq i)) := by
    intro i
    show Tm.E.realize (SupportTerm.along incl (SupportTerm.along
      ((OrderEmbedding.subtype _).trans φ.symm.toOrderEmbedding) (q i).2)) = _
    rw [← Tm.E.realize_along incl, hq i, ← hrq i, Tm.E.realize_along]
  have L0 : N.R (fun k => SupportTerm.along F0
      (Sum.elim z0 (fun i => SupportTerm.along incl0 (rq i)) k))
      (fun k => Sum.elim (Sum.elim t (fun b => SupportTerm.along incl' (c b)))
        (fun i => SupportTerm.along (((OrderEmbedding.subtype _).trans incl' : _ ↪o Is)) (q i).2)
        (Sum.map Sum.swap id k)) := by
    refine OrderPresentation.NatDiagAll.of_realize_eq _ _ ?_
    rintro ((i | j) | i)
    · exact congrArg Tm.E.realize ((hz0 i).trans (hc i).symm)
    · rfl
    · exact (hreal i).symm
  have L1 : N.R (fun k => Sum.elim (Sum.elim s (fun b => SupportTerm.along incl' (c b)))
        (fun i => SupportTerm.along (((OrderEmbedding.subtype _).trans incl' : _ ↪o Is)) (q i).2)
        (Sum.map Sum.swap id k))
      (fun k => SupportTerm.along F1
        (Sum.elim z1 (fun i => SupportTerm.along incl1 (rq i)) k)) := by
    refine OrderPresentation.NatDiagAll.of_realize_eq _ _ ?_
    rintro ((i | j) | i)
    · exact congrArg Tm.E.realize ((hc i).trans (hz1 i).symm)
    · rfl
    · refine (hreal i).trans ?_
      show _ = Tm.E.realize (SupportTerm.along (incl1.trans F1) (rq i))
      rw [hincl1]
  have L2 := N.trans _ _ _ (N.trans _ _ _ L0 K3) L1
  have L3 := N.of_along _ _ F0 F1 L2
  exact infra_12_2_id_back SD Tm d h pY μ (Sum.elim a v) incl0 incl1 z0 z1 (max (g σ τ) #γ) hpl1
    hXJ occ rq hrq (le_max_right _ _) hlt L3 σ₁ hσ₁ hσ₁inf hX hJ

end
end AEC
end

/-! ### From infra_12_2_rl_bound -/
section
/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:439-443
- step: (r2) the testing bound of Lemma 12.5 for the boundary layout: a permitted parameter layout given by representing terms of the boundary occurrences has the testing bound of Lemma 12.5 (Definition of a layout testing bound used by Lemma 12.6).
- excerpt: aec.tex 4770 "The finite family of these designated parts is exactly a parameter layout covered by Lemma 12.5. That lemma also allows the bounded old matched tuple as fixed data. Use its testing bound for this layout in the following placement and realization arguments."; 4750 (Lemma 12.6) "a permitted parameter layout B"
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_fw_realize` (representing terms of the boundary occurrences avoiding the top-only tile `infra_12_2_rl_layout`, the testing bound of Lemma 12.5 for this layout `infra_12_2_rl_bound`, the K-diagram match (15) from the realized placement `infra_12_2_rl_match`, and the assembly, which applies Lemma 12.6 to the strip); no hypothesis beyond `infra_12_2_fw_realize`'s own, except the outputs of the earlier steps of the same proof.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_2_rl_bound (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (SD : StableDiagram K) (Tm : PointedOrderTemplate D) :
    ∃ g : Cardinal.{u} → Cardinal.{u} → Cardinal.{u}, ∃ T : Set Cardinal.{u},
      EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, ∀ {n : ℕ} {L : Set (Finset (Fin n))} (σ' : ActiveLabel L ↪ ℕ)
        (d : TiledOrders Tm.J₀ σ'), d.IsRationallyTiledAt μ → #(d.Vertex Finset.univ) = μ →
      ∀ (X Y : GeometricSystem K n L) (PY : Y.IsPointed D) (h : PrescribedBoundaryIso K X Y)
        (pY : TiledPresentation Tm d PY)
        (q0 : (Σ s : {s : Finset (Fin n) // s ≠ Finset.univ}, (X.vertex s.1).carrier) → SupportTerm Tm.E.lab Tm.E.arity (d.Vertex Finset.univ)),
        (∀ o, Tm.E.realize (q0 o) =
          pY.iso Finset.univ (Y.le (Finset.subset_univ _) (h.onFace o.1.1 o.1.2 o.2))) →
        LayoutTestingBound K Tm.E SD q0 μ g := by
  classical
  obtain ⟨g, -, T5, hT5, h125⟩ := infra_12_5_remaining K Tm.E SD Tm.J₀
  obtain ⟨T6, hT6, hlev⟩ := infra_12_2_id_levels K SD g (#Tm.J₀ ⊔ aleph0)
  refine ⟨g, T5 ∩ T6, hT5.inter hT6, ?_⟩
  rintro μ ⟨hμ5, hμ6⟩ n L σ' d hdRat hdcard X Y PY h pY q0 hq0
  obtain ⟨hcμ, -, hgμ⟩ := hlev μ hμ6
  have hJ0 : #Tm.J₀ < μ := le_sup_left.trans_lt hcμ
  obtain ⟨m, 𝒜, H, _, _, φ, hface, hpart⟩ := infra_12_2_id_bridge d μ hdRat
  have hTcard : #(TiledOrder Tm.J₀ H) = μ := (Cardinal.mk_congr φ.toEquiv).symm.trans hdcard
  unfold LayoutTestingBound
  intro Istar _ _ incl α β σ τ hσinf hα hβ hσμ hτμ t s c hyp ι q κ hq hκinf hκμ
  let N := Tm.E.natPlacementRel SD
  let incl' : TiledOrder Tm.J₀ H ↪o Istar := φ.symm.toOrderEmbedding.trans incl
  let c' : β → SupportTerm Tm.E.lab Tm.E.arity (TiledOrder Tm.J₀ H) :=
    fun b => SupportTerm.along φ.toOrderEmbedding (c b)
  have hφ : φ.toOrderEmbedding.trans incl' = incl := by
    ext x; simp [incl']
  have hc : ∀ b, SupportTerm.along incl' (c' b) = SupportTerm.along incl (c b) := by
    intro b
    show SupportTerm.along (φ.toOrderEmbedding.trans incl') (c b) = _
    rw [hφ]
  -- realizations of designated-part terms read in Istar
  have hpr : ∀ (A : Finset (Fin m))
      (r : SupportTerm Tm.E.lab Tm.E.arity ↥(TiledOrder.part (J₀ := Tm.J₀) (H := H) A))
      (o : (Σ s : {s : Finset (Fin n) // s ≠ Finset.univ}, (X.vertex s.1).carrier)),
      Tm.E.realize (SupportTerm.along
          ((OrderEmbedding.subtype _).trans φ.symm.toOrderEmbedding) r) =
        pY.iso Finset.univ (Y.le (Finset.subset_univ _) (h.onFace o.1.1 o.1.2 o.2)) →
      Tm.E.realize (SupportTerm.along (((OrderEmbedding.subtype _).trans incl' : _ ↪o Istar)) r) =
        Tm.E.realize (SupportTerm.along incl (q0 o)) := by
    intro A r o hr
    show Tm.E.realize (SupportTerm.along incl (SupportTerm.along
      ((OrderEmbedding.subtype _).trans φ.symm.toOrderEmbedding) r)) = _
    rw [← Tm.E.realize_along incl, hr, ← hq0 o, Tm.E.realize_along]
  have key := h125 μ hμ5 m 𝒜 H hTcard incl' σ τ hα hβ hσinf hσμ hτμ hJ0 (hgμ σ τ hσμ hτμ) t s c'
    ?hyp
  case hyp =>
    intro ι' q' hq' hquery
    have hocc : ∀ i : ι', ∃ o : (Σ s : {s : Finset (Fin n) // s ≠ Finset.univ}, (X.vertex s.1).carrier),
        Tm.E.realize (SupportTerm.along
          ((OrderEmbedding.subtype _).trans φ.symm.toOrderEmbedding) (q' i).2) =
        pY.iso Finset.univ (Y.le (Finset.subset_univ _) (h.onFace o.1.1 o.1.2 o.2)) := by
      intro i
      obtain ⟨s0, hs0, hA⟩ := hpart (q' i).1.1 (q' i).1.2
      obtain ⟨x, hx⟩ := infra_12_2_id_query_in Tm d h pY φ s0 hs0 (q' i).1.1 hA (q' i).2
      exact ⟨⟨⟨s0, hs0⟩, x⟩, hx⟩
    choose occ' hocc' using hocc
    have H1 : N.R _ _ := OrderPresentation.NatDiagAll.of_one
      ((hσinf.trans le_self_add).trans le_self_add) (hyp occ' hq' hquery)
    have L0 : N.R (Sum.elim (Sum.elim t (fun b => SupportTerm.along incl' (c' b)))
          (fun i => SupportTerm.along (((OrderEmbedding.subtype _).trans incl' : _ ↪o Istar)) (q' i).2))
        (Sum.elim (Sum.elim t (fun b => SupportTerm.along incl (c b)))
          (fun i => SupportTerm.along incl (q0 (occ' i)))) := by
      refine OrderPresentation.NatDiagAll.of_realize_eq _ _ ?_
      rintro ((j | b) | i)
      · rfl
      · exact congrArg Tm.E.realize (hc b)
      · exact hpr _ _ _ (hocc' i)
    have L1 : N.R (Sum.elim (Sum.elim s (fun b => SupportTerm.along incl (c b)))
          (fun i => SupportTerm.along incl (q0 (occ' i))))
        (Sum.elim (Sum.elim s (fun b => SupportTerm.along incl' (c' b)))
          (fun i => SupportTerm.along (((OrderEmbedding.subtype _).trans incl' : _ ↪o Istar)) (q' i).2)) := by
      refine OrderPresentation.NatDiagAll.of_realize_eq _ _ ?_
      rintro ((j | b) | i)
      · rfl
      · exact congrArg Tm.E.realize (hc b).symm
      · exact (hpr _ _ _ (hocc' i)).symm
    exact (N.trans _ _ _ (N.trans _ _ _ L0 H1) L1) _
      ((hσinf.trans le_self_add).trans le_self_add) hquery
  -- the query of the goal, represented in designated parts
  have hout : ∀ i : ι, ∃ q'' : Σ A : 𝒜, SupportTerm Tm.E.lab Tm.E.arity
      ↥(TiledOrder.part (J₀ := Tm.J₀) (H := H) A.1),
      Tm.E.realize (SupportTerm.along
          ((OrderEmbedding.subtype _).trans φ.symm.toOrderEmbedding) q''.2) =
        pY.iso Finset.univ (Y.le (Finset.subset_univ _)
          (h.onFace (q i).1.1 (q i).1.2 (q i).2)) := by
    intro i
    obtain ⟨A, hA𝒜, hA⟩ := hface (q i).1.1 (q i).1.2
    obtain ⟨r, hr⟩ := infra_12_2_id_query_out Tm d h pY φ (q i).1.1 (q i).1.2 A hA (q i).2
    exact ⟨⟨⟨A, hA𝒜⟩, r⟩, hr⟩
  choose q'' hq'' using hout
  have hquery : #((α ⊕ β) ⊕ ι) ≤ σ + τ + κ := hq.trans le_add_self
  have K1 := key κ ι q'' hquery hκμ
  have K2 : N.R _ _ := OrderPresentation.NatDiagAll.of_one
    ((hσinf.trans le_self_add).trans le_self_add) K1
  have L0 : N.R (Sum.elim (Sum.elim t (fun b => SupportTerm.along incl (c b)))
        (fun i => SupportTerm.along incl (q0 (q i))))
      (Sum.elim (Sum.elim t (fun b => SupportTerm.along incl' (c' b)))
        (fun i => SupportTerm.along (((OrderEmbedding.subtype _).trans incl' : _ ↪o Istar)) (q'' i).2)) := by
    refine OrderPresentation.NatDiagAll.of_realize_eq _ _ ?_
    rintro ((j | b) | i)
    · rfl
    · exact congrArg Tm.E.realize (hc b).symm
    · exact (hpr _ _ _ (hq'' i)).symm
  have L1 : N.R (Sum.elim (Sum.elim s (fun b => SupportTerm.along incl' (c' b)))
        (fun i => SupportTerm.along (((OrderEmbedding.subtype _).trans incl' : _ ↪o Istar)) (q'' i).2))
      (Sum.elim (Sum.elim s (fun b => SupportTerm.along incl (c b)))
        (fun i => SupportTerm.along incl (q0 (q i)))) := by
    refine OrderPresentation.NatDiagAll.of_realize_eq _ _ ?_
    rintro ((j | b) | i)
    · rfl
    · exact congrArg Tm.E.realize (hc b)
    · exact hpr _ _ _ (hq'' i)
  exact (N.trans _ _ _ (N.trans _ _ _ L0 K2) L1) κ hκinf hq

end
end AEC
end

/-! ### From infra_12_2_inactive_bij -/
section
/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:66-70
- step: above Corollary 10.10's threshold, the inclusion of the vertex at the largest active lower label is a bijection (Corollary 10.10, no growth).
- excerpt: aec.tex 4680 "If the top label is inactive, let u be the largest active label. It is a proper subset of the axis set, and the top vertex is $ X_{u}.$ Every vertex is the vertex at its largest active lower label, which is contained in u. Thus the map at u already gives all the comparisons in question."; 5196 "All these ranks are at least $\gamma $, so Corollary 10.10 shows that the same formula gives \(\|X_t\|\). It also shows that an inactive vertex equals $ X\_{a\_L(t)}$."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): Corollary 10.10's identification of a vertex with the vertex at its largest active lower label (aec.tex 5196).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_2_inactive_bij (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) :
    ∃ lam : Cardinal.{u}, D.lam0 < lam ∧
      ∀ {n : ℕ} {L : Set (Finset (Fin n))} (X : GeometricSystem K n L) (PX : X.IsPointed D)
        {t a : Finset (Fin n)} (ha : IsLargestActive L t a),
        lam ≤ Model.card (X.vertex a) → Function.Bijective (X.le ha.2.1) := by
  have infra_12_2_inactive_points (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
      (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
      {L : Set (Finset (Fin n))} {X : GeometricSystem K n L} (PX : X.IsPointed D)
      {t a : Finset (Fin n)} (ha : IsLargestActive L t a)
      (hcard : D.lam0 ≤ Model.card (X.vertex a)) :
      ∀ y, InPointSet D (X.vertex t) (PX.copy t) y ↔
        ∃ x, InPointSet D (X.vertex a) (PX.copy a) x ∧ X.le ha.2.1 x = y := by
    intro y
    constructor
    · intro hy
      have hy1 : y ∈ X.inP t := by
        rw [PX.inP_eq]
        exact hy
      rw [X.span_lower] at hy1
      have hind : X.indep t = pointIndep D (X.vertex t) (PX.copy t) :=
        funext fun S => propext (PX.indep_eq t S)
      rw [hind, pointClosureOf_pointIndep D hD _ _ (X.inK t)] at hy1
      have hsub : X.lower t ⊆ X.le ha.2.1 '' {x | InPointSet D (X.vertex a) (PX.copy a) x} := by
        rintro _ ⟨s, hs, hst, z, hz, rfl⟩
        have hsa : s ⊆ a := ha.2.2 s hs hst
        refine ⟨X.le hsa z, inPointSet_map D (X.le hsa) (X.le_strong hsa) (PX.copy_comm hsa)
          (PX.piece_inPoint hD hls0 hs hz), ?_⟩
        exact (congrArg (fun e => e z) (X.le_trans hsa ha.2.1)).symm
      have h' : InPointSet D (X.vertex t) (PX.copy t) y ∧
          InClosure (pointIndep D (X.vertex t) (PX.copy t)) (X.lower t) y := by
        simpa [pointClosure] using hy1
      have hy2 : y ∈ pointClosure D (X.vertex t) (PX.copy t)
          (X.le ha.2.1 '' {x | InPointSet D (X.vertex a) (PX.copy a) x}) := by
        simpa [pointClosure] using And.intro h'.1 (InClosure.mono hsub h'.2)
      have hct : D.lam0 ≤ Model.card (X.vertex t) :=
        hcard.trans (Cardinal.mk_le_of_injective (X.le ha.2.1).injective)
      exact infra_10_5_rel_closed K D hD (X.vertex t) (PX.copy t) (X.inK t) (PX.copy_strong t) hct
        hls0 (X.vertex a) (PX.copy a) (X.le ha.2.1) (X.inK a) (PX.copy_strong a) (X.le_strong _)
        (PX.copy_comm _) hcard hy2
    · rintro ⟨x, hx, rfl⟩
      exact inPointSet_map D (X.le ha.2.1) (X.le_strong _) (PX.copy_comm _) hx
  obtain ⟨lam, hlam, hbij, -, -⟩ := corollary_10_10 K D hD hD0 hls0
  refine ⟨lam, hlam, ?_⟩
  intro n L X PX t a ha hca
  exact hbij ⟨X.vertex a, PX.copy a, PX.copy_strong a, PX.copy_delta a⟩
    ⟨X.vertex t, PX.copy t, PX.copy_strong t, PX.copy_delta t⟩ (X.le ha.2.1) (X.le_strong _)
    (PX.copy_comm _) hca (infra_12_2_inactive_points K D hD hls0 PX ha (hlam.le.trans hca))


end
end AEC
end

/-! ### From infra_12_2_fw_pad -/
section
/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:466-473
- step: (f5) padded placement at one test size: from locally possible prescriptions on every bounded boundary list, Lemma 6.4's padded-order clause gives, for each bounded test size κ, a placement of the requested tuple in an enlargement of the target's E-order, keeping the old tuple fixed, with the prescribed comparison on every boundary query of size at most κ.
- excerpt: aec.tex 4782 "Apply Lemma 6.4 to the chosen boundary parameter set, keeping the old tuple fixed. The underlying E-order need not be well-ordered, so use its padded-order clause with the coherent locally possible prescriptions on every bounded subset. For each bounded desired test size, closure under the full profile-count recursion in that lemma supplies a placement in an enlargement of this E-order realizing all prescriptions through that size."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_act_forward` (tiled datum `infra_12_2_fw_datum`, presentation `infra_12_2_fw_present` with `infra_12_2_fw_present_transport`, unoccupied strip `infra_12_2_fw_strip`, local possibility `infra_12_2_fw_local`, padded placement at one test size `infra_12_2_fw_pad`, identification at the Lemma 12.5 bound `infra_12_2_fw_ident`, realization by Lemma 12.6 `infra_12_2_fw_realize`, and the assembly); no hypothesis beyond the forward step's own, except the outputs of the earlier steps of the same proof. The local possibility of `infra_12_2_fw_local` is taken as the hypothesis (it is that step's output). Split (Dec 15, REPAIR OF STUB DECOMPOSITION) into `infra_12_2_pad_levels`, `infra_12_2_pad_local`, `infra_12_2_pad_compact`, `infra_12_2_pad_match` and the assembly below; the tiled presentation `pX` of the source (the output of `infra_12_2_fw_present` for X) is added as a hypothesis, so that the source's diagrams are read in the same E-order.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_12_2_fw_realize -/
section
/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:488-492
- step: (f7) realization: a placement with the prescribed comparison on every bounded query, retaining the old tuple whose representations avoid an unoccupied convex strip of cardinality µ in the top-only tile, is realized by Lemma 12.6 by a tuple of the actual target top satisfying (15) for the larger tuple.
- excerpt: aec.tex 4784 "Apply Lemma 12.6 to this substrip. It realizes the placed comparison by a tuple v⁺ inside the actual target, retaining a⁺ and satisfying (15) for the larger tuple. This completes the forward step."
- note: Split (Dec 15, REPAIR OF STUB DECOMPOSITION) into `infra_12_2_rl_layout`, `infra_12_2_rl_bound`, `infra_12_2_rl_match`; the assembly below is proved: take the boundary layout (representing terms of the boundary occurrences, outside the top-only tile, hence outside the strip), its testing bound g from Lemma 12.5, apply Lemma 12.6 (`infra_12_6_remaining` at g) to the strip with the old coordinates retained, and read the realized tuple in the target top. REPAIR OF STUB DECOMPOSITION (Dec 15): the stub also takes `d.IsRationallyTiledAt μ` (output of `infra_12_2_fw_datum` in the same proof, needed to read the layout as Lemma 12.5's) and `CategoricalUnbounded K` (a standing hypothesis of Theorem 12.2's proof); no paper hypothesis added. Original note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_act_forward` (tiled datum `infra_12_2_fw_datum`, presentation `infra_12_2_fw_present` with `infra_12_2_fw_present_transport`, unoccupied strip `infra_12_2_fw_strip`, local possibility `infra_12_2_fw_local`, padded placement at one test size `infra_12_2_fw_pad`, identification at the Lemma 12.5 bound `infra_12_2_fw_ident`, realization by Lemma 12.6 `infra_12_2_fw_realize`, and the assembly); no hypothesis beyond the forward step's own, except the outputs of the earlier steps of the same proof.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_12_2_succ_inactive -/
section
/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:66-70
- step: If the top label is inactive, the top vertex is the vertex at the largest active label u, a proper face, and the prescribed map at u gives the lift.
- excerpt: aec.tex 4680 "If the top label is inactive, let u be the largest active label. It is a proper subset of the axis set, and the top vertex is $ X_{u}.$ Every vertex is the vertex at its largest active lower label, which is contained in u. Thus the map at u already gives all the comparisons in question. We may assume the top label is active."; 4768 "The zero-axis and inactive-top cases were addressed above."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): inactive-top case of `infra_12_2_step_succ`. "The top vertex is X_u" is Corollary 10.10's identification of an inactive vertex with the vertex at its largest active lower label (aec.tex 5196 "It also shows that an inactive vertex equals $ X_{a\_L(t)}$"), so the levels are those above Corollary 10.10's threshold.
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): assembled from `infra_12_2_inactive_bij`: every vertex X_t is identified with X_{a(t)}, a(t) its largest active lower label, which is a proper face because the top label is inactive; the lift at t is the prescribed map at a(t) carried along these identifications. The levels are the sufficiently closed levels at or above Corollary 10.10's threshold (each X_{a(t)} contains the piece H_{a(t)} of size μ).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- A bijective embedding as an isomorphism. -/
private noncomputable def equivOfBij12 {L : Language} {M N : Type u} [L.Structure M]
    [L.Structure N] (f : M ↪[L] N) (hb : Function.Bijective (f : M → N)) : M ≃[L] N where
  toFun := f
  invFun := (Equiv.ofBijective (f : M → N) hb).invFun
  left_inv := (Equiv.ofBijective (f : M → N) hb).left_inv
  right_inv := (Equiv.ofBijective (f : M → N) hb).right_inv
  map_fun' := f.map_fun'
  map_rel' := f.map_rel'

theorem infra_12_2_succ_inactive (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) (n : ℕ)
    {L : Set (Finset (Fin (n + 1)))} (hL : Admissible (n + 1) L) (htop : Finset.univ ∉ L) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, ExactBoundaryLiftingAt D (n + 1) L μ := by
  obtain ⟨lam, hlam, hbij⟩ := infra_12_2_inactive_bij K D hD hD0 hls0
  have hcl := (lamClosedLevel_eligible K).tail lam
  refine ⟨eligibleTail {μ | LamClosedLevel K μ} lam, ⟨Set.subset_univ _, hcl.2⟩, ?_⟩
  intro μ hμ X Y PX PY hX hY h hh
  have hcard : ∀ (Z : GeometricSystem K (n + 1) L), Z.UniformAt μ → ∀ a (haL : a ∈ L),
      lam ≤ Model.card (Z.vertex a) := by
    intro Z hZ a haL
    refine hμ.2.trans ?_
    rw [← hZ.2 a haL, ← Z.piece_card a haL]
    exact Cardinal.mk_set_le _
  choose a ha using hL.exists_largest
  have hne : ∀ t, a t ≠ Finset.univ := fun t h' => htop (h' ▸ (ha t).1)
  have bX : ∀ t, Function.Bijective (X.le (ha t).2.1) :=
    fun t => hbij X PX (ha t) (hcard X hX _ (ha t).1)
  have bY : ∀ t, Function.Bijective (Y.le (ha t).2.1) :=
    fun t => hbij Y PY (ha t) (hcard Y hY _ (ha t).1)
  let φX : ∀ t, (X.vertex (a t)).carrier ≃[K.τ] (X.vertex t).carrier :=
    fun t => equivOfBij12 (X.le (ha t).2.1) (bX t)
  let φY : ∀ t, (Y.vertex (a t)).carrier ≃[K.τ] (Y.vertex t).carrier :=
    fun t => equivOfBij12 (Y.le (ha t).2.1) (bY t)
  have Xtr : ∀ {r s t : Finset (Fin (n + 1))} (h1 : r ⊆ s) (h2 : s ⊆ t) (h3 : r ⊆ t) z,
      X.le h2 (X.le h1 z) = X.le h3 z :=
    fun h1 h2 h3 z => (congrArg (fun e => e z) (X.le_trans h1 h2)).symm
  have Ytr : ∀ {r s t : Finset (Fin (n + 1))} (h1 : r ⊆ s) (h2 : s ⊆ t) (h3 : r ⊆ t) z,
      Y.le h2 (Y.le h1 z) = Y.le h3 z :=
    fun h1 h2 h3 z => (congrArg (fun e => e z) (Y.le_trans h1 h2)).symm
  have hcP : ∀ r s (hr : r ≠ Finset.univ) (hs : s ≠ Finset.univ) (hrs : r ⊆ s) z,
      h.onFace s hs (X.le hrs z) = Y.le hrs (h.onFace r hr z) :=
    fun r s hr hs hrs z => congrArg (fun e => e z) (h.comm r s hr hs hrs)
  have hE : ∀ t (w : (X.vertex (a t)).carrier),
      ((φY t).comp ((h.onFace (a t) (hne t)).comp (φX t).symm)) (X.le (ha t).2.1 w) =
        Y.le (ha t).2.1 (h.onFace (a t) (hne t) w) := by
    intro t w
    show φY t (h.onFace (a t) (hne t) ((φX t).symm (φX t w))) = _
    rw [Language.Equiv.symm_apply_apply]
    rfl
  refine ⟨fun t => (φY t).comp ((h.onFace (a t) (hne t)).comp (φX t).symm), ?_, ?_, ?_, ?_⟩
  · intro t
    exact strong_of_equiv K _ (X.inK t)
  · intro t m
    beta_reduce
    have hc : PX.copy t m = X.le (ha t).2.1 (PX.copy (a t) m) :=
      (congrArg (fun e => e m) (PX.copy_comm (ha t).2.1)).symm
    rw [hc, hE, hh (a t) (hne t) m]
    exact congrArg (fun e => e m) (PY.copy_comm (ha t).2.1)
  · intro s hs x
    beta_reduce
    obtain ⟨w, rfl⟩ := (bX s).2 x
    rw [hE, hcP (a s) s (hne s) hs (ha s).2.1 w]
  · intro s t hst x
    beta_reduce
    obtain ⟨w, rfl⟩ := (bX s).2 x
    have hst' : a s ⊆ a t := (ha t).2.2 (a s) (ha s).1 ((ha s).2.1.trans hst)
    rw [Xtr (ha s).2.1 hst ((ha s).2.1.trans hst) w,
      ← Xtr hst' (ha t).2.1 ((ha s).2.1.trans hst) w, hE t (X.le hst' w), hE s w,
      hcP (a s) (a t) (hne s) (hne t) hst' w,
      Ytr hst' (ha t).2.1 ((ha s).2.1.trans hst), Ytr (ha s).2.1 hst ((ha s).2.1.trans hst)]

end
end AEC
end

/-! ### From infra_12_2_act_forward -/
section
/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:456-459
- step: (e) forward step: a bounded match satisfying (15) extends to any requested bounded tuple of the source top, by a tuple of the actual target top (tiled presentations with a top-only tile, Lemma 6.4's padded clause at the Lemma 12.5 bound, realization by Lemma 12.6 in an unoccupied convex substrip).
- excerpt: aec.tex 4778 "For a forward step, enlarge a⁻ to a requested bounded tuple v⁻ in the source top. Prescribe its joint comparisons with B⁺ by transport along h, and prescribe the actual values a⁺ for the old coordinates."; 4784 "Apply Lemma 12.6 to this substrip. It realizes the placed comparison by a tuple v⁺ inside the actual target, retaining a⁺ and satisfying (15) for the larger tuple. This completes the forward step."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_succ_active` (fewer-axis lifting on one common class `infra_12_2_act_fewer`, top cardinality `infra_12_2_act_card`, the empty match `infra_12_2_act_match_empty`, the forward step `infra_12_2_act_forward`, the backward step `infra_12_2_act_backward`, the alternating chain `infra_12_2_act_chain`, the union map `infra_12_2_act_unionmap` with atomic preservation `infra_12_2_act_atomic`, and the assembly); no hypothesis beyond `infra_12_2_succ_active`'s own. Split (Dec 15, REPAIR OF STUB DECOMPOSITION) into `infra_12_2_fw_datum`, `infra_12_2_fw_present` (with `infra_12_2_fw_present_transport`), `infra_12_2_fw_strip`, `infra_12_2_fw_local`, `infra_12_2_fw_pad`, `infra_12_2_fw_ident`, `infra_12_2_fw_realize`; the assembly below is proved (Dec 15, REPAIR OF STUB DECOMPOSITION: it also supplies the top cardinalities from `infra_12_2_act_card` to `infra_12_2_fw_ident`, and the rational tiling of the datum to `infra_12_2_fw_realize`): fix a concatenation order of the active labels, take the tiled datum, present the target, represent the old target tuple, choose a strip avoiding its positions, and chain local possibility, placement, identification and realization.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_2_act_forward (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) (SD : StableDiagram K) {n : ℕ}
    {L : Set (Finset (Fin (n + 1)))} (hL : Admissible (n + 1) L) (htop : Finset.univ ∈ L) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, (∀ m < n + 1, ∀ L' : Set (Finset (Fin m)), Admissible m L' →
          ExactBoundaryLiftingAt D m L' μ) →
      ∀ (X Y : GeometricSystem K (n + 1) L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
        X.UniformAt μ → Y.UniformAt μ →
        ∀ h : PrescribedBoundaryIso K X Y, h.IsPointed PX PY →
        ∀ {α β : Type u} (a : α → (X.vertex Finset.univ).carrier)
          (b : α → (Y.vertex Finset.univ).carrier), #α < μ → BoundaryMatch SD h μ a b →
        ∀ v : β → (X.vertex Finset.univ).carrier, #β < μ →
          ∃ w : β → (Y.vertex Finset.univ).carrier,
            BoundaryMatch SD h μ (Sum.elim a v) (Sum.elim b w) := by
  have infra_12_2_fw_datum (J₀ : Type u) [LinearOrder J₀] {n : ℕ} {L : Set (Finset (Fin n))}
      (σ : ActiveLabel L ↪ ℕ) (htop : (Finset.univ : Finset (Fin n)) ∈ L) (μ : Cardinal.{u})
      (hμ : aleph0 ≤ μ) (hJ₀ : #J₀ ≤ μ) :
      ∃ d : TiledOrders J₀ σ, d.IsAt μ ∧ d.IsRationallyTiledAt μ ∧ d.HasTopOnlyTile htop μ ∧
        #(d.Vertex Finset.univ) = μ := by
    classical
    have hne : Nonempty (SlotLabel σ) := ⟨topSlot σ htop⟩
    let H : Type u := (μ.ord * μ.ord).ToType
    have hH : #H = μ := by
      simp only [H, Cardinal.mk_toType, Ordinal.card_mul, Cardinal.card_ord]
      exact Cardinal.mul_eq_self hμ
    let R : Type u := Lex (H × ℚ)
    have hR : #R = μ := by
      change #(H × ℚ) = μ
      rw [Cardinal.mk_prod, Cardinal.lift_uzero, hH, Cardinal.mkRat, Cardinal.lift_aleph0]
      exact Cardinal.mul_aleph0_eq hμ
    have hRd : DenselyOrdered R ∧ NoMinOrder R ∧ NoMaxOrder R ∧ #R = μ :=
      ⟨show DenselyOrdered (Lex (H × ℚ)) from inferInstance, inferInstance, inferInstance, hR⟩
    let d : TiledOrders J₀ σ := ⟨fun _ => R, fun _ => R, fun _ => inferInstance, fun _ => inferInstance⟩
    have hRat : IsRationalTileAt R μ := ⟨H, inferInstance, inferInstance, hH, ⟨OrderIso.refl _⟩⟩
    refine ⟨d, ⟨fun _ => hRd, fun _ => hRd⟩, fun _ => ⟨hRat, hRat⟩,
      ⟨H, inferInstance, inferInstance, Ordinal.type_toType _, ⟨OrderIso.refl _⟩⟩, ?_⟩
    have hV : #(d.Vertex Finset.univ) = #d.Pos :=
      Cardinal.mk_congr (Equiv.subtypeUnivEquiv (fun p i _ => Finset.subset_univ _))
    rw [hV]
    change #(J₀ ⊕ (Σ _ : SlotLabel σ, (R ⊕ R))) = μ
    rw [Cardinal.mk_sum, Cardinal.mk_congr (Equiv.sigmaEquivProd _ _), Cardinal.mk_prod,
      Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, Cardinal.lift_id, hR,
      Cardinal.add_eq_self hμ, Cardinal.lift_uzero]
    have hfin : Cardinal.lift.{u} #(SlotLabel σ) < aleph0 := by
      rw [Cardinal.lift_lt_aleph0]
      haveI : Finite (SlotLabel σ) := Subtype.finite
      exact Cardinal.lt_aleph0_of_finite _
    have hpos : Cardinal.lift.{u} #(SlotLabel σ) ≠ 0 := by
      rw [Ne, Cardinal.lift_eq_zero]; exact Cardinal.mk_ne_zero_iff.2 hne
    rw [mul_comm, Cardinal.mul_eq_left hμ (hfin.le.trans hμ) hpos]
    exact Cardinal.add_eq_right hμ hJ₀
  have infra_12_2_fw_local (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
      (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
      (SD : StableDiagram K) {n : ℕ} {L : Set (Finset (Fin (n + 1)))} (hL : Admissible (n + 1) L) :
      ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
        ∀ μ ∈ T, ∀ (X Y : GeometricSystem K (n + 1) L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
          X.UniformAt μ → Y.UniformAt μ →
          ∀ h : PrescribedBoundaryIso K X Y, h.IsPointed PX PY →
          ∀ {α β : Type u} (a : α → (X.vertex Finset.univ).carrier)
            (b : α → (Y.vertex Finset.univ).carrier), BoundaryMatch SD h μ a b →
          ∀ (v : β → (X.vertex Finset.univ).carrier) {γ : Type u} (occ : γ → Σ s : {s : Finset (Fin (n + 1)) // s ≠ Finset.univ}, (X.vertex s.1).carrier),
            #((α ⊕ β) ⊕ γ) < μ →
            ∃ c : β → (Y.vertex Finset.univ).carrier,
              ∀ (σ : Cardinal.{u}) (hσ : #((α ⊕ β) ⊕ γ) ≤ σ) (hσinf : aleph0 ≤ σ)
                (hX : SD.t σ ≤ Model.card (X.vertex Finset.univ))
                (hY : SD.t σ ≤ Model.card (Y.vertex Finset.univ)),
                SD.same hσ (X.inK Finset.univ) (Y.inK Finset.univ) hX hY
                  (Sum.elim (Sum.elim a v) (fun i => X.le (Finset.subset_univ _) (occ i).2))
                  (Sum.elim (Sum.elim b c) (fun i => Y.le (Finset.subset_univ _) (h.onFace (occ i).1.1 (occ i).1.2 (occ i).2))) := by
    classical
    haveI : ArbitrarilyLarge K := arbitrarilyLarge_of_categoricalUnbounded K
    obtain ⟨Tc, hTc, hcard⟩ := infra_12_2_act_card K D hD hD0 hls0 hL
    refine ⟨_, ((hTc.inter (infra_12_2_act_tclosed SD)).tail
      (Order.succ (ls K ⊔ aleph0))).countableCofinality, ?_⟩
    rintro μ ⟨⟨⟨hμc, hμt⟩, hμl⟩, hcof⟩ X Y PX PY hXu hYu h hPt α β a b hab v γ occ hlt
    have hlμ : ls K ⊔ aleph0 < μ := Order.succ_le_iff.mp hμl
    have hω : aleph0 < μ := le_sup_right.trans_lt hlμ
    have hls : ls K < μ := le_sup_left.trans_lt hlμ
    have hXc : Model.card (X.vertex Finset.univ) = μ := hcard μ hμc X PX hXu
    have hYc : Model.card (Y.vertex Finset.univ) = μ := hcard μ hμc Y PY hYu
    -- the boundary parameters of the request with the old tuple form one bounded list
    have hαγ : #(α ⊕ γ) < μ :=
      (Cardinal.mk_le_of_injective (f := Sum.map (Sum.inl : α → α ⊕ β) (id : γ → γ))
        (Sum.map_injective.2 ⟨Sum.inl_injective, Function.injective_id⟩)).trans_lt hlt
    have hσ0 : #(α ⊕ γ) ⊔ aleph0 < μ := max_lt hαγ hω
    have htσ : SD.t (#(α ⊕ γ) ⊔ aleph0) ≤ μ := (hμt _ hσ0).le
    -- the invariant matches that list jointly with the old tuple (15)
    have H := hab occ hαγ (#(α ⊕ γ) ⊔ aleph0) le_sup_left le_sup_right
      (htσ.trans_eq hXc.symm) (htσ.trans_eq hYc.symm)
    -- bounded diagram homogeneity (Proposition 4.3) gives an isomorphism of the tops over it
    obtain ⟨e, he⟩ := (prop43_hull_back_and_forth K SD μ hls hcof (fun σ _ hσ => hμt σ hσ)).2
      (X.vertex Finset.univ) (Y.vertex Finset.univ) _ _ (X.inK _) (Y.inK _) hαγ hXc hYc
      ⟨_, le_sup_left, le_sup_right, _, _, H⟩
    refine ⟨fun j => e (v j), fun σ hσ hσinf hX hY => ?_⟩
    refine SD.of_strong hσ (X.inK _) (Y.inK _) hX hY _ _ e.toEmbedding hσinf
      (strong_of_equiv K e (X.inK _)) ?_
    rintro ((i | j) | k)
    · simpa using he (Sum.inl i)
    · rfl
    · simpa using he (Sum.inr k)
  have infra_12_2_fw_present (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
      (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) {n : ℕ}
      {L : Set (Finset (Fin n))} (hL : Admissible n L) :
      ∃ Tm : PointedOrderTemplate D, ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
        ∀ μ ∈ T, #Tm.J₀ < μ ∧
          ∀ (σ : ActiveLabel L ↪ ℕ) (d : TiledOrders Tm.J₀ σ), d.IsAt μ →
          ∀ (Y : GeometricSystem K n L) (PY : Y.IsPointed D), Y.UniformAt μ →
            Nonempty (TiledPresentation Tm d PY) := by
    classical
    obtain ⟨Tm, μ0, hall, -⟩ := proposition_11_6 K D hD hD0 hls0 hL
    obtain ⟨T9, hT9, h119⟩ := theorem_11_9 K D hD hD0 hls0 hL
    obtain ⟨Tr, hTr, hroot⟩ := infra_11_9_sc_root_iso K D hD hD0 hls0 hL
    refine ⟨Tm, eligibleTail (T9 ∩ Tr) (Order.succ (μ0 ⊔ #Tm.J₀ ⊔ aleph0)),
      (hT9.inter hTr).tail _, ?_⟩
    rintro μ ⟨⟨hμ9, hμr⟩, hμt⟩
    have hlt : μ0 ⊔ #Tm.J₀ ⊔ aleph0 < μ := Order.succ_le_iff.mp hμt
    have hμ0 : μ0 ≤ μ := (le_sup_left.trans le_sup_left).trans hlt.le
    have hJ : #Tm.J₀ < μ := (le_sup_right.trans le_sup_left).trans_lt hlt
    have hω : aleph0 ≤ μ := le_sup_right.trans hlt.le
    refine ⟨hJ, fun σ d hd Y PY hYu => ?_⟩
    obtain ⟨P, PP, hPu, -, ⟨pP⟩⟩ := (hall μ hμ0 hω).1 σ d hd
    obtain ⟨e0, he0⟩ := hroot μ hμr P Y PP PY hPu hYu
    have hpc : ∀ s (hs : s ∈ L), #(P.piece s hs) = #(Y.piece s hs) := fun s hs => by
      rw [P.piece_card, Y.piece_card, hPu.2 s hs, hYu.2 s hs]
    let e : ∀ s (hs : s ∈ L), s ≠ ∅ → P.piece s hs ≃ Y.piece s hs :=
      fun s hs _ => Classical.choice (Cardinal.eq.1 (hpc s hs))
    obtain ⟨f, hfb, -, -⟩ := (h119 μ hμ9).1 P Y PP PY hPu hYu e0 he0 e
    exact infra_12_2_fw_present_transport Tm d f hfb pP
  have infra_12_2_fw_pad (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
      (D : MinimalData K) (SD : StableDiagram K) (Tm : PointedOrderTemplate D) {n : ℕ}
      {L : Set (Finset (Fin n))} (hL : Admissible n L) (htop : (Finset.univ : Finset (Fin n)) ∈ L) :
      ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
        ∀ μ ∈ T, ∀ (σ' : ActiveLabel L ↪ ℕ) (d : TiledOrders Tm.J₀ σ'), d.IsAt μ →
          d.IsRationallyTiledAt μ → d.HasTopOnlyTile htop μ → #(d.Vertex Finset.univ) = μ →
        ∀ (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
          X.UniformAt μ → Y.UniformAt μ →
          ∀ h : PrescribedBoundaryIso K X Y, h.IsPointed PX PY →
          ∀ (pY : TiledPresentation Tm d PY) (pX : TiledPresentation Tm d PX)
            {α β : Type u} (a : α → (X.vertex Finset.univ).carrier)
            (b : α → (Y.vertex Finset.univ).carrier), #α < μ → BoundaryMatch SD h μ a b →
          ∀ v : β → (X.vertex Finset.univ).carrier, #β < μ →
          ∀ rb : α → SupportTerm Tm.E.lab Tm.E.arity (d.Vertex Finset.univ),
            (∀ i, Tm.E.realize (rb i) = pY.iso Finset.univ (b i)) →
          (∀ {γ : Type u} (occ : γ → Σ s : {s : Finset (Fin n) // s ≠ Finset.univ}, (X.vertex s.1).carrier), #((α ⊕ β) ⊕ γ) < μ →
            ∃ c : β → (Y.vertex Finset.univ).carrier,
              ∀ (σ : Cardinal.{u}) (hσ : #((α ⊕ β) ⊕ γ) ≤ σ) (hσinf : aleph0 ≤ σ)
                (hX : SD.t σ ≤ Model.card (X.vertex Finset.univ))
                (hY : SD.t σ ≤ Model.card (Y.vertex Finset.univ)),
                SD.same hσ (X.inK Finset.univ) (Y.inK Finset.univ) hX hY
                  (Sum.elim (Sum.elim a v) (fun i => X.le (Finset.subset_univ _) (occ i).2))
                  (Sum.elim (Sum.elim b c) (fun i => Y.le (Finset.subset_univ _) (h.onFace (occ i).1.1 (occ i).1.2 (occ i).2)))) →
          ∀ κ < μ, ∃ (Jstar : Type u) (_ : LinearOrder Jstar) (_ : Nonempty Jstar)
              (incl : d.Vertex Finset.univ ↪o Jstar)
              (zStar : α ⊕ β → SupportTerm Tm.E.lab Tm.E.arity Jstar),
              (∀ i, zStar (Sum.inl i) = SupportTerm.along incl (rb i)) ∧
              PlacedMatch SD h μ Tm.E incl (pY.iso Finset.univ) (Sum.elim a v) zStar κ := by
    classical
    obtain ⟨T, hT, hTμ⟩ := infra_12_2_pad_levels K SD
    refine ⟨T, hT, ?_⟩
    intro μ hμ σ' d hdAt hdRat hdTop hdcard X Y PX PY hXu hYu h hPt pY pX α β a b ha hab v hv rb hrb
      hloc κ hκ
    obtain ⟨hls, hμ0, ht, hrec⟩ := hTμ μ hμ
    choose repX hrepX using fun x : (X.vertex Finset.univ).carrier =>
      Tm.E.realize_surjective (pX.iso Finset.univ x)
    choose repB hrepB using fun o : (Σ s : {s : Finset (Fin n) // s ≠ Finset.univ}, (X.vertex s.1).carrier) =>
      Tm.E.realize_surjective (pY.iso Finset.univ (Y.le (Finset.subset_univ _) (h.onFace o.1.1 o.1.2 o.2)))
    let rep := Sum.elim repB rb
    let src : (Σ s : {s : Finset (Fin n) // s ≠ Finset.univ}, (X.vertex s.1).carrier) ⊕ α →
        (X.vertex Finset.univ).carrier := Sum.elim (fun o => X.le (Finset.subset_univ _) o.2) a
    have hζμ : #(α ⊕ β) < μ := by
      rw [mk_sum, lift_id, lift_id]; exact add_lt_of_lt hμ0.le ha hv
    let σ : Cardinal.{u} := max #(α ⊕ β) aleph0
    let bb : Cardinal.{u} := max (ls K) aleph0
    let κ' : Cardinal.{u} := max (max (max κ #α) σ) bb
    have hσμ : σ < μ := max_lt hζμ hμ0
    have hbbμ : bb < μ := max_lt hls hμ0
    have hκ'μ : κ' < μ := max_lt (max_lt (max_lt hκ ha) hσμ) hbbμ
    have hσκ' : σ ≤ κ' := le_max_of_le_left (le_max_right _ _)
    have hbbκ' : bb ≤ κ' := le_max_right _ _
    have hκ'inf : aleph0 ≤ κ' := (le_max_right _ _).trans hσκ'
    have hlab : #Tm.E.lab ≤ κ' :=
      (Tm.E.lab_small.trans Tm.E.ell_eq.le).trans ((le_max_left _ _).trans hbbκ')
    have hclosed : infra_69_pad_recursion σ bb κ' (Order.succ σ).ord < μ :=
      hrec σ κ' (le_max_right _ _) hσμ hκ'μ
    obtain ⟨P, hP⟩ := infra_12_2_pad_compact Tm.E SD rep (fun x => repX (src x))
      (fun i => repX (Sum.elim a v i)) σ bb κ' (le_max_right _ _) (le_max_left _ _) (le_max_right _ _)
      hσκ' hbbκ' hlab (fun {β'} hβ' p => infra_12_2_pad_local K D SD Tm d X Y PX PY h pX pY a v repX hrepX rep
        (fun o => hrepB o) b rb hrb (fun i => rfl) μ hμ0 ht hls hdcard hloc p (by
        rw [mk_sum, lift_id, lift_id]; exact add_lt_of_lt hμ0.le hζμ (hβ'.trans_lt hclosed)))
    haveI : Nonempty P.J := ⟨P.f (Classical.arbitrary _)⟩
    -- the old coordinates are realized at their old values (aec.tex 4782 "keeping the old tuple fixed")
    have hακ' : #α ≤ κ' := le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
    have hold : ∀ i, Tm.E.realize (P.z (Sum.inl i)) = Tm.E.realize (SupportTerm.along P.f (rb i)) := by
      intro i
      have H := hP hακ' (Sum.inr : α → (Σ s : {s : Finset (Fin n) // s ≠ Finset.univ}, (X.vertex s.1).carrier) ⊕ α)
      exact OrderPresentation.NatDiagAll.realize_eq H (c₁ := Sum.inl (Sum.inl i)) (c₂ := Sum.inr i) rfl
    let zStar : α ⊕ β → SupportTerm Tm.E.lab Tm.E.arity P.J :=
      Sum.elim (fun i => SupportTerm.along P.f (rb i)) (fun j => P.z (Sum.inr j))
    refine ⟨P.J, inferInstance, inferInstance, P.f, zStar, fun i => rfl, ?_⟩
    refine infra_12_2_pad_match K D SD Tm d X Y PX PY h pX pY a v repX hrepX rep (fun o => hrepB o)
      μ P.f zStar κ ?_
    intro γ occ hγ hγμ
    let p : γ ⊕ α → (Σ s : {s : Finset (Fin n) // s ≠ Finset.univ}, (X.vertex s.1).carrier) ⊕ α :=
      Sum.elim (fun j => Sum.inl (occ j)) Sum.inr
    have hp : #(γ ⊕ α) ≤ κ' := by
      rw [mk_sum, lift_id, lift_id]
      exact (add_le_add (hγ.trans (le_max_of_le_left (le_max_of_le_left (le_max_left _ _)))) hακ').trans
        (add_eq_self hκ'inf).le
    have H := (Tm.E.natPlacementRel SD).reindex _ _
      (Sum.map id Sum.inl : (α ⊕ β) ⊕ γ → (α ⊕ β) ⊕ (γ ⊕ α)) (hP hp p)
    have hR : (fun c => Sum.elim (fun i => repX (Sum.elim a v i)) (fun j => repX (src (p j)))
        (Sum.map id Sum.inl c)) = Sum.elim (fun i => repX (Sum.elim a v i))
          (fun j => repX (X.le (Finset.subset_univ _) (occ j).2)) := by
      funext c; rcases c with c | c <;> rfl
    have hL : ∀ c, Tm.E.realize (Sum.elim zStar (fun j => SupportTerm.along P.f (rep (Sum.inl (occ j)))) c) =
        Tm.E.realize (P.joint (fun j => rep (p j)) (Sum.map id Sum.inl c)) := by
      rintro ((i | j) | g)
      · exact (hold i).symm
      · rfl
      · rfl
    exact (Tm.E.natPlacementRel SD).trans _ _ _
      (OrderPresentation.NatDiagAll.of_realize_eq _ _ hL) (hR ▸ H)
  have infra_12_2_fw_realize (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
      (D : MinimalData K) (SD : StableDiagram K) (Tm : PointedOrderTemplate D) :
      ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
        ∀ μ ∈ T, ∀ {n : ℕ} {L : Set (Finset (Fin n))} (σ' : ActiveLabel L ↪ ℕ)
          (htop : (Finset.univ : Finset (Fin n)) ∈ L) (d : TiledOrders Tm.J₀ σ'),
          d.IsRationallyTiledAt μ → #(d.Vertex Finset.univ) = μ →
        ∀ (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
          (h : PrescribedBoundaryIso K X Y) (pY : TiledPresentation Tm d PY)
          {α β : Type u} (a : α → (X.vertex Finset.univ).carrier)
          (b : α → (Y.vertex Finset.univ).carrier) (v : β → (X.vertex Finset.univ).carrier),
          #α < μ → #β < μ →
        ∀ rb : α → SupportTerm Tm.E.lab Tm.E.arity (d.Vertex Finset.univ),
          (∀ i, Tm.E.realize (rb i) = pY.iso Finset.univ (b i)) →
        ∀ V : Set (d.Vertex Finset.univ), V.OrdConnected → #V = μ →
          (∀ p ∈ V, d.tileOf p.1 = some (topSlot σ' htop)) → (∀ i k, (rb i).pos k ∉ V) →
        ∀ {Jstar : Type u} [LinearOrder Jstar] [Nonempty Jstar] (incl : d.Vertex Finset.univ ↪o Jstar)
          (zStar : α ⊕ β → SupportTerm Tm.E.lab Tm.E.arity Jstar),
          (∀ i, zStar (Sum.inl i) = SupportTerm.along incl (rb i)) →
          PlacedMatch SD h μ Tm.E incl (pY.iso Finset.univ) (Sum.elim a v) zStar μ →
          ∃ w : β → (Y.vertex Finset.univ).carrier,
            BoundaryMatch SD h μ (Sum.elim a v) (Sum.elim b w) := by
    classical
    obtain ⟨g, T1, hT1, hbound⟩ := infra_12_2_rl_bound K D SD Tm
    obtain ⟨T2, hT2, h126⟩ := infra_12_6_remaining K Tm.E SD g
    refine ⟨eligibleTail (T1 ∩ T2) (Order.succ aleph0), (hT1.inter hT2).tail _, ?_⟩
    rintro μ ⟨⟨hμ1, hμ2⟩, hμω⟩ n L σ' htop d hdRat hdcard X Y PX PY h pY α β a b v ha hb rb hrb
      V hVc hVcard hVtop hrbV Jstar _ _ incl zStar hold hpl
    have hω : aleph0 < μ := Order.succ_le_iff.mp hμω
    obtain ⟨q0, hq0, hq0top⟩ := infra_12_2_rl_layout Tm htop d h pY
    have hq0V : ∀ o k, (q0 o).pos k ∉ V := fun o k hk => hq0top o k (hVtop _ hk)
    have hLTB : LayoutTestingBound K Tm.E SD q0 μ g := hbound μ hμ1 σ' d hdRat hdcard X Y PY h pY q0 hq0
    have hσ : #(α ⊕ β) < μ := by
      rw [Cardinal.mk_sum]
      simp only [Cardinal.lift_id]
      exact add_lt_of_lt hω.le ha hb
    obtain ⟨z, hzold, hz⟩ := h126 μ hμ2 (J := d.Vertex Finset.univ) (Jstar := Jstar) incl V hdcard hVc hVcard q0 hq0V hLTB #(α ⊕ β) le_rfl hσ
      zStar (Set.range Sum.inl) (by
        rintro _ ⟨i, rfl⟩
        exact ⟨rb i, hrbV i, hold i⟩)
    exact ⟨_, infra_12_2_rl_match SD Tm d h pY μ hω a b v rb hrb incl zStar hpl q0 hq0 z
      (fun i => (hzold _ ⟨i, rfl⟩).symm.trans (hold i)) hz⟩
  classical
  obtain ⟨Tm, T1, hT1, hpres⟩ := infra_12_2_fw_present K D hD hD0 hls0 hL
  obtain ⟨T2, hT2, hloc⟩ := infra_12_2_fw_local K D hD hD0 hls0 SD hL
  obtain ⟨T3, hT3, hpad⟩ := infra_12_2_fw_pad K D SD Tm hL htop
  obtain ⟨T4, hT4, hid⟩ := infra_12_2_fw_ident K D SD Tm hL htop
  obtain ⟨T5, hT5, hreal⟩ := infra_12_2_fw_realize K D SD Tm
  obtain ⟨T6, hT6, hcard⟩ := infra_12_2_act_card K D hD hD0 hls0 hL
  refine ⟨eligibleTail (((((T1 ∩ T2) ∩ T3) ∩ T4) ∩ T5) ∩ T6) (Order.succ aleph0),
    (((((hT1.inter hT2).inter hT3).inter hT4).inter hT5).inter hT6).tail _, ?_⟩
  rintro μ ⟨⟨⟨⟨⟨⟨hμ1, hμ2⟩, hμ3⟩, hμ4⟩, hμ5⟩, hμ6⟩, hμω⟩ hfew X Y PX PY hXu hYu h hPt α β a b ha hab
    v hv
  have hμ0 : aleph0 < μ := Order.succ_le_iff.mp hμω
  obtain ⟨hJ₀, hpresμ⟩ := hpres μ hμ1
  -- a fixed concatenation order of the active labels (aec.tex 4388)
  let σ' : ActiveLabel L ↪ ℕ :=
    ⟨_, (Countable.exists_injective_nat (ActiveLabel L)).choose_spec⟩
  -- the tiled datum with a top-only tile (aec.tex 4770)
  obtain ⟨d, hdAt, hdRat, hdTop, hdcard⟩ :=
    infra_12_2_fw_datum Tm.J₀ σ' htop μ hμ0.le hJ₀.le
  obtain ⟨pY⟩ := hpresμ σ' d hdAt Y PY hYu
  obtain ⟨pX⟩ := hpresμ σ' d hdAt X PX hXu
  -- representations of the old target tuple
  choose rb hrb using fun i => Tm.E.realize_surjective (pY.iso Finset.univ (b i))
  let P : Set (d.Vertex Finset.univ) := ⋃ i, Set.range (rb i).pos
  have hPμ : #P < μ := by
    refine (Cardinal.mk_iUnion_le _).trans_lt (Cardinal.mul_lt_of_lt hμ0.le ha ?_)
    exact (ciSup_le' fun i => (Cardinal.lt_aleph0_of_finite _).le).trans_lt hμ0
  -- an unoccupied convex strip in the top-only tile (aec.tex 4784)
  obtain ⟨V, hVc, hVcard, hVP, hVtop⟩ := infra_12_2_fw_strip d htop μ hμ0.le hdTop P hPμ
  have hrbV : ∀ i k, (rb i).pos k ∉ V := fun i k hk =>
    Set.disjoint_left.1 hVP hk (Set.mem_iUnion.2 ⟨i, k, rfl⟩)
  -- local possibility, placement at every test size, identification (aec.tex 4778–4782)
  have hpad' := hpad μ hμ3 σ' d hdAt hdRat hdTop hdcard X Y PX PY hXu hYu h hPt pY pX a b ha hab
    v hv rb hrb (fun occ hlt => hloc μ hμ2 X Y PX PY hXu hYu h hPt a b hab v occ hlt)
  obtain ⟨Jstar, _, _, incl, zStar, hold, hplace⟩ :=
    hid μ hμ4 σ' d hdAt hdRat hdTop hdcard X Y PX PY hXu hYu (hcard μ hμ6 X PX hXu)
      (hcard μ hμ6 Y PY hYu) h hPt pY a b ha hab v hv rb hrb hpad'
  -- realization by Lemma 12.6 (aec.tex 4784)
  exact hreal μ hμ5 σ' htop d hdRat hdcard X Y PX PY h pY a b v ha hv rb hrb V hVc hVcard hVtop hrbV
    incl zStar hold hplace

end
end AEC
end

/-! ### From infra_12_2_act_backward -/
section
/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:492-493
- step: (f) backward step: a bounded match satisfying (15) extends to any requested bounded tuple of the target top; the forward step for the interchanged systems and h⁻¹.
- excerpt: aec.tex 4784 "Interchanging the two systems and using h⁻¹ gives the backward step with the same invariant."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_succ_active` (fewer-axis lifting on one common class `infra_12_2_act_fewer`, top cardinality `infra_12_2_act_card`, the empty match `infra_12_2_act_match_empty`, the forward step `infra_12_2_act_forward`, the backward step `infra_12_2_act_backward`, the alternating chain `infra_12_2_act_chain`, the union map `infra_12_2_act_unionmap` with atomic preservation `infra_12_2_act_atomic`, and the assembly); no hypothesis beyond `infra_12_2_succ_active`'s own.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_2_act_backward (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) (SD : StableDiagram K) {n : ℕ}
    {L : Set (Finset (Fin (n + 1)))} (hL : Admissible (n + 1) L) (htop : Finset.univ ∈ L) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, (∀ m < n + 1, ∀ L' : Set (Finset (Fin m)), Admissible m L' →
          ExactBoundaryLiftingAt D m L' μ) →
      ∀ (X Y : GeometricSystem K (n + 1) L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
        X.UniformAt μ → Y.UniformAt μ →
        ∀ h : PrescribedBoundaryIso K X Y, h.IsPointed PX PY →
        ∀ {α β : Type u} (a : α → (X.vertex Finset.univ).carrier)
          (b : α → (Y.vertex Finset.univ).carrier), #α < μ → BoundaryMatch SD h μ a b →
        ∀ w : β → (Y.vertex Finset.univ).carrier, #β < μ →
          ∃ v : β → (X.vertex Finset.univ).carrier,
            BoundaryMatch SD h μ (Sum.elim a v) (Sum.elim b w) := by
  obtain ⟨T, hT, hF⟩ := infra_12_2_act_forward K D hD hD0 hls0 SD hL htop
  refine ⟨T, hT, fun μ hμ hfew X Y PX PY hXu hYu h hP α β a b hα hab w hw => ?_⟩
  obtain ⟨v, hv⟩ := hF μ hμ hfew Y X PY PX hYu hXu h.symm
    (PrescribedBoundaryIso.isPointed_symm hP) b a hα hab.symm w hw
  exact ⟨v, BoundaryMatch.of_symm hv⟩

end
end AEC
end
