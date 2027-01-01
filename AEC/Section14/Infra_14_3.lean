module

public import AEC.Section14.ResultsSupport
public import AEC.Section10.ResultsSupport
public import AEC.Section14.LiftStage
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import AEC.Section8.Lemma85Subchain
public import Mathlib.Order.WellFounded
public import AEC.Section14.Infra_14_2
public import AEC.Section11.Lemma115
public import AEC.Section2.DirectedLimit
public import AEC.Section11.Infra_11_5_a
public import AEC.Section12.SplitLastAxis
public import AEC.Section12.Infra_12_3_a
public import AEC.Section11.PointBasis
public import AEC.Section2.ChainLift
public import AEC.Section4.ClosedLevels
public import AEC.Section14.LiftChain
public import AEC.Section10.Results

@[expose] public section
/-! ### From infra_14_3_base -/
section
/-!
For κ = γ all pieces have size γ, so Theorem 12.2 applies at the chosen common level.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- A countable family of unbounded classes closed under strictly increasing countable suprema
has a common member above any given cardinal (Theorem 13.5's common level). -/
theorem exists_mem_iInter_eligible (T : ℕ → Set Cardinal.{u})
    (hT : ∀ n, EligibleSubclass Set.univ (T n)) (κ : Cardinal.{u}) :
    ∃ γ, κ ≤ γ ∧ ∀ n, γ ∈ T n := by
  classical
  let U : ℕ → Set Cardinal.{u} := fun n =>
    Nat.rec (T 0) (fun m prev => prev ∩ T (m + 1)) n
  have hU : ∀ n, EligibleSubclass Set.univ (U n) := by
    intro n
    induction n with
    | zero => exact hT 0
    | succ m ih => exact EligibleSubclass.inter ih (hT (m + 1))
  have hUanti : ∀ n m, n ≤ m → U m ⊆ U n := by
    intro n m hnm
    induction hnm with
    | refl => exact subset_rfl
    | step _ ih => exact fun x hx => ih hx.1
  have hUT : ∀ n, U n ⊆ T n := by
    intro n
    cases n with
    | zero => exact subset_rfl
    | succ m => exact fun x hx => hx.2
  let seq : ℕ → Cardinal.{u} := fun n =>
    Nat.rec (Classical.choose ((hU 0).2.1 κ))
      (fun m prev => Classical.choose ((hU (m + 1)).2.1 (Order.succ prev))) n
  have hmem : ∀ n, seq n ∈ U n := by
    intro n
    cases n with
    | zero => exact (Classical.choose_spec ((hU 0).2.1 κ)).2
    | succ m => exact (Classical.choose_spec ((hU (m + 1)).2.1 (Order.succ (seq m)))).2
  have hstep : ∀ m, Order.succ (seq m) ≤ seq (m + 1) := fun m =>
    (Classical.choose_spec ((hU (m + 1)).2.1 (Order.succ (seq m)))).1
  have hstrict : StrictMono seq :=
    strictMono_nat_of_lt_succ fun m => (Order.lt_succ _).trans_le (hstep m)
  refine ⟨sSup (Set.range seq), ?_, ?_⟩
  · exact (Classical.choose_spec ((hU 0).2.1 κ)).1.trans
      (le_csSup bddAbove_of_small ⟨0, rfl⟩)
  · intro j
    let tail : ℕ → Cardinal.{u} := fun n => seq (n + j)
    have htail : ∀ n, tail n ∈ U j := fun n => hUanti j (n + j) (Nat.le_add_left j n) (hmem _)
    have htailStrict : StrictMono tail := fun a b hab => hstrict (Nat.add_lt_add_right hab j)
    have hsup : sSup (Set.range tail) ∈ U j := (hU j).2.2.sup tail htail htailStrict
    have hsame : sSup (Set.range tail) = sSup (Set.range seq) := by
      apply le_antisymm
      · exact csSup_le_csSup bddAbove_of_small (Set.range_nonempty _)
          (by rintro _ ⟨n, rfl⟩; exact ⟨n + j, rfl⟩)
      · refine csSup_le (Set.range_nonempty _) ?_
        rintro _ ⟨n, rfl⟩
        exact (hstrict.monotone (Nat.le_add_right n j)).trans
          (le_csSup bddAbove_of_small ⟨n, rfl⟩)
    exact hUT j (hUanti j j le_rfl (hsame ▸ hsup))

theorem infra_14_3_base (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    (κ0 : Cardinal.{u}) :
    ∃ γ : Cardinal.{u}, κ0 ≤ γ ∧ aleph0 ≤ γ ∧
      ∀ {n : ℕ} {L : Set (Finset (Fin n))} (_hL : Admissible n L)
        (A : CardinalAssignment n L γ)
        (_hconst : ∀ s, s ∈ L → A.kappa s = γ)
        (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
        (_hassign : ∀ s (hs : s ∈ L),
          X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s)
        (h : PrescribedBoundaryIso K X Y), h.IsPointed PX PY →
          BoundaryExtendsToTop PX PY h := by
  classical
  -- Theorem 12.2 gives a closed unbounded class of good levels for each shape.
  have allk : ∀ k {L : Set (Finset (Fin k))}, Admissible k L →
      ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
        ∀ μ ∈ T, ExactBoundaryLiftingAt D k L μ := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k IH =>
      intro L hL
      exact infra_12_2_step K D hD hD0 hls0 k (fun m hm L' hL' => IH m hm hL') hL
  let ι := Σ k : ℕ, Finset (Finset (Fin k))
  let Tf : ι → Set Cardinal.{u} := fun i =>
    if h : Admissible i.1 (↑i.2 : Set (Finset (Fin i.1))) then Classical.choose (allk i.1 h)
    else Set.univ
  have hTf : ∀ i, EligibleSubclass Set.univ (Tf i) := by
    intro i
    by_cases h : Admissible i.1 (↑i.2 : Set (Finset (Fin i.1)))
    · simp only [Tf, dite_eq_left h]
      exact (Classical.choose_spec (allk i.1 h)).1
    · simp only [Tf, dite_eq_right h]
      exact ⟨subset_rfl, fun κ => ⟨κ, le_rfl, trivial⟩, ⟨fun _ _ _ => trivial⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  obtain ⟨γ, hγκ, hγT⟩ := exists_mem_iInter_eligible (fun m => Tf (e m))
    (fun m => hTf (e m)) (max κ0 ℵ₀)
  have hγ : ℵ₀ ≤ γ := (le_max_right _ _).trans hγκ
  refine ⟨γ, (le_max_left _ _).trans hγκ, hγ, ?_⟩
  intro n L hL A hconst X Y PX PY hassign h hpt
  have hγmem : ∀ i, γ ∈ Tf i := by
    intro i
    obtain ⟨m, rfl⟩ := he i
    exact hγT m
  have hF : ∃ F : Finset (Finset (Fin n)), (↑F : Set (Finset (Fin n))) = L :=
    ⟨L.toFinset, by simp⟩
  obtain ⟨F, hFL⟩ := hF
  have hAd : Admissible n (↑F) := by simpa [hFL] using hL
  have hθ : γ ∈ Classical.choose (allk n hL) := by
    have h1 : γ ∈ Tf ⟨n, F⟩ := hγmem _
    simp only [Tf, dite_eq_left hAd] at h1
    have : Classical.choose (allk n hL) = Classical.choose (allk n hAd) := by
      subst hFL
      rfl
    rw [this]
    exact h1
  have hlift := (Classical.choose_spec (allk n hL)).2 γ hθ
  let X' : GeometricSystem K n L := { X with level := γ }
  let Y' : GeometricSystem K n L := { Y with level := γ }
  have hUX : X'.UniformAt γ := by
    refine ⟨rfl, ?_⟩
    intro s hs
    rw [(hassign s hs).1, hconst s hs]
  have hUY : Y'.UniformAt γ := by
    refine ⟨rfl, ?_⟩
    intro s hs
    rw [(hassign s hs).2, hconst s hs]
  let PX' : X'.IsPointed D :=
    { copy := PX.copy
      copy_strong := PX.copy_strong
      copy_delta := PX.copy_delta
      root_diagram := PX.root_diagram
      copy_comm := PX.copy_comm
      inP_eq := PX.inP_eq
      indep_eq := PX.indep_eq
      piece_disjoint := PX.piece_disjoint
      piece_indep := PX.piece_indep }
  let PY' : Y'.IsPointed D :=
    { copy := PY.copy
      copy_strong := PY.copy_strong
      copy_delta := PY.copy_delta
      root_diagram := PY.root_diagram
      copy_comm := PY.copy_comm
      inP_eq := PY.inP_eq
      indep_eq := PY.indep_eq
      piece_disjoint := PY.piece_disjoint
      piece_indep := PY.piece_indep }
  let h' : PrescribedBoundaryIso K X' Y' :=
    { onFace := h.onFace
      onFace_strong := h.onFace_strong
      comm := h.comm }
  have hpt' : h'.IsPointed PX' PY' := hpt
  obtain ⟨e, heS, heC, heF, heL⟩ := hlift X' Y' PX' PY' hUX hUY h' hpt'
  refine ⟨e Finset.univ, heS _, heC _, ?_⟩
  intro s hs x
  rw [heL s Finset.univ (Finset.subset_univ s) x, heF s hs x]

end
end AEC
end

/-! ### From infra_14_3_st_card_cof -/
section
/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:291-299
- step: Here are the cardinal calculations at proper stages.
- excerpt: If κ is a regular limit cardinal, there are fewer than κ earlier stages at every i < δ = κ. Regularity bounds their sizes and their union by a cardinal below κ. ... If κ is singular, at a proper stage i < δ fewer than cf(κ) earlier cardinals have been used. Their supremum is therefore below κ. Both that supremum and |i| have a common cardinal bound below κ ... Their maximum bounds the union and can be used in choosing χ.

The cardinal calculation behind the three cases (successor, regular limit, singular) of aec.tex 5276–5280: fewer than cf(κ) cardinals below κ have sum below κ. INTERPRETATION (Dec 15): the paper's case split is the case analysis of this single bound; the successor case ("Every proper stage index has cardinality at most τ") is the instance cf(τ⁺) = τ⁺.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_3_st_card_cof {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {ι : Type u}
    (hι : #ι < κ.ord.cof) (a : ι → Cardinal.{u}) (ha : ∀ i, a i < κ) :
    Cardinal.sum a < κ := by
  have hsup : ⨆ i, a i < κ := Cardinal.iSup_lt_of_lt_cof_ord hι ha
  have hικ : #ι < κ := hι.trans_le (Ordinal.cof_ord_le κ)
  refine (Cardinal.sum_le_lift_mk_mul_iSup a).trans_lt ?_
  rw [Cardinal.lift_id]
  exact Cardinal.mul_lt_of_lt hκ hικ hsup

end
end AEC
end

/-! ### From infra_14_3_st_card_incr -/
section
/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:319-327
- step: At a limit their sizes are the same cardinal sum of the initial piece and the previously added disjoint pieces.
- excerpt: The variable pieces have equal sizes on the two sides and at all growing labels. This is immediate initially and at successors, where the same additional cardinal χ is used everywhere. At a limit their sizes are the same cardinal sum of the initial piece and the previously added disjoint pieces.

Two well-ordered families of sets whose new parts P_i \ ⋃_{j<i} P_j have equal sizes have unions of equal size (aec.tex 5282).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- A union over a well-order is the disjoint union of the new parts. -/
theorem iUnion_eq_iUnion_new143 {I : Type u} [LinearOrder I] [WellFoundedLT I] {α : Type u}
    (P : I → Set α) : ⋃ i, P i = ⋃ i, (P i \ ⋃ (j) (_ : j < i), P j) := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_sdiff, not_exists, not_and]
  constructor
  · rintro ⟨i, hi⟩
    have hne : {i | x ∈ P i}.Nonempty := ⟨i, hi⟩
    obtain ⟨i₀, hi₀, hmin⟩ := wellFounded_lt.has_min _ hne
    exact ⟨i₀, hi₀, fun j hj hx => hmin j hx hj⟩
  · rintro ⟨i, hi, -⟩
    exact ⟨i, hi⟩

/-- The new parts of a family over a linear order are pairwise disjoint. -/
theorem pairwise_disjoint_new143 {I : Type u} [LinearOrder I] {α : Type u} (P : I → Set α) :
    Pairwise (Function.onFun Disjoint fun i => P i \ ⋃ (j) (_ : j < i), P j) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact Set.disjoint_left.2 fun x hx hy =>
      hy.2 (Set.mem_iUnion₂.2 ⟨i, h, hx.1⟩)
  · exact Set.disjoint_left.2 fun x hx hy =>
      hx.2 (Set.mem_iUnion₂.2 ⟨j, h, hy.1⟩)

theorem infra_14_3_st_card_incr {I : Type u} [LinearOrder I] [WellFoundedLT I] {α β : Type u}
    (P : I → Set α) (P' : I → Set β)
    (hinc : ∀ i, #↥(P i \ ⋃ (j) (_ : j < i), P j) = #↥(P' i \ ⋃ (j) (_ : j < i), P' j)) :
    #↥(⋃ i, P i) = #↥(⋃ i, P' i) := by
  rw [iUnion_eq_iUnion_new143 P, iUnion_eq_iUnion_new143 P',
    mk_iUnion_eq_sum_mk (pairwise_disjoint_new143 P),
    mk_iUnion_eq_sum_mk (pairwise_disjoint_new143 P')]
  exact congrArg Cardinal.sum (funext hinc)

end
end AEC
end

/-! ### From infra_14_3_st_ch_bound -/
section
/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:246-248
- step: Choose a cardinal χ < κ which bounds γ, all retained piece sizes, all old vertex sizes, and the next requested enumeration segments.
- excerpt: Choose a cardinal χ < κ which bounds γ, all retained piece sizes, all old vertex sizes, and the next requested enumeration segments.

Finitely many cardinals below the infinite κ, and γ < κ, have a common bound χ with γ ≤ χ < κ (aec.tex 5262, 5264). REPAIR OF STUB DECOMPOSITION: piece of `infra_14_3_st_chain`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open Cardinal

theorem infra_14_3_st_ch_bound {κ γ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hγκ : γ < κ)
    {ι : Type u} [Finite ι] (a : ι → Cardinal.{u}) (ha : ∀ i, a i < κ) :
    ∃ χ, γ ≤ χ ∧ χ < κ ∧ ∀ i, a i ≤ χ := by
  classical
  haveI := Fintype.ofFinite ι
  have hbot : (⊥ : Cardinal.{u}) < κ := lt_of_le_of_lt bot_le hγκ
  refine ⟨γ ⊔ Finset.univ.sup a, le_sup_left, sup_lt_iff.2 ⟨hγκ, ?_⟩, fun i => ?_⟩
  · exact (Finset.sup_lt_iff hbot).2 fun i _ => ha i
  · exact (Finset.le_sup (f := a) (Finset.mem_univ i)).trans le_sup_right

end
end AEC
end

/-! ### From infra_14_3_st_ch_cofinal -/
section
/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:210-216
- step: Let δ = cf(κ). Choose an increasing sequence (α_i : i < δ) of ordinals below κ, cofinal in κ.
- excerpt: Let δ = cf(κ). Choose an increasing sequence $ (α_{i}: i < $ δ) of ordinals below κ, cofinal in κ

The stage indices (aec.tex 5256): a well-order J of type cf(κ), nonempty, without a largest element, every proper initial segment of size below cf(κ), and an increasing cofinal map into the ordinals below κ (as `κ.ord.ToType`). REPAIR OF STUB DECOMPOSITION: piece of `infra_14_3_st_chain`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open Cardinal

theorem infra_14_3_st_ch_cofinal {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    ∃ (J : Type u) (_ : LinearOrder J) (_ : WellFoundedLT J) (_ : Nonempty J)
      (α : J → κ.ord.ToType), Monotone α ∧ (∀ a, ∃ i, a < α i) ∧ (∀ i : J, ∃ j, i < j) ∧
      ∀ i : J, #(Set.Iio i) < κ.ord.cof := by
  haveI : Nonempty κ.ord.ToType :=
    Cardinal.nonempty_ord_toType (ne_of_gt (lt_of_lt_of_le Cardinal.aleph0_pos hκ))
  haveI : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder hκ
  obtain ⟨J, _, _, _, s, hs, hcof, -, hIio⟩ := MarkedChain85.regular_cofinal_subchain κ.ord.ToType
  rw [Ordinal.cof_toType] at hIio
  refine ⟨J, inferInstance, inferInstance, inferInstance, s, hs.monotone, ?_, ?_, hIio⟩
  · intro a
    obtain ⟨a', ha'⟩ := exists_gt a
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hcof a'
    exact ⟨i, ha'.trans_le hi⟩
  · intro i
    obtain ⟨a', ha'⟩ := exists_gt (s i)
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hcof a'
    exact ⟨j, hs.lt_iff_lt.mp (ha'.trans_le hj)⟩

end
end AEC
end

/-! ### From infra_14_3_st_ch_cover -/
section
/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:329-336
- step: Finally take the unions over i < δ. The requested enumeration segments are cofinal, so these unions are the two original systems.
- excerpt: Finally take the unions over i < δ. The requested enumeration segments are cofinal, so these unions are the two original systems.

Reading off the chain (aec.tex 5284): the stages form a chain, so they are directed; every point is some enumeration value below some α_i, and the next index after i is a successor index whose requested segment contains it. REPAIR OF STUB DECOMPOSITION: piece of `infra_14_3_st_chain`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_3_st_ch_cover {K : AbstractElementaryClass.{u}} {D : MinimalData K} {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L}
    {PX : X.IsPointed D} {PY : Y.IsPointed D} {h : PrescribedBoundaryIso K X Y}
    {HX : ∀ s, s ∈ L → Set (X.vertex s).carrier} {HY : ∀ s, s ∈ L → Set (Y.vertex s).carrier}
    {γ : Cardinal.{u}} {A : CardinalAssignment n L γ} {κ : Cardinal.{u}}
    (J : Type u) [LinearOrder J] [WellFoundedLT J] [Nonempty J] (hnomax : ∀ i : J, ∃ j, i < j)
    (α : J → κ.ord.ToType) (hα : Monotone α) (hcof : ∀ a, ∃ i, a < α i)
    (eX : ∀ t, κ.ord.ToType → (X.vertex t).carrier) (eY : ∀ t, κ.ord.ToType → (Y.vertex t).carrier)
    (heX : ∀ t, Function.Surjective (eX t)) (heY : ∀ t, Function.Surjective (eY t))
    (S : J → LiftStage D PX PY h HX HY A κ) (hle : ∀ i j, i ≤ j → (S i).Le (S j))
    (hreqX : ∀ i, (∃ j, j < i ∧ ∀ k, k < i → k ≤ j) → ∀ t a, a < α i →
      eX t a ∈ Set.range ((S i).intoX.onVertex t))
    (hreqY : ∀ i, (∃ j, j < i ∧ ∀ k, k < i → k ≤ j) → ∀ t a, a < α i →
      eY t a ∈ Set.range ((S i).intoY.onVertex t)) :
    (∀ i j, ∃ k, (S i).Le (S k) ∧ (S j).Le (S k)) ∧
      (∀ t (x : (X.vertex t).carrier), ∃ i y, (S i).intoX.onVertex t y = x) ∧
      ∀ t (y : (Y.vertex t).carrier), ∃ i z, (S i).intoY.onVertex t z = y := by
  have hsucc : ∀ i : J, ∃ i', i < i' ∧ ∀ k, k < i' → k ≤ i := by
    intro i
    obtain ⟨j, hj⟩ := hnomax i
    have hne : ({k | i < k} : Set J).Nonempty := ⟨j, hj⟩
    refine ⟨(wellFounded_lt (α := J)).min _ hne, (wellFounded_lt (α := J)).min_mem _ hne,
      fun k hk => ?_⟩
    by_contra hki
    exact (wellFounded_lt (α := J)).not_lt_min _ (show k ∈ {k | i < k} from not_le.1 hki) hk
  have hcov : ∀ a, ∃ i, (∃ j, j < i ∧ ∀ k, k < i → k ≤ j) ∧ a < α i := by
    intro a
    obtain ⟨i, hi⟩ := hcof a
    obtain ⟨i', hii', hmx⟩ := hsucc i
    exact ⟨i', ⟨i, hii', hmx⟩, hi.trans_le (hα hii'.le)⟩
  refine ⟨fun i j => ⟨max i j, hle _ _ (le_max_left _ _), hle _ _ (le_max_right _ _)⟩, ?_, ?_⟩
  · intro t x
    obtain ⟨a, rfl⟩ := heX t x
    obtain ⟨i, hi, ha⟩ := hcov a
    obtain ⟨y, hy⟩ := hreqX i hi t a ha
    exact ⟨i, y, hy⟩
  · intro t y
    obtain ⟨a, rfl⟩ := heY t y
    obtain ⟨i, hi, ha⟩ := hcov a
    obtain ⟨z, hz⟩ := hreqY i hi t a ha
    exact ⟨i, z, hz⟩

end
end AEC
end

/-! ### From infra_14_3_st_ch_rec -/
section
/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:210-216
- step: We construct continuous chains of subsystems ... and compatible full system isomorphisms
- excerpt: Let δ = cf(κ). ... We construct continuous chains of subsystems $ (U_{i^{-}}: i < $ δ), $ (U_{i^{+}}: i < $ δ), and compatible full system isomorphisms $ f_{i}: U_{i^{-}} ≃ U_{i^{+}}. $

Recursion with history along a well-order (the construction of the chain, aec.tex 5256): if a new element can be chosen after every admissible history, there is a sequence each of whose elements is admissible after its own history. REPAIR OF STUB DECOMPOSITION: piece of `infra_14_3_st_chain`.
-/


namespace AEC
section

universe u v

set_option linter.unusedVariables false

open Cardinal

theorem infra_14_3_st_ch_rec {J : Type u} [LinearOrder J] [WellFoundedLT J] {σ : Type v}
    (Q : ∀ i : J, ({j // j < i} → σ) → σ → Prop)
    (step : ∀ i (c : {j // j < i} → σ),
      (∀ x : {j // j < i}, Q x.1 (fun y => c ⟨y.1, y.2.trans x.2⟩) (c x)) → ∃ b, Q i c b) :
    ∃ F : J → σ, ∀ i, Q i (fun j => F j.1) (F i) := by
  classical
  rcases isEmpty_or_nonempty J with hJ | hJ
  · exact ⟨fun i => isEmptyElim i, fun i => isEmptyElim i⟩
  obtain ⟨i0, -, hi0⟩ := (wellFounded_lt (α := J)).has_min Set.univ
    ⟨Classical.arbitrary J, trivial⟩
  haveI : IsEmpty {j // j < i0} := ⟨fun x => hi0 x.1 trivial x.2⟩
  haveI : Nonempty σ := ⟨Classical.choose (step i0 isEmptyElim (fun x => isEmptyElim x))⟩
  let G : ∀ i : J, (∀ j : J, j < i → σ) → σ := fun i r =>
    if h : ∀ x : {j // j < i}, Q x.1 (fun y => r y.1 (y.2.trans x.2)) (r x.1 x.2) then
      Classical.choose (step i (fun x => r x.1 x.2) h)
    else Classical.arbitrary σ
  let F : J → σ := (wellFounded_lt (α := J)).fix G
  have hF : ∀ i, F i = G i (fun j _ => F j) := fun i => (wellFounded_lt (α := J)).fix_eq G i
  refine ⟨F, fun i => (wellFounded_lt (α := J)).induction (C := fun i => Q i (fun j => F j.1) (F i)) i ?_⟩
  intro i ih
  have h : ∀ x : {j // j < i}, Q x.1 (fun y => F y.1) (F x.1) := fun x => ih x.1 x.2
  rw [hF i]
  simp only [G, h, implies_true, ↓reduceDIte]
  exact Classical.choose_spec (step i (fun x => F x.1) h)

end
end AEC
end

/-! ### From infra_14_3_st_ch_reqsize -/
section
/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:246-248
- step: the next requested enumeration segments
- excerpt: Choose a cardinal χ < κ which bounds γ, all retained piece sizes, all old vertex sizes, and the next requested enumeration segments.

The requested points at a stage, an initial segment below some α_i of the enumerations of the finitely many vertices, are fewer than κ (aec.tex 5264, 5276–5280). REPAIR OF STUB DECOMPOSITION: piece of `infra_14_3_st_chain`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_3_st_ch_reqsize {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) {n : ℕ}
    (V : Finset (Fin n) → Type u) (e : ∀ t, κ.ord.ToType → V t) (a : κ.ord.ToType)
    (A : Set κ.ord.ToType) (hA : A ⊆ Set.Iio a) :
    #(Σ t, {x // x ∈ e t '' A}) < κ := by
  have hT : #κ.ord.ToType = κ := mk_ord_toType κ
  have hIio : #(Set.Iio a) < κ := by
    refine (mk_Iio_lt a ?_).trans_eq hT
    rw [hT, Ordinal.type_toType]
  have hA' : ∀ t, #(e t '' A) ≤ max ℵ₀ #(Set.Iio a) := fun t =>
    (mk_image_le.trans (mk_le_mk_of_subset hA)).trans (le_max_right _ _)
  exact (su_card_sigma (fun t => e t '' A) (le_max_left _ _) hA').trans_lt
    (max_lt hκ hIio)

end
end AEC
end

/-! ### From infra_14_3_st_ch_vert -/
section
/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:210-216
- step: fix enumerations of every growing vertex on each side by κ
- excerpt: Choose an increasing sequence $ (α_{i}: i < $ δ) of ordinals below κ, cofinal in κ, and fix enumerations of every growing vertex on each side by κ.

Every vertex of the two systems has an enumeration by κ (aec.tex 5256): its size is at most κ (by the basis condition at γ, the vertex is the closure of finitely many pieces of size at most κ, or it is smaller than γ). Stated for all vertices; the retained ones are smaller. REPAIR OF STUB DECOMPOSITION: piece of `infra_14_3_st_chain`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_3_st_ch_vert (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    {γ : Cardinal.{u}} (hγ : ℵ₀ ≤ γ) (hls0 : ls K ≤ D.lam0) (hγ0 : D.lam0 < γ)
    (hγΔ : D.diagramBound ≤ γ)
    (hγbasis : ∀ M : PointedModel K D, K.Mem M.M → γ ≤ Model.card M.M →
      ∀ Q : Set M.M.carrier,
        (∀ F : Set M.M.carrier, F.Finite → F ⊆ Q → pointIndep D M.M M.copy F) →
        {x | InPointSet D M.M M.copy x} = PointClosureOf (pointIndep D M.M M.copy) Q →
        #Q = Model.card M.M)
    {κ : Cardinal.{u}} (hκ : γ < κ)
    (ih : ∀ {n : ℕ} {L : Set (Finset (Fin n))} (_hL : Admissible n L)
      (A : CardinalAssignment n L γ)
      (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
      (_hassign : ∀ s (hs : s ∈ L),
        X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s)
      (_hbelow : ∀ s, s ∈ L → A.kappa s < κ)
      (h : PrescribedBoundaryIso K X Y), h.IsPointed PX PY →
        BoundaryExtendsToTop PX PY h)
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L)
    (A : CardinalAssignment n L γ)
    (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
    (hassign : ∀ s (hs : s ∈ L),
      X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s)
    (hmax : ∀ s, s ∈ L → A.kappa s ≤ κ) (hreach : ∃ s, s ∈ L ∧ A.kappa s = κ)
    (h : PrescribedBoundaryIso K X Y) (hpt : h.IsPointed PX PY) (htop : Finset.univ ∈ L)
    (HX : ∀ s, s ∈ L → Set (X.vertex s).carrier)
    (HY : ∀ s, s ∈ L → Set (Y.vertex s).carrier)
    (hcard : ∀ s (hs : s ∈ L), #(HX s hs) = A.kappa s ∧ #(HY s hs) = A.kappa s)
    (hspanX : ∀ t, X.inP t = PointClosureOf (X.indep t)
      {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HX s hs ∧ X.le hst z = y})
    (hspanY : ∀ t, Y.inP t = PointClosureOf (Y.indep t)
      {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HY s hs ∧ Y.le hst z = y})
    (hbasX : PX.IsBasisPartition HX) (hbasY : PY.IsBasisPartition HY)
    (hface : ∀ s (hs : s ∈ L) (ht : s ≠ Finset.univ),
      (h.onFace s ht).toEmbedding '' HX s hs = HY s hs) :
    (∀ t, ∃ e : κ.ord.ToType → (X.vertex t).carrier, Function.Surjective e) ∧
      ∀ t, ∃ e : κ.ord.ToType → (Y.vertex t).carrier, Function.Surjective e := by
  classical
  have hM0 : Nonempty D.M0.carrier := by
    have h1 : ℵ₀ ≤ Model.card D.M0 := D.card_eq ▸ ((isLSBound_ls K).1.trans hls0)
    exact Cardinal.mk_ne_zero_iff.mp (lt_of_lt_of_le aleph0_pos h1).ne'
  have key : ∀ (Z : GeometricSystem K n L) (PZ : Z.IsPointed D)
      (HZ : ∀ s, s ∈ L → Set (Z.vertex s).carrier)
      (hcZ : ∀ s (hs : s ∈ L), #(HZ s hs) = A.kappa s)
      (hspZ : ∀ t, Z.inP t = PointClosureOf (Z.indep t)
        {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HZ s hs ∧ Z.le hst z = y})
      (hbZ : PZ.IsBasisPartition HZ) (t : Finset (Fin n)),
      ∃ e : κ.ord.ToType → (Z.vertex t).carrier, Function.Surjective e := by
    intro Z PZ HZ hcZ hspZ hbZ t
    haveI : Nonempty (Z.vertex t).carrier := ⟨PZ.copy t (Classical.arbitrary _)⟩
    have hle : Model.card (Z.vertex t) ≤ κ := by
      by_cases hγt : γ ≤ Model.card (Z.vertex t)
      swap
      · exact (le_of_lt (not_le.1 hγt)).trans hκ.le
      let Q : Set (Z.vertex t).carrier :=
        {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HZ s hs ∧ Z.le hst z = y}
      have hZmem : K.Mem (Z.vertex t) := Z.inK t
      have hcardt : D.lam0 ≤ Model.card (Z.vertex t) := hγ0.le.trans hγt
      let PM : PointedModel K D := ⟨Z.vertex t, PZ.copy t, PZ.copy_strong t, PZ.copy_delta t⟩
      have hQind : ∀ F : Set (Z.vertex t).carrier, F.Finite → F ⊆ Q →
          pointIndep D (Z.vertex t) (PZ.copy t) F := by
        intro F hF hFQ
        refine (infra_pm_indep_map K D hD (Z.vertex t) (PZ.copy t) hZmem (PZ.copy_strong t) hcardt
          hls0 (Z.vertex Finset.univ) (PZ.copy Finset.univ) (Z.le (Finset.subset_univ t))
          (Z.inK _) (PZ.copy_strong _) (Z.le_strong _) (PZ.copy_comm _) F).2 ?_
        refine hbZ.2 _ (hF.image _) ?_
        rintro _ ⟨y, hy, rfl⟩
        obtain ⟨s, hs, hst, z, hz, rfl⟩ := hFQ hy
        exact ⟨s, hs, z, hz, congrArg (fun e => e z) (Z.le_trans hst (Finset.subset_univ t))⟩
      have hind : Z.indep t = pointIndep D (Z.vertex t) (PZ.copy t) :=
        funext fun S => propext (PZ.indep_eq t S)
      have hspan : {x | InPointSet D (Z.vertex t) (PZ.copy t) x} =
          PointClosureOf (pointIndep D (Z.vertex t) (PZ.copy t)) Q := by
        rw [← PZ.inP_eq t, hspZ t, hind]
      have hQ : #Q = Model.card (Z.vertex t) := hγbasis PM hZmem hγt Q hQind hspan
      rw [← hQ]
      refine (mk_le_of_surjective (f := fun p : Σ s : {s : Finset (Fin n) // s ⊆ t ∧ s ∈ L},
          HZ s.1 s.2.2 => (⟨Z.le p.1.2.1 p.2.1, p.1.1, p.1.2.2, p.1.2.1, p.2.1, p.2.2, rfl⟩ : Q))
          ?_).trans (su_card_sigma (fun s : {s : Finset (Fin n) // s ⊆ t ∧ s ∈ L} => HZ s.1 s.2.2)
          (hγ.trans hκ.le) fun s => (hcZ s.1 s.2.2).le.trans (hmax s.1 s.2.2))
      rintro ⟨_, s, hs, hst, z, hz, rfl⟩
      exact ⟨⟨⟨s, hst, hs⟩, z, hz⟩, rfl⟩
    have hle' : #(Z.vertex t).carrier ≤ #κ.ord.ToType := by
      rw [mk_ord_toType]; exact hle
    obtain ⟨f⟩ := hle'
    exact ⟨Function.invFun f, Function.invFun_surjective f.injective⟩
  exact ⟨key X PX HX (fun s hs => (hcard s hs).1) hspanX hbasX,
    key Y PY HY (fun s hs => (hcard s hs).2) hspanY hbasY⟩

end
end AEC
end

/-! ### From infra_14_3_st_cubes -/
section
/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:218-222
- step: Apply Lemma 14.2 on both sides.
- excerpt: For the initial stage, choose χ < κ bounding γ, the retained pieces, and the sizes of the requested initial enumeration segments. Apply Lemma 14.2 on both sides.

Lemma 14.2 at the fixed partitions, packaged as the subcubes of a stage: pieces H_s ∩ P(U_s) (aec.tex 5322 "Put I_{s,-} = H_{s,-} ∩ P(U_{s,-})"), growing pieces of size χ, vertices of size at most χ (aec.tex 5306 "Their sizes are at most χ").
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_3_st_cubes (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    {γ : Cardinal.{u}} (hγ : ℵ₀ ≤ γ) (hls0 : ls K ≤ D.lam0) (hγ0 : D.lam0 < γ)
    (hγΔ : D.diagramBound ≤ γ)
    (hγbasis : ∀ M : PointedModel K D, K.Mem M.M → γ ≤ Model.card M.M →
      ∀ Q : Set M.M.carrier,
        (∀ F : Set M.M.carrier, F.Finite → F ⊆ Q → pointIndep D M.M M.copy F) →
        {x | InPointSet D M.M M.copy x} = PointClosureOf (pointIndep D M.M M.copy) Q →
        #Q = Model.card M.M)
    {κ : Cardinal.{u}} (hκ : γ < κ)
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L)
    (A : CardinalAssignment n L γ)
    (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
    (hassign : ∀ s (hs : s ∈ L),
      X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s)
    (hmax : ∀ s, s ∈ L → A.kappa s ≤ κ) (hreach : ∃ s, s ∈ L ∧ A.kappa s = κ)
    (h : PrescribedBoundaryIso K X Y) (hpt : h.IsPointed PX PY) (htop : Finset.univ ∈ L)
    (HX : ∀ s, s ∈ L → Set (X.vertex s).carrier)
    (HY : ∀ s, s ∈ L → Set (Y.vertex s).carrier)
    (hcard : ∀ s (hs : s ∈ L), #(HX s hs) = A.kappa s ∧ #(HY s hs) = A.kappa s)
    (hspanX : ∀ t, X.inP t = PointClosureOf (X.indep t)
      {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HX s hs ∧ X.le hst z = y})
    (hspanY : ∀ t, Y.inP t = PointClosureOf (Y.indep t)
      {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HY s hs ∧ Y.le hst z = y})
    (hbasX : PX.IsBasisPartition HX) (hbasY : PY.IsBasisPartition HY)
    (hface : ∀ s (hs : s ∈ L) (ht : s ≠ Finset.univ),
      (h.onFace s ht).toEmbedding '' HX s hs = HY s hs)
    (χ : Cardinal.{u}) (hχ : γ ≤ χ) (hχκ : χ < κ)
    (hsmall : ∀ s, s ∈ L → A.kappa s < κ → A.kappa s ≤ χ)
    (reqX : ∀ t : Finset (Fin n), Set (X.vertex t).carrier)
    (reqY : ∀ t : Finset (Fin n), Set (Y.vertex t).carrier)
    (hreqX : #(Σ t, {x // x ∈ reqX t}) ≤ χ)
    (hreqY : #(Σ t, {x // x ∈ reqY t}) ≤ χ) :
    ∃ C : LiftCube D PX PY h HX HY A κ, C.rho = χ ∧
      (∀ t, Model.card (C.UX.vertex t) ≤ χ ∧ Model.card (C.UY.vertex t) ≤ χ) ∧
      (∀ t x, x ∈ reqX t → x ∈ Set.range (C.intoX.onVertex t)) ∧
      (∀ t y, y ∈ reqY t → y ∈ Set.range (C.intoY.onVertex t)) := by
  obtain ⟨UX, UY, PUX, PUY, intoX, intoY, hexact, hcards, hptX, hptY, -, -, hreqXc, hreqYc,
      hretX, hretY, hpieces, hfaceR, -⟩ :=
    infra_14_2_subcubes K D hD γ χ κ A X Y PX PY h hpt hassign htop hγ hls0 hγ0 hγΔ hγbasis hχ hχκ
      hmax hreach hsmall HX HY hcard hspanX hspanY hbasX hbasY hface reqX reqY hreqX hreqY
  refine ⟨{ UX := UX, UY := UY, PUX := PUX, PUY := PUY, intoX := intoX, intoY := intoY,
            ptX := hptX, ptY := hptY,
            pieceX := fun s hs => (hexact s hs).1, pieceY := fun s hs => (hexact s hs).2,
            retainX := hretX, retainY := hretY,
            retainPieceX := fun s hs hk => ((hpieces s hs).2.2.1 hk).1,
            retainPieceY := fun s hs hk => ((hpieces s hs).2.2.1 hk).2,
            face := hfaceR, rho := χ, rho_ge := hχ, rho_lt := hχκ,
            growX := fun s hs hk => ((hpieces s hs).2.2.2 hk).1,
            growY := fun s hs hk => ((hpieces s hs).2.2.2 hk).2,
            smallX := fun t => (hcards t).1.trans_lt hχκ,
            smallY := fun t => (hcards t).2.trans_lt hχκ }, rfl, hcards, hreqXc, hreqYc⟩

end
end AEC
end

/-! ### From infra_14_3_st_ext_assign -/
section
/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:256-266
- step: The cardinal assignment on L' is monotone.
- excerpt: The old pieces have their previous cardinalities and the additional pieces all have cardinality χ. ... The cardinal assignment on L' is monotone. Comparisons among old labels use the old monotonicity, comparisons among new labels use equality to χ, and an old label below a new one has size at most χ by its choice. No new label is contained in an old one. All assigned cardinals are at least γ and the maximum is still strictly below κ.

The assignment on L' = L ∪ {s ∪ {k} : s ∈ Q} (aec.tex 5268): old sizes σ on old labels, χ on new labels.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_3_st_ext_assign {n : ℕ} {L Q : Set (Finset (Fin n))} {γ χ κ : Cardinal.{u}}
    (hQ : Q ⊆ L) (σ : Finset (Fin n) → Cardinal.{u})
    (hσγ : ∀ s, s ∈ L → γ ≤ σ s) (hσmono : ∀ s t, s ∈ L → t ∈ L → s ⊆ t → σ s ≤ σ t)
    (hσχ : ∀ s, s ∈ L → σ s ≤ χ) (hχ : γ ≤ χ) (hχκ : χ < κ) :
    ∃ A' : CardinalAssignment (n + 1) (extendFamily n L Q) γ,
      (∀ s, s ∈ L → A'.kappa (castUp n s) = σ s) ∧
      (∀ s, s ∈ Q → A'.kappa (withLast n s) = χ) ∧
      ∀ t, t ∈ extendFamily n L Q → A'.kappa t < κ := by
  classical
  have kc : ∀ s, (if Fin.last n ∈ castUp n s then χ else σ (toOld n (castUp n s))) = σ s := by
    intro s
    rw [ite_eq_right (last_not_mem_castUp n s), toOld_castUp]
  have kw : ∀ s, (if Fin.last n ∈ withLast n s then χ else σ (toOld n (withLast n s))) = χ := by
    intro s
    exact ite_eq_left (last_mem_withLast n s)
  refine ⟨{ kappa := fun t => if Fin.last n ∈ t then χ else σ (toOld n t)
            lower := fun t ht => ?_
            mono := fun t₁ t₂ h₁ h₂ hsub => ?_ }, fun s hs => kc s, fun s hs => kw s, ?_⟩
  · rcases ht with ⟨s, hs, rfl⟩ | ⟨s, hq, rfl⟩
    · show γ ≤ (if Fin.last n ∈ castUp n s then χ else σ (toOld n (castUp n s)))
      rw [kc]; exact hσγ s hs
    · show γ ≤ (if Fin.last n ∈ withLast n s then χ else σ (toOld n (withLast n s)))
      rw [kw]; exact hχ
  · rcases h₁ with ⟨s, hs, rfl⟩ | ⟨s, hq, rfl⟩ <;> rcases h₂ with ⟨s', hs', rfl⟩ | ⟨s', hq', rfl⟩
    · show (if Fin.last n ∈ castUp n s then χ else σ (toOld n (castUp n s))) ≤
        (if Fin.last n ∈ castUp n s' then χ else σ (toOld n (castUp n s')))
      rw [kc, kc]; exact hσmono s s' hs hs' (castUp_subset_castUp_iff.mp hsub)
    · show (if Fin.last n ∈ castUp n s then χ else σ (toOld n (castUp n s))) ≤
        (if Fin.last n ∈ withLast n s' then χ else σ (toOld n (withLast n s')))
      rw [kc, kw]; exact hσχ s hs
    · exact absurd hsub (withLast_not_subset_castUp s s')
    · show (if Fin.last n ∈ withLast n s then χ else σ (toOld n (withLast n s))) ≤
        (if Fin.last n ∈ withLast n s' then χ else σ (toOld n (withLast n s')))
      rw [kw, kw]
  · intro t ht
    rcases ht with ⟨s, hs, rfl⟩ | ⟨s, hq, rfl⟩
    · show (if Fin.last n ∈ castUp n s then χ else σ (toOld n (castUp n s))) < κ
      rw [kc]; exact (hσχ s hs).trans_lt hχκ
    · show (if Fin.last n ∈ withLast n s then χ else σ (toOld n (withLast n s))) < κ
      rw [kw]; exact hχκ

end
end AEC
end

/-! ### From infra_14_3_st_final -/
section
/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:329-336
- step: Finally take the unions over i < δ.
- excerpt: Finally take the unions over i < δ. The requested enumeration segments are cofinal, so these unions are the two original systems. The union of the $ f_{i} $ is an onto isomorphism of the tops with every prescribed restriction.

Final union (aec.tex 5284): a directed family of stages whose subsystems cover every vertex of both systems ("these unions are the two original systems") gives the top isomorphism as the union of the stage maps. REPAIR OF STUB DECOMPOSITION (Dec 15): the covering hypotheses were for the tops only, which does not give the proper-face restrictions (a point of a proper vertex need not come from a stage's vertex there); restated to every vertex, as the paper says.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_3_st_final {K : AbstractElementaryClass.{u}} {D : MinimalData K} {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L}
    {PX : X.IsPointed D} {PY : Y.IsPointed D} {h : PrescribedBoundaryIso K X Y}
    {HX : ∀ s, s ∈ L → Set (X.vertex s).carrier} {HY : ∀ s, s ∈ L → Set (Y.vertex s).carrier}
    {γ : Cardinal.{u}} {A : CardinalAssignment n L γ} {κ : Cardinal.{u}}
    (I : Type u) [Nonempty I] (S : I → LiftStage D PX PY h HX HY A κ)
    (hdir : ∀ i j, ∃ k, (S i).Le (S k) ∧ (S j).Le (S k))
    (hcovX : ∀ t (x : (X.vertex t).carrier), ∃ i y, (S i).intoX.onVertex t y = x)
    (hcovY : ∀ t (y : (Y.vertex t).carrier), ∃ i z, (S i).intoY.onVertex t z = y) :
    BoundaryExtendsToTop PX PY h := by
  classical
  obtain ⟨i0⟩ := ‹Nonempty I›
  -- finitely many top points lie in one stage
  have hfin : ∀ (m : ℕ) (xs : Fin m → (X.vertex Finset.univ).carrier), ∃ k, ∀ l,
      xs l ∈ Set.range ((S k).intoX.onVertex Finset.univ) := by
    intro m
    induction m with
    | zero => intro xs; exact ⟨i0, fun l => l.elim0⟩
    | succ m ih =>
      intro xs
      obtain ⟨k1, hk1⟩ := ih (fun l => xs l.succ)
      obtain ⟨i, y, hy⟩ := hcovX Finset.univ (xs 0)
      obtain ⟨k, hk1k, hik⟩ := hdir k1 i
      refine ⟨k, fun l => Fin.cases ?_ (fun l => ?_) l⟩
      · exact hik.1 Finset.univ ⟨y, hy⟩
      · exact hk1k.1 Finset.univ (hk1 l)
  -- the union of the stage maps is well defined
  have hval : ∀ i j (y : ((S i).UX.vertex Finset.univ).carrier)
      (y' : ((S j).UX.vertex Finset.univ).carrier),
      (S i).intoX.onVertex Finset.univ y = (S j).intoX.onVertex Finset.univ y' →
      (S i).intoY.onVertex Finset.univ ((S i).top y) =
        (S j).intoY.onVertex Finset.univ ((S j).top y') := by
    intro i j y y' hyy
    obtain ⟨k, hik, hjk⟩ := hdir i j
    obtain ⟨x1, h11, h12⟩ := hik.2.2 y
    obtain ⟨x2, h21, h22⟩ := hjk.2.2 y'
    have hx : x1 = x2 :=
      ((S k).intoX.onVertex Finset.univ).injective (h11.trans (hyy.trans h21.symm))
    rw [← h12, ← h22, hx]
  choose ix yx hyx using hcovX Finset.univ
  let F : (X.vertex Finset.univ).carrier → (Y.vertex Finset.univ).carrier := fun x =>
    (S (ix x)).intoY.onVertex Finset.univ ((S (ix x)).top (yx x))
  have hF : ∀ i y, F ((S i).intoX.onVertex Finset.univ y) =
      (S i).intoY.onVertex Finset.univ ((S i).top y) :=
    fun i y => hval _ _ _ _ (hyx _)
  have hinj : Function.Injective F := by
    intro a b hab
    obtain ⟨i, ya, rfl⟩ := hcovX _ a
    obtain ⟨j, yb, rfl⟩ := hcovX _ b
    rw [hF, hF] at hab
    obtain ⟨k, hik, hjk⟩ := hdir i j
    obtain ⟨x1, h11, h12⟩ := hik.2.2 ya
    obtain ⟨x2, h21, h22⟩ := hjk.2.2 yb
    rw [← h11, ← h21]
    congr 1
    apply (S k).top.injective
    apply ((S k).intoY.onVertex Finset.univ).injective
    rw [h12, h22]
    exact hab
  let E : Language.Embedding K.τ (X.vertex Finset.univ).carrier (Y.vertex Finset.univ).carrier :=
    { toFun := F
      inj' := hinj
      map_fun' := fun {m} f xs => by
        obtain ⟨k, hk⟩ := hfin m xs
        choose ys hys using hk
        have hxs : xs = (S k).intoX.onVertex Finset.univ ∘ ys := funext fun l => (hys l).symm
        subst hxs
        refine (congrArg F (((S k).intoX.onVertex Finset.univ).map_fun f ys).symm).trans ?_
        rw [hF, Language.Equiv.map_fun, Language.Embedding.map_fun]
        exact congrArg (Language.Structure.funMap f) (funext fun l => (hF k (ys l)).symm)
      map_rel' := fun {m} r xs => by
        obtain ⟨k, hk⟩ := hfin m xs
        choose ys hys using hk
        have hxs : xs = (S k).intoX.onVertex Finset.univ ∘ ys := funext fun l => (hys l).symm
        subst hxs
        have hc : F ∘ ((S k).intoX.onVertex Finset.univ ∘ ys) =
            (S k).intoY.onVertex Finset.univ ∘ ((S k).top ∘ ys) := funext fun l => hF k (ys l)
        refine (iff_of_eq (congrArg (Language.Structure.RelMap r) hc)).trans ?_
        exact ((((S k).intoY.onVertex Finset.univ).map_rel r _).trans ((S k).top.map_rel r ys)).trans
          (((S k).intoX.onVertex Finset.univ).map_rel r ys).symm }
  have hsurj : Function.Surjective E := by
    intro y
    obtain ⟨i, z, rfl⟩ := hcovY _ y
    refine ⟨(S i).intoX.onVertex Finset.univ ((S i).top.symm z), ?_⟩
    show F _ = _
    rw [hF, Language.Equiv.apply_symm_apply]
  let e := embeddingEquivOfSurjective E hsurj
  refine ⟨e, strong_of_equiv K e (X.inK _), fun a => ?_, fun s hs x => ?_⟩
  · show F (PX.copy Finset.univ a) = PY.copy Finset.univ a
    rw [← show (S i0).intoX.onVertex Finset.univ ((S i0).PUX.copy Finset.univ a) =
        PX.copy Finset.univ a from DFunLike.congr_fun ((S i0).ptX _) a, hF, (S i0).top_pt]
    exact DFunLike.congr_fun ((S i0).ptY _) a
  · show F (X.le (Finset.subset_univ s) x) = Y.le (Finset.subset_univ s) (h.onFace s hs x)
    obtain ⟨i, z, rfl⟩ := hcovX s x
    have hc := DFunLike.congr_fun ((S i).intoX.comm (Finset.subset_univ s)) z
    simp only [Language.Embedding.comp_apply] at hc
    rw [show X.le (Finset.subset_univ s) ((S i).intoX.onVertex s z) =
        (S i).intoX.onVertex Finset.univ ((S i).UX.le (Finset.subset_univ s) z) from hc.symm,
      hF, (S i).top_face s hs z]

end
end AEC
end

/-! ### From infra_14_3_st_glue -/
section
/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:250-252
- step: Add a new last axis k. Regard U_i± → U_{i+1}± as the two layers of systems with active labels L'.
- excerpt: Add a new last axis k. Regard $ U_{i^{±}} → U_{i+1^{±}} $ as the two layers of systems with active labels L' = L ∪ {s ∪ {k}: s ∈ Q}. The old pieces have their previous cardinalities and the additional pieces all have cardinality χ. These are valid decompositions: the old and added coordinate sets are disjoint subsets of the fixed global basis, and their unions span the new vertices.

Adding an axis to a pointed system along an arrow with complementary pieces, without a uniform level (aec.tex 5268; the converse direction of Lemma 11.5, aec.tex 4372, `Lemma115Glue`, whose proof `glued` does not use uniformity except for the piece ranks). The piece ranks of the glued system are the old piece sizes at old labels and the complement sizes at new labels.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_3_st_glue (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) (Q : Set (Finset (Fin n))) (hQ : Q ⊆ L)
    (hQu : UpwardClosed L Q)
    (X0 Y0 : GeometricSystem K n L) (P0 : X0.IsPointed D) (P1 : Y0.IsPointed D)
    (f : GeometricArrow K X0 Y0) (hfP : f.IsPointed P0 P1)
    (C : ∀ s, s ∈ L → Set (Y0.vertex s).carrier) (hC : IsPieceExtension f C)
    (hCn : ∀ s (hs : s ∈ L), s ∉ Q → C s hs = ∅) :
    ∃ (Z : GeometricSystem K (n + 1) (extendFamily n L Q)) (PZ : Z.IsPointed D)
      (a : ∀ s, (X0.vertex s).carrier ≃[K.τ] (Z.vertex (castUp n s)).carrier)
      (b : ∀ s, (Y0.vertex s).carrier ≃[K.τ] (Z.vertex (withLast n s)).carrier),
      (∀ {s t} (hst : s ⊆ t) x, a t (X0.le hst x) = Z.le (castUp_mono hst) (a s x)) ∧
      (∀ {s t} (hst : s ⊆ t) y, b t (Y0.le hst y) = Z.le (withLast_mono hst) (b s y)) ∧
      (∀ s x, b s (f.onVertex s x) = Z.le (castUp_subset_withLast s) (a s x)) ∧
      (∀ s c, a s (P0.copy s c) = PZ.copy (castUp n s) c) ∧
      (∀ s c, b s (P1.copy s c) = PZ.copy (withLast n s) c) ∧
      (∀ s (hs : s ∈ L),
        Z.pieceRank (castUp n s) (castUp_mem_extendFamily hs) = #(X0.piece s hs)) ∧
      ∀ s (hs : s ∈ L) (hq : s ∈ Q),
        Z.pieceRank (withLast n s) (withLast_mem_extendFamily hq) = #(C s hs) := by
  classical
  let Z := Glue115.glued f hL hQ hQu C
  let ea : ∀ s, (X0.vertex s).carrier ≃ (Z.vertex (castUp n s)).carrier := fun s =>
    Equiv.ofBijective (Glue115.a0 f s) ⟨(Glue115.a0 f s).injective, Glue115.a0_surj f s⟩
  let eb : ∀ s, (Y0.vertex s).carrier ≃ (Z.vertex (withLast n s)).carrier := fun s =>
    Equiv.ofBijective (Glue115.b0 f s) ⟨(Glue115.b0 f s).injective, Glue115.b0_surj f s⟩
  let a : ∀ s, (X0.vertex s).carrier ≃[K.τ] (Z.vertex (castUp n s)).carrier := fun s =>
    embeddingEquivOfSurjective (Glue115.a0 f s) (Glue115.a0_surj f s)
  let b : ∀ s, (Y0.vertex s).carrier ≃[K.τ] (Z.vertex (withLast n s)).carrier := fun s =>
    embeddingEquivOfSurjective (Glue115.b0 f s) (Glue115.b0_surj f s)
  have hla : ∀ {s t} (hst : s ⊆ t) x, a t (X0.le hst x) = Z.le (castUp_mono hst) (a s x) := by
    intro s t hst x
    apply Subtype.ext
    show Y0.le _ (f.onVertex t (X0.le hst x)) = Y0.le _ (Y0.le _ (f.onVertex s x))
    rw [Glue115.comm_apply, Glue115.le_le, Glue115.le_le]
  have hlb : ∀ {s t} (hst : s ⊆ t) y, b t (Y0.le hst y) = Z.le (withLast_mono hst) (b s y) := by
    intro s t hst y
    apply Subtype.ext
    show Y0.le _ (Y0.le hst y) = Y0.le _ (Y0.le _ y)
    rw [Glue115.le_le, Glue115.le_le]
  have hab : ∀ s x, b s (f.onVertex s x) = Z.layerMap hL hQ s (a s x) := by
    intro s x
    apply Subtype.ext
    show Y0.le _ (f.onVertex s x) = Y0.le _ (Y0.le _ (f.onVertex s x))
    rw [Glue115.le_le]
  have hinPX : ∀ s, Z.inP (castUp n s) = a s '' X0.inP s := by
    intro s
    change Z.inP (castUp n s) = ea s '' X0.inP s
    rw [Glue115.glued_inP, Glue115.lower_castUp f hQ C s, X0.span_lower]
    exact Glue115.PointClosureOf.image_equiv (ea s)
      (fun S => (Glue115.indep_castUp f hL hQ hQu C s S).symm) _
  have hinPY : ∀ s, Z.inP (withLast n s) = b s '' Y0.inP s := by
    intro s
    change Z.inP (withLast n s) = eb s '' Y0.inP s
    rw [Glue115.glued_inP, Glue115.lower_withLast f hL hQ hQu C hC hCn s, Y0.span_lower]
    exact Glue115.PointClosureOf.image_equiv (eb s)
      (fun S => (Glue115.indep_withLast f hL hQ hQu C s S).symm) _
  obtain ⟨PZ, hPZ⟩ := infra_11_5_glue_pointed K D hD hls0 hL Q hQ hQu X0 Y0 f C hC hCn P0 P1 hfP Z a b
    ⟨hla, hlb, hab, fun s S => Glue115.indep_castUp f hL hQ hQu C s S,
      fun s S => Glue115.indep_withLast f hL hQ hQu C s S, hinPX, hinPY,
      fun s hs => Glue115.piece_castUp f hQ C hs,
      fun s hs => Glue115.complement_withLast f hL hQ hQu C hCn hs⟩
  refine ⟨Z, PZ, a, b, hla, hlb, hab, hPZ, ?_, ?_, ?_⟩
  · intro s c
    have e1 := DFunLike.congr_fun (PZ.copy_comm (castUp_subset_withLast s)) c
    simp only [Language.Embedding.comp_apply] at e1
    rw [← e1, ← hPZ s c]
    have e2 := hab s (P0.copy s c)
    have e3 := DFunLike.congr_fun (hfP s) c
    simp only [Language.Embedding.comp_apply] at e3
    rw [← e3, e2]
    rfl
  · intro s hs
    show #(Glue115.gPiece f hQ C (castUp n s) _) = _
    rw [← Glue115.piece_castUp f hQ C hs, Cardinal.mk_image_eq (Glue115.a0 f s).injective]
  · intro s hs hq
    have h := Glue115.complement_withLast f hL hQ hQu C hCn hs
    have e : Glue115.gPiece f hQ C (withLast n s) (withLast_mem_extendFamily hq) =
        Glue115.b0 f s '' C s hs := by
      rw [h]; ext y; exact ⟨fun hy => ⟨hq, hy⟩, fun ⟨_, hy⟩ => hy⟩
    show #(Glue115.gPiece f hQ C (withLast n s) _) = _
    rw [e, Cardinal.mk_image_eq (Glue115.b0 f s).injective]

end
end AEC
end

/-! ### From infra_14_3_st_inactive -/
section
/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:203-208
- step: As before, an inactive top equals a proper active vertex and its prescribed map already gives the conclusion.
- excerpt: As before, an inactive top equals a proper active vertex and its prescribed map already gives the conclusion. Assume the top is active.

Inactive top (aec.tex 5254). Hypotheses: the pieces have the assignment, all at least γ, and γ is the section's standing choice (Corollary 10.10 through `hγbasis`, aec.tex 5188/5196 "Corollary 10.10 shows that the same formula gives ‖X_t‖. It also shows that an inactive vertex equals X_{a_L(t)}").
REPAIR OF STUB DECOMPOSITION (Dec 15): `hγinact` is the section's standing choice of γ above Corollary 10.10's no-growth threshold in the form used for inactive vertices (aec.tex 5188 "Choose it strictly above the no-growth threshold λ of Corollary 10.10"; 5196 "It also shows that an inactive vertex equals X_{a_L(t)}"), the threshold of `infra_12_2_inactive_bij`; Theorem 14.3 makes the choice in `infra_14_3_remaining`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

private noncomputable def equivOfBij143 {L : Language} {M N : Type u} [L.Structure M]
    [L.Structure N] (f : M ↪[L] N) (hb : Function.Bijective (f : M → N)) : M ≃[L] N where
  toFun := f
  invFun := (Equiv.ofBijective (f : M → N) hb).invFun
  left_inv := (Equiv.ofBijective (f : M → N) hb).left_inv
  right_inv := (Equiv.ofBijective (f : M → N) hb).right_inv
  map_fun' := f.map_fun'
  map_rel' := f.map_rel'

theorem infra_14_3_st_inactive (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    {γ : Cardinal.{u}} (hγ : ℵ₀ ≤ γ) (hls0 : ls K ≤ D.lam0) (hγ0 : D.lam0 < γ)
    (hγΔ : D.diagramBound ≤ γ)
    (hγbasis : ∀ M : PointedModel K D, K.Mem M.M → γ ≤ Model.card M.M →
      ∀ Q : Set M.M.carrier,
        (∀ F : Set M.M.carrier, F.Finite → F ⊆ Q → pointIndep D M.M M.copy F) →
        {x | InPointSet D M.M M.copy x} = PointClosureOf (pointIndep D M.M M.copy) Q →
        #Q = Model.card M.M)
    (hγinact : ∀ {n : ℕ} {L : Set (Finset (Fin n))} (X : GeometricSystem K n L)
      (PX : X.IsPointed D) {t a : Finset (Fin n)} (ha : IsLargestActive L t a),
      γ ≤ Model.card (X.vertex a) → Function.Bijective (X.le ha.2.1))
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L)
    (A : CardinalAssignment n L γ)
    (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
    (hassign : ∀ s (hs : s ∈ L),
      X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s)
    (htop : Finset.univ ∉ L)
    (h : PrescribedBoundaryIso K X Y) (hpt : h.IsPointed PX PY) :
    BoundaryExtendsToTop PX PY h := by
  obtain ⟨a, ha⟩ := hL.exists_largest (Finset.univ : Finset (Fin n))
  have hne : a ≠ Finset.univ := fun h' => htop (h' ▸ ha.1)
  have hcard' : ∀ (Z : GeometricSystem K n L), (∀ s (hs : s ∈ L), γ ≤ Z.pieceRank s hs) →
      ∀ b, b ∈ L → γ ≤ Model.card (Z.vertex b) := by
    intro Z hZ b hb
    refine (hZ b hb).trans ?_
    rw [← Z.piece_card b hb]
    exact Cardinal.mk_set_le _
  have hcard : ∀ (Z : GeometricSystem K n L), (∀ s (hs : s ∈ L), γ ≤ Z.pieceRank s hs) →
      γ ≤ Model.card (Z.vertex a) := fun Z hZ => hcard' Z hZ a ha.1
  have bX : Function.Bijective (X.le ha.2.1) := hγinact X PX ha
    (hcard X fun s hs => (hassign s hs).1 ▸ A.lower s hs)
  have bY : Function.Bijective (Y.le ha.2.1) := hγinact Y PY ha
    (hcard Y fun s hs => (hassign s hs).2 ▸ A.lower s hs)
  let φX := equivOfBij143 (X.le ha.2.1) bX
  let φY := equivOfBij143 (Y.le ha.2.1) bY
  have Xtr : ∀ {r s t : Finset (Fin n)} (h1 : r ⊆ s) (h2 : s ⊆ t) (h3 : r ⊆ t) z,
      X.le h2 (X.le h1 z) = X.le h3 z :=
    fun h1 h2 h3 z => (congrArg (fun e => e z) (X.le_trans h1 h2)).symm
  have Ytr : ∀ {r s t : Finset (Fin n)} (h1 : r ⊆ s) (h2 : s ⊆ t) (h3 : r ⊆ t) z,
      Y.le h2 (Y.le h1 z) = Y.le h3 z :=
    fun h1 h2 h3 z => (congrArg (fun e => e z) (Y.le_trans h1 h2)).symm
  have hcP : ∀ r s (hr : r ≠ Finset.univ) (hs : s ≠ Finset.univ) (hrs : r ⊆ s) z,
      h.onFace s hs (X.le hrs z) = Y.le hrs (h.onFace r hr z) :=
    fun r s hr hs hrs z => congrArg (fun e => e z) (h.comm r s hr hs hrs)
  let e := φY.comp ((h.onFace a hne).comp φX.symm)
  have hE : ∀ w, e (X.le ha.2.1 w) = Y.le ha.2.1 (h.onFace a hne w) := by
    intro w
    show φY (h.onFace a hne (φX.symm (φX w))) = _
    rw [Language.Equiv.symm_apply_apply]
    rfl
  refine ⟨e, strong_of_equiv K _ (X.inK _), ?_, ?_⟩
  · intro m
    have hc : PX.copy Finset.univ m = X.le ha.2.1 (PX.copy a m) :=
      (congrArg (fun e => e m) (PX.copy_comm ha.2.1)).symm
    rw [hc, hE, hpt a hne m]
    exact congrArg (fun e => e m) (PY.copy_comm ha.2.1)
  · intro s hs x
    obtain ⟨b, hb⟩ := hL.exists_largest s
    have hba : b ⊆ a := ha.2.2 b hb.1 (Finset.subset_univ b)
    have hbne : b ≠ Finset.univ := fun h' => hs (Finset.eq_univ_of_forall fun i =>
      hb.2.1 (h' ▸ Finset.mem_univ i))
    have bXs : Function.Bijective (X.le hb.2.1) := hγinact X PX hb
      (hcard' X (fun s hs => (hassign s hs).1 ▸ A.lower s hs) b hb.1)
    obtain ⟨w, rfl⟩ := bXs.2 x
    rw [Xtr hb.2.1 (Finset.subset_univ s) (Finset.subset_univ b) w,
      ← Xtr hba ha.2.1 (Finset.subset_univ b) w, hE, hcP b a hbne hne hba w,
      Ytr hba ha.2.1 (Finset.subset_univ b), hcP b s hbne hs hb.2.1 w,
      Ytr hb.2.1 (Finset.subset_univ s) (Finset.subset_univ b)]

end
end AEC
end

/-! ### From infra_14_3_st_init_assign -/
section
/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:218-222
- step: This gives systems with the same piece sizes and maximum below κ.
- excerpt: For the initial stage, choose χ < κ bounding γ, the retained pieces, and the sizes of the requested initial enumeration segments. Apply Lemma 14.2 on both sides. This gives systems with the same piece sizes and maximum below κ, whose proper-face maps are the restrictions of the given prescription.

The initial cardinal assignment: the retained values κ_s < κ, and χ on the growing labels (aec.tex 5262).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_3_st_init_assign {n : ℕ} {L : Set (Finset (Fin n))} {γ κ χ : Cardinal.{u}}
    (A : CardinalAssignment n L γ) (hmax : ∀ s, s ∈ L → A.kappa s ≤ κ)
    (hχ : γ ≤ χ) (hχκ : χ < κ) (hsmall : ∀ s, s ∈ L → A.kappa s < κ → A.kappa s ≤ χ) :
    ∃ A0 : CardinalAssignment n L γ,
      (∀ s, s ∈ L → A.kappa s < κ → A0.kappa s = A.kappa s) ∧
      (∀ s, s ∈ L → A.kappa s = κ → A0.kappa s = χ) ∧
      ∀ s, s ∈ L → A0.kappa s < κ := by
  classical
  refine ⟨{ kappa := fun s => if A.kappa s < κ then A.kappa s else χ
            lower := fun s hs => ?_
            mono := fun s t hs ht hst => ?_ }, ?_, ?_, ?_⟩
  · show γ ≤ (if A.kappa s < κ then A.kappa s else χ)
    split_ifs
    · exact A.lower s hs
    · exact hχ
  · show (if A.kappa s < κ then A.kappa s else χ) ≤ (if A.kappa t < κ then A.kappa t else χ)
    have hm := A.mono s t hs ht hst
    split_ifs with h1 h2 h2
    · exact hm
    · exact hsmall s hs h1
    · exact absurd (hm.trans_lt h2) h1
    · exact le_rfl
  · intro s hs h1
    show (if A.kappa s < κ then A.kappa s else χ) = A.kappa s
    exact ite_eq_left h1
  · intro s hs h1
    show (if A.kappa s < κ then A.kappa s else χ) = χ
    exact ite_eq_right (by rw [h1]; exact lt_irrefl κ)
  · intro s hs
    show (if A.kappa s < κ then A.kappa s else χ) < κ
    split_ifs with h1
    · exact h1
    · exact hχκ

end
end AEC
end

/-! ### From infra_14_3_st_layer_bdry -/
section
/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:268-277
- step: Prescribe the boundary maps of these enlarged shapes by f_i on the entire old cube and by the given h_t on every enlarged proper face of the new cube.
- excerpt: Prescribe the boundary maps of these enlarged shapes by $ f_{i} $ on the entire old cube and by the given $ h_{t} $ on every enlarged proper face of the new cube. They commute on all indicated subfaces: on an old proper face the two prescriptions already agree by the invariant for $ f_{i}. $

A full isomorphism of the lower layers and an isomorphism of the proper upper faces, commuting with the inclusions and the layer maps, form a prescribed boundary isomorphism of the shape L' (aec.tex 5270). Every proper face of the n+1 axes is an old label castUp s (any s, including the old top) or a new label withLast s with s proper.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_3_st_layer_bdry {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    {D : MinimalData K} {n : ℕ} {L Q : Set (Finset (Fin n))}
    {Z Z' : GeometricSystem K (n + 1) (extendFamily n L Q)} (PZ : Z.IsPointed D) (PZ' : Z'.IsPointed D)
    (φ : ∀ s : Finset (Fin n), (Z.vertex (castUp n s)).carrier ≃[K.τ] (Z'.vertex (castUp n s)).carrier)
    (ψ : ∀ s : Finset (Fin n), s ≠ Finset.univ →
      (Z.vertex (withLast n s)).carrier ≃[K.τ] (Z'.vertex (withLast n s)).carrier)
    (hφ : ∀ {s t : Finset (Fin n)} (hst : s ⊆ t) x,
      φ t (Z.le (castUp_mono hst) x) = Z'.le (castUp_mono hst) (φ s x))
    (hψ : ∀ {s t : Finset (Fin n)} (hs : s ≠ Finset.univ) (ht : t ≠ Finset.univ) (hst : s ⊆ t) x,
      ψ t ht (Z.le (withLast_mono hst) x) = Z'.le (withLast_mono hst) (ψ s hs x))
    (hφψ : ∀ (s : Finset (Fin n)) (hs : s ≠ Finset.univ) x,
      ψ s hs (Z.le (castUp_subset_withLast s) x) = Z'.le (castUp_subset_withLast s) (φ s x))
    (hφp : ∀ s a, φ s (PZ.copy (castUp n s) a) = PZ'.copy (castUp n s) a)
    (hψp : ∀ s (hs : s ≠ Finset.univ) a, ψ s hs (PZ.copy (withLast n s) a) = PZ'.copy (withLast n s) a) :
    ∃ H : PrescribedBoundaryIso K Z Z', H.IsPointed PZ PZ' ∧
      (∀ s x, H.onFace (castUp n s) (castUp_ne_univ s) x = φ s x) ∧
      ∀ s (hs : s ≠ Finset.univ) x, H.onFace (withLast n s) (withLast_ne_univ hs) x = ψ s hs x := by
  let F : ∀ u : Finset (Fin (n + 1)), u ≠ Finset.univ →
      (Z.vertex u).carrier ≃[K.τ] (Z'.vertex u).carrier := fun u hu =>
    if hl : Fin.last n ∈ u then
      (Z'.leEquiv (withLast_toOld_eq hl)).comp ((ψ _ (toOld_ne_univ_of_last hl hu)).comp
        (Z.leEquiv (withLast_toOld_eq hl)).symm)
    else
      (Z'.leEquiv (castUp_toOld_eq hl)).comp ((φ _).comp (Z.leEquiv (castUp_toOld_eq hl)).symm)
  have P1 : ∀ t x, F (castUp n t) (castUp_ne_univ t) x = φ t x := by
    intro t x
    dsimp only [F]
    rw [dite_eq_right_of_eq_false (eq_false (last_not_mem_castUp n t))]
    have ht' : t ⊆ toOld n (castUp n t) := (toOld_castUp t).ge
    show Z'.le _ (φ _ (Z.le _ x)) = _
    rw [show Z.le _ x = Z.le (castUp_mono ht') x from rfl, hφ ht' x,
      infra_11_5_le_le Z' _ _ (Finset.Subset.refl _), Z'.le_refl]
    rfl
  have P2 : ∀ t (ht : t ≠ Finset.univ) x,
      F (withLast n t) (withLast_ne_univ ht) x = ψ t ht x := by
    intro t ht x
    dsimp only [F]
    rw [dite_eq_left_of_eq_true (eq_true (last_mem_withLast n t))]
    have ht' : t ⊆ toOld n (withLast n t) := (toOld_withLast t).ge
    show Z'.le _ (ψ _ _ (Z.le _ x)) = _
    rw [show Z.le _ x = Z.le (withLast_mono ht') x from rfl, hψ ht _ ht' x,
      infra_11_5_le_le Z' _ _ (Finset.Subset.refl _), Z'.le_refl]
    rfl
  have hwne : ∀ t, withLast n t ≠ Finset.univ → t ≠ Finset.univ := fun t hu h =>
    hu (by rw [h, withLast_univ_eq])
  have hcases : ∀ u : Finset (Fin (n + 1)), (∃ t, u = castUp n t) ∨ ∃ t, u = withLast n t := by
    intro u
    by_cases hl : Fin.last n ∈ u
    · exact Or.inr ⟨_, (withLast_toOld_eq hl).symm⟩
    · exact Or.inl ⟨_, (castUp_toOld_eq hl).symm⟩
  refine ⟨{ onFace := F
            onFace_strong := fun u hu => strong_of_equiv K _ (Z.inK u)
            comm := ?_ }, ?_, P1, P2⟩
  · intro u v hu hv huv
    ext z
    show F v hv (Z.le huv z) = Z'.le huv (F u hu z)
    rcases hcases u with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;> rcases hcases v with ⟨t', rfl⟩ | ⟨t', rfl⟩
    · have h' : t ⊆ t' := castUp_subset_castUp_iff.mp huv
      rw [P1, P1]
      exact hφ h' z
    · have h' : t ⊆ t' := castUp_subset_withLast_iff.mp huv
      have ht' := hwne t' hv
      rw [P1, P2 t' ht',
        ← infra_11_5_le_le Z (castUp_mono h') (castUp_subset_withLast t') huv, hφψ, hφ h' z]
      exact infra_11_5_le_le Z' _ _ _ _
    · exact absurd huv (withLast_not_subset_castUp t t')
    · have h' : t ⊆ t' := withLast_subset_withLast_iff.mp huv
      have ht := hwne t hu
      have ht' := hwne t' hv
      rw [P2 t' ht', P2 t ht]
      exact hψ ht ht' h' z
  · intro u hu c
    show F u hu (PZ.copy u c) = PZ'.copy u c
    rcases hcases u with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · rw [P1, hφp]
    · have ht := hwne t hu
      rw [P2 t ht, hψp]

end
end AEC
end

/-! ### From infra_14_3_st_lim_support -/
section
/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:279-289
- step: Every point in a union vertex occurs at some stage and has a finite support in that stage's selected pieces.
- excerpt: Every point in a union vertex occurs at some stage and has a finite support in that stage’s selected pieces, so the union pieces span.

A point of the ambient vertex that lies in the image of a pointed subsystem has a finite support in the images of the subsystem's pieces, which lie in the fixed partition (aec.tex 5274). REPAIR OF STUB DECOMPOSITION: piece of `infra_14_3_st_limit`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_3_st_lim_support {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    {D : MinimalData K} (hD : D.ProductAxioms) {n : ℕ} {L : Set (Finset (Fin n))}
    {X U : GeometricSystem K n L} (PU : U.IsPointed D)
    (HX : ∀ s, s ∈ L → Set (X.vertex s).carrier) (ι : GeometricArrow K U (X.repiece HX))
    (t : Finset (Fin n)) (z : (U.vertex t).carrier) (hz : ι.onVertex t z ∈ X.inP t) :
    InClosure (X.indep t)
      {w | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z', z' ∈ HX s hs ∧ z' ∈ Set.range (ι.onVertex s) ∧
        X.le hst z' = w} (ι.onVertex t z) := by
  have hpres := ι.indep_image t
  have hxpt : X.indep t {ι.onVertex t z} := by
    rw [X.span_lower t] at hz
    exact hz.1
  have hzpt : U.indep t {z} := (hpres {z}).2 (by rw [Set.image_singleton]; exact hxpt)
  have hzP : z ∈ U.inP t := by
    rw [PU.inP_eq t]
    exact (pointIndep_singleton_iff D hD _ _ (U.inK t) z).1 ((PU.indep_eq t {z}).1 hzpt)
  rw [U.span_lower t] at hzP
  have hcl := InClosure.image (ι.onVertex t) (ι.onVertex t).injective hpres hzP.2
  refine InClosure.mono ?_ hcl
  rintro _ ⟨_, ⟨s, hs, hst, y, hy, rfl⟩, rfl⟩
  have hc := DFunLike.congr_fun (ι.comm hst) y
  simp only [Language.Embedding.comp_apply] at hc
  exact ⟨s, hs, hst, ι.onVertex s y, ι.extends_piece s hs ⟨y, hy, rfl⟩, ⟨y, rfl⟩, hc.symm⟩

end
end AEC
end

/-! ### From infra_14_3_st_lim_top -/
section
/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:279-289
- step: put f_i = ⋃_{j<i} f_j. The maps are coherent, so f_i is an onto isomorphism between these unions, with its required face restrictions.
- excerpt: At a nonzero limit $ i < \delta $, take componentwise unions and put $ f_{i} = \bigcup_{j<i} f_{j} $. The maps are coherent, so $ f_{i} $ is an onto isomorphism between these unions, with its required face restrictions.

Given a cube whose vertex ranges are the unions of the ranges of a chain of stages, the union of the stage top maps is a pointed isomorphism of its tops with the required face restrictions, extending every stage (aec.tex 5272, corrected against source/eventual.pdf). REPAIR OF STUB DECOMPOSITION: piece of `infra_14_3_st_limit`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_3_st_lim_top {K : AbstractElementaryClass.{u}} {D : MinimalData K} {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L}
    {PX : X.IsPointed D} {PY : Y.IsPointed D} {h : PrescribedBoundaryIso K X Y}
    {HX : ∀ s, s ∈ L → Set (X.vertex s).carrier} {HY : ∀ s, s ∈ L → Set (Y.vertex s).carrier}
    {γ : Cardinal.{u}} {A : CardinalAssignment n L γ} {κ : Cardinal.{u}}
    (I : Type u) [LinearOrder I] [Nonempty I] (S : I → LiftStage D PX PY h HX HY A κ)
    (hmono : ∀ i j, i ≤ j → (S i).Le (S j))
    (C : LiftCube D PX PY h HX HY A κ)
    (hrX : ∀ t, Set.range (C.intoX.onVertex t) = ⋃ i, Set.range ((S i).intoX.onVertex t))
    (hrY : ∀ t, Set.range (C.intoY.onVertex t) = ⋃ i, Set.range ((S i).intoY.onVertex t)) :
    ∃ T : LiftStage D PX PY h HX HY A κ, T.toLiftCube = C ∧ ∀ i, (S i).Le T := by
  classical
  obtain ⟨i0⟩ := ‹Nonempty I›
  -- transition maps between the stage tops
  have himgS : ∀ {i j : I}, i ≤ j → ∀ x, ∃ y,
      (S j).intoX.onVertex Finset.univ y = (S i).intoX.onVertex Finset.univ x :=
    fun hij x => (hmono _ _ hij).1 Finset.univ ⟨x, rfl⟩
  let m : ∀ {i j : I}, i ≤ j → Language.Embedding K.τ ((S i).UX.vertex Finset.univ).carrier
      ((S j).UX.vertex Finset.univ).carrier := fun hij => factorEmbedding _ _ (himgS hij)
  have hm : ∀ {i j : I} (hij : i ≤ j) x,
      (S j).intoX.onVertex Finset.univ (m hij x) = (S i).intoX.onVertex Finset.univ x :=
    fun hij x => factorEmbedding_apply _ _ _ x
  -- the stage tops inside the union tops
  have hgX : ∀ i x, ∃ y, C.intoX.onVertex Finset.univ y = (S i).intoX.onVertex Finset.univ x := by
    intro i x
    have hx : (S i).intoX.onVertex Finset.univ x ∈ Set.range (C.intoX.onVertex Finset.univ) := by
      rw [hrX]; exact Set.mem_iUnion.2 ⟨i, x, rfl⟩
    exact hx
  have hgY : ∀ i y, ∃ z, C.intoY.onVertex Finset.univ z = (S i).intoY.onVertex Finset.univ y := by
    intro i y
    have hy : (S i).intoY.onVertex Finset.univ y ∈ Set.range (C.intoY.onVertex Finset.univ) := by
      rw [hrY]; exact Set.mem_iUnion.2 ⟨i, y, rfl⟩
    exact hy
  let gX : ∀ i, Language.Embedding K.τ ((S i).UX.vertex Finset.univ).carrier
      (C.UX.vertex Finset.univ).carrier := fun i => factorEmbedding _ _ (hgX i)
  let gY : ∀ i, Language.Embedding K.τ ((S i).UY.vertex Finset.univ).carrier
      (C.UY.vertex Finset.univ).carrier := fun i => factorEmbedding _ _ (hgY i)
  have hgXa : ∀ i x, C.intoX.onVertex Finset.univ (gX i x) = (S i).intoX.onVertex Finset.univ x :=
    fun i x => factorEmbedding_apply _ _ _ x
  have hgYa : ∀ i y, C.intoY.onVertex Finset.univ (gY i y) = (S i).intoY.onVertex Finset.univ y :=
    fun i y => factorEmbedding_apply _ _ _ y
  have hcomm : ∀ {i j : I} (hij : i ≤ j) x,
      gY j ((S j).top (m hij x)) = gY i ((S i).top x) := by
    intro i j hij x
    obtain ⟨x', hx'1, hx'2⟩ := (hmono i j hij).2.2 x
    have he : m hij x = x' := ((S j).intoX.onVertex Finset.univ).injective ((hm hij x).trans hx'1.symm)
    apply (C.intoY.onVertex Finset.univ).injective
    rw [hgYa, hgYa, he, hx'2]
  obtain ⟨v, -, hv⟩ := chain_lift K (fun i => (S i).UX.vertex Finset.univ) m
    (fun i x => ((S i).intoX.onVertex Finset.univ).injective (hm (le_refl i) x))
    (fun {i j k} hij hjk => Language.Embedding.ext fun x => by
      simp only [Language.Embedding.comp_apply]
      exact ((S k).intoX.onVertex Finset.univ).injective
        ((hm (le_trans hij hjk) x).trans ((hm hjk _).trans (hm hij x)).symm))
    (fun i => (S i).UX.inK _)
    (fun hij => strong_factorEmbedding _ _ ((S _).intoX.onVertex_strong _)
      ((S _).intoX.onVertex_strong _) _)
    (C.UX.vertex Finset.univ) (C.UX.inK _) gX
    (fun i => strong_factorEmbedding _ _ ((S i).intoX.onVertex_strong _)
      (C.intoX.onVertex_strong _) _)
    (fun {i j} hij => Language.Embedding.ext fun x => by
      simp only [Language.Embedding.comp_apply]
      exact (C.intoX.onVertex Finset.univ).injective
        ((hgXa j _).trans ((hm hij x).trans (hgXa i x).symm)))
    (fun y => by
      have hy : C.intoX.onVertex Finset.univ y ∈ ⋃ i, Set.range ((S i).intoX.onVertex Finset.univ) := by
        rw [← hrX]; exact ⟨y, rfl⟩
      obtain ⟨i, x, hx⟩ := Set.mem_iUnion.1 hy
      exact ⟨i, x, (C.intoX.onVertex Finset.univ).injective ((hgXa i x).trans hx)⟩)
    (C.UY.vertex Finset.univ) (C.UY.inK _) (fun i => (gY i).comp (S i).top.toEmbedding)
    (fun i => K.strong_trans _ _ (strong_of_equiv K (S i).top ((S i).UX.inK _))
      (strong_factorEmbedding _ _ ((S i).intoY.onVertex_strong _) (C.intoY.onVertex_strong _) _))
    (fun {i j} hij => Language.Embedding.ext fun x => by
      simp only [Language.Embedding.comp_apply]
      exact hcomm hij x)
  have hvx : ∀ i x, v (gX i x) = gY i ((S i).top x) := fun i x => DFunLike.congr_fun (hv i) x
  have hsurj : Function.Surjective v := by
    intro y
    have hy : C.intoY.onVertex Finset.univ y ∈ ⋃ i, Set.range ((S i).intoY.onVertex Finset.univ) := by
      rw [← hrY]; exact ⟨y, rfl⟩
    obtain ⟨i, w, hw⟩ := Set.mem_iUnion.1 hy
    refine ⟨gX i ((S i).top.symm w), ?_⟩
    rw [hvx]
    apply (C.intoY.onVertex Finset.univ).injective
    rw [hgYa, Language.Equiv.apply_symm_apply, hw]
  let top := embeddingEquivOfSurjective v hsurj
  have htop : ∀ x, top x = v x := fun x => rfl
  have top_pt : ∀ a, top (C.PUX.copy Finset.univ a) = C.PUY.copy Finset.univ a := by
    intro a
    have e1 : C.PUX.copy Finset.univ a = gX i0 ((S i0).PUX.copy Finset.univ a) := by
      apply (C.intoX.onVertex Finset.univ).injective
      rw [hgXa, show C.intoX.onVertex Finset.univ (C.PUX.copy Finset.univ a) = PX.copy Finset.univ a from
        DFunLike.congr_fun (C.ptX _) a]
      exact (DFunLike.congr_fun ((S i0).ptX _) a).symm
    rw [htop, e1, hvx, (S i0).top_pt]
    apply (C.intoY.onVertex Finset.univ).injective
    rw [hgYa, show C.intoY.onVertex Finset.univ (C.PUY.copy Finset.univ a) = PY.copy Finset.univ a from
      DFunLike.congr_fun (C.ptY _) a]
    exact DFunLike.congr_fun ((S i0).ptY _) a
  have top_face : ∀ (s : Finset (Fin n)) (hs : s ≠ Finset.univ) (x : (C.UX.vertex s).carrier),
      C.intoY.onVertex Finset.univ (top (C.UX.le (Finset.subset_univ s) x)) =
        Y.le (Finset.subset_univ s) (h.onFace s hs (C.intoX.onVertex s x)) := by
    intro s hs x
    have hx : C.intoX.onVertex s x ∈ ⋃ i, Set.range ((S i).intoX.onVertex s) := by
      rw [← hrX]; exact ⟨x, rfl⟩
    obtain ⟨i, z, hz⟩ := Set.mem_iUnion.1 hx
    have e1 : C.UX.le (Finset.subset_univ s) x = gX i ((S i).UX.le (Finset.subset_univ s) z) := by
      apply (C.intoX.onVertex Finset.univ).injective
      have hc1 := DFunLike.congr_fun (C.intoX.comm (Finset.subset_univ s)) x
      have hc2 := DFunLike.congr_fun ((S i).intoX.comm (Finset.subset_univ s)) z
      simp only [Language.Embedding.comp_apply] at hc1 hc2
      rw [hgXa, hc1, hc2, hz]
    rw [htop, e1, hvx, hgYa, (S i).top_face s hs z, hz]
  let T : LiftStage D PX PY h HX HY A κ :=
    { toLiftCube := C, top := top, top_pt := top_pt, top_face := top_face }
  refine ⟨T, rfl, fun i => ⟨fun t => ?_, fun t => ?_, fun x => ?_⟩⟩
  · show Set.range ((S i).intoX.onVertex t) ⊆ Set.range (C.intoX.onVertex t)
    rw [hrX t]
    exact Set.subset_iUnion (fun i => Set.range ((S i).intoX.onVertex t)) i
  · show Set.range ((S i).intoY.onVertex t) ⊆ Set.range (C.intoY.onVertex t)
    rw [hrY t]
    exact Set.subset_iUnion (fun i => Set.range ((S i).intoY.onVertex t)) i
  · refine ⟨gX i x, hgXa i x, ?_⟩
    show C.intoY.onVertex Finset.univ (top (gX i x)) = _
    rw [htop, hvx, hgYa]

end
end AEC
end

/-! ### From infra_14_3_st_lim_union -/
section
/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:279-289
- step: The component unions are strong submodels of the actual ambient vertices by the AEC common-upper-bound axiom.
- excerpt: The component unions are strong submodels of the actual ambient vertices by the AEC common-upper-bound axiom.

Union of an increasing family of strong submodels of a model of K, indexed by a nonempty linear order (aec.tex 5274): it is a model of K, strong in the ambient model, with range the union of the ranges. Generalizes `infra_14_2_su_union` (indexed by ℕ) to the limit stages i < δ. REPAIR OF STUB DECOMPOSITION: piece of `infra_14_3_st_limit`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_3_st_lim_union (K : AbstractElementaryClass.{u}) (M : Model K.τ) (hM : K.Mem M)
    (I : Type u) [LinearOrder I] [Nonempty I]
    (N : I → Model K.τ) (f : ∀ i, Language.Embedding K.τ (N i).carrier M.carrier)
    (hf : ∀ i, K.Strong (f i))
    (hmono : ∀ i j, i ≤ j → Set.range (f i) ⊆ Set.range (f j)) :
    ∃ (U : Model K.τ) (g : Language.Embedding K.τ U.carrier M.carrier),
      K.Mem U ∧ K.Strong g ∧ Set.range g = ⋃ i, Set.range (f i) := by
  classical
  have hNmem : ∀ i, K.Mem (N i) := fun i => K.strong_mem_dom (f i) (hf i)
  have himg : ∀ {i j : I}, i ≤ j → ∀ x, ∃ y, f j y = f i x := fun hij x =>
    hmono _ _ hij ⟨x, rfl⟩
  let m : ∀ {i j : I}, i ≤ j → Language.Embedding K.τ (N i).carrier (N j).carrier :=
    fun hij => factorEmbedding (f _) (f _) (himg hij)
  have hm : ∀ {i j : I} (hij : i ≤ j) x, f j (m hij x) = f i x := fun hij x =>
    factorEmbedding_apply _ _ _ x
  let S : DirectedSystem K.τ :=
    { ι := I, nonempty := inferInstance, rel := (· ≤ ·), refl := le_refl,
      trans := fun hij hjk => le_trans hij hjk,
      directed := fun i j => ⟨max i j, le_max_left _ _, le_max_right _ _⟩, obj := N,
      map := fun hij => m hij,
      map_refl := fun i => Language.Embedding.ext fun x => (f i).injective (hm (le_refl i) x),
      map_trans := fun {i j k} hij hjk => Language.Embedding.ext fun x => by
        simp only [Language.Embedding.comp_apply]
        exact (f k).injective ((hm (le_trans hij hjk) x).trans ((hm hjk _).trans (hm hij x)).symm) }
  obtain ⟨Lm, hLmem, -, huniv⟩ :=
    directLimit_in_class K S hNmem (fun hij => strong_factorEmbedding _ _ (hf _) (hf _) _)
  obtain ⟨φ, hφs, hφ⟩ := huniv M f hM hf (fun hij => Language.Embedding.ext fun x => hm hij x)
  refine ⟨Lm.obj, φ, hLmem, hφs, ?_⟩
  ext y
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨i, x, rfl⟩ := Lm.joint u
    exact Set.mem_iUnion.2 ⟨i, x, (DFunLike.congr_fun (hφ i) x).symm⟩
  · intro hy
    obtain ⟨i, x, rfl⟩ := Set.mem_iUnion.1 hy
    exact ⟨Lm.canon i x, DFunLike.congr_fun (hφ i) x⟩

end
end AEC
end

/-! ### From infra_14_3_st_restrict -/
section
/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:218-222
- step: whose proper-face maps are the restrictions of the given prescription
- excerpt: Apply Lemma 14.2 on both sides. This gives systems with the same piece sizes and maximum below κ, whose proper-face maps are the restrictions of the given prescription.

Restricting the prescription h to the subcubes, using h_t[U_t⁻] = U_t⁺ (Lemma 14.2(3), aec.tex 5216).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- A bijective embedding as an isomorphism. -/
noncomputable def equivOfBij143r {L : Language} {M N : Type u} [L.Structure M]
    [L.Structure N] (f : M ↪[L] N) (hb : Function.Bijective (f : M → N)) : M ≃[L] N where
  toFun := f
  invFun := (Equiv.ofBijective (f : M → N) hb).invFun
  left_inv := (Equiv.ofBijective (f : M → N) hb).left_inv
  right_inv := (Equiv.ofBijective (f : M → N) hb).right_inv
  map_fun' := f.map_fun'
  map_rel' := f.map_rel'


theorem infra_14_3_st_restrict {K : AbstractElementaryClass.{u}} {D : MinimalData K} {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L}
    {PX : X.IsPointed D} {PY : Y.IsPointed D} {h : PrescribedBoundaryIso K X Y}
    {HX : ∀ s, s ∈ L → Set (X.vertex s).carrier} {HY : ∀ s, s ∈ L → Set (Y.vertex s).carrier}
    {γ : Cardinal.{u}} {A : CardinalAssignment n L γ} {κ : Cardinal.{u}}
    (hpt : h.IsPointed PX PY) (C : LiftCube D PX PY h HX HY A κ) :
    ∃ h' : PrescribedBoundaryIso K C.UX C.UY, h'.IsPointed C.PUX C.PUY ∧
      ∀ (s : Finset (Fin n)) (hs : s ≠ Finset.univ) (x : (C.UX.vertex s).carrier),
        C.intoY.onVertex s (h'.onFace s hs x) = h.onFace s hs (C.intoX.onVertex s x) := by
  classical
  have himg : ∀ (s : Finset (Fin n)) (hs : s ≠ Finset.univ) (x : (C.UX.vertex s).carrier),
      ∃ y, C.intoY.onVertex s y = h.onFace s hs (C.intoX.onVertex s x) := by
    intro s hs x
    have hm : h.onFace s hs (C.intoX.onVertex s x) ∈ Set.range (C.intoY.onVertex s) := by
      rw [← C.face s hs]
      exact ⟨_, ⟨x, rfl⟩, rfl⟩
    exact hm
  let g : ∀ (s : Finset (Fin n)) (hs : s ≠ Finset.univ),
      Language.Embedding K.τ (C.UX.vertex s).carrier (C.UY.vertex s).carrier := fun s hs =>
    factorEmbedding ((h.onFace s hs).toEmbedding.comp (C.intoX.onVertex s))
      (C.intoY.onVertex s) (himg s hs)
  have gapp : ∀ s hs x, C.intoY.onVertex s (g s hs x) = h.onFace s hs (C.intoX.onVertex s x) :=
    fun s hs x => factorEmbedding_apply _ _ (himg s hs) x
  have gbij : ∀ s hs, Function.Bijective (g s hs) := by
    intro s hs
    refine ⟨(g s hs).injective, fun y => ?_⟩
    have hm : C.intoY.onVertex s y ∈
        (h.onFace s hs).toEmbedding '' Set.range (C.intoX.onVertex s) := by
      rw [C.face s hs]
      exact ⟨y, rfl⟩
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hm
    exact ⟨x, (C.intoY.onVertex s).injective (by rw [gapp]; exact hx)⟩
  have cX : ∀ {s t : Finset (Fin n)} (hst : s ⊆ t) (x : (C.UX.vertex s).carrier),
      C.intoX.onVertex t (C.UX.le hst x) = X.le hst (C.intoX.onVertex s x) :=
    fun hst x => DFunLike.congr_fun (C.intoX.comm hst) x
  have cY : ∀ {s t : Finset (Fin n)} (hst : s ⊆ t) (y : (C.UY.vertex s).carrier),
      C.intoY.onVertex t (C.UY.le hst y) = Y.le hst (C.intoY.onVertex s y) :=
    fun hst y => DFunLike.congr_fun (C.intoY.comm hst) y
  refine ⟨{ onFace := fun s hs => equivOfBij143r (g s hs) (gbij s hs)
            onFace_strong := fun s hs => strong_of_equiv K _ (C.UX.inK s)
            comm := ?_ }, ?_, ?_⟩
  · intro s t hs ht hst
    ext x
    apply (C.intoY.onVertex t).injective
    show C.intoY.onVertex t (g t ht (C.UX.le hst x)) = C.intoY.onVertex t (C.UY.le hst (g s hs x))
    rw [gapp, cX, cY, gapp]
    exact DFunLike.congr_fun (h.comm s t hs ht hst) _
  · intro s hs a
    apply (C.intoY.onVertex s).injective
    show C.intoY.onVertex s (g s hs (C.PUX.copy s a)) = C.intoY.onVertex s (C.PUY.copy s a)
    rw [gapp]
    have e1 := DFunLike.congr_fun (C.ptX s) a
    have e2 := DFunLike.congr_fun (C.ptY s) a
    simp only [Language.Embedding.comp_apply] at e1 e2
    rw [e1, e2]
    exact hpt s hs a
  · intro s hs x
    exact gapp s hs x

end
end AEC
end

/-! ### From infra_14_3_st_succ_cubes -/
section
/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:222-224
- step: Apply the extension part of Lemma 14.2.
- excerpt: Apply the extension part of Lemma 14.2. It produces $ U_{i+1^{±}} $ containing the old systems and the requested segments, with exactly χ new independent coordinates at every label in Q = {s ∈ L: $ κ_{s} = $ κ}, and none at the other labels.

The extension part of Lemma 14.2 at the fixed partitions, over the old subcubes (vertices of size at most χ), with exactly χ added coordinates at every growing label on both sides (aec.tex 5264, 5326 "The additional piece therefore has cardinality exactly χ").
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_3_st_succ_cubes (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    {γ : Cardinal.{u}} (hγ : ℵ₀ ≤ γ) (hls0 : ls K ≤ D.lam0) (hγ0 : D.lam0 < γ)
    (hγΔ : D.diagramBound ≤ γ)
    (hγbasis : ∀ M : PointedModel K D, K.Mem M.M → γ ≤ Model.card M.M →
      ∀ Q : Set M.M.carrier,
        (∀ F : Set M.M.carrier, F.Finite → F ⊆ Q → pointIndep D M.M M.copy F) →
        {x | InPointSet D M.M M.copy x} = PointClosureOf (pointIndep D M.M M.copy) Q →
        #Q = Model.card M.M)
    {κ : Cardinal.{u}} (hκ : γ < κ)
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L)
    (A : CardinalAssignment n L γ)
    (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
    (hassign : ∀ s (hs : s ∈ L),
      X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s)
    (hmax : ∀ s, s ∈ L → A.kappa s ≤ κ) (hreach : ∃ s, s ∈ L ∧ A.kappa s = κ)
    (h : PrescribedBoundaryIso K X Y) (hpt : h.IsPointed PX PY) (htop : Finset.univ ∈ L)
    (HX : ∀ s, s ∈ L → Set (X.vertex s).carrier)
    (HY : ∀ s, s ∈ L → Set (Y.vertex s).carrier)
    (hcard : ∀ s (hs : s ∈ L), #(HX s hs) = A.kappa s ∧ #(HY s hs) = A.kappa s)
    (hspanX : ∀ t, X.inP t = PointClosureOf (X.indep t)
      {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HX s hs ∧ X.le hst z = y})
    (hspanY : ∀ t, Y.inP t = PointClosureOf (Y.indep t)
      {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HY s hs ∧ Y.le hst z = y})
    (hbasX : PX.IsBasisPartition HX) (hbasY : PY.IsBasisPartition HY)
    (hface : ∀ s (hs : s ∈ L) (ht : s ≠ Finset.univ),
      (h.onFace s ht).toEmbedding '' HX s hs = HY s hs)
    (χ : Cardinal.{u}) (hχ : γ ≤ χ) (hχκ : χ < κ)
    (hsmall : ∀ s, s ∈ L → A.kappa s < κ → A.kappa s ≤ χ)
    (reqX : ∀ t : Finset (Fin n), Set (X.vertex t).carrier)
    (reqY : ∀ t : Finset (Fin n), Set (Y.vertex t).carrier)
    (hreqX : #(Σ t, {x // x ∈ reqX t}) ≤ χ)
    (hreqY : #(Σ t, {x // x ∈ reqY t}) ≤ χ)
    (S : LiftCube D PX PY h HX HY A κ)
    (holdX : ∀ t, Model.card (S.UX.vertex t) ≤ χ) (holdY : ∀ t, Model.card (S.UY.vertex t) ≤ χ) :
    ∃ C : LiftCube D PX PY h HX HY A κ, C.rho = χ ∧
      (∀ t, Model.card (C.UX.vertex t) ≤ χ ∧ Model.card (C.UY.vertex t) ≤ χ) ∧
      (∀ t x, x ∈ reqX t → x ∈ Set.range (C.intoX.onVertex t)) ∧
      (∀ t y, y ∈ reqY t → y ∈ Set.range (C.intoY.onVertex t)) ∧
      (∃ (keepX : GeometricArrow K S.UX C.UX) (keepY : GeometricArrow K S.UY C.UY),
        keepX.IsPointed S.PUX C.PUX ∧ keepY.IsPointed S.PUY C.PUY ∧
        (∀ t, (C.intoX.onVertex t).comp (keepX.onVertex t) = S.intoX.onVertex t) ∧
        (∀ t, (C.intoY.onVertex t).comp (keepY.onVertex t) = S.intoY.onVertex t)) ∧
      ∀ s (hs : s ∈ L), A.kappa s = κ →
        #↥(C.imgX s hs \ S.imgX s hs) = χ ∧ #↥(C.imgY s hs \ S.imgY s hs) = χ := by
  classical
  have hχ0 : aleph0 ≤ χ := hγ.trans hχ
  let rX : ∀ t : Finset (Fin n), Set (X.vertex t).carrier :=
    fun t => reqX t ∪ Set.range (S.intoX.onVertex t)
  let rY : ∀ t : Finset (Fin n), Set (Y.vertex t).carrier :=
    fun t => reqY t ∪ Set.range (S.intoY.onVertex t)
  have hreqXt : ∀ t, #(reqX t) ≤ χ := fun t =>
    (mk_le_of_injective (f := fun x : reqX t => (⟨t, x⟩ : Σ t, {x // x ∈ reqX t}))
      (fun a b hab => by simpa using hab)).trans hreqX
  have hreqYt : ∀ t, #(reqY t) ≤ χ := fun t =>
    (mk_le_of_injective (f := fun x : reqY t => (⟨t, x⟩ : Σ t, {x // x ∈ reqY t}))
      (fun a b hab => by simpa using hab)).trans hreqY
  have hrX : #(Σ t, {x // x ∈ rX t}) ≤ χ :=
    su_card_sigma (fun t => rX t) hχ0 (fun t => su_card_union hχ0 (hreqXt t)
      (mk_range_le.trans (by simpa [Model.card] using holdX t)))
  have hrY : #(Σ t, {y // y ∈ rY t}) ≤ χ :=
    su_card_sigma (fun t => rY t) hχ0 (fun t => su_card_union hχ0 (hreqYt t)
      (mk_range_le.trans (by simpa [Model.card] using holdY t)))
  obtain ⟨UX, UY, PUX, PUY, intoX, intoY, hexact, hcards, hptX, hptY, -, -, hreqXc, hreqYc,
      hretX, hretY, hpieces, hfaceR, hold⟩ :=
    infra_14_2_subcubes K D hD γ χ κ A X Y PX PY h hpt hassign htop hγ hls0 hγ0 hγΔ hγbasis hχ hχκ
      hmax hreach hsmall HX HY hcard hspanX hspanY hbasX hbasY hface rX rY hrX hrY
  obtain ⟨keepX, keepY, hkX, hkY, hcX, hcY, hfresh⟩ :=
    hold S.UX S.UY S.PUX S.PUY S.intoX S.intoY S.ptX S.ptY holdX holdY
      (fun s hs => (S.pieceX s hs).trans_subset Set.inter_subset_left)
      (fun s hs => (S.pieceY s hs).trans_subset Set.inter_subset_left)
      (fun t x hx => Or.inr hx) (fun t y hy => Or.inr hy)
  let C : LiftCube D PX PY h HX HY A κ :=
    { UX := UX, UY := UY, PUX := PUX, PUY := PUY, intoX := intoX, intoY := intoY,
      ptX := hptX, ptY := hptY,
      pieceX := fun s hs => (hexact s hs).1, pieceY := fun s hs => (hexact s hs).2,
      retainX := hretX, retainY := hretY,
      retainPieceX := fun s hs hk => ((hpieces s hs).2.2.1 hk).1,
      retainPieceY := fun s hs hk => ((hpieces s hs).2.2.1 hk).2,
      face := hfaceR, rho := χ, rho_ge := hχ, rho_lt := hχκ,
      growX := fun s hs hk => ((hpieces s hs).2.2.2 hk).1,
      growY := fun s hs hk => ((hpieces s hs).2.2.2 hk).2,
      smallX := fun t => (hcards t).1.trans_lt hχκ,
      smallY := fun t => (hcards t).2.trans_lt hχκ }
  refine ⟨C, rfl, hcards, fun t x hx => hreqXc t x (Or.inl hx), fun t y hy => hreqYc t y (Or.inl hy),
    ⟨keepX, keepY, hkX, hkY, hcX, hcY⟩, ?_⟩
  intro s hs hk
  obtain ⟨FX, FY, hFX, hFY, hFXs, hFYs, hFXd, hFYd⟩ := hfresh s hs hk
  have imgXc : #(C.imgX s hs) = χ := by
    show #(intoX.onVertex s '' UX.piece s hs) = χ
    rw [mk_image_eq (intoX.onVertex s).injective]; exact ((hpieces s hs).2.2.2 hk).1
  have imgYc : #(C.imgY s hs) = χ := by
    show #(intoY.onVertex s '' UY.piece s hs) = χ
    rw [mk_image_eq (intoY.onVertex s).injective]; exact ((hpieces s hs).2.2.2 hk).2
  constructor
  · refine le_antisymm ((mk_le_mk_of_subset Set.sdiff_subset).trans imgXc.le) ?_
    rw [← hFX]
    refine mk_le_mk_of_subset fun a ha => ⟨hFXs ha, ?_⟩
    rintro ⟨b, -, hb⟩
    exact hFXd a ha b hb
  · refine le_antisymm ((mk_le_mk_of_subset Set.sdiff_subset).trans imgYc.le) ?_
    rw [← hFY]
    refine mk_le_mk_of_subset fun a ha => ⟨hFYs ha, ?_⟩
    rintro ⟨b, -, hb⟩
    exact hFYd a ha b hb

end
end AEC
end

/-! ### From infra_14_3_st_upclosed -/
section
/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:246-248
- step: The set Q is upward closed.
- excerpt: The set Q is upward closed: if s ∈ Q and s ⊆ t ∈ L, then $ κ ≤ κ_{t} ≤ $ κ, so t ∈ Q.

Q = {s ∈ L : κ_s = κ} is upward closed in L (aec.tex 5266).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_3_st_upclosed {n : ℕ} {L : Set (Finset (Fin n))} {γ κ : Cardinal.{u}}
    (A : CardinalAssignment n L γ) (hmax : ∀ s, s ∈ L → A.kappa s ≤ κ) :
    UpwardClosed L {s | s ∈ L ∧ A.kappa s = κ} := by
  rintro s t ⟨hs, hsκ⟩ hst ht
  exact ⟨ht, le_antisymm (hmax t ht) (hsκ ▸ A.mono s t hs ht hst)⟩

end
end AEC
end

/-! ### From infra_14_3_st_lim_cube -/
section
/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:279-289
- step: At a nonzero limit i < δ, take componentwise unions.
- excerpt: At a nonzero limit $ i < \delta $, take componentwise unions and put $ f_{i} = \bigcup_{j<i} f_{j} $. ... Union pieces are still independent by finite character. Every point in a union vertex occurs at some stage and has a finite support in that stage’s selected pieces, so the union pieces span. These are thus systems of the required shape, and inclusions continue to preserve relative independence.

The componentwise unions of a chain of stages form a cube (subsystems of both sides with selected pieces H_s ∩ P(U_s)) whose vertex ranges and piece images are the unions, with growing pieces of the common size ρ (aec.tex 5272–5274; sizes from the proper-stage checks 5276–5282 as hypotheses). REPAIR OF STUB DECOMPOSITION: piece of `infra_14_3_st_limit`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_3_st_lim_cube (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {γ : Cardinal.{u}} (hls0 : ls K ≤ D.lam0)
    (hγΔ : D.diagramBound ≤ γ) {κ : Cardinal.{u}}
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L)
    (A : CardinalAssignment n L γ)
    (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
    (hmax : ∀ s, s ∈ L → A.kappa s ≤ κ)
    (h : PrescribedBoundaryIso K X Y)
    (HX : ∀ s, s ∈ L → Set (X.vertex s).carrier)
    (HY : ∀ s, s ∈ L → Set (Y.vertex s).carrier)
    (hcard : ∀ s (hs : s ∈ L), #(HX s hs) = A.kappa s ∧ #(HY s hs) = A.kappa s)
    (hbasX : PX.IsBasisPartition HX) (hbasY : PY.IsBasisPartition HY)
    (I : Type u) [LinearOrder I] [Nonempty I] (S : I → LiftStage D PX PY h HX HY A κ)
    (hmono : ∀ i j, i ≤ j → (S i).Le (S j))
    (ρ : Cardinal.{u}) (hργ : γ ≤ ρ) (hρκ : ρ < κ)
    (hgrow : ∀ s (hs : s ∈ L), A.kappa s = κ →
      #↥(⋃ i, (S i).imgX s hs) = ρ ∧ #↥(⋃ i, (S i).imgY s hs) = ρ)
    (hvert : ∀ t, #↥(⋃ i, Set.range ((S i).intoX.onVertex t)) < κ ∧
      #↥(⋃ i, Set.range ((S i).intoY.onVertex t)) < κ) :
    ∃ C : LiftCube D PX PY h HX HY A κ,
      (∀ t, Set.range (C.intoX.onVertex t) = ⋃ i, Set.range ((S i).intoX.onVertex t)) ∧
      (∀ t, Set.range (C.intoY.onVertex t) = ⋃ i, Set.range ((S i).intoY.onVertex t)) ∧
      C.rho = ρ ∧
      ∀ s (hs : s ∈ L), C.imgX s hs = (⋃ i, (S i).imgX s hs) ∧
        C.imgY s hs = ⋃ i, (S i).imgY s hs := by
  classical
  obtain ⟨i0⟩ := ‹Nonempty I›
  have h0 : ∅ ∈ L := hL.empty_mem
  have hUX : ∀ t, ∃ (U : Model K.τ) (g : Language.Embedding K.τ U.carrier (X.vertex t).carrier),
      K.Mem U ∧ K.Strong g ∧ Set.range g = ⋃ i, Set.range ((S i).intoX.onVertex t) := fun t =>
    infra_14_3_st_lim_union K (X.vertex t) (X.inK t) I (fun i => (S i).UX.vertex t)
      (fun i => (S i).intoX.onVertex t) (fun i => (S i).intoX.onVertex_strong t)
      (fun i j hij => (hmono i j hij).1 t)
  choose UX gX hUXm hgX hrgX using hUX
  have hleX : ∀ {s t : Finset (Fin n)} (hst : s ⊆ t) (y : (UX s).carrier),
      X.le hst (gX s y) ∈ Set.range (gX t) := by
    intro s t hst y
    have hy : gX s y ∈ ⋃ i, Set.range ((S i).intoX.onVertex s) := by
      rw [← hrgX s]; exact ⟨y, rfl⟩
    obtain ⟨i, w, hw⟩ := Set.mem_iUnion.1 hy
    rw [hrgX t, ← hw]
    have hc := DFunLike.congr_fun ((S i).intoX.comm hst) w
    simp only [Language.Embedding.comp_apply] at hc
    exact Set.mem_iUnion.2 ⟨i, _, hc⟩
  have hcopyX : ∀ t a, PX.copy t a ∈ Set.range (gX t) := by
    intro t a
    rw [hrgX t]
    exact Set.mem_iUnion.2 ⟨i0, (S i0).PUX.copy t a, DFunLike.congr_fun ((S i0).ptX t) a⟩
  have hsuppX : ∀ t (y : (UX t).carrier), gX t y ∈ X.inP t →
      InClosure (X.indep t)
        {w | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HX s hs ∧ z ∈ Set.range (gX s) ∧
          X.le hst z = w} (gX t y) := by
    intro t y hy
    have hmem : gX t y ∈ ⋃ i, Set.range ((S i).intoX.onVertex t) := by
      rw [← hrgX t]; exact ⟨y, rfl⟩
    obtain ⟨i, w, hw⟩ := Set.mem_iUnion.1 hmem
    rw [← hw] at hy ⊢
    refine InClosure.mono ?_ (infra_14_3_st_lim_support hD (S i).PUX HX (S i).intoX t w hy)
    rintro _ ⟨s, hs, hst, z', hz', ⟨v, rfl⟩, rfl⟩
    refine ⟨s, hs, hst, _, hz', ?_, rfl⟩
    rw [hrgX s]
    exact Set.mem_iUnion.2 ⟨i, v, rfl⟩
  have hpγX : γ ≤ #((S i0).UX.piece ∅ h0) := by
    by_cases hk : A.kappa ∅ < κ
    · have e : #((S i0).UX.piece ∅ h0) = #(HX ∅ h0) := by
        rw [← (S i0).retainPieceX ∅ h0 hk]; exact (mk_image_eq ((S i0).intoX.onVertex ∅).injective).symm
      rw [e, (hcard ∅ h0).1]; exact A.lower ∅ h0
    · rw [(S i0).growX ∅ h0 (le_antisymm (hmax ∅ h0) (not_lt.mp hk))]; exact (S i0).rho_ge
  have hbigX : D.diagramBound ≤ Model.card (UX ∅) := by
    refine hγΔ.trans (hpγX.trans ((mk_set_le _).trans ?_))
    show #((S i0).UX.vertex ∅).carrier ≤ #(UX ∅).carrier
    rw [← mk_range_eq _ ((S i0).intoX.onVertex ∅).injective, ← mk_range_eq _ (gX ∅).injective]
    refine mk_le_mk_of_subset ?_
    rw [hrgX ∅]
    exact Set.subset_iUnion (fun i => Set.range ((S i).intoX.onVertex ∅)) i0
  obtain ⟨CX, PCX, intoCX, hptX, hrangeX, hpieceX, -⟩ :=
    infra_14_2_su_system K D hD hls0 X PX HX hbasX UX gX hUXm hgX hbigX hleX hcopyX hsuppX
  have himgX : ∀ s (hs : s ∈ L), intoCX.onVertex s '' CX.piece s hs = ⋃ i, (S i).imgX s hs := by
    intro s hs
    rw [hpieceX s hs]
    ext x
    constructor
    · rintro ⟨hx, hr⟩
      have hr' : x ∈ ⋃ i, Set.range ((S i).intoX.onVertex s) := by rw [← hrgX s]; exact hr
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hr'
      have hi' : x ∈ HX s hs ∩ Set.range ((S i).intoX.onVertex s) := ⟨hx, hi⟩
      rw [← (S i).pieceX s hs] at hi'
      exact Set.mem_iUnion.2 ⟨i, hi'⟩
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
      have hi' : x ∈ (S i).intoX.onVertex s '' (S i).UX.piece s hs := hi
      rw [(S i).pieceX s hs] at hi'
      refine ⟨hi'.1, ?_⟩
      have : x ∈ ⋃ i, Set.range ((S i).intoX.onVertex s) := Set.mem_iUnion.2 ⟨i, hi'.2⟩
      rw [← hrgX s] at this
      exact this
  have hrX : ∀ t, Set.range (intoCX.onVertex t) = ⋃ i, Set.range ((S i).intoX.onVertex t) :=
    fun t => (hrangeX t).trans (hrgX t)
  have hUY : ∀ t, ∃ (U : Model K.τ) (g : Language.Embedding K.τ U.carrier (Y.vertex t).carrier),
      K.Mem U ∧ K.Strong g ∧ Set.range g = ⋃ i, Set.range ((S i).intoY.onVertex t) := fun t =>
    infra_14_3_st_lim_union K (Y.vertex t) (Y.inK t) I (fun i => (S i).UY.vertex t)
      (fun i => (S i).intoY.onVertex t) (fun i => (S i).intoY.onVertex_strong t)
      (fun i j hij => (hmono i j hij).2.1 t)
  choose UY gY hUYm hgY hrgY using hUY
  have hleY : ∀ {s t : Finset (Fin n)} (hst : s ⊆ t) (y : (UY s).carrier),
      Y.le hst (gY s y) ∈ Set.range (gY t) := by
    intro s t hst y
    have hy : gY s y ∈ ⋃ i, Set.range ((S i).intoY.onVertex s) := by
      rw [← hrgY s]; exact ⟨y, rfl⟩
    obtain ⟨i, w, hw⟩ := Set.mem_iUnion.1 hy
    rw [hrgY t, ← hw]
    have hc := DFunLike.congr_fun ((S i).intoY.comm hst) w
    simp only [Language.Embedding.comp_apply] at hc
    exact Set.mem_iUnion.2 ⟨i, _, hc⟩
  have hcopyY : ∀ t a, PY.copy t a ∈ Set.range (gY t) := by
    intro t a
    rw [hrgY t]
    exact Set.mem_iUnion.2 ⟨i0, (S i0).PUY.copy t a, DFunLike.congr_fun ((S i0).ptY t) a⟩
  have hsuppY : ∀ t (y : (UY t).carrier), gY t y ∈ Y.inP t →
      InClosure (Y.indep t)
        {w | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HY s hs ∧ z ∈ Set.range (gY s) ∧
          Y.le hst z = w} (gY t y) := by
    intro t y hy
    have hmem : gY t y ∈ ⋃ i, Set.range ((S i).intoY.onVertex t) := by
      rw [← hrgY t]; exact ⟨y, rfl⟩
    obtain ⟨i, w, hw⟩ := Set.mem_iUnion.1 hmem
    rw [← hw] at hy ⊢
    refine InClosure.mono ?_ (infra_14_3_st_lim_support hD (S i).PUY HY (S i).intoY t w hy)
    rintro _ ⟨s, hs, hst, z', hz', ⟨v, rfl⟩, rfl⟩
    refine ⟨s, hs, hst, _, hz', ?_, rfl⟩
    rw [hrgY s]
    exact Set.mem_iUnion.2 ⟨i, v, rfl⟩
  have hpγY : γ ≤ #((S i0).UY.piece ∅ h0) := by
    by_cases hk : A.kappa ∅ < κ
    · have e : #((S i0).UY.piece ∅ h0) = #(HY ∅ h0) := by
        rw [← (S i0).retainPieceY ∅ h0 hk]; exact (mk_image_eq ((S i0).intoY.onVertex ∅).injective).symm
      rw [e, (hcard ∅ h0).2]; exact A.lower ∅ h0
    · rw [(S i0).growY ∅ h0 (le_antisymm (hmax ∅ h0) (not_lt.mp hk))]; exact (S i0).rho_ge
  have hbigY : D.diagramBound ≤ Model.card (UY ∅) := by
    refine hγΔ.trans (hpγY.trans ((mk_set_le _).trans ?_))
    show #((S i0).UY.vertex ∅).carrier ≤ #(UY ∅).carrier
    rw [← mk_range_eq _ ((S i0).intoY.onVertex ∅).injective, ← mk_range_eq _ (gY ∅).injective]
    refine mk_le_mk_of_subset ?_
    rw [hrgY ∅]
    exact Set.subset_iUnion (fun i => Set.range ((S i).intoY.onVertex ∅)) i0
  obtain ⟨CY, PCY, intoCY, hptY, hrangeY, hpieceY, -⟩ :=
    infra_14_2_su_system K D hD hls0 Y PY HY hbasY UY gY hUYm hgY hbigY hleY hcopyY hsuppY
  have himgY : ∀ s (hs : s ∈ L), intoCY.onVertex s '' CY.piece s hs = ⋃ i, (S i).imgY s hs := by
    intro s hs
    rw [hpieceY s hs]
    ext x
    constructor
    · rintro ⟨hx, hr⟩
      have hr' : x ∈ ⋃ i, Set.range ((S i).intoY.onVertex s) := by rw [← hrgY s]; exact hr
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hr'
      have hi' : x ∈ HY s hs ∩ Set.range ((S i).intoY.onVertex s) := ⟨hx, hi⟩
      rw [← (S i).pieceY s hs] at hi'
      exact Set.mem_iUnion.2 ⟨i, hi'⟩
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
      have hi' : x ∈ (S i).intoY.onVertex s '' (S i).UY.piece s hs := hi
      rw [(S i).pieceY s hs] at hi'
      refine ⟨hi'.1, ?_⟩
      have : x ∈ ⋃ i, Set.range ((S i).intoY.onVertex s) := Set.mem_iUnion.2 ⟨i, hi'.2⟩
      rw [← hrgY s] at this
      exact this
  have hrY : ∀ t, Set.range (intoCY.onVertex t) = ⋃ i, Set.range ((S i).intoY.onVertex t) :=
    fun t => (hrangeY t).trans (hrgY t)
  let C : LiftCube D PX PY h HX HY A κ :=
    { UX := CX, UY := CY, PUX := PCX, PUY := PCY, intoX := intoCX, intoY := intoCY,
      ptX := hptX, ptY := hptY
      pieceX := fun s hs => by rw [hpieceX s hs]; exact congrArg (HX s hs ∩ ·) (hrangeX s).symm
      pieceY := fun s hs => by rw [hpieceY s hs]; exact congrArg (HY s hs ∩ ·) (hrangeY s).symm
      retainX := fun t ht x => by
        have hx : x ∈ Set.range (intoCX.onVertex t) := by
          rw [hrX t]; exact Set.mem_iUnion.2 ⟨i0, (S i0).retainX t ht x⟩
        exact hx
      retainY := fun t ht y => by
        have hy : y ∈ Set.range (intoCY.onVertex t) := by
          rw [hrY t]; exact Set.mem_iUnion.2 ⟨i0, (S i0).retainY t ht y⟩
        exact hy
      retainPieceX := fun s hs hk => by
        rw [hpieceX s hs, hrgX s]
        refine Set.inter_eq_left.2 fun x hx => Set.mem_iUnion.2 ⟨i0, ?_⟩
        rw [← (S i0).retainPieceX s hs hk] at hx
        obtain ⟨y, -, rfl⟩ := hx
        exact ⟨y, rfl⟩
      retainPieceY := fun s hs hk => by
        rw [hpieceY s hs, hrgY s]
        refine Set.inter_eq_left.2 fun x hx => Set.mem_iUnion.2 ⟨i0, ?_⟩
        rw [← (S i0).retainPieceY s hs hk] at hx
        obtain ⟨y, -, rfl⟩ := hx
        exact ⟨y, rfl⟩
      face := fun s ht => by
        refine Set.Subset.antisymm ?_ ?_
        · rintro _ ⟨x, ⟨w, rfl⟩, rfl⟩
          have hw : intoCX.onVertex s w ∈ ⋃ i, Set.range ((S i).intoX.onVertex s) := by
            rw [← hrX s]; exact ⟨w, rfl⟩
          obtain ⟨i, v, hv⟩ := Set.mem_iUnion.1 hw
          have hfi : (h.onFace s ht).toEmbedding ((S i).intoX.onVertex s v) ∈
              Set.range ((S i).intoY.onVertex s) := by
            rw [← (S i).face s ht]; exact ⟨_, ⟨v, rfl⟩, rfl⟩
          have hu : (h.onFace s ht).toEmbedding ((S i).intoX.onVertex s v) ∈
              ⋃ i, Set.range ((S i).intoY.onVertex s) := Set.mem_iUnion.2 ⟨i, hfi⟩
          rw [← hrY s, hv] at hu
          exact hu
        · rintro y ⟨w, rfl⟩
          have hw : intoCY.onVertex s w ∈ ⋃ i, Set.range ((S i).intoY.onVertex s) := by
            rw [← hrY s]; exact ⟨w, rfl⟩
          obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hw
          rw [← (S i).face s ht] at hi
          obtain ⟨x, ⟨v, rfl⟩, hx⟩ := hi
          have hv : (S i).intoX.onVertex s v ∈ ⋃ i, Set.range ((S i).intoX.onVertex s) :=
            Set.mem_iUnion.2 ⟨i, v, rfl⟩
          rw [← hrX s] at hv
          exact ⟨_, hv, hx⟩
      rho := ρ
      rho_ge := hργ
      rho_lt := hρκ
      growX := fun s hs hk => by
        rw [← mk_image_eq (intoCX.onVertex s).injective, himgX s hs]; exact (hgrow s hs hk).1
      growY := fun s hs hk => by
        rw [← mk_image_eq (intoCY.onVertex s).injective, himgY s hs]; exact (hgrow s hs hk).2
      smallX := fun t => by
        show #(CX.vertex t).carrier < κ
        rw [← mk_range_eq _ (intoCX.onVertex t).injective, hrX t]; exact (hvert t).1
      smallY := fun t => by
        show #(CY.vertex t).carrier < κ
        rw [← mk_range_eq _ (intoCY.onVertex t).injective, hrY t]; exact (hvert t).2 }
  exact ⟨C, hrX, hrY, rfl, fun s hs => ⟨himgX s hs, himgY s hs⟩⟩

end
end AEC
end

/-! ### From infra_14_3_st_full -/
section
/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:218-222
- step: compatible full system isomorphisms f_i; every proper-face restriction of f_i is the given h_t
- excerpt: and compatible full system isomorphisms $ f_{i}: U_{i^{−}} ≃ U_{i^{+}}. $ Every proper-face restriction of $ f_{i} $ is the given $ h_{t} $ on that subface.

The full system isomorphism of a stage: its top map together with the restrictions of h on the proper faces, commuting with all inclusions (aec.tex 5256).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_3_st_full {K : AbstractElementaryClass.{u}} {D : MinimalData K} {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L}
    {PX : X.IsPointed D} {PY : Y.IsPointed D} {h : PrescribedBoundaryIso K X Y}
    {HX : ∀ s, s ∈ L → Set (X.vertex s).carrier} {HY : ∀ s, s ∈ L → Set (Y.vertex s).carrier}
    {γ : Cardinal.{u}} {A : CardinalAssignment n L γ} {κ : Cardinal.{u}}
    (hpt : h.IsPointed PX PY) (S : LiftStage D PX PY h HX HY A κ) :
    ∃ φ : ∀ s, (S.UX.vertex s).carrier ≃[K.τ] (S.UY.vertex s).carrier,
      (∀ (s : Finset (Fin n)) (hs : s ≠ Finset.univ) (x : (S.UX.vertex s).carrier),
        S.intoY.onVertex s (φ s x) = h.onFace s hs (S.intoX.onVertex s x)) ∧
      φ Finset.univ = S.top ∧
      (∀ (s t : Finset (Fin n)) (hst : s ⊆ t) (x : (S.UX.vertex s).carrier),
        φ t (S.UX.le hst x) = S.UY.le hst (φ s x)) ∧
      ∀ s a, φ s (S.PUX.copy s a) = S.PUY.copy s a := by
  classical
  obtain ⟨h', hpt', happ⟩ := infra_14_3_st_restrict hpt S.toLiftCube
  let φ : ∀ s, (S.UX.vertex s).carrier ≃[K.τ] (S.UY.vertex s).carrier := fun s =>
    if hs : s = Finset.univ then (by subst hs; exact S.top) else h'.onFace s hs
  have hφu : φ Finset.univ = S.top := by
    show (if hs : (Finset.univ : Finset (Fin n)) = Finset.univ then _ else _) = S.top
    rw [dite_eq_left_of_eq_true (eq_self _)]
  have hφp : ∀ s (hs : s ≠ Finset.univ), φ s = h'.onFace s hs := fun s hs => by
    show (if hs : s = Finset.univ then _ else _) = _
    rw [dite_eq_right_of_eq_false (eq_false hs)]
  have cX : ∀ {s t : Finset (Fin n)} (hst : s ⊆ t) (x : (S.UX.vertex s).carrier),
      S.intoX.onVertex t (S.UX.le hst x) = X.le hst (S.intoX.onVertex s x) :=
    fun hst x => DFunLike.congr_fun (S.intoX.comm hst) x
  have cY : ∀ {s t : Finset (Fin n)} (hst : s ⊆ t) (y : (S.UY.vertex s).carrier),
      S.intoY.onVertex t (S.UY.le hst y) = Y.le hst (S.intoY.onVertex s y) :=
    fun hst y => DFunLike.congr_fun (S.intoY.comm hst) y
  refine ⟨φ, fun s hs x => by rw [hφp s hs]; exact happ s hs x, hφu, ?_, ?_⟩
  · intro s t hst x
    by_cases ht : t = Finset.univ
    · subst ht
      rw [hφu]
      by_cases hs : s = Finset.univ
      · subst hs
        rw [S.UX.le_refl, S.UY.le_refl]
        simp only [Language.Embedding.refl_apply, hφu]
      · rw [hφp s hs]
        apply (S.intoY.onVertex Finset.univ).injective
        rw [S.top_face s hs x, cY, happ s hs x]
    · have hs : s ≠ Finset.univ := fun h0 => ht (Finset.eq_univ_of_forall fun i =>
        hst (h0 ▸ Finset.mem_univ i))
      rw [hφp t ht, hφp s hs]
      exact DFunLike.congr_fun (h'.comm s t hs ht hst) x
  · intro s a
    by_cases hs : s = Finset.univ
    · subst hs
      rw [hφu]
      exact S.top_pt a
    · rw [hφp s hs]
      exact hpt' s hs a

end
end AEC
end

/-! ### From infra_14_3_st_initial -/
section
/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:218-222
- step: The induction hypothesis at that maximum supplies f_0.
- excerpt: For the initial stage, choose χ < κ bounding γ, the retained pieces, and the sizes of the requested initial enumeration segments. Apply Lemma 14.2 on both sides. This gives systems with the same piece sizes and maximum below κ, whose proper-face maps are the restrictions of the given prescription. The induction hypothesis at that maximum supplies $ f_{0}. $

Initial stage (aec.tex 5262). Assembly (to be written) from `infra_14_3_st_cubes`, `infra_14_3_st_restrict`, `infra_14_3_st_init_assign` and the induction hypothesis.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_3_st_initial (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    {γ : Cardinal.{u}} (hγ : ℵ₀ ≤ γ) (hls0 : ls K ≤ D.lam0) (hγ0 : D.lam0 < γ)
    (hγΔ : D.diagramBound ≤ γ)
    (hγbasis : ∀ M : PointedModel K D, K.Mem M.M → γ ≤ Model.card M.M →
      ∀ Q : Set M.M.carrier,
        (∀ F : Set M.M.carrier, F.Finite → F ⊆ Q → pointIndep D M.M M.copy F) →
        {x | InPointSet D M.M M.copy x} = PointClosureOf (pointIndep D M.M M.copy) Q →
        #Q = Model.card M.M)
    {κ : Cardinal.{u}} (hκ : γ < κ)
    (ih : ∀ {n : ℕ} {L : Set (Finset (Fin n))} (_hL : Admissible n L)
      (A : CardinalAssignment n L γ)
      (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
      (_hassign : ∀ s (hs : s ∈ L),
        X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s)
      (_hbelow : ∀ s, s ∈ L → A.kappa s < κ)
      (h : PrescribedBoundaryIso K X Y), h.IsPointed PX PY →
        BoundaryExtendsToTop PX PY h)
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L)
    (A : CardinalAssignment n L γ)
    (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
    (hassign : ∀ s (hs : s ∈ L),
      X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s)
    (hmax : ∀ s, s ∈ L → A.kappa s ≤ κ) (hreach : ∃ s, s ∈ L ∧ A.kappa s = κ)
    (h : PrescribedBoundaryIso K X Y) (hpt : h.IsPointed PX PY) (htop : Finset.univ ∈ L)
    (HX : ∀ s, s ∈ L → Set (X.vertex s).carrier)
    (HY : ∀ s, s ∈ L → Set (Y.vertex s).carrier)
    (hcard : ∀ s (hs : s ∈ L), #(HX s hs) = A.kappa s ∧ #(HY s hs) = A.kappa s)
    (hspanX : ∀ t, X.inP t = PointClosureOf (X.indep t)
      {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HX s hs ∧ X.le hst z = y})
    (hspanY : ∀ t, Y.inP t = PointClosureOf (Y.indep t)
      {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HY s hs ∧ Y.le hst z = y})
    (hbasX : PX.IsBasisPartition HX) (hbasY : PY.IsBasisPartition HY)
    (hface : ∀ s (hs : s ∈ L) (ht : s ≠ Finset.univ),
      (h.onFace s ht).toEmbedding '' HX s hs = HY s hs)
    (χ : Cardinal.{u}) (hχ : γ ≤ χ) (hχκ : χ < κ)
    (hsmall : ∀ s, s ∈ L → A.kappa s < κ → A.kappa s ≤ χ)
    (reqX : ∀ t : Finset (Fin n), Set (X.vertex t).carrier)
    (reqY : ∀ t : Finset (Fin n), Set (Y.vertex t).carrier)
    (hreqX : #(Σ t, {x // x ∈ reqX t}) ≤ χ)
    (hreqY : #(Σ t, {x // x ∈ reqY t}) ≤ χ) :
    ∃ S : LiftStage D PX PY h HX HY A κ, S.rho = χ ∧
      (∀ t, Model.card (S.UX.vertex t) ≤ χ ∧ Model.card (S.UY.vertex t) ≤ χ) ∧
      (∀ t x, x ∈ reqX t → x ∈ Set.range (S.intoX.onVertex t)) ∧
      (∀ t y, y ∈ reqY t → y ∈ Set.range (S.intoY.onVertex t)) := by
  obtain ⟨A0, hA0s, hA0g, hA0κ⟩ := infra_14_3_st_init_assign A hmax hχ hχκ hsmall
  obtain ⟨C, hCρ, hCcard, hCreqX, hCreqY⟩ :=
    infra_14_3_st_cubes K D hD hγ hls0 hγ0 hγΔ hγbasis hκ hL A X Y PX PY hassign hmax hreach h hpt
      htop HX HY hcard hspanX hspanY hbasX hbasY hface χ hχ hχκ hsmall reqX reqY hreqX hreqY
  obtain ⟨h', hpt', happ⟩ := infra_14_3_st_restrict hpt C
  have hassign0 : ∀ s (hs : s ∈ L),
      C.UX.pieceRank s hs = A0.kappa s ∧ C.UY.pieceRank s hs = A0.kappa s := by
    intro s hs
    rw [← C.UX.piece_card s hs, ← C.UY.piece_card s hs]
    by_cases hk : A.kappa s < κ
    · rw [hA0s s hs hk]
      have eX : #(C.UX.piece s hs) = #(HX s hs) := by
        rw [← C.retainPieceX s hs hk]; exact (mk_image_eq (C.intoX.onVertex s).injective).symm
      have eY : #(C.UY.piece s hs) = #(HY s hs) := by
        rw [← C.retainPieceY s hs hk]; exact (mk_image_eq (C.intoY.onVertex s).injective).symm
      exact ⟨eX.trans (hcard s hs).1, eY.trans (hcard s hs).2⟩
    · have hk' : A.kappa s = κ := le_antisymm (hmax s hs) (not_lt.mp hk)
      rw [hA0g s hs hk', C.growX s hs hk', C.growY s hs hk', hCρ]
      exact ⟨rfl, rfl⟩
  obtain ⟨e, -, hept, heface⟩ :=
    ih hL A0 C.UX C.UY C.PUX C.PUY hassign0 hA0κ h' hpt'
  refine ⟨{ toLiftCube := C, top := e, top_pt := hept, top_face := ?_ }, hCρ, hCcard, hCreqX, hCreqY⟩
  intro s hs x
  rw [heface s hs x]
  have := DFunLike.congr_fun (C.intoY.comm (Finset.subset_univ s)) (h'.onFace s hs x)
  simp only [Language.Embedding.comp_apply] at this
  rw [this, happ s hs x]
  rfl

end
end AEC
end

/-! ### From infra_14_3_st_limit -/
section
/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:279-289
- step: At a nonzero limit i < δ, take componentwise unions and put f_i = ⋃_{j<i} f_j.
- excerpt: At a nonzero limit $ i < \delta $, take componentwise unions and put $ f_{i} = \bigcup_{j<i} f_{j} $. The maps are coherent, so $ f_{i} $ is an onto isomorphism between these unions, with its required face restrictions. The component unions are strong submodels of the actual ambient vertices by the AEC common-upper-bound axiom. Union pieces are still independent by finite character. Every point in a union vertex occurs at some stage and has a finite support in that stage's selected pieces, so the union pieces span.

The limit-stage sentence of aec.tex 5276 was a text-extraction defect; it is corrected against source/eventual.pdf (see the excerpt above; formerly recorded as an INTERPRETATION). The union stage of a chain of stages (aec.tex 5272–5274), given the size checks of the proper stage (common size ρ of the union growing pieces, union vertices below κ, aec.tex 5276–5282) as hypotheses. Assembly from `infra_14_3_st_lim_cube` (componentwise unions) and `infra_14_3_st_lim_top` (the union of the stage maps).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_3_st_limit (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    {γ : Cardinal.{u}} (hγ : ℵ₀ ≤ γ) (hls0 : ls K ≤ D.lam0) (hγ0 : D.lam0 < γ)
    (hγΔ : D.diagramBound ≤ γ)
    (hγbasis : ∀ M : PointedModel K D, K.Mem M.M → γ ≤ Model.card M.M →
      ∀ Q : Set M.M.carrier,
        (∀ F : Set M.M.carrier, F.Finite → F ⊆ Q → pointIndep D M.M M.copy F) →
        {x | InPointSet D M.M M.copy x} = PointClosureOf (pointIndep D M.M M.copy) Q →
        #Q = Model.card M.M)
    {κ : Cardinal.{u}} (hκ : γ < κ)
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L)
    (A : CardinalAssignment n L γ)
    (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
    (hassign : ∀ s (hs : s ∈ L),
      X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s)
    (hmax : ∀ s, s ∈ L → A.kappa s ≤ κ) (hreach : ∃ s, s ∈ L ∧ A.kappa s = κ)
    (h : PrescribedBoundaryIso K X Y) (hpt : h.IsPointed PX PY) (htop : Finset.univ ∈ L)
    (HX : ∀ s, s ∈ L → Set (X.vertex s).carrier)
    (HY : ∀ s, s ∈ L → Set (Y.vertex s).carrier)
    (hcard : ∀ s (hs : s ∈ L), #(HX s hs) = A.kappa s ∧ #(HY s hs) = A.kappa s)
    (hspanX : ∀ t, X.inP t = PointClosureOf (X.indep t)
      {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HX s hs ∧ X.le hst z = y})
    (hspanY : ∀ t, Y.inP t = PointClosureOf (Y.indep t)
      {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HY s hs ∧ Y.le hst z = y})
    (hbasX : PX.IsBasisPartition HX) (hbasY : PY.IsBasisPartition HY)
    (hface : ∀ s (hs : s ∈ L) (ht : s ≠ Finset.univ),
      (h.onFace s ht).toEmbedding '' HX s hs = HY s hs)
    (I : Type u) [LinearOrder I] [Nonempty I] (S : I → LiftStage D PX PY h HX HY A κ)
    (hmono : ∀ i j, i ≤ j → (S i).Le (S j))
    (ρ : Cardinal.{u}) (hργ : γ ≤ ρ) (hρκ : ρ < κ)
    (hgrow : ∀ s (hs : s ∈ L), A.kappa s = κ →
      #↥(⋃ i, (S i).imgX s hs) = ρ ∧ #↥(⋃ i, (S i).imgY s hs) = ρ)
    (hvert : ∀ t, #↥(⋃ i, Set.range ((S i).intoX.onVertex t)) < κ ∧
      #↥(⋃ i, Set.range ((S i).intoY.onVertex t)) < κ) :
    ∃ T : LiftStage D PX PY h HX HY A κ, (∀ i, (S i).Le T) ∧
      (∀ t, Set.range (T.intoX.onVertex t) = ⋃ i, Set.range ((S i).intoX.onVertex t)) ∧
      (∀ t, Set.range (T.intoY.onVertex t) = ⋃ i, Set.range ((S i).intoY.onVertex t)) ∧
      T.rho = ρ ∧
      ∀ s (hs : s ∈ L), T.imgX s hs = (⋃ i, (S i).imgX s hs) ∧
        T.imgY s hs = ⋃ i, (S i).imgY s hs := by
  obtain ⟨C, hrX, hrY, hρ, himg⟩ := infra_14_3_st_lim_cube K D hD hls0 hγΔ hL A X Y PX PY hmax h HX HY
    hcard hbasX hbasY I S hmono ρ hργ hρκ hgrow hvert
  obtain ⟨T, rfl, hle⟩ := infra_14_3_st_lim_top I S hmono C hrX hrY
  exact ⟨T, hle, hrX, hrY, hρ, himg⟩

end
end AEC
end

/-! ### From infra_14_3_st_succ -/
section
/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:222-224
- step: Suppose U_i± and f_i are given.
- excerpt: Suppose $ U_{i^{±}} $ and $ f_{i} $ are given. Choose a cardinal χ < κ which bounds γ, all retained piece sizes, all old vertex sizes, and the next requested enumeration segments. ... Apply the extension part of Lemma 14.2. ... Add a new last axis k. ... The cardinal induction hypothesis applies to this shape as well, since it is simultaneous in the number of axes and its maximum decreased. It yields an isomorphism of the new tops extending $ f_{i} $ and all the enlarged proper-face maps. This is the required $ f_{i+1}. $

Successor stage (aec.tex 5264–5270). Assembly (to be written) from `infra_14_3_st_succ_cubes`, `infra_14_3_st_restrict`, `infra_14_3_st_full`, `infra_14_3_st_upclosed`, `infra_14_3_st_glue`, `infra_14_3_st_ext_assign`, `infra_14_3_st_layer_bdry` and the induction hypothesis on L'.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_3_st_succ (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    {γ : Cardinal.{u}} (hγ : ℵ₀ ≤ γ) (hls0 : ls K ≤ D.lam0) (hγ0 : D.lam0 < γ)
    (hγΔ : D.diagramBound ≤ γ)
    (hγbasis : ∀ M : PointedModel K D, K.Mem M.M → γ ≤ Model.card M.M →
      ∀ Q : Set M.M.carrier,
        (∀ F : Set M.M.carrier, F.Finite → F ⊆ Q → pointIndep D M.M M.copy F) →
        {x | InPointSet D M.M M.copy x} = PointClosureOf (pointIndep D M.M M.copy) Q →
        #Q = Model.card M.M)
    {κ : Cardinal.{u}} (hκ : γ < κ)
    (ih : ∀ {n : ℕ} {L : Set (Finset (Fin n))} (_hL : Admissible n L)
      (A : CardinalAssignment n L γ)
      (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
      (_hassign : ∀ s (hs : s ∈ L),
        X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s)
      (_hbelow : ∀ s, s ∈ L → A.kappa s < κ)
      (h : PrescribedBoundaryIso K X Y), h.IsPointed PX PY →
        BoundaryExtendsToTop PX PY h)
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L)
    (A : CardinalAssignment n L γ)
    (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
    (hassign : ∀ s (hs : s ∈ L),
      X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s)
    (hmax : ∀ s, s ∈ L → A.kappa s ≤ κ) (hreach : ∃ s, s ∈ L ∧ A.kappa s = κ)
    (h : PrescribedBoundaryIso K X Y) (hpt : h.IsPointed PX PY) (htop : Finset.univ ∈ L)
    (HX : ∀ s, s ∈ L → Set (X.vertex s).carrier)
    (HY : ∀ s, s ∈ L → Set (Y.vertex s).carrier)
    (hcard : ∀ s (hs : s ∈ L), #(HX s hs) = A.kappa s ∧ #(HY s hs) = A.kappa s)
    (hspanX : ∀ t, X.inP t = PointClosureOf (X.indep t)
      {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HX s hs ∧ X.le hst z = y})
    (hspanY : ∀ t, Y.inP t = PointClosureOf (Y.indep t)
      {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HY s hs ∧ Y.le hst z = y})
    (hbasX : PX.IsBasisPartition HX) (hbasY : PY.IsBasisPartition HY)
    (hface : ∀ s (hs : s ∈ L) (ht : s ≠ Finset.univ),
      (h.onFace s ht).toEmbedding '' HX s hs = HY s hs)
    (χ : Cardinal.{u}) (hχ : γ ≤ χ) (hχκ : χ < κ)
    (hsmall : ∀ s, s ∈ L → A.kappa s < κ → A.kappa s ≤ χ)
    (reqX : ∀ t : Finset (Fin n), Set (X.vertex t).carrier)
    (reqY : ∀ t : Finset (Fin n), Set (Y.vertex t).carrier)
    (hreqX : #(Σ t, {x // x ∈ reqX t}) ≤ χ)
    (hreqY : #(Σ t, {x // x ∈ reqY t}) ≤ χ)
    (S : LiftStage D PX PY h HX HY A κ)
    (holdX : ∀ t, Model.card (S.UX.vertex t) ≤ χ) (holdY : ∀ t, Model.card (S.UY.vertex t) ≤ χ)
    (hρS : ∀ s, s ∈ L → A.kappa s < κ → A.kappa s ≤ S.rho) :
    ∃ T : LiftStage D PX PY h HX HY A κ, S.Le T ∧ T.rho = χ ∧
      (∀ t, Model.card (T.UX.vertex t) ≤ χ ∧ Model.card (T.UY.vertex t) ≤ χ) ∧
      (∀ t x, x ∈ reqX t → x ∈ Set.range (T.intoX.onVertex t)) ∧
      (∀ t y, y ∈ reqY t → y ∈ Set.range (T.intoY.onVertex t)) ∧
      ∀ s (hs : s ∈ L), A.kappa s = κ →
        #↥(T.imgX s hs \ S.imgX s hs) = χ ∧ #↥(T.imgY s hs \ S.imgY s hs) = χ := by
  obtain ⟨C, hCρ, hCcard, hCreqX, hCreqY, ⟨keepX, keepY, hkXp, hkYp, compX, compY⟩, hgrow⟩ :=
    infra_14_3_st_succ_cubes K D hD hγ hls0 hγ0 hγΔ hγbasis hκ hL A X Y PX PY hassign hmax hreach h
      hpt htop HX HY hcard hspanX hspanY hbasX hbasY hface χ hχ hχκ hsmall reqX reqY hreqX hreqY
      S.toLiftCube holdX holdY
  obtain ⟨φS, hφS_face, hφS_top, hφS_comm, hφS_pt⟩ := infra_14_3_st_full hpt S
  obtain ⟨h'C, hpt'C, happC⟩ := infra_14_3_st_restrict hpt C
  -- the growing labels Q = {s ∈ L : κ_s = κ}
  let Q : Set (Finset (Fin n)) := {s | s ∈ L ∧ A.kappa s = κ}
  have hQ : Q ⊆ L := fun s hs => hs.1
  have hQu : UpwardClosed L Q := infra_14_3_st_upclosed A hmax
  have hlt : ∀ s (hs : s ∈ L), s ∉ Q → A.kappa s < κ := fun s hs hnq =>
    lt_of_le_of_ne (hmax s hs) (fun e => hnq ⟨hs, e⟩)
  -- old piece sizes
  have hσX : ∀ s (hs : s ∈ L),
      #(S.UX.piece s hs) = if A.kappa s < κ then A.kappa s else S.rho := by
    intro s hs
    split_ifs with hk
    · have e : #(S.UX.piece s hs) = #(HX s hs) := by
        rw [← S.retainPieceX s hs hk]; exact (mk_image_eq (S.intoX.onVertex s).injective).symm
      exact e.trans (hcard s hs).1
    · exact S.growX s hs (le_antisymm (hmax s hs) (not_lt.mp hk))
  have hσY : ∀ s (hs : s ∈ L),
      #(S.UY.piece s hs) = if A.kappa s < κ then A.kappa s else S.rho := by
    intro s hs
    split_ifs with hk
    · have e : #(S.UY.piece s hs) = #(HY s hs) := by
        rw [← S.retainPieceY s hs hk]; exact (mk_image_eq (S.intoY.onVertex s).injective).symm
      exact e.trans (hcard s hs).2
    · exact S.growY s hs (le_antisymm (hmax s hs) (not_lt.mp hk))
  let σ : Finset (Fin n) → Cardinal.{u} := fun s =>
    haveI := Classical.propDecidable (s ∈ L)
    if s ∈ L then (if A.kappa s < κ then A.kappa s else S.rho) else γ
  have hσ : ∀ s, s ∈ L → σ s = if A.kappa s < κ then A.kappa s else S.rho := fun s hs => by
    simp [σ, hs]
  have hσγ : ∀ s, s ∈ L → γ ≤ σ s := by
    intro s hs
    rw [hσ s hs]
    split_ifs
    · exact A.lower s hs
    · exact S.rho_ge
  have hσmono : ∀ s t, s ∈ L → t ∈ L → s ⊆ t → σ s ≤ σ t := by
    intro s t hs ht hst
    rw [hσ s hs, hσ t ht]
    split_ifs with h1 h2 h2
    · exact A.mono s t hs ht hst
    · exact hρS s hs h1
    · exact absurd (lt_of_le_of_lt (le_antisymm (hmax s hs) (not_lt.mp h1) ▸ A.mono s t hs ht hst) h2)
        (lt_irrefl _)
    · exact le_rfl
  have hσχ : ∀ s, s ∈ L → σ s ≤ χ := by
    intro s hs
    rw [hσ s hs]
    split_ifs with hk
    · exact hsmall s hs hk
    · rw [← S.growX s hs (le_antisymm (hmax s hs) (not_lt.mp hk))]
      exact (mk_set_le _).trans (holdX s)
  obtain ⟨A', hA'old, hA'new, hA'lt⟩ := infra_14_3_st_ext_assign hQ σ hσγ hσmono hσχ hχ hχκ
  -- the complementary pieces of the growth arrows
  let CX' : ∀ s, s ∈ L → Set (C.UX.vertex s).carrier := fun s hs =>
    C.UX.piece s hs \ keepX.onVertex s '' S.UX.piece s hs
  let CY' : ∀ s, s ∈ L → Set (C.UY.vertex s).carrier := fun s hs =>
    C.UY.piece s hs \ keepY.onVertex s '' S.UY.piece s hs
  have hCX : IsPieceExtension keepX CX' := fun s hs =>
    ⟨Set.disjoint_sdiff_right, Set.union_sdiff_cancel (keepX.extends_piece s hs)⟩
  have hCY : IsPieceExtension keepY CY' := fun s hs =>
    ⟨Set.disjoint_sdiff_right, Set.union_sdiff_cancel (keepY.extends_piece s hs)⟩
  have hCXn : ∀ s (hs : s ∈ L), s ∉ Q → CX' s hs = ∅ := by
    intro s hs hnq
    have hk := hlt s hs hnq
    refine Set.sdiff_eq_empty.mpr fun y hy => ?_
    have h1 : C.intoX.onVertex s y ∈ HX s hs := by
      rw [← C.retainPieceX s hs hk]; exact ⟨y, hy, rfl⟩
    rw [← S.retainPieceX s hs hk] at h1
    obtain ⟨w, hw, hwy⟩ := h1
    refine ⟨w, hw, (C.intoX.onVertex s).injective ?_⟩
    rw [← hwy]; exact DFunLike.congr_fun (compX s) w
  have hCYn : ∀ s (hs : s ∈ L), s ∉ Q → CY' s hs = ∅ := by
    intro s hs hnq
    have hk := hlt s hs hnq
    refine Set.sdiff_eq_empty.mpr fun y hy => ?_
    have h1 : C.intoY.onVertex s y ∈ HY s hs := by
      rw [← C.retainPieceY s hs hk]; exact ⟨y, hy, rfl⟩
    rw [← S.retainPieceY s hs hk] at h1
    obtain ⟨w, hw, hwy⟩ := h1
    refine ⟨w, hw, (C.intoY.onVertex s).injective ?_⟩
    rw [← hwy]; exact DFunLike.congr_fun (compY s) w
  have hCXc : ∀ s (hs : s ∈ L), A.kappa s = κ → #(CX' s hs) = χ := by
    intro s hs hk
    show #↥(C.UX.piece s hs \ keepX.onVertex s '' S.UX.piece s hs) = χ
    rw [← mk_image_eq (C.intoX.onVertex s).injective, Set.image_sdiff (C.intoX.onVertex s).injective,
      Set.image_image]
    have e : (fun w => C.intoX.onVertex s (keepX.onVertex s w)) = S.intoX.onVertex s :=
      funext fun w => DFunLike.congr_fun (compX s) w
    rw [e]
    exact (hgrow s hs hk).1
  have hCYc : ∀ s (hs : s ∈ L), A.kappa s = κ → #(CY' s hs) = χ := by
    intro s hs hk
    show #↥(C.UY.piece s hs \ keepY.onVertex s '' S.UY.piece s hs) = χ
    rw [← mk_image_eq (C.intoY.onVertex s).injective, Set.image_sdiff (C.intoY.onVertex s).injective,
      Set.image_image]
    have e : (fun w => C.intoY.onVertex s (keepY.onVertex s w)) = S.intoY.onVertex s :=
      funext fun w => DFunLike.congr_fun (compY s) w
    rw [e]
    exact (hgrow s hs hk).2
  -- the two layers as systems of the enlarged shape L'
  obtain ⟨Z, PZ, a, b, ha, hb, hab, hpa, hpb, hrA, hrB⟩ :=
    infra_14_3_st_glue K D hD hls0 hL Q hQ hQu S.UX C.UX S.PUX C.PUX keepX hkXp CX' hCX hCXn
  obtain ⟨Z', PZ', a', b', ha', hb', hab', hpa', hpb', hrA', hrB'⟩ :=
    infra_14_3_st_glue K D hD hls0 hL Q hQ hQu S.UY C.UY S.PUY C.PUY keepY hkYp CY' hCY hCYn
  have hassign' : ∀ t (ht : t ∈ extendFamily n L Q),
      Z.pieceRank t ht = A'.kappa t ∧ Z'.pieceRank t ht = A'.kappa t := by
    intro t ht
    rcases mem_extendFamily.mp ht with ⟨s, hs, rfl⟩ | ⟨s, hq, rfl⟩
    · rw [hrA s hs, hrA' s hs, hA'old s hs, hσX s hs, hσY s hs, hσ s hs]
      exact ⟨rfl, rfl⟩
    · rw [hrB s hq.1 hq, hrB' s hq.1 hq, hA'new s hq, hCXc s hq.1 hq.2, hCYc s hq.1 hq.2]
      exact ⟨rfl, rfl⟩
  -- the boundary prescription: f_i on the old cube, h_t on the enlarged proper faces
  let φ : ∀ s : Finset (Fin n), (Z.vertex (castUp n s)).carrier ≃[K.τ] (Z'.vertex (castUp n s)).carrier :=
    fun s => (a' s).comp ((φS s).comp (a s).symm)
  let ψ : ∀ s : Finset (Fin n), s ≠ Finset.univ →
      (Z.vertex (withLast n s)).carrier ≃[K.τ] (Z'.vertex (withLast n s)).carrier :=
    fun s hs => (b' s).comp ((h'C.onFace s hs).comp (b s).symm)
  have hkey : ∀ s (hs : s ≠ Finset.univ) w,
      h'C.onFace s hs (keepX.onVertex s w) = keepY.onVertex s (φS s w) := by
    intro s hs w
    apply (C.intoY.onVertex s).injective
    rw [happC s hs, show C.intoX.onVertex s (keepX.onVertex s w) = S.intoX.onVertex s w from
        DFunLike.congr_fun (compX s) w,
      show C.intoY.onVertex s (keepY.onVertex s (φS s w)) = S.intoY.onVertex s (φS s w) from
        DFunLike.congr_fun (compY s) _, hφS_face s hs w]
  have hφ : ∀ {s t : Finset (Fin n)} (hst : s ⊆ t) x,
      φ t (Z.le (castUp_mono hst) x) = Z'.le (castUp_mono hst) (φ s x) := by
    intro s t hst x
    rw [← (a s).apply_symm_apply x]
    generalize (a s).symm x = w
    rw [← ha hst w]
    simp only [φ, Language.Equiv.comp_apply, Language.Equiv.symm_apply_apply]
    rw [hφS_comm s t hst w, ha' hst]
  have hψ : ∀ {s t : Finset (Fin n)} (hs : s ≠ Finset.univ) (ht : t ≠ Finset.univ) (hst : s ⊆ t) x,
      ψ t ht (Z.le (withLast_mono hst) x) = Z'.le (withLast_mono hst) (ψ s hs x) := by
    intro s t hs ht hst x
    rw [← (b s).apply_symm_apply x]
    generalize (b s).symm x = w
    rw [← hb hst w]
    simp only [ψ, Language.Equiv.comp_apply, Language.Equiv.symm_apply_apply]
    rw [show h'C.onFace t ht (C.UX.le hst w) = C.UY.le hst (h'C.onFace s hs w) from
      DFunLike.congr_fun (h'C.comm s t hs ht hst) w, hb' hst]
  have hφψ : ∀ (s : Finset (Fin n)) (hs : s ≠ Finset.univ) x,
      ψ s hs (Z.le (castUp_subset_withLast s) x) = Z'.le (castUp_subset_withLast s) (φ s x) := by
    intro s hs x
    rw [← (a s).apply_symm_apply x]
    generalize (a s).symm x = w
    rw [← hab s w]
    simp only [φ, ψ, Language.Equiv.comp_apply, Language.Equiv.symm_apply_apply]
    rw [← hab' s, hkey s hs w]
  have hφp : ∀ s c, φ s (PZ.copy (castUp n s) c) = PZ'.copy (castUp n s) c := by
    intro s c
    rw [← hpa s c]
    simp only [φ, Language.Equiv.comp_apply, Language.Equiv.symm_apply_apply]
    rw [hφS_pt, hpa']
  have hψp : ∀ s (hs : s ≠ Finset.univ) c,
      ψ s hs (PZ.copy (withLast n s) c) = PZ'.copy (withLast n s) c := by
    intro s hs c
    rw [← hpb s c]
    simp only [ψ, Language.Equiv.comp_apply, Language.Equiv.symm_apply_apply]
    rw [hpt'C s hs c, hpb']
  obtain ⟨H, HPt, Hφ, Hψ⟩ := infra_14_3_st_layer_bdry PZ PZ' φ ψ hφ hψ hφψ hφp hψp
  -- the induction hypothesis on L' gives f_{i+1}
  obtain ⟨e, -, ept, eface⟩ :=
    ih (Admissible.step hL hQ hQu) A' Z Z' PZ PZ' hassign' hA'lt H HPt
  have weu : withLast n (Finset.univ : Finset (Fin n)) = Finset.univ := withLast_univ_eq n
  let top : (C.UX.vertex Finset.univ).carrier ≃[K.τ] (C.UY.vertex Finset.univ).carrier :=
    (b' Finset.univ).symm.comp ((Z'.leEquiv weu).symm.comp (e.comp ((Z.leEquiv weu).comp
      (b Finset.univ))))
  have htop_eq : ∀ z k, e (Z.le weu.le (b Finset.univ z)) = Z'.le weu.le (b' Finset.univ k) →
      top z = k := by
    intro z k hk
    simp only [top, Language.Equiv.comp_apply]
    rw [Z.leEquiv_apply, hk, ← Z'.leEquiv_apply weu, Language.Equiv.symm_apply_apply,
      Language.Equiv.symm_apply_apply]
  have ccZ : ∀ {s t : Finset (Fin (n + 1))} (hst : s ⊆ t) c, Z.le hst (PZ.copy s c) = PZ.copy t c :=
    fun hst c => DFunLike.congr_fun (PZ.copy_comm hst) c
  have ccZ' : ∀ {s t : Finset (Fin (n + 1))} (hst : s ⊆ t) c,
      Z'.le hst (PZ'.copy s c) = PZ'.copy t c :=
    fun hst c => DFunLike.congr_fun (PZ'.copy_comm hst) c
  have top_pt : ∀ c, top (C.PUX.copy Finset.univ c) = C.PUY.copy Finset.univ c := fun c =>
    htop_eq _ _ (by rw [hpb, hpb', ccZ, ccZ', ept])
  have top_face : ∀ (s : Finset (Fin n)) (hs : s ≠ Finset.univ) (x : (C.UX.vertex s).carrier),
      top (C.UX.le (Finset.subset_univ s) x) = C.UY.le (Finset.subset_univ s) (h'C.onFace s hs x) := by
    intro s hs x
    refine htop_eq _ _ ?_
    rw [hb, infra_11_5_le_le Z _ _ (Finset.subset_univ _),
      eface (withLast n s) (withLast_ne_univ hs), Hψ s hs, hb',
      infra_11_5_le_le Z' _ _ (Finset.subset_univ _)]
    simp only [ψ, Language.Equiv.comp_apply, Language.Equiv.symm_apply_apply]
  let T : LiftStage D PX PY h HX HY A κ :=
    { toLiftCube := C, top := top, top_pt := top_pt,
      top_face := fun s hs x => by
        rw [top_face s hs x]
        have := DFunLike.congr_fun (C.intoY.comm (Finset.subset_univ s)) (h'C.onFace s hs x)
        simp only [Language.Embedding.comp_apply] at this
        rw [this, happC s hs x]
        rfl }
  have hkeeptop : ∀ x, top (keepX.onVertex Finset.univ x) = keepY.onVertex Finset.univ (S.top x) := by
    intro x
    refine htop_eq _ _ ?_
    rw [hab, infra_11_5_le_le Z _ _ (Finset.subset_univ _),
      eface (castUp n Finset.univ) (castUp_ne_univ _), Hφ, hab',
      infra_11_5_le_le Z' _ _ (Finset.subset_univ _)]
    simp only [φ, Language.Equiv.comp_apply, Language.Equiv.symm_apply_apply]
    rw [hφS_top]
  refine ⟨T, ⟨?_, ?_, ?_⟩, hCρ, hCcard, hCreqX, hCreqY, hgrow⟩
  · rintro t _ ⟨w, rfl⟩
    exact ⟨keepX.onVertex t w, DFunLike.congr_fun (compX t) w⟩
  · rintro t _ ⟨w, rfl⟩
    exact ⟨keepY.onVertex t w, DFunLike.congr_fun (compY t) w⟩
  · intro x
    refine ⟨keepX.onVertex Finset.univ x, DFunLike.congr_fun (compX _) x, ?_⟩
    show C.intoY.onVertex Finset.univ (top (keepX.onVertex Finset.univ x)) = _
    rw [hkeeptop]
    exact DFunLike.congr_fun (compY _) _

end
end AEC
end

/-! ### From infra_14_3_st_ch_init -/
section
/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:222-224
- step: For the initial stage, choose χ < κ bounding γ, the retained pieces, and the sizes of the requested initial enumeration segments.
- excerpt: For the initial stage, choose χ < κ bounding γ, the retained pieces, and the sizes of the requested initial enumeration segments. Apply Lemma 14.2 on both sides. ... The induction hypothesis at that maximum supplies $ f_{0}. $

The initial stage of the chain (aec.tex 5262): χ from `infra_14_3_st_ch_bound`, the stage from `infra_14_3_st_initial`; it covers the requests, and its growth over the (empty) earlier chain is χ at every growing label on both sides. REPAIR OF STUB DECOMPOSITION: piece of `infra_14_3_st_chain`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_3_st_ch_init (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    {γ : Cardinal.{u}} (hγ : ℵ₀ ≤ γ) (hls0 : ls K ≤ D.lam0) (hγ0 : D.lam0 < γ)
    (hγΔ : D.diagramBound ≤ γ)
    (hγbasis : ∀ M : PointedModel K D, K.Mem M.M → γ ≤ Model.card M.M →
      ∀ Q : Set M.M.carrier,
        (∀ F : Set M.M.carrier, F.Finite → F ⊆ Q → pointIndep D M.M M.copy F) →
        {x | InPointSet D M.M M.copy x} = PointClosureOf (pointIndep D M.M M.copy) Q →
        #Q = Model.card M.M)
    {κ : Cardinal.{u}} (hκ : γ < κ)
    (ih : ∀ {n : ℕ} {L : Set (Finset (Fin n))} (_hL : Admissible n L)
      (A : CardinalAssignment n L γ)
      (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
      (_hassign : ∀ s (hs : s ∈ L),
        X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s)
      (_hbelow : ∀ s, s ∈ L → A.kappa s < κ)
      (h : PrescribedBoundaryIso K X Y), h.IsPointed PX PY →
        BoundaryExtendsToTop PX PY h)
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L)
    (A : CardinalAssignment n L γ)
    (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
    (hassign : ∀ s (hs : s ∈ L),
      X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s)
    (hmax : ∀ s, s ∈ L → A.kappa s ≤ κ) (hreach : ∃ s, s ∈ L ∧ A.kappa s = κ)
    (h : PrescribedBoundaryIso K X Y) (hpt : h.IsPointed PX PY) (htop : Finset.univ ∈ L)
    (HX : ∀ s, s ∈ L → Set (X.vertex s).carrier)
    (HY : ∀ s, s ∈ L → Set (Y.vertex s).carrier)
    (hcard : ∀ s (hs : s ∈ L), #(HX s hs) = A.kappa s ∧ #(HY s hs) = A.kappa s)
    (hspanX : ∀ t, X.inP t = PointClosureOf (X.indep t)
      {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HX s hs ∧ X.le hst z = y})
    (hspanY : ∀ t, Y.inP t = PointClosureOf (Y.indep t)
      {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HY s hs ∧ Y.le hst z = y})
    (hbasX : PX.IsBasisPartition HX) (hbasY : PY.IsBasisPartition HY)
    (hface : ∀ s (hs : s ∈ L) (ht : s ≠ Finset.univ),
      (h.onFace s ht).toEmbedding '' HX s hs = HY s hs)
    (reqX : ∀ t : Finset (Fin n), Set (X.vertex t).carrier)
    (reqY : ∀ t : Finset (Fin n), Set (Y.vertex t).carrier)
    (hreqX : #(Σ t, {x // x ∈ reqX t}) < κ) (hreqY : #(Σ t, {x // x ∈ reqY t}) < κ)
    (ι : Type u) [IsEmpty ι] (c : ι → LiftStage D PX PY h HX HY A κ) :
    ∃ b : LiftStage D PX PY h HX HY A κ, b.ChainStep c reqX reqY := by
  classical
  have hκ0 : ℵ₀ ≤ κ := hγ.trans hκ.le
  let a : ULift.{u} (Bool ⊕ Finset (Fin n)) → Cardinal.{u} := fun p =>
    match p.down with
    | Sum.inl true => #(Σ t, {x // x ∈ reqX t})
    | Sum.inl false => #(Σ t, {x // x ∈ reqY t})
    | Sum.inr s => if s ∈ L ∧ A.kappa s < κ then A.kappa s else 0
  have ha : ∀ p, a p < κ := by
    rintro ⟨(_ | _) | s⟩
    · exact hreqY
    · exact hreqX
    · show (if s ∈ L ∧ A.kappa s < κ then A.kappa s else 0) < κ
      split_ifs with hs
      · exact hs.2
      · exact lt_of_lt_of_le aleph0_pos hκ0
  obtain ⟨χ, hχ, hχκ, hχa⟩ := infra_14_3_st_ch_bound hκ0 hκ a ha
  have hsm : ∀ s, s ∈ L → A.kappa s < κ → A.kappa s ≤ χ := by
    intro s hs hk
    have := hχa ⟨Sum.inr s⟩
    simp only [a, hs, hk, and_self, ↓reduceIte] at this
    exact this
  obtain ⟨S, hρ, -, hrX, hrY⟩ := infra_14_3_st_initial K D hD hγ hls0 hγ0 hγΔ hγbasis hκ ih hL A
    X Y PX PY hassign hmax hreach h hpt htop HX HY hcard hspanX hspanY hbasX hbasY hface χ hχ hχκ
    hsm reqX reqY (hχa ⟨Sum.inl true⟩) (hχa ⟨Sum.inl false⟩)
  refine ⟨S, fun x => isEmptyElim x, hrX, hrY, fun s hs hk => hρ ▸ hsm s hs hk, ?_⟩
  have hX : ∀ s (hs : s ∈ L), A.kappa s = κ → #↥(S.imgX s hs) = S.rho := fun s hs hk =>
    (Cardinal.mk_image_eq (S.intoX.onVertex s).injective).trans (S.growX s hs hk)
  have hY : ∀ s (hs : s ∈ L), A.kappa s = κ → #↥(S.imgY s hs) = S.rho := fun s hs hk =>
    (Cardinal.mk_image_eq (S.intoY.onVertex s).injective).trans (S.growY s hs hk)
  intro s hs s' hs' hk hk'
  simp only [Set.iUnion_of_empty, Set.sdiff_empty]
  exact ⟨(hX s hs hk).trans (hX s' hs' hk').symm, (hY s hs hk).trans (hX s hs hk).symm⟩

end
end AEC
end

/-! ### From infra_14_3_st_ch_limit -/
section
/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:279-289
- step: At a nonzero limit i < δ, take componentwise unions and put f_i = ⋃_{j<i} f_j.
- excerpt: At a nonzero limit $ i < \delta $, take componentwise unions and put $ f_{i} = \bigcup_{j<i} f_{j} $. ... At a limit their sizes are the same cardinal sum of the initial piece and the previously added disjoint pieces.

A limit stage of the chain (aec.tex 5272–5282): fewer than cf(κ) earlier stages, so the union vertices are below κ (`infra_14_3_st_card_cof`); the earlier growth is uniform, so the union growing pieces have one size ρ on both sides (`infra_14_3_st_card_incr`); the stage is the union (`infra_14_3_st_limit`), with no growth over the earlier stages and no requests. REPAIR OF STUB DECOMPOSITION: piece of `infra_14_3_st_chain`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_3_st_ch_limit (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    {γ : Cardinal.{u}} (hγ : ℵ₀ ≤ γ) (hls0 : ls K ≤ D.lam0) (hγ0 : D.lam0 < γ)
    (hγΔ : D.diagramBound ≤ γ)
    (hγbasis : ∀ M : PointedModel K D, K.Mem M.M → γ ≤ Model.card M.M →
      ∀ Q : Set M.M.carrier,
        (∀ F : Set M.M.carrier, F.Finite → F ⊆ Q → pointIndep D M.M M.copy F) →
        {x | InPointSet D M.M M.copy x} = PointClosureOf (pointIndep D M.M M.copy) Q →
        #Q = Model.card M.M)
    {κ : Cardinal.{u}} (hκ : γ < κ)
    (ih : ∀ {n : ℕ} {L : Set (Finset (Fin n))} (_hL : Admissible n L)
      (A : CardinalAssignment n L γ)
      (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
      (_hassign : ∀ s (hs : s ∈ L),
        X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s)
      (_hbelow : ∀ s, s ∈ L → A.kappa s < κ)
      (h : PrescribedBoundaryIso K X Y), h.IsPointed PX PY →
        BoundaryExtendsToTop PX PY h)
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L)
    (A : CardinalAssignment n L γ)
    (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
    (hassign : ∀ s (hs : s ∈ L),
      X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s)
    (hmax : ∀ s, s ∈ L → A.kappa s ≤ κ) (hreach : ∃ s, s ∈ L ∧ A.kappa s = κ)
    (h : PrescribedBoundaryIso K X Y) (hpt : h.IsPointed PX PY) (htop : Finset.univ ∈ L)
    (HX : ∀ s, s ∈ L → Set (X.vertex s).carrier)
    (HY : ∀ s, s ∈ L → Set (Y.vertex s).carrier)
    (hcard : ∀ s (hs : s ∈ L), #(HX s hs) = A.kappa s ∧ #(HY s hs) = A.kappa s)
    (hspanX : ∀ t, X.inP t = PointClosureOf (X.indep t)
      {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HX s hs ∧ X.le hst z = y})
    (hspanY : ∀ t, Y.inP t = PointClosureOf (Y.indep t)
      {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HY s hs ∧ Y.le hst z = y})
    (hbasX : PX.IsBasisPartition HX) (hbasY : PY.IsBasisPartition HY)
    (hface : ∀ s (hs : s ∈ L) (ht : s ≠ Finset.univ),
      (h.onFace s ht).toEmbedding '' HX s hs = HY s hs)
    (ι : Type u) [LinearOrder ι] [WellFoundedLT ι] [Nonempty ι] (hι : #ι < κ.ord.cof)
    (c : ι → LiftStage D PX PY h HX HY A κ) (hmono : ∀ x y, x ≤ y → (c x).Le (c y))
    (hρ : ∀ x s, s ∈ L → A.kappa s < κ → A.kappa s ≤ (c x).rho)
    (hunif : ∀ x, LiftStage.UniformOver (fun y : {y // y < x} => c y.1) (c x)) :
    ∃ b : LiftStage D PX PY h HX HY A κ, b.ChainStep c (fun _ => ∅) (fun _ => ∅) := by
  classical
  have hκ0 : ℵ₀ ≤ κ := hγ.trans hκ.le
  obtain ⟨s0, hs0, hk0⟩ := hreach
  obtain ⟨i0⟩ := (inferInstance : Nonempty ι)
  have hU : ∀ {α : Type u} (f : ι → Set α) (i : ι),
      ⋃ y : {y // y < i}, f y.1 = ⋃ (j) (_ : j < i), f j := by
    intro α f i
    ext z
    simp only [Set.mem_iUnion, Subtype.exists, exists_prop]
  have hincX : ∀ s (hs : s ∈ L), A.kappa s = κ → ∀ i,
      #↥((c i).imgX s hs \ ⋃ (j) (_ : j < i), (c j).imgX s hs) =
        #↥((c i).imgX s0 hs0 \ ⋃ (j) (_ : j < i), (c j).imgX s0 hs0) := by
    intro s hs hk i
    have := (hunif i s hs s0 hs0 hk hk0).1
    rw [hU (fun j => (c j).imgX s hs) i, hU (fun j => (c j).imgX s0 hs0) i] at this
    exact this
  have hincY : ∀ s (hs : s ∈ L), A.kappa s = κ → ∀ i,
      #↥((c i).imgY s hs \ ⋃ (j) (_ : j < i), (c j).imgY s hs) =
        #↥((c i).imgX s0 hs0 \ ⋃ (j) (_ : j < i), (c j).imgX s0 hs0) := by
    intro s hs hk i
    have := (hunif i s hs s0 hs0 hk hk0).2
    rw [hU (fun j => (c j).imgY s hs) i, hU (fun j => (c j).imgX s hs) i] at this
    exact this.trans (hincX s hs hk i)
  let ρ := #↥(⋃ i, (c i).imgX s0 hs0)
  have himg : ∀ i, #↥((c i).imgX s0 hs0) = (c i).rho := fun i =>
    (Cardinal.mk_image_eq ((c i).intoX.onVertex s0).injective).trans ((c i).growX s0 hs0 hk0)
  have hρi : ∀ i, (c i).rho ≤ ρ := fun i =>
    (himg i).symm.le.trans (mk_le_mk_of_subset (Set.subset_iUnion (fun j => (c j).imgX s0 hs0) i))
  have hργ : γ ≤ ρ := (c i0).rho_ge.trans (hρi i0)
  have hρκ : ρ < κ := (mk_iUnion_le_sum_mk.trans_lt
    (infra_14_3_st_card_cof hκ0 hι _ fun i => (himg i).trans_lt (c i).rho_lt))
  have hgrow : ∀ s (hs : s ∈ L), A.kappa s = κ →
      #↥(⋃ i, (c i).imgX s hs) = ρ ∧ #↥(⋃ i, (c i).imgY s hs) = ρ := fun s hs hk =>
    ⟨infra_14_3_st_card_incr _ _ (hincX s hs hk), infra_14_3_st_card_incr _ _ (hincY s hs hk)⟩
  have hvert : ∀ t, #↥(⋃ i, Set.range ((c i).intoX.onVertex t)) < κ ∧
      #↥(⋃ i, Set.range ((c i).intoY.onVertex t)) < κ := fun t =>
    ⟨mk_iUnion_le_sum_mk.trans_lt (infra_14_3_st_card_cof hκ0 hι _ fun i =>
        (Cardinal.mk_range_eq _ ((c i).intoX.onVertex t).injective).trans_lt ((c i).smallX t)),
      mk_iUnion_le_sum_mk.trans_lt (infra_14_3_st_card_cof hκ0 hι _ fun i =>
        (Cardinal.mk_range_eq _ ((c i).intoY.onVertex t).injective).trans_lt ((c i).smallY t))⟩
  obtain ⟨T, hle, -, -, hTρ, hTimg⟩ := infra_14_3_st_limit K D hD hγ hls0 hγ0 hγΔ hγbasis hκ
    hL A X Y PX PY hassign hmax ⟨s0, hs0, hk0⟩ h hpt htop HX HY hcard hspanX hspanY hbasX hbasY
    hface ι c hmono ρ hργ hρκ hgrow hvert
  refine ⟨T, hle, fun _ _ hx => absurd hx (Set.notMem_empty _),
    fun _ _ hy => absurd hy (Set.notMem_empty _),
    fun s hs hk => (hρ i0 s hs hk).trans ((hρi i0).trans hTρ.symm.le), ?_⟩
  intro s hs s' hs' hk hk'
  rw [(hTimg s hs).1, (hTimg s' hs').1, (hTimg s hs).2]
  simp only [sdiff_self, Set.bot_eq_empty]
  exact ⟨by simp, by simp⟩

end
end AEC
end

/-! ### From infra_14_3_st_ch_succ -/
section
/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:246-248
- step: Suppose U_i± and f_i are given. Choose a cardinal χ < κ which bounds γ, all retained piece sizes, all old vertex sizes, and the next requested enumeration segments.
- excerpt: Suppose $ U_{i^{±}} $ and $ f_{i} $ are given. Choose a cardinal χ < κ which bounds γ, all retained piece sizes, all old vertex sizes, and the next requested enumeration segments. ... This is the required $ f_{i+1}. $

A successor stage of the chain (aec.tex 5264–5270): with the last earlier stage m, χ from `infra_14_3_st_ch_bound` and the stage from `infra_14_3_st_succ`; the union of the earlier stages is stage m, so the growth over it is exactly χ at every growing label on both sides. REPAIR OF STUB DECOMPOSITION: piece of `infra_14_3_st_chain`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_3_st_ch_succ (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    {γ : Cardinal.{u}} (hγ : ℵ₀ ≤ γ) (hls0 : ls K ≤ D.lam0) (hγ0 : D.lam0 < γ)
    (hγΔ : D.diagramBound ≤ γ)
    (hγbasis : ∀ M : PointedModel K D, K.Mem M.M → γ ≤ Model.card M.M →
      ∀ Q : Set M.M.carrier,
        (∀ F : Set M.M.carrier, F.Finite → F ⊆ Q → pointIndep D M.M M.copy F) →
        {x | InPointSet D M.M M.copy x} = PointClosureOf (pointIndep D M.M M.copy) Q →
        #Q = Model.card M.M)
    {κ : Cardinal.{u}} (hκ : γ < κ)
    (ih : ∀ {n : ℕ} {L : Set (Finset (Fin n))} (_hL : Admissible n L)
      (A : CardinalAssignment n L γ)
      (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
      (_hassign : ∀ s (hs : s ∈ L),
        X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s)
      (_hbelow : ∀ s, s ∈ L → A.kappa s < κ)
      (h : PrescribedBoundaryIso K X Y), h.IsPointed PX PY →
        BoundaryExtendsToTop PX PY h)
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L)
    (A : CardinalAssignment n L γ)
    (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
    (hassign : ∀ s (hs : s ∈ L),
      X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s)
    (hmax : ∀ s, s ∈ L → A.kappa s ≤ κ) (hreach : ∃ s, s ∈ L ∧ A.kappa s = κ)
    (h : PrescribedBoundaryIso K X Y) (hpt : h.IsPointed PX PY) (htop : Finset.univ ∈ L)
    (HX : ∀ s, s ∈ L → Set (X.vertex s).carrier)
    (HY : ∀ s, s ∈ L → Set (Y.vertex s).carrier)
    (hcard : ∀ s (hs : s ∈ L), #(HX s hs) = A.kappa s ∧ #(HY s hs) = A.kappa s)
    (hspanX : ∀ t, X.inP t = PointClosureOf (X.indep t)
      {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HX s hs ∧ X.le hst z = y})
    (hspanY : ∀ t, Y.inP t = PointClosureOf (Y.indep t)
      {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HY s hs ∧ Y.le hst z = y})
    (hbasX : PX.IsBasisPartition HX) (hbasY : PY.IsBasisPartition HY)
    (hface : ∀ s (hs : s ∈ L) (ht : s ≠ Finset.univ),
      (h.onFace s ht).toEmbedding '' HX s hs = HY s hs)
    (reqX : ∀ t : Finset (Fin n), Set (X.vertex t).carrier)
    (reqY : ∀ t : Finset (Fin n), Set (Y.vertex t).carrier)
    (hreqX : #(Σ t, {x // x ∈ reqX t}) < κ) (hreqY : #(Σ t, {x // x ∈ reqY t}) < κ)
    (ι : Type u) (c : ι → LiftStage D PX PY h HX HY A κ) (m : ι) (hm : ∀ x, (c x).Le (c m))
    (hρm : ∀ s, s ∈ L → A.kappa s < κ → A.kappa s ≤ (c m).rho) :
    ∃ b : LiftStage D PX PY h HX HY A κ, b.ChainStep c reqX reqY := by
  classical
  have hκ0 : ℵ₀ ≤ κ := hγ.trans hκ.le
  let S := c m
  let a : ULift.{u} (Bool ⊕ Finset (Fin n) ⊕ Bool × Finset (Fin n)) → Cardinal.{u} := fun p =>
    match p.down with
    | Sum.inl true => #(Σ t, {x // x ∈ reqX t})
    | Sum.inl false => #(Σ t, {x // x ∈ reqY t})
    | Sum.inr (Sum.inl s) => if s ∈ L ∧ A.kappa s < κ then A.kappa s else 0
    | Sum.inr (Sum.inr (true, t)) => Model.card (S.UX.vertex t)
    | Sum.inr (Sum.inr (false, t)) => Model.card (S.UY.vertex t)
  have ha : ∀ p, a p < κ := by
    rintro ⟨(_ | _) | s | ⟨(_ | _), t⟩⟩
    · exact hreqY
    · exact hreqX
    · show (if s ∈ L ∧ A.kappa s < κ then A.kappa s else 0) < κ
      split_ifs with hs
      · exact hs.2
      · exact lt_of_lt_of_le aleph0_pos hκ0
    · exact S.smallY t
    · exact S.smallX t
  obtain ⟨χ, hχ, hχκ, hχa⟩ := infra_14_3_st_ch_bound hκ0 hκ a ha
  have hsm : ∀ s, s ∈ L → A.kappa s < κ → A.kappa s ≤ χ := by
    intro s hs hk
    have := hχa ⟨Sum.inr (Sum.inl s)⟩
    simp only [a, hs, hk, and_self, ↓reduceIte] at this
    exact this
  obtain ⟨T, hST, hρ, -, hrX, hrY, hgrow⟩ := infra_14_3_st_succ K D hD hγ hls0 hγ0 hγΔ hγbasis hκ
    ih hL A X Y PX PY hassign hmax hreach h hpt htop HX HY hcard hspanX hspanY hbasX hbasY hface χ
    hχ hχκ hsm reqX reqY (hχa ⟨Sum.inl true⟩) (hχa ⟨Sum.inl false⟩) S
    (fun t => hχa ⟨Sum.inr (Sum.inr (true, t))⟩) (fun t => hχa ⟨Sum.inr (Sum.inr (false, t))⟩)
    hρm
  refine ⟨T, fun x => (hm x).trans hST, hrX, hrY, fun s hs hk => hρ ▸ hsm s hs hk, ?_⟩
  have uX : ∀ s (hs : s ∈ L), ⋃ x, (c x).imgX s hs = S.imgX s hs := fun s hs =>
    Set.Subset.antisymm (Set.iUnion_subset fun x => (hm x).imgX_subset s hs)
      (Set.subset_iUnion (fun x => (c x).imgX s hs) m)
  have uY : ∀ s (hs : s ∈ L), ⋃ x, (c x).imgY s hs = S.imgY s hs := fun s hs =>
    Set.Subset.antisymm (Set.iUnion_subset fun x => (hm x).imgY_subset s hs)
      (Set.subset_iUnion (fun x => (c x).imgY s hs) m)
  intro s hs s' hs' hk hk'
  rw [uX s hs, uX s' hs', uY s hs]
  exact ⟨(hgrow s hs hk).1.trans (hgrow s' hs' hk').1.symm,
    (hgrow s hs hk).2.trans (hgrow s hs hk).1.symm⟩

end
end AEC
end

/-! ### From infra_14_3_st_chain -/
section
/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:210-216
- step: Let δ = cf(κ). We construct continuous chains of subsystems and compatible full system isomorphisms.
- excerpt: Let δ = cf(κ). Choose an increasing sequence $ (α_{i}: i < $ δ) of ordinals below κ, cofinal in κ, and fix enumerations of every growing vertex on each side by κ. We construct continuous chains of subsystems ... and compatible full system isomorphisms $ f_{i}: U_{i^{−}} ≃ U_{i^{+}}. $

The transfinite construction (aec.tex 5256–5282). Assembly by recursion with history (`infra_14_3_st_ch_rec`) along the index order of `infra_14_3_st_ch_cofinal` (type cf(κ)): an initial index takes `infra_14_3_st_ch_init`, an index with a last predecessor `infra_14_3_st_ch_succ`, a limit index `infra_14_3_st_ch_limit`; initial and successor indices i request the enumeration values (`infra_14_3_st_ch_vert`) below α_i (`infra_14_3_st_ch_reqsize`), limit indices request nothing; `infra_14_3_st_ch_cover` reads off the chain. REPAIR OF STUB DECOMPOSITION (Dec 15): split into these stubs. The conclusion is the directed family of stages covering every vertex of both systems (aec.tex 5284 "these unions are the two original systems"), read off by `infra_14_3_st_final`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_3_st_chain (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    {γ : Cardinal.{u}} (hγ : ℵ₀ ≤ γ) (hls0 : ls K ≤ D.lam0) (hγ0 : D.lam0 < γ)
    (hγΔ : D.diagramBound ≤ γ)
    (hγbasis : ∀ M : PointedModel K D, K.Mem M.M → γ ≤ Model.card M.M →
      ∀ Q : Set M.M.carrier,
        (∀ F : Set M.M.carrier, F.Finite → F ⊆ Q → pointIndep D M.M M.copy F) →
        {x | InPointSet D M.M M.copy x} = PointClosureOf (pointIndep D M.M M.copy) Q →
        #Q = Model.card M.M)
    {κ : Cardinal.{u}} (hκ : γ < κ)
    (ih : ∀ {n : ℕ} {L : Set (Finset (Fin n))} (_hL : Admissible n L)
      (A : CardinalAssignment n L γ)
      (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
      (_hassign : ∀ s (hs : s ∈ L),
        X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s)
      (_hbelow : ∀ s, s ∈ L → A.kappa s < κ)
      (h : PrescribedBoundaryIso K X Y), h.IsPointed PX PY →
        BoundaryExtendsToTop PX PY h)
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L)
    (A : CardinalAssignment n L γ)
    (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
    (hassign : ∀ s (hs : s ∈ L),
      X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s)
    (hmax : ∀ s, s ∈ L → A.kappa s ≤ κ) (hreach : ∃ s, s ∈ L ∧ A.kappa s = κ)
    (h : PrescribedBoundaryIso K X Y) (hpt : h.IsPointed PX PY) (htop : Finset.univ ∈ L)
    (HX : ∀ s, s ∈ L → Set (X.vertex s).carrier)
    (HY : ∀ s, s ∈ L → Set (Y.vertex s).carrier)
    (hcard : ∀ s (hs : s ∈ L), #(HX s hs) = A.kappa s ∧ #(HY s hs) = A.kappa s)
    (hspanX : ∀ t, X.inP t = PointClosureOf (X.indep t)
      {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HX s hs ∧ X.le hst z = y})
    (hspanY : ∀ t, Y.inP t = PointClosureOf (Y.indep t)
      {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HY s hs ∧ Y.le hst z = y})
    (hbasX : PX.IsBasisPartition HX) (hbasY : PY.IsBasisPartition HY)
    (hface : ∀ s (hs : s ∈ L) (ht : s ≠ Finset.univ),
      (h.onFace s ht).toEmbedding '' HX s hs = HY s hs) :
    ∃ (I : Type u) (_ : Nonempty I) (S : I → LiftStage D PX PY h HX HY A κ),
      (∀ i j, ∃ k, (S i).Le (S k) ∧ (S j).Le (S k)) ∧
      (∀ t (x : (X.vertex t).carrier), ∃ i y, (S i).intoX.onVertex t y = x) ∧
      ∀ t (y : (Y.vertex t).carrier), ∃ i z, (S i).intoY.onVertex t z = y := by
  have hκ0 : ℵ₀ < κ := hγ.trans_lt hκ
  obtain ⟨J, _, _, _, α, hα, hcof, hnomax, hIio⟩ := infra_14_3_st_ch_cofinal hκ0.le
  obtain ⟨hvX, hvY⟩ := infra_14_3_st_ch_vert K D hD hγ hls0 hγ0 hγΔ hγbasis hκ ih hL A X Y PX PY
    hassign hmax hreach h hpt htop HX HY hcard hspanX hspanY hbasX hbasY hface
  choose eX heX using hvX
  choose eY heY using hvY
  classical
  -- initial and successor indices request the segment below α_i; limit indices nothing
  let seg : J → Set κ.ord.ToType := fun i =>
    if (∃ j, j < i ∧ ∀ k, k < i → k ≤ j) ∨ (∀ k, ¬ k < i) then Set.Iio (α i) else ∅
  have hseg : ∀ i, seg i ⊆ Set.Iio (α i) := by
    intro i
    by_cases hc : (∃ j, j < i ∧ ∀ k, k < i → k ≤ j) ∨ (∀ k, ¬ k < i)
    · simp only [seg, hc, ↓reduceIte]; exact subset_rfl
    · simp only [seg, hc, ↓reduceIte]; exact Set.empty_subset _
  let reqX : J → ∀ t : Finset (Fin n), Set (X.vertex t).carrier := fun i t => eX t '' seg i
  let reqY : J → ∀ t : Finset (Fin n), Set (Y.vertex t).carrier := fun i t => eY t '' seg i
  have hsX : ∀ i, #(Σ t, {x // x ∈ reqX i t}) < κ := fun i =>
    infra_14_3_st_ch_reqsize hκ0 (fun t => (X.vertex t).carrier) eX (α i) (seg i) (hseg i)
  have hsY : ∀ i, #(Σ t, {x // x ∈ reqY i t}) < κ := fun i =>
    infra_14_3_st_ch_reqsize hκ0 (fun t => (Y.vertex t).carrier) eY (α i) (seg i) (hseg i)
  obtain ⟨Fs, hF⟩ := infra_14_3_st_ch_rec (σ := LiftStage D PX PY h HX HY A κ)
    (fun (i : J) c b => LiftStage.ChainStep c b (reqX i) (reqY i)) (fun i c hc => by
      by_cases hemp : ∀ k, ¬ k < i
      · haveI : IsEmpty {j // j < i} := ⟨fun x => hemp x.1 x.2⟩
        exact infra_14_3_st_ch_init K D hD hγ hls0 hγ0 hγΔ hγbasis hκ ih hL A X Y PX PY hassign hmax
          hreach h hpt htop HX HY hcard hspanX hspanY hbasX hbasY hface (reqX i) (reqY i) (hsX i)
          (hsY i) {j // j < i} c
      · by_cases hmx : ∃ m : {j // j < i}, ∀ x : {j // j < i}, x ≤ m
        · obtain ⟨m, hm⟩ := hmx
          have hm' : ∀ x, (c x).Le (c m) := by
            intro x
            rcases (hm x).lt_or_eq with hlt | heq
            · exact (hc m).1 ⟨x.1, hlt⟩
            · rw [heq]; exact LiftStage.Le.refl _
          exact infra_14_3_st_ch_succ K D hD hγ hls0 hγ0 hγΔ hγbasis hκ ih hL A X Y PX PY hassign hmax
            hreach h hpt htop HX HY hcard hspanX hspanY hbasX hbasY hface (reqX i) (reqY i) (hsX i)
            (hsY i) {j // j < i} c m hm' (hc m).2.2.2.1
        · have hne : ∃ k, k < i := by
            by_contra hn
            exact hemp fun k hk => hn ⟨k, hk⟩
          obtain ⟨k0, hk0⟩ := hne
          haveI : Nonempty {j // j < i} := ⟨⟨k0, hk0⟩⟩
          have hnot : ¬ ((∃ j, j < i ∧ ∀ k, k < i → k ≤ j) ∨ (∀ k, ¬ k < i)) := by
            rintro (⟨j, hj, hjk⟩ | h')
            · exact hmx ⟨⟨j, hj⟩, fun x => hjk x.1 x.2⟩
            · exact hemp h'
          have hrX : reqX i = fun _ => ∅ := funext fun t => by
            simp only [reqX, seg, hnot, ↓reduceIte, Set.image_empty]
          have hrY : reqY i = fun _ => ∅ := funext fun t => by
            simp only [reqY, seg, hnot, ↓reduceIte, Set.image_empty]
          rw [hrX, hrY]
          refine infra_14_3_st_ch_limit K D hD hγ hls0 hγ0 hγΔ hγbasis hκ ih hL A X Y PX PY hassign hmax
            hreach h hpt htop HX HY hcard hspanX hspanY hbasX hbasY hface {j // j < i} (hIio i) c
            (fun x y hxy => ?_) (fun x => (hc x).2.2.2.1) (fun x => ?_)
          · rcases hxy.lt_or_eq with hlt | heq
            · exact (hc y).1 ⟨x.1, hlt⟩
            · rw [heq]; exact LiftStage.Le.refl _
          · exact LiftStage.UniformOver.of_reindex
              (c := fun y : {k : J // k < x.1} => c ⟨y.1, y.2.trans x.2⟩)
              (c' := fun y : {y // y < x} => c y.1) (b := c x)
              (fun y => ⟨⟨⟨y.1, y.2.trans x.2⟩, y.2⟩, rfl⟩) (fun y => ⟨⟨y.1.1, y.2⟩, rfl⟩)
              (hc x).2.2.2.2)
  have hle : ∀ i j, i ≤ j → (Fs i).Le (Fs j) := by
    intro i j hij
    rcases hij.lt_or_eq with hlt | heq
    · exact (hF j).1 ⟨i, hlt⟩
    · rw [heq]; exact LiftStage.Le.refl _
  have hreqX' : ∀ i, (∃ j, j < i ∧ ∀ k, k < i → k ≤ j) → ∀ t a, a < α i →
      eX t a ∈ Set.range ((Fs i).intoX.onVertex t) := by
    intro i hi t a ha
    refine (hF i).2.1 t _ ⟨a, ?_, rfl⟩
    have hc : (∃ j, j < i ∧ ∀ k, k < i → k ≤ j) ∨ (∀ k, ¬ k < i) := Or.inl hi
    simp only [seg, hc, ↓reduceIte]
    exact ha
  have hreqY' : ∀ i, (∃ j, j < i ∧ ∀ k, k < i → k ≤ j) → ∀ t a, a < α i →
      eY t a ∈ Set.range ((Fs i).intoY.onVertex t) := by
    intro i hi t a ha
    refine (hF i).2.2.1 t _ ⟨a, ?_, rfl⟩
    have hc : (∃ j, j < i ∧ ∀ k, k < i → k ≤ j) ∨ (∀ k, ¬ k < i) := Or.inl hi
    simp only [seg, hc, ↓reduceIte]
    exact ha
  obtain ⟨hdir, hcX, hcY⟩ :=
    infra_14_3_st_ch_cover J hnomax α hα hcof eX eY heX heY Fs hle hreqX' hreqY'
  exact ⟨J, inferInstance, Fs, hdir, hcX, hcY⟩

end
end AEC
end

/-! ### From infra_14_3_step -/
section
/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:194-201
- step: Suppose κ > γ and the assertion is known at every smaller maximum.
- excerpt: Proof. We induct on the cardinal $ κ = max_{s∈L} κ_{s}, $ proving the assertion simultaneously for all finite shapes and all assignments with that maximum. For κ = γ all pieces have size γ, so Theorem 12.2 applies at the chosen common level. Suppose κ > γ and the assertion is known at every smaller maximum.
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): `hγΔ : D.diagramBound ≤ γ` is the section's standing choice of γ (aec.tex 5188 "above all fixed point and single-model thresholds"), made in `infra_14_3_remaining`; the step applies Lemma 14.2, which needs it.
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): split into the inactive case (`infra_14_3_st_inactive`, 5254), the fixed partitions of Lemma 14.2 (`infra_14_2_partitions`), the transfinite chain of stages (`infra_14_3_st_chain`, 5256–5282, with its own stubs) and the final union (`infra_14_3_st_final`, 5284); assembly proved.
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): `hγinact` (inactive vertices are their largest active lower vertex at sizes ≥ γ) is the section's standing choice of γ above Corollary 10.10's no-growth threshold (aec.tex 5188 "Choose it strictly above the no-growth threshold λ of Corollary 10.10"; 5196 "It also shows that an inactive vertex equals X_{a_L(t)}"); `infra_14_3_remaining` chooses γ above the threshold of `infra_12_2_inactive_bij`. No new paper hypothesis.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_3_step (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    {γ : Cardinal.{u}} (hγ : ℵ₀ ≤ γ) (hls0 : ls K ≤ D.lam0) (hγ0 : D.lam0 < γ)
    (hγΔ : D.diagramBound ≤ γ)
    (hγbasis : ∀ M : PointedModel K D, K.Mem M.M → γ ≤ Model.card M.M →
      ∀ Q : Set M.M.carrier,
        (∀ F : Set M.M.carrier, F.Finite → F ⊆ Q → pointIndep D M.M M.copy F) →
        {x | InPointSet D M.M M.copy x} = PointClosureOf (pointIndep D M.M M.copy) Q →
        #Q = Model.card M.M)
    (hγinact : ∀ {n : ℕ} {L : Set (Finset (Fin n))} (X : GeometricSystem K n L)
      (PX : X.IsPointed D) {t a : Finset (Fin n)} (ha : IsLargestActive L t a),
      γ ≤ Model.card (X.vertex a) → Function.Bijective (X.le ha.2.1))
    {κ : Cardinal.{u}} (hκ : γ < κ)
    (ih : ∀ {n : ℕ} {L : Set (Finset (Fin n))} (_hL : Admissible n L)
      (A : CardinalAssignment n L γ)
      (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
      (_hassign : ∀ s (hs : s ∈ L),
        X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s)
      (_hbelow : ∀ s, s ∈ L → A.kappa s < κ)
      (h : PrescribedBoundaryIso K X Y), h.IsPointed PX PY →
        BoundaryExtendsToTop PX PY h) :
    ∀ {n : ℕ} {L : Set (Finset (Fin n))} (_hL : Admissible n L)
      (A : CardinalAssignment n L γ)
      (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
      (_hassign : ∀ s (hs : s ∈ L),
        X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s)
      (_hmax : ∀ s, s ∈ L → A.kappa s ≤ κ)
      (_hreach : ∃ s, s ∈ L ∧ A.kappa s = κ)
      (h : PrescribedBoundaryIso K X Y), h.IsPointed PX PY →
        BoundaryExtendsToTop PX PY h := by
  intro n L hL A X Y PX PY hassign hmax hreach h hpt
  by_cases htop : Finset.univ ∈ L
  · obtain ⟨HX, HY, hcard, hspanX, hspanY, hbasX, hbasY, hface⟩ :=
      infra_14_2_partitions K D hD γ κ A X Y PX PY h hpt hassign htop hγ hls0 hmax hreach
    obtain ⟨I, hI, S, hdir, hcovX, hcovY⟩ :=
      infra_14_3_st_chain K D hD hγ hls0 hγ0 hγΔ hγbasis hκ ih hL A X Y PX PY hassign hmax hreach
        h hpt htop HX HY hcard hspanX hspanY hbasX hbasY hface
    exact infra_14_3_st_final I S hdir hcovX hcovY
  · exact infra_14_3_st_inactive K D hD hγ hls0 hγ0 hγΔ hγbasis hγinact hL A X Y PX PY hassign htop h hpt

end
end AEC
end

/-! ### From infra_14_3_remaining -/
section
/-!
# Hole tip `infra_14_3_remaining`

Cardinal induction for Theorem 14.3. The uniform level is the base. At a larger maximum the
inductive step applies, using the hypothesis at every strictly smaller maximum.
The uniform level is chosen above the fixed-diagram threshold as well (aec.tex 5188 "Choose it
strictly above the no-growth threshold λ of Corollary 10.10, and above all fixed point and
single-model thresholds"); REPAIR OF STUB DECOMPOSITION (Dec 15): the choice is made here and
passed to `infra_14_3_step` as `hγΔ`, which Lemma 14.2 needs.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_3_remaining (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) :
    ∃ γ : Cardinal.{u}, aleph0 ≤ γ ∧
      ∀ {n : ℕ} {L : Set (Finset (Fin n))}, Admissible n L →
      ∀ (A : CardinalAssignment n L γ)
        (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
        (∀ s (hs : s ∈ L), X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s) →
        ∀ h : PrescribedBoundaryIso K X Y, h.IsPointed PX PY →
          BoundaryExtendsToTop PX PY h := by
  classical
  obtain ⟨lam, hlam0, -, -, hrank⟩ := corollary_10_10 K D hD hD0 hls0
  obtain ⟨lamI, -, hbijI⟩ := infra_12_2_inactive_bij K D hD hD0 hls0
  obtain ⟨γ, hγlam, hγ, hbase⟩ := infra_14_3_base K D hD hD0 hls0
    (max (max (Order.succ lam) D.diagramBound) lamI)
  have hlamγ : lam < γ := (Order.lt_succ lam).trans_le
    ((le_max_left _ _).trans ((le_max_left _ _).trans hγlam))
  have hγΔ : D.diagramBound ≤ γ := (le_max_right _ _).trans ((le_max_left _ _).trans hγlam)
  have hγinact : ∀ {n : ℕ} {L : Set (Finset (Fin n))} (X : GeometricSystem K n L)
      (PX : X.IsPointed D) {t a : Finset (Fin n)} (ha : IsLargestActive L t a),
      γ ≤ Model.card (X.vertex a) → Function.Bijective (X.le ha.2.1) :=
    by intro n L X PX t a ha hc; exact hbijI X PX ha (((le_max_right _ _).trans hγlam).trans hc)
  have hγ0 : D.lam0 < γ := hlam0.trans hlamγ
  have hγbasis : ∀ M : PointedModel K D, K.Mem M.M → γ ≤ Model.card M.M →
      ∀ Q : Set M.M.carrier,
        (∀ F : Set M.M.carrier, F.Finite → F ⊆ Q → pointIndep D M.M M.copy F) →
        {x | InPointSet D M.M M.copy x} = PointClosureOf (pointIndep D M.M M.copy) Q →
        #Q = Model.card M.M :=
    fun M hM hγM Q hQ hspan => hrank M hM (hlamγ.trans_le hγM) Q hQ hspan
  refine ⟨γ, hγ, ?_⟩
  let lift (ρ : Cardinal.{u}) : Prop :=
    γ ≤ ρ ∧
      ∀ {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L)
        (A : CardinalAssignment n L γ)
        (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
        (hassign : ∀ s (hs : s ∈ L),
          X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s)
        (hmax : ∀ s, s ∈ L → A.kappa s ≤ ρ)
        (h : PrescribedBoundaryIso K X Y), h.IsPointed PX PY →
          BoundaryExtendsToTop PX PY h
  have hlift : ∀ ρ, γ ≤ ρ → lift ρ := by
    intro ρ
    induction ρ using WellFoundedLT.induction with
    | ind ρ IH =>
      intro hργ
      refine ⟨hργ, ?_⟩
      intro n L hL A X Y PX PY hassign hmax h hpt
      let ι := {s : Finset (Fin n) // s ∈ L}
      have hι : Nonempty ι := ⟨⟨∅, hL.empty_mem⟩⟩
      haveI : Fintype ι := Fintype.ofFinite ι
      obtain ⟨i, -, hi⟩ := Finset.exists_max_image (Finset.univ : Finset ι)
        (fun s => A.kappa s.1) Finset.univ_nonempty
      have hle : ∀ s, s ∈ L → A.kappa s ≤ A.kappa i.1 := fun s hs =>
        hi ⟨s, hs⟩ (Finset.mem_univ _)
      have hγm : γ ≤ A.kappa i.1 := A.lower i.1 i.2
      have hbelowLift : ∀ {n' : ℕ} {L' : Set (Finset (Fin n'))} (hL' : Admissible n' L')
          (A' : CardinalAssignment n' L' γ)
          (X' Y' : GeometricSystem K n' L') (PX' : X'.IsPointed D) (PY' : Y'.IsPointed D)
          (hassign' : ∀ s (hs : s ∈ L'),
            X'.pieceRank s hs = A'.kappa s ∧ Y'.pieceRank s hs = A'.kappa s)
          (hbelow : ∀ s, s ∈ L' → A'.kappa s < ρ)
          (h' : PrescribedBoundaryIso K X' Y'), h'.IsPointed PX' PY' →
            BoundaryExtendsToTop PX' PY' h' := by
        intro n' L' hL' A' X' Y' PX' PY' hassign' hbelow h' hpt'
        let ι' := {s : Finset (Fin n') // s ∈ L'}
        have hι' : Nonempty ι' := ⟨⟨∅, hL'.empty_mem⟩⟩
        haveI : Fintype ι' := Fintype.ofFinite ι'
        obtain ⟨j, -, hj⟩ := Finset.exists_max_image (Finset.univ : Finset ι')
          (fun s => A'.kappa s.1) Finset.univ_nonempty
        have hlej : ∀ s, s ∈ L' → A'.kappa s ≤ A'.kappa j.1 := fun s hs =>
          hj ⟨s, hs⟩ (Finset.mem_univ _)
        have hmρ : A'.kappa j.1 < ρ := hbelow j.1 j.2
        have hγj : γ ≤ A'.kappa j.1 := A'.lower j.1 j.2
        by_cases hjeq : A'.kappa j.1 = γ
        · exact hbase hL' A' (fun s hs =>
            le_antisymm (by simpa [hjeq] using hlej s hs) (A'.lower s hs))
            X' Y' PX' PY' hassign' h' hpt'
        · have hγlt : γ < A'.kappa j.1 := lt_of_le_of_ne hγj (fun h => hjeq h.symm)
          exact (IH (A'.kappa j.1) hmρ hγj).2 hL' A' X' Y' PX' PY' hassign' hlej h' hpt'
      by_cases hsmall : A.kappa i.1 < ρ
      · exact hbelowLift hL A X Y PX PY hassign
          (fun s hs => (hle s hs).trans_lt hsmall) h hpt
      · have hEq : A.kappa i.1 = ρ := le_antisymm (hmax i.1 i.2) (le_of_not_gt hsmall)
        by_cases hgt : γ < ρ
        · exact infra_14_3_step K D hD hγ hls0 hγ0 hγΔ hγbasis hγinact hgt hbelowLift hL A X Y PX PY hassign hmax
            ⟨i.1, i.2, hEq⟩ h hpt
        · have hργ' : ρ = γ := le_antisymm (le_of_not_gt hgt) hργ
          exact hbase hL A (fun s hs =>
            le_antisymm ((hmax s hs).trans hργ'.le) (A.lower s hs)) X Y PX PY hassign h hpt
  intro n L hL A X Y PX PY hassign h hpt
  let ι := {s : Finset (Fin n) // s ∈ L}
  have hι : Nonempty ι := ⟨⟨∅, hL.empty_mem⟩⟩
  haveI : Fintype ι := Fintype.ofFinite ι
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image (Finset.univ : Finset ι)
    (fun s => A.kappa s.1) Finset.univ_nonempty
  have hle : ∀ s, s ∈ L → A.kappa s ≤ A.kappa i.1 := fun s hs =>
    hi ⟨s, hs⟩ (Finset.mem_univ _)
  have hγm : γ ≤ A.kappa i.1 := A.lower i.1 i.2
  exact (hlift (A.kappa i.1) hγm).2 hL A X Y PX PY hassign hle h hpt

end
end AEC
end
