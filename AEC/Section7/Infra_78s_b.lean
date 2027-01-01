module

public import AEC.Section7.Infra_78s_a
public import AEC.Section7.Bookkeeping
public import AEC.Section6.Infra_613s_b
public import AEC.Section7.Infra_79s_s0_b
public import AEC.Section6.Infra_610s_b_b
public import AEC.Section7.Infra_72
public import AEC.Section7.Infra_713s_s0_Part1
public import AEC.Section7.Infra_79s_s0_a
public import AEC.Section6.Infra_67s
public import AEC.Section7.GeneralPackage
public import AEC.Section6.Infra_610s_a
public import AEC.Section6.infra_613s_trans
public import AEC.Section6.ProductTiedScheme
public import AEC.Section6.infra_69s_exists_seq
public import AEC.Section7.general_proposition_7_3
public import AEC.Section7.Infra_75s_b

@[expose] public section
/-! ### From infra_78s_el_inv5_fin -/
section
/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: invariant (5) at a limit stage for a finite mark — local character in the union, then transitivity
- excerpt: aec.tex 2973 "At limits use the working scheme's unions; Definition 7.7 preserves the marginal invariant." For a finite mark (Proposition 7.8 proper) this is local character (Proposition 6.13) and transitivity, cf. 3077 "Each finite sublist of the fixed mark is a finite tuple. Its actual free evaluations at the proper stages persist at the union by local character and transitivity."
- note: piece of `infra_78s_el_inv5`; general-scheme counterpart of `infra_78_limit_invariant5_finite` (LimitStep.lean). Proved (Dec 8): the stages below the limit as a `LevelKChain` over X_∞ (ordinal indexing by the Bookkeeping lemmas `infra_78_stg`, `_lt`, `_mono`, `_surj`, `_ord_limit`), Proposition 6.13 (`infra_613s_local`, a finite mark is shorter than the cofinality), the stage's invariant (5) read in Y_∞ (`infra_79s_tiedFreeMixed_right_congr`), and transitivity (`infra_79s_tied_trans`). Not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **Invariant (5) at a union, finite mark.** -/
theorem infra_78s_el_inv5_fin (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ κ ρ, μ ∈ T → κ ∈ T → ∀ (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible),
        μ < ρ → Order.succ ρ < κ →
        ∀ (X : W.Object μ hμ) (p : GaloisTypeRep K S W hμ X) (θ : Cardinal.{u}), ℵ₀ ≤ θ → θ < μ →
        Finite p.idx → p.ν = μ →
        ∀ (seq : ApproximationSequence p) (k : (Order.succ ρ).ord.ToType), Order.IsSuccLimit k →
        ∀ (C : General.StageChain78 W hμ hκ X p seq ρ {a // a < k}) (Xu Yu : W.Object κ hκ)
          (lX : ∀ a, SystemArrow K S (W.asSystem hκ (C.st a).Xo) (W.asSystem hκ Xu))
          (lY : ∀ a, SystemArrow K S (W.asSystem hκ (C.st a).Yo) (W.asSystem hκ Yu))
          (ju : SystemArrow K S (W.asSystem hκ Xu) (W.asSystem hκ Yu))
          (hlX : ∀ a, W.permitted (X := (C.st a).Xo) (Y := Xu) (lX a))
          (hlY : ∀ a, W.permitted (X := (C.st a).Yo) (Y := Yu) (lY a))
          (hju : W.permitted (X := Xu) (Y := Yu) ju),
          (∀ a b (h : a ≤ b), SystemArrow.comp (C.arr a b h).fX (lX b) = lX a) →
          (∀ a b (h : a ≤ b), SystemArrow.comp (C.arr a b h).fY (lY b) = lY a) →
          (∀ a, SystemArrow.comp (C.st a).j (lY a) = SystemArrow.comp (lX a) ju) →
          (∀ x : Occurrence K S (W.asSystem hκ Xu), ∃ a y, (lX a).mapOcc y = x) →
          ∀ a0, General.IsTiedFreeMixed (SystemArrow.comp (C.st a0).ι (lX a0)) p
            (asTuple ju hju ((lY a0).mapOcc ∘ (C.st a0).b)) (Equiv.refl _) := by
  classical
  obtain ⟨T1, h1, Hloc⟩ := infra_613s_local W hW T5 hT5
  refine ⟨T1, h1, ?_⟩
  intro μ κ ρ hμT hκT hμ hκ hμρ hρκ X p θ hθ hθμ hp hν seq k hk C Xu Yu lX lY ju hlX hlY hju
    hlXc hlYc hsq hcX a0
  have hμ0 : ℵ₀ ≤ μ := W.eligible_infinite μ hμ
  have hκ0 : ℵ₀ ≤ κ := W.eligible_infinite κ hκ
  have hμκ : μ < κ := hμρ.trans ((Order.lt_succ_of_not_isMax (not_isMax ρ)).trans hρκ)
  have hpfin : #p.idx < ℵ₀ := Cardinal.lt_aleph0_of_finite _
  have eY : ∀ a b (h : a ≤ b) y, (lY a).mapOcc y = (lY b).mapOcc ((C.arr a b h).fY.mapOcc y) :=
    fun a b h y => by rw [← hlYc a b h]; rfl
  have hιc : ∀ a, SystemArrow.comp (C.st a).ι (lX a) = SystemArrow.comp (C.st a0).ι (lX a0) := by
    intro a
    have h1 : ∀ c (h : c ≤ max a a0), SystemArrow.comp (C.st c).ι (lX c) =
        SystemArrow.comp (C.st (max a a0)).ι (lX (max a a0)) := by
      intro c h
      rw [← hlXc c _ h, ← SystemArrow.comp_assoc, (C.arr c _ h).ι_comp]
    rw [h1 a (le_max_left _ _), h1 a0 (le_max_right _ _)]
  have hbc : ∀ a x, (lY a).mapOcc ((C.st a).b x) = (lY a0).mapOcc ((C.st a0).b x) := by
    intro a x
    have h1 : ∀ c (h : c ≤ max a a0), (lY c).mapOcc ((C.st c).b x) =
        (lY (max a a0)).mapOcc ((C.st (max a a0)).b x) := by
      intro c h
      rw [eY c _ h, ← (C.arr c _ h).b_comp]
    rw [h1 a (le_max_left _ _), h1 a0 (le_max_right _ _)]
  -- the stages below the limit, indexed by ordinals, as one chain over `X_∞`
  obtain ⟨hδ0, hδlim⟩ := infra_78_stg_ord_limit (ρ := ρ) k hk
  let st : ∀ α, α < (Ordinal.ToType.toOrd k).1 → {a // a < k} := fun α hα =>
    ⟨infra_78_stg (ρ := ρ) k α hα, infra_78_stg_lt k α hα⟩
  let C' : General.LevelKChain W hκ :=
    { δ := (Ordinal.ToType.toOrd k).1
      hlim := ⟨hδ0, hδlim⟩
      obj := fun α hα => (C.st (st α hα)).Xo
      le := fun hα hβ h => (C.arr _ _ (infra_78_stg_mono k hα hβ h)).fX
      le_arrow := fun _ _ _ => (C.arr _ _ _).hfX
      le_comp := fun _ _ _ _ _ => C.compX _ _ _ _ _
      unionObj := Xu
      toUnion := fun α hα => lX (st α hα)
      toUnion_arrow := fun _ _ => hlX _
      toUnion_comp := fun _ _ _ => hlXc _ _ _
      joint := fun x => by
        obtain ⟨a, y, hy⟩ := hcX x
        obtain ⟨α, hα, he⟩ := infra_78_stg_surj k a.1 a.2
        have ha : st α hα = a := Subtype.ext he
        subst ha
        exact ⟨α, hα, y, hy⟩ }
  let q : GaloisTypeRep K S W hκ C'.unionObj := asTuple ju hju ((lY a0).mapOcc ∘ (C.st a0).b)
  have hqκ : #q.idx < κ := (hpfin.trans_le hκ0 : #p.idx < κ)
  have hcof : #q.idx < C'.δ.cof :=
    (hpfin.trans_le (Ordinal.aleph0_le_cof_iff.2 (Ordinal.one_lt_cof_iff.2 hδlim)) : #p.idx < _)
  -- Proposition 6.13: the (finite) mark is free over `X_∞` from some stage
  obtain ⟨jo, hjo, hF⟩ := Hloc κ hκT hκ C' q rfl hqκ hcof
  have hF' : General.IsTiedFreeMixed (lX (st jo hjo)) (q.restrict (lX (st jo hjo)) (hlX _)) q
      (Equiv.refl _) := hF
  -- the stage's invariant (5), read in `Y_∞`
  have hS : SameGaloisType (asTuple (C.st (st jo hjo)).j (C.st (st jo hjo)).j_arrow
      (C.st (st jo hjo)).b) (q.restrict (lX (st jo hjo)) (hlX _)) (Equiv.refl _) (Equiv.refl _) := by
    refine ⟨κ, hκ, Yu, lY (st jo hjo), SystemArrow.refl _, hlY _,
      W.structural_iso Yu Yu _ (W.isStructIso_refl Yu), fun v => ?_, fun t => hbc _ t⟩
    ext x
    exact DFunLike.congr_fun (congrArg (fun e => e.onVertex v) (hsq (st jo hjo))) x
  have hR := infra_79s_tiedFreeMixed_right_congr (q := p)
    (qB := asTuple (C.st (st jo hjo)).j (C.st (st jo hjo)).j_arrow (C.st (st jo hjo)).b)
    (qB' := q.restrict (lX (st jo hjo)) (hlX _)) (C.st (st jo hjo)).ι (Equiv.refl _) (Equiv.refl _)
    (C.st (st jo hjo)).inv5 hS (hpfin.trans_le hμ0) hμκ.le hμκ.le
  -- transitivity
  have hT := infra_79s_tied_trans hW (C.st (st jo hjo)).ι (C.st (st jo hjo)).ι_arrow
    (lX (st jo hjo)) (hlX _) p _ q _ (Equiv.refl _) hμκ.le le_rfl hR hF'
  rw [hιc] at hT
  have key : ∀ e' : p.idx ≃ q.idx, e' = Equiv.refl _ →
      General.IsTiedFreeMixed (SystemArrow.comp (C.st a0).ι (lX a0)) p q e' →
      General.IsTiedFreeMixed (SystemArrow.comp (C.st a0).ι (lX a0)) p q (Equiv.refl _) := by
    rintro e' rfl h; exact h
  exact key _ (by ext t; rfl) hT

end
end AEC
end

/-! ### From infra_78s_el_inv5_tied -/
section
/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: invariant (5) at a limit stage for a bounded mark satisfying Definition 7.7
- excerpt: aec.tex 2973 "At limits use the working scheme's unions; Definition 7.7 preserves the marginal invariant."; 2928 "A bounded marginal type p satisfies the continuity condition used here if the following holds at every sufficiently closed eligible level to which p is freely lifted."
- note: piece of `infra_78s_el_inv5`; general-scheme counterpart of `infra_78_matrix_limit_step_def77` (Prop78General.lean). Proved (Dec 8): Definition 7.7 at κ, with stage-wise freeness over X_0 by cancellation through the Theorem 6.10 free lift (existence, transitivity, uniqueness).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **Invariant (5) at a union, bounded mark with Definition 7.7.** -/
theorem infra_78s_el_inv5_tied (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ κ ρ, μ ∈ T → κ ∈ T → ∀ (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible),
        μ < ρ → Order.succ ρ < κ →
        ∀ (X : W.Object μ hμ) (p : GaloisTypeRep K S W hμ X) (θ : Cardinal.{u}), ℵ₀ ≤ θ → θ < μ →
        (#p.idx ≤ θ ∧ General.ContinuityTiedAt p hκ) → p.ν = μ →
        ∀ (seq : ApproximationSequence p) (k : (Order.succ ρ).ord.ToType), Order.IsSuccLimit k →
        ∀ (C : General.StageChain78 W hμ hκ X p seq ρ {a // a < k}) (Xu Yu : W.Object κ hκ)
          (lX : ∀ a, SystemArrow K S (W.asSystem hκ (C.st a).Xo) (W.asSystem hκ Xu))
          (lY : ∀ a, SystemArrow K S (W.asSystem hκ (C.st a).Yo) (W.asSystem hκ Yu))
          (ju : SystemArrow K S (W.asSystem hκ Xu) (W.asSystem hκ Yu))
          (hlX : ∀ a, W.permitted (X := (C.st a).Xo) (Y := Xu) (lX a))
          (hlY : ∀ a, W.permitted (X := (C.st a).Yo) (Y := Yu) (lY a))
          (hju : W.permitted (X := Xu) (Y := Yu) ju),
          (∀ a b (h : a ≤ b), SystemArrow.comp (C.arr a b h).fX (lX b) = lX a) →
          (∀ a b (h : a ≤ b), SystemArrow.comp (C.arr a b h).fY (lY b) = lY a) →
          (∀ a, SystemArrow.comp (C.st a).j (lY a) = SystemArrow.comp (lX a) ju) →
          (∀ x : Occurrence K S (W.asSystem hκ Xu), ∃ a y, (lX a).mapOcc y = x) →
          ∀ a0, General.IsTiedFreeMixed (SystemArrow.comp (C.st a0).ι (lX a0)) p
            (asTuple ju hju ((lY a0).mapOcc ∘ (C.st a0).b)) (Equiv.refl _) := by
  classical
  obtain ⟨Te, he, Hex⟩ := infra_610s_exist W hW T5 hT5
  obtain ⟨Tu, hu, Hun⟩ := infra_610s_unique W hW T5 hT5
  refine ⟨Te ∩ Tu, he.inter hu, ?_⟩
  intro μ κ ρ hμT hκT hμ hκ hμρ hρκ X p θ hθ hθμ hp hν seq k hk C Xu Yu lX lY ju hlX hlY hju
    hlXc hlYc hsq hcX a0
  have hμ0 : ℵ₀ ≤ μ := W.eligible_infinite μ hμ
  have hκ0 : ℵ₀ ≤ κ := W.eligible_infinite κ hκ
  have hμκ : μ < κ := hμρ.trans ((Order.lt_succ_of_not_isMax (not_isMax ρ)).trans hρκ)
  have eY : ∀ a b (h : a ≤ b) y, (lY a).mapOcc y = (lY b).mapOcc ((C.arr a b h).fY.mapOcc y) :=
    fun a b h y => by rw [← hlYc a b h]; rfl
  have hιc : ∀ a, SystemArrow.comp (C.st a).ι (lX a) = SystemArrow.comp (C.st a0).ι (lX a0) := by
    intro a
    have h1 : ∀ c (h : c ≤ max a a0), SystemArrow.comp (C.st c).ι (lX c) =
        SystemArrow.comp (C.st (max a a0)).ι (lX (max a a0)) := by
      intro c h
      rw [← hlXc c _ h, ← SystemArrow.comp_assoc, (C.arr c _ h).ι_comp]
    rw [h1 a (le_max_left _ _), h1 a0 (le_max_right _ _)]
  have hbc : ∀ a x, (lY a).mapOcc ((C.st a).b x) = (lY a0).mapOcc ((C.st a0).b x) := by
    intro a x
    have h1 : ∀ c (h : c ≤ max a a0), (lY c).mapOcc ((C.st c).b x) =
        (lY (max a a0)).mapOcc ((C.st (max a a0)).b x) := by
      intro c h
      rw [eY c _ h, ← (C.arr c _ h).b_comp]
    rw [h1 a (le_max_left _ _), h1 a0 (le_max_right _ _)]
  -- the stages below the limit, indexed by ordinals, as one chain over `X_∞`
  obtain ⟨hδ0, hδlim⟩ := infra_78_stg_ord_limit (ρ := ρ) k hk
  let st : ∀ α, α < (Ordinal.ToType.toOrd k).1 → {a // a < k} := fun α hα =>
    ⟨infra_78_stg (ρ := ρ) k α hα, infra_78_stg_lt k α hα⟩
  let C' : General.LevelKChain W hκ :=
    { δ := (Ordinal.ToType.toOrd k).1
      hlim := ⟨hδ0, hδlim⟩
      obj := fun α hα => (C.st (st α hα)).Xo
      le := fun hα hβ h => (C.arr _ _ (infra_78_stg_mono k hα hβ h)).fX
      le_arrow := fun _ _ _ => (C.arr _ _ _).hfX
      le_comp := fun _ _ _ _ _ => C.compX _ _ _ _ _
      unionObj := Xu
      toUnion := fun α hα => lX (st α hα)
      toUnion_arrow := fun _ _ => hlX _
      toUnion_comp := fun _ _ _ => hlXc _ _ _
      joint := fun x => by
        obtain ⟨a, y, hy⟩ := hcX x
        obtain ⟨α, hα, he⟩ := infra_78_stg_surj k a.1 a.2
        have ha : st α hα = a := Subtype.ext he
        subst ha
        exact ⟨α, hα, y, hy⟩ }
  let q : GaloisTypeRep K S W hκ C'.unionObj := asTuple ju hju ((lY a0).mapOcc ∘ (C.st a0).b)
  let q : GaloisTypeRep K S W hκ C'.unionObj := asTuple ju hju ((lY a0).mapOcc ∘ (C.st a0).b)
  have hpμ : #p.idx < μ := hp.1.trans_lt hθμ
  have hpκ : #p.idx < κ := hpμ.trans hμκ
  -- each stage's invariant (5), read in `Y_∞`
  have hR : ∀ a, General.IsTiedFreeMixed (C.st a).ι p (q.restrict (lX a) (hlX a))
      (Equiv.refl _) := by
    intro a
    have hS : SameGaloisType (asTuple (C.st a).j (C.st a).j_arrow (C.st a).b)
        (q.restrict (lX a) (hlX _)) (Equiv.refl _) (Equiv.refl _) := by
      refine ⟨κ, hκ, Yu, lY a, SystemArrow.refl _, hlY _,
        W.structural_iso Yu Yu _ (W.isStructIso_refl Yu), fun v => ?_, fun t => hbc _ t⟩
      ext x
      exact DFunLike.congr_fun (congrArg (fun e => e.onVertex v) (hsq a)) x
    have h := infra_79s_tiedFreeMixed_right_congr (q := p)
      (qB := asTuple (C.st a).j (C.st a).j_arrow (C.st a).b)
      (qB' := q.restrict (lX a) (hlX _)) (C.st a).ι (Equiv.refl _) (Equiv.refl _)
      (C.st a).inv5 hS (hpμ.trans_le le_rfl) hμκ.le hμκ.le
    exact h
  let s0 := st 0 hδ0
  -- stage-wise tied freeness over `X_0`: cancellation through the free lift (Theorem 6.10)
  have hst : ∀ (i : Ordinal.{u}) (hi : i < C'.δ),
      General.IsTiedFree (C'.le C'.hlim.1 hi (bot_le : (0 : Ordinal.{u}) ≤ i))
        (q.restrict (C'.toUnion 0 C'.hlim.1) (C'.toUnion_arrow 0 C'.hlim.1))
        (q.restrict (C'.toUnion i hi) (C'.toUnion_arrow i hi)) (Equiv.refl _) := by
    intro i hi
    let f := C'.le C'.hlim.1 hi (bot_le : (0 : Ordinal.{u}) ≤ i)
    have hf := C'.le_arrow C'.hlim.1 hi (bot_le : (0 : Ordinal.{u}) ≤ i)
    obtain ⟨r, eB, hrν, -, hr⟩ := Hex κ κ hκT.1 hκT.1 hκ hκ le_rfl f hf
      (q.restrict (C'.toUnion 0 C'.hlim.1) (C'.toUnion_arrow 0 C'.hlim.1)) rfl hpκ
    have ht := infra_79s_tied_trans hW (C.st s0).ι (C.st s0).ι_arrow f hf p _ r
      (Equiv.refl _) eB hμκ.le le_rfl (hR s0) hr
    have hιf : SystemArrow.comp (C.st s0).ι f = (C.st (st i hi)).ι :=
      (C.arr _ _ (infra_78_stg_mono k C'.hlim.1 hi bot_le)).ι_comp
    rw [hιf] at ht
    have hU := Hun μ κ hμT.2 hκT.2 hμ hκ hμκ.le (C.st (st i hi)).ι (C.st (st i hi)).ι_arrow p
      (q.restrict (lX (st i hi)) (hlX _)) r (Equiv.refl _) ((Equiv.refl _).trans eB) hν hpμ rfl hrν
      (hR _) ht
    have hc := infra_79s_tiedFreeMixed_right_congr (qB := r)
      (qB' := q.restrict (C'.toUnion i hi) (C'.toUnion_arrow i hi)) f eB
      ((Equiv.refl _).trans eB).symm hr hU.symm hpκ (by rw [hrν]) le_rfl
    have key : ∀ e' : (q.restrict (C'.toUnion 0 C'.hlim.1) (C'.toUnion_arrow 0 C'.hlim.1)).idx ≃
        (q.restrict (C'.toUnion i hi) (C'.toUnion_arrow i hi)).idx, e' = Equiv.refl _ →
        General.IsTiedFreeMixed f _ _ e' → General.IsTiedFree f
          (q.restrict (C'.toUnion 0 C'.hlim.1) (C'.toUnion_arrow 0 C'.hlim.1))
          (q.restrict (C'.toUnion i hi) (C'.toUnion_arrow i hi)) (Equiv.refl _) := by
      rintro e' rfl h; exact h
    exact key _ (by ext t; exact eB.symm_apply_apply t) hc
  -- Definition 7.7 at the chosen level κ
  have hU := hp.2 C' (C.st s0).ι (C.st s0).ι_arrow q (Equiv.refl _) rfl (hR s0) hst
  have hU' : General.IsTiedFreeMixed (lX s0) (q.restrict (lX s0) (hlX _)) q (Equiv.refl _) := hU
  have hT := infra_79s_tied_trans hW (C.st s0).ι (C.st s0).ι_arrow
    (lX s0) (hlX _) p _ q _ (Equiv.refl _) hμκ.le le_rfl (hR s0) hU'
  rw [hιc] at hT
  have key : ∀ e' : p.idx ≃ q.idx, e' = Equiv.refl _ →
      General.IsTiedFreeMixed (SystemArrow.comp (C.st a0).ι (lX a0)) p q e' →
      General.IsTiedFreeMixed (SystemArrow.comp (C.st a0).ι (lX a0)) p q (Equiv.refl _) := by
    rintro e' rfl h; exact h
  exact key _ (by ext t; rfl) hT

end
end AEC
end

/-! ### From infra_78s_es_galois -/
section
/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the seed's mark realizes p — a tuple over `X` hosted at the larger level `κ` whose bounded
  diagrams over `X` are those of `p` has the Galois type of `p`
- excerpt: aec.tex 2942 "Extend X by a presentation arrow to a level-κ object X_0, and choose
  Y_0 ≥ X_0 containing a realization b of the free lift of p." and 2710 (Theorem 6.10) "There is a
  specified actual type p_B over B, called its free lift, extending p."
- proof: a level-`λ` copy of the tuple (Definition 5.2(2), mixed downward closure,
  `infra_713s_level_copy`) has the bounded diagrams of `p`, hence its type (the testing theorem,
  `infra_72_differing_test`, aec.tex 2643); the witness of that identification is compressed to
  level `λ` (`infra_79s_compress`) and amalgamated with the large host over the copy at `κ`
  (Corollary 6.7 placement, `infra_67s_amalgam_at_mu`).
- note: piece of `infra_78s_en_seed`. Interpretation (not a repair): "a realization b of the free
  lift of p" is read as `tp(b/X) = p` (the free lift extends p) with `b` hosted at level κ.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Cross-level realization.** At levels `λ < κ` of an eligible subclass, a tuple `r` over a
level-`λ` object `X`, hosted at level `κ`, whose diagrams over queries of size `< λ` agree with
those of `p` (hosted at `λ`), has the Galois type of `p`. -/
theorem infra_78s_es_galois {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ κ, μ ∈ T → κ ∈ T → μ < κ → ∀ (hμ : μ ∈ W.eligible) {X : W.Object μ hμ}
        (p r : GaloisTypeRep K S W hμ X) (e : p.idx ≃ r.idx), p.ν = μ → r.ν = κ → #p.idx < μ →
        (∀ {β : Type u} (Z : β → Occurrence K S (W.asSystem hμ X)), #β < μ →
          W.DiagramEq (X := p.host) (Y := r.host) (typeJoint (p := p) Z)
            (alignJoint e.symm (typeJoint (p := r) Z))) →
        SameGaloisType p r e (Equiv.refl _) := by
  classical
  obtain ⟨tail⟩ := infra_72_testing_tail W hW T5 hT5
  obtain ⟨T1, h1, Ham⟩ := infra_67s_amalgam_at_mu W hW T5 hT5
  refine ⟨tail.T ∩ T1, tail.subclass.inter h1, ?_⟩
  rintro μ κ ⟨hμT, hμ1⟩ ⟨hκT, hκ1⟩ hμκ hμ X p r e hpν hrν hidx hD
  have hμinf := W.eligible_infinite μ hμ
  have hridx : #r.idx < μ := (Cardinal.mk_congr e).symm.trans_lt hidx
  -- a level-`λ` copy `t'` of `r`, with an arrow back to the host of `r`
  obtain ⟨t', e', rr, ht'ν, hrr, hR⟩ := infra_713s_level_copy hW r hridx.le
  -- the testing theorem at `λ`: `p` and the copy have the same type
  have hS1 : SameGaloisType p t' e e' := by
    by_contra hne
    obtain ⟨β, Z, hβ, hnot⟩ :=
      infra_72_differing_test hW tail hμT p t' e e' hpν ht'ν hridx hne
    have hβμ : #β < μ := hβ.trans_lt
      ((tail.mem hμT).2.2 _ (le_max_right _ _) (max_lt hridx (tail.mem hμT).2.1))
    have hs : #(r.idx ⊕ β) < μ := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      exact Cardinal.add_lt_of_lt hμinf hridx hβμ
    apply hnot
    -- `p` against `r`
    have d1 : W.DiagramEq (X := p.host) (Y := r.host) (alignJoint e (typeJoint (p := p) Z))
        (typeJoint (p := r) Z) := by
      refine infra_79s_dEq_transport (hD Z hβμ) (Equiv.sumCongr e.symm (Equiv.refl β)) ?_ ?_
      · rintro (k | x) <;> rfl
      · rintro (k | x)
        · show r.val k = r.val (e.symm.symm (e.symm k))
          rw [Equiv.symm_symm, Equiv.apply_symm_apply]
        · rfl
    -- the copy against `r`, along `rr`
    have d2 := W.diagram_preserved t'.host r.host rr hrr (alignJoint e' (typeJoint (p := t') Z))
      (infra_79s_lt_host t' (alignJoint e' (typeJoint (p := t') Z)) hs)
      (infra_79s_lt_host r (typeJoint (p := r) Z) hs)
    have d2' : W.DiagramEq (X := t'.host) (Y := r.host) (alignJoint e' (typeJoint (p := t') Z))
        (typeJoint (p := r) Z) := by
      refine infra_79s_dEq_transport d2 (Equiv.refl _) (fun _ => rfl) ?_
      rintro (k | x)
      · show r.val k = rr.mapOcc (t'.val (e'.symm k))
        rw [← hR.2 (e'.symm k), Equiv.apply_symm_apply]
      · show (⟨(Z x).1, r.incl.onVertex (Z x).1 (Z x).2⟩ : Occurrence K S _) =
          ⟨(Z x).1, rr.onVertex (Z x).1 (t'.incl.onVertex (Z x).1 (Z x).2)⟩
        rw [hR.1]
    exact W.diagram_trans _ _ _ _ _ _ d1 (W.diagram_symm _ _ _ _ d2')
  -- compress the witness to level `λ` and amalgamate with the host of `r` over the copy
  obtain ⟨ρ, hρ, H, f1, f2, hf1, hf2, hc, hv⟩ := hS1
  obtain ⟨D, j, f', g', hf', hg', hfj, hgj⟩ :=
    infra_79s_compress hW f1 f2 hf1 hf2 (by rw [hpν, ht'ν])
  subst hfj hgj
  have ht'T : t'.ν ∈ T1 := by rw [ht'ν]; exact hμ1
  have hrT : r.ν ∈ T1 := by rw [hrν]; exact hκ1
  obtain ⟨Z, k, c, hk, hc', hcomm⟩ :=
    Ham t'.ν r.ν ht'T hrT t'.hν r.hν (by rw [ht'ν, hrν]; exact hμκ) t'.host D r.host g' rr hg' hrr
  refine ⟨r.ν, r.hν, Z, f'.comp k, c, W.comp _ _ hf' hk, hc', ?_, ?_⟩
  · intro v
    ext x
    have e1 : (j.onVertex v) (f'.onVertex v (p.incl.onVertex v x)) =
        (j.onVertex v) (g'.onVertex v (t'.incl.onVertex v x)) := DFunLike.congr_fun (hc v) x
    have e3 : k.onVertex v (g'.onVertex v (t'.incl.onVertex v x)) =
        c.onVertex v (rr.onVertex v (t'.incl.onVertex v x)) :=
      DFunLike.congr_fun (congrArg (fun z => z.onVertex v) hcomm) (t'.incl.onVertex v x)
    change k.onVertex v (f'.onVertex v (p.incl.onVertex v x)) = c.onVertex v (r.incl.onVertex v x)
    rw [(j.onVertex v).injective e1, e3, hR.1]
  · intro t
    have v1 : j.mapOcc (f'.mapOcc (p.val (e.symm t))) = j.mapOcc (g'.mapOcc (t'.val (e'.symm t))) :=
      hv t
    have v3 : k.mapOcc (g'.mapOcc (t'.val (e'.symm t))) = c.mapOcc (rr.mapOcc (t'.val (e'.symm t))) :=
      congrArg (fun z => z.mapOcc (t'.val (e'.symm t))) hcomm
    have v4 : rr.mapOcc (t'.val (e'.symm t)) = r.val t := by
      rw [← hR.2 (e'.symm t), Equiv.apply_symm_apply]
    change k.mapOcc (f'.mapOcc (p.val (e.symm t))) = c.mapOcc (r.val t)
    rw [j.mapOcc_injective v1, v3, v4]

end
end AEC
end

/-! ### From infra_78s_sh_majority -/
section
/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the majority characterization of free extension, mixed level (tp(b, c/X_i) = tp(b, c/A)^fr_{X_i})
- excerpt: aec.tex 2995-2997 "These copies are inside A and compute the actual large-base type. The majority characterization of free extension now says that tp(b, c/X_i) = tp(b, c/A)^fr_{X_i}. Explicitly, move a large-base query into A over the selected copies and over canonical approximations for the small type. Choose an index outside the exception sets for the query and its moved copy. The actual answer therefore equals the small free evaluation. The testing theorem identifies the whole type. The bounds needed for this argument are below λ, since |b, c| ≤ θ."
- note: piece of `infra_78s_shrink`; general-scheme counterpart of `infra_78_isolation_over_A`'s freeness step (IsolationTransfer.lean). Stub (Dec 8).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Mixed common move.** One query `Z` from `X_i` moves into `A` over two bounded families of
lists in `A` at once. -/
theorem infra_78s_common_move_two {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {μ κ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {hκ : κ ∈ W.eligible} (hμκ : μ ≤ κ)
    {A : W.Object μ hμ} {Xi : W.Object κ hκ}
    (fa : SystemArrow K S (W.asSystem hμ A) (W.asSystem hκ Xi))
    (hfa : W.permitted (X := A) (Y := Xi) fa) {N I1 I2 ι : Type u}
    (F1 : I1 → N → Occurrence K S (W.asSystem hμ A))
    (F2 : I2 → N → Occurrence K S (W.asSystem hμ A))
    (h1 : #(I1 × N) < μ) (h2 : #(I2 × N) < μ)
    (Z : ι → Occurrence K S (W.asSystem hκ Xi)) (hι : #ι < μ) :
    ∃ Z1 : ι → Occurrence K S (W.asSystem hμ A),
      (∀ k, W.DiagramEq (X := A) (Y := Xi) (seqJoint (F1 k) Z1)
        (seqJoint (fun t => ⟨(F1 k t).1, fa.onVertex (F1 k t).1 (F1 k t).2⟩) Z)) ∧
      (∀ k, W.DiagramEq (X := A) (Y := Xi) (seqJoint (F2 k) Z1)
        (seqJoint (fun t => ⟨(F2 k t).1, fa.onVertex (F2 k t).1 (F2 k t).2⟩) Z)) := by
  classical
  let xs : (I1 × N) ⊕ (I2 × N) → Occurrence K S (W.asSystem hμ A) :=
    Sum.elim (fun ij => F1 ij.1 ij.2) (fun ij => F2 ij.1 ij.2)
  have hxs : #((I1 × N) ⊕ (I2 × N)) < μ := by
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt (W.eligible_infinite μ hμ) h1 h2
  obtain ⟨Z1, hZ1⟩ := infra_610s_move_mixed hW fa hfa hμκ xs Z hxs hι
  refine ⟨Z1, fun k => ?_, fun k => ?_⟩
  · let ρ : N ⊕ ι → ((I1 × N) ⊕ (I2 × N)) ⊕ ι := fun t =>
      match t with
      | Sum.inl j => Sum.inl (Sum.inl (k, j))
      | Sum.inr x => Sum.inr x
    have hρ : Function.Injective ρ := by
      intro x y hxy
      cases x <;> cases y <;> simp_all [ρ]
    have hpre := WorkingScheme.diagramEq_precomp (W := W) A Xi _ _ ρ hρ hZ1
    convert hpre using 1 <;> funext t <;> cases t <;> rfl
  · let ρ : N ⊕ ι → ((I1 × N) ⊕ (I2 × N)) ⊕ ι := fun t =>
      match t with
      | Sum.inl j => Sum.inl (Sum.inr (k, j))
      | Sum.inr x => Sum.inr x
    have hρ : Function.Injective ρ := by
      intro x y hxy
      cases x <;> cases y <;> simp_all [ρ]
    have hpre := WorkingScheme.diagramEq_precomp (W := W) A Xi _ _ ρ hρ hZ1
    convert hpre using 1 <;> funext t <;> cases t <;> rfl

/-- **Majority characterization (mixed level).** A tuple over `X_i` (level `κ`) whose type is
computed, on every test of each size `τ < λ`, by a bounded family of copies inside a level-`λ`
`A → X_i` (with `|Z| + ℵ₀` exceptions) is the tied free lift of its type over `A`. -/
theorem infra_78s_sh_majority {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {μ κ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {hκ : κ ∈ W.eligible} (hμκ : μ ≤ κ)
    {A U : W.Object μ hμ} {Xi Yi : W.Object κ hκ}
    (incl : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ U))
    (hincl : W.permitted (X := A) (Y := U) incl)
    (fa : SystemArrow K S (W.asSystem hμ A) (W.asSystem hκ Xi))
    (hfa : W.permitted (X := A) (Y := Xi) fa)
    (fu : SystemArrow K S (W.asSystem hμ U) (W.asSystem hκ Yi))
    (hfu : W.permitted (X := U) (Y := Yi) fu)
    (j : SystemArrow K S (W.asSystem hκ Xi) (W.asSystem hκ Yi))
    (hj : W.permitted (X := Xi) (Y := Yi) j)
    (hsq : SystemArrow.comp incl fu = SystemArrow.comp fa j) {N : Type u}
    (v : N → Occurrence K S (W.asSystem hμ U)) (hN : #N < μ)
    (hcop : ∀ τ, τ < μ → ∃ (κI : Type u) (fam : κI → N → Occurrence K S (W.asSystem hμ A)),
      τ + ℵ₀ < #κI ∧ #(κI × N) < μ ∧
      ∀ {ι : Type u} (Z : ι → Occurrence K S (W.asSystem hκ Xi)), #ι ≤ τ →
        #{k : κI // ¬ W.DiagramEq (X := Yi) (Y := Xi)
          (typeJoint (p := asTuple j hj (fu.mapOcc ∘ v)) Z)
          (seqJoint (fa.mapOcc ∘ fam k) Z)} ≤ #ι + ℵ₀) :
    General.IsTiedFreeMixed fa (asTuple incl hincl v) (asTuple j hj (fu.mapOcc ∘ v))
      (Equiv.refl _) := by
  classical
  intro seq ι Z Z0 hlen hιτ hιμ hmove
  have hcι : ℵ₀ ≤ #ι + ℵ₀ := le_add_self
  obtain ⟨κI, fam, hlenF, hbnd, hexc⟩ := hcop #ι hιμ
  -- "move a large-base query into A over the selected copies and over canonical approximations"
  obtain ⟨Z1, hZ1a, hZ1b⟩ := infra_78s_common_move_two hW hμκ fa hfa seq.family fam
    seq.concat_bounded hbnd Z hιμ
  have hsqv : ∀ v (x : ((W.asSystem hμ A).obj v).carrier),
      fu.onVertex v (incl.onVertex v x) = j.onVertex v (fa.onVertex v x) := fun v x =>
    DFunLike.congr_fun (congrArg (fun e => e.onVertex v) hsq) x
  have hNι : #(N ⊕ ι) < μ := by
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt (W.eligible_infinite μ hμ) hN hιμ
  -- compare the small type on `Z₀` and on `Z₁` through the canonical approximations
  obtain ⟨i, hi1, hi2⟩ := infra_78_exists_outside_two
    {i | ¬ W.DiagramEq (X := U) (Y := A)
      (typeJoint (p := asTuple incl hincl v) Z0) (seqJoint (seq.family i) Z0)}
    {i | ¬ W.DiagramEq (X := U) (Y := A)
      (typeJoint (p := asTuple incl hincl v) Z1) (seqJoint (seq.family i) Z1)}
    hcι (seq.few_exceptions Z0 hιτ) (seq.few_exceptions Z1 hιτ)
    ((add_le_add hιτ le_rfl).trans_lt hlen)
  simp only [Set.mem_ofPred_eq, not_not] at hi1 hi2
  have E1 : W.DiagramEq (X := U) (Y := U)
      (typeJoint (p := asTuple incl hincl v) Z0) (typeJoint (p := asTuple incl hincl v) Z1) := by
    have a1 := W.diagram_trans _ _ _ _ _ _ hi1 (hmove i)
    have a2 := W.diagram_trans _ _ _ _ _ _ a1 (W.diagram_symm _ _ _ _ (hZ1a i))
    exact W.diagram_trans _ _ _ _ _ _ a2 (W.diagram_symm _ _ _ _ hi2)
  -- "Choose an index outside the exception sets for the query and its moved copy."
  let Z1' : ι → Occurrence K S (W.asSystem hκ Xi) := fun b => fa.mapOcc (Z1 b)
  obtain ⟨k, hk1, hk2⟩ := infra_78_exists_outside_two
    {k : κI | ¬ W.DiagramEq (X := Yi) (Y := Xi)
      (typeJoint (p := asTuple j hj (fu.mapOcc ∘ v)) Z1') (seqJoint (fa.mapOcc ∘ fam k) Z1')}
    {k : κI | ¬ W.DiagramEq (X := Yi) (Y := Xi)
      (typeJoint (p := asTuple j hj (fu.mapOcc ∘ v)) Z) (seqJoint (fa.mapOcc ∘ fam k) Z)}
    hcι (hexc Z1' le_rfl) (hexc Z le_rfl) hlenF
  simp only [Set.mem_ofPred_eq, not_not] at hk1 hk2
  -- the small type on `Z₁`, pushed to `Y_i`, is the large type on `fa(Z₁)`
  have b1 : W.DiagramEq (X := U) (Y := Yi) (typeJoint (p := asTuple incl hincl v) Z1)
      (typeJoint (p := asTuple j hj (fu.mapOcc ∘ v)) Z1') := by
    have D := W.diagram_preserved U Yi fu hfu (typeJoint (p := asTuple incl hincl v) Z1) hNι
      (hNι.trans_le hμκ)
    refine infra_613s_diagramEq_of_eq D (fun t => rfl) ?_
    rintro (t | b)
    · rfl
    · show (⟨(Z1 b).1, fu.onVertex (Z1 b).1 (incl.onVertex (Z1 b).1 (Z1 b).2)⟩ :
        Occurrence K S (W.asSystem hκ Yi)) =
        ⟨(Z1 b).1, j.onVertex (Z1 b).1 (fa.onVertex (Z1 b).1 (Z1 b).2)⟩
      rw [hsqv]
  -- the copy `k` in `A` against its image in `X_i`
  have b2 : W.DiagramEq (X := A) (Y := Xi) (seqJoint (fam k) Z1)
      (seqJoint (fa.mapOcc ∘ fam k) Z1') := by
    have D := W.diagram_preserved A Xi fa hfa (seqJoint (fam k) Z1) hNι (hNι.trans_le hμκ)
    exact infra_613s_diagramEq_of_eq D (fun t => rfl) (fun t => by cases t <;> rfl)
  have c1 := W.diagram_trans _ _ _ _ _ _ b1 hk1
  have c2 := W.diagram_trans _ _ _ _ _ _ c1 (W.diagram_symm _ _ _ _ b2)
  have c3 := W.diagram_trans _ _ _ _ _ _ c2 (hZ1b k)
  have c4 : W.DiagramEq (X := U) (Y := Yi) (typeJoint (p := asTuple incl hincl v) Z1)
      (typeJoint (p := asTuple j hj (fu.mapOcc ∘ v)) Z) := by
    refine W.diagram_trans _ _ _ _ _ _ c3 (W.diagram_symm _ _ _ _ ?_)
    exact infra_613s_diagramEq_of_eq hk2 (fun t => rfl) (fun t => by cases t <;> rfl)
  -- "The actual answer therefore equals the small free evaluation."
  have c5 := W.diagram_trans _ _ _ _ _ _ E1 c4
  exact infra_613s_diagramEq_of_eq c5 (fun t => rfl) (fun t => by cases t <;> rfl)

end
end AEC
end

/-! ### From infra_78s_tied_base_mono -/
section
/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: base monotonicity of tied freeness ("Its restrictions at every later successor are then free from their preceding base")
- excerpt: aec.tex 2983 "Local character makes its type free from some X_j. Its restrictions at every later successor are then free from their preceding base"
- note: piece of `infra_78s_st_free`; general-scheme port of `infra_78_tiedFree_base_mono` (TiedLocalCharacter.lean), with Lemma 6.9 at the level as the hypothesis `Hseq` (the shape of `infra_612s_exists_seq_ge`). Proved (Dec 8): the image `g(x)` of a Lemma 6.9 sequence `x` for `q ↾ X` is an approximation sequence for `q ↾ A` (`infra_78s_tied_restrict`); a common move (`infra_613s_common_move`) compares both majorities. Not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Base monotonicity of tied freeness (any scheme).** With Lemma 6.9 at the level, if `q` over
`B` is tied free along `X → A → B` from its restriction to `X`, then it is tied free along `A → B`
from its restriction to `A`. -/
theorem infra_78s_tied_base_mono {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    (Hseq : ∀ {A : W.Object μ hμ} (q : GaloisTypeRep K S W hμ A),
        q.ν = μ → #q.idx < μ → ∀ lam, lam < μ →
        ∃ seq : ApproximationSequence q,
          lam ≤ seq.τ ∧ seq.τ + ℵ₀ < #(seq.κIndex) ∧ seq.τ < μ ∧ seq.τ = max lam ℵ₀)
    {X A B : W.Object μ hμ}
    (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ A))
    (hg : W.permitted (X := X) (Y := A) g)
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f)
    (q : GaloisTypeRep K S W hμ B) (hνμ : q.ν = μ) (hidx : #q.idx < μ)
    (h : General.IsTiedFree (SystemArrow.comp g f)
      (q.restrict (SystemArrow.comp g f) (W.comp g f hg hf)) q (Equiv.refl _)) :
    General.IsTiedFree f (q.restrict f hf) q (Equiv.refl _) := by
  classical
  have hc := infra_78s_tied_restrict g hg f hf q h
  intro seq ι Z Z0 hκ hι hιμ hmove
  obtain ⟨sX, hτlo, hκX, hτμ, -⟩ :=
    Hseq ((q.restrict f hf).restrict g hg) hνμ hidx #ι hιμ
  -- `g(x)` is an approximation sequence for `q ↾ A`.
  let b : ApproximationSequence (q.restrict f hf) :=
    { τ := sX.τ
      κIndex := sX.κIndex
      family := fun j k => g.mapOcc (sX.family j k)
      concat_bounded := sX.concat_bounded
      few_exceptions := fun {β} Y hY => by
        obtain ⟨Y0, hY0⟩ := infra_610s_ta_move hW g hg le_rfl sX Y (hY.trans_lt hτμ)
        have ht := hc sX Y Y0 hκX hY (hY.trans_lt hτμ) hY0
        refine le_trans ?_ (sX.few_exceptions Y0 hY)
        refine Cardinal.mk_le_of_injective (f := fun j => ⟨j.1, fun hgood => j.2 ?_⟩)
          (by
            intro j₁ j₂ hj
            apply Subtype.ext
            have := congrArg Subtype.val hj
            exact this)
        have e1 := W.diagram_symm _ _ _ _ ht
        have e2 := W.diagram_trans _ _ _ _ _ _ e1 hgood
        have e3 := W.diagram_trans _ _ _ _ _ _ e2 (hY0 j.1)
        exact infra_613s_diagramEq_of_eq e3 (fun t => by cases t <;> rfl) (fun t => rfl) }
  have hιX : #ι ≤ sX.τ := hτlo
  obtain ⟨Z1, hZ1a, hZ1b⟩ := infra_613s_common_move hW f hf seq b Z hιμ
  obtain ⟨Z0', hZ0'⟩ :=
    infra_610s_ta_move hW (SystemArrow.comp g f) (W.comp g f hg hf) le_rfl sX Z hιμ
  have hq := h sX Z Z0' hκX hιX hιμ hZ0'
  have hcι : ℵ₀ ≤ #ι + ℵ₀ := le_add_self
  -- Compare `q ↾ A` on `Z₀` and on `Z₁` through `seq`.
  obtain ⟨i, hi1, hi2⟩ := infra_78_exists_outside_two
    {i | ¬ W.DiagramEq (X := q.host) (Y := A)
      (typeJoint (p := q.restrict f hf) Z0) (seqJoint (seq.family i) Z0)}
    {i | ¬ W.DiagramEq (X := q.host) (Y := A)
      (typeJoint (p := q.restrict f hf) Z1) (seqJoint (seq.family i) Z1)}
    hcι (seq.few_exceptions Z0 hι) (seq.few_exceptions Z1 hι)
    ((add_le_add hι le_rfl).trans_lt hκ)
  simp only [Set.mem_ofPred_eq, not_not] at hi1 hi2
  have E1 : W.DiagramEq (X := q.host) (Y := q.host)
      (typeJoint (p := q.restrict f hf) Z0) (typeJoint (p := q.restrict f hf) Z1) := by
    have a1 := W.diagram_trans _ _ _ _ _ _ hi1 (hmove i)
    have a2 := W.diagram_trans _ _ _ _ _ _ a1 (W.diagram_symm _ _ _ _ (hZ1a i))
    exact W.diagram_trans _ _ _ _ _ _ a2 (W.diagram_symm _ _ _ _ hi2)
  -- Compare `q ↾ A` on `Z₁` with `q` on `Z` through `g(x)` and `x`.
  obtain ⟨j, hj1, hj2⟩ := infra_78_exists_outside_two
    {j | ¬ W.DiagramEq (X := q.host) (Y := A)
      (typeJoint (p := q.restrict f hf) Z1) (seqJoint (b.family j) Z1)}
    {j | ¬ W.DiagramEq (X := q.host) (Y := X)
      (typeJoint (p := (q.restrict f hf).restrict g hg) Z0') (seqJoint (sX.family j) Z0')}
    hcι (b.few_exceptions Z1 hιX) (sX.few_exceptions Z0' hιX)
    ((add_le_add hιX le_rfl).trans_lt hκX)
  simp only [Set.mem_ofPred_eq, not_not] at hj1 hj2
  have b1 := W.diagram_trans _ _ _ _ _ _ hj1 (hZ1b j)
  have b2 := W.diagram_trans _ _ _ _ _ _ b1 (W.diagram_symm _ _ _ _ (hZ0' j))
  have b3 := W.diagram_trans _ _ _ _ _ _ b2 (W.diagram_symm _ _ _ _ hj2)
  have E2 := W.diagram_trans _ _ _ _ _ _ b3 hq
  exact W.diagram_trans _ _ _ _ _ _ E1 E2

end
end AEC
end

/-! ### From infra_78s_el_inv5 -/
section
/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: invariant (5) at a limit stage — the mark stays the tied free lift over X in the union pair
- excerpt: aec.tex 2973 "At limits use the working scheme's unions; Definition 7.7 preserves the marginal invariant."
- note: piece of `infra_78s_eb_limit`; general-scheme counterpart of the single-model `infra_78_limit_invariant5` / `infra_78_matrix_limit_step_def77` (LimitStep.lean, Prop78General.lean). Pre-decomposed (Dec 8) by the two cases of the hypothesis on the mark: `infra_78s_el_inv5_fin` (finite mark) and `infra_78s_el_inv5_tied` (bounded mark with Definition 7.7); assembled sorry-free. Interpretation, not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **Invariant (5) at a union.** -/
theorem infra_78s_el_inv5 (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ κ ρ, μ ∈ T → κ ∈ T → ∀ (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible),
        μ < ρ → Order.succ ρ < κ →
        ∀ (X : W.Object μ hμ) (p : GaloisTypeRep K S W hμ X) (θ : Cardinal.{u}), ℵ₀ ≤ θ → θ < μ →
        (Finite p.idx ∨ (#p.idx ≤ θ ∧ General.ContinuityTiedAt p hκ)) → p.ν = μ →
        ∀ (seq : ApproximationSequence p) (k : (Order.succ ρ).ord.ToType), Order.IsSuccLimit k →
        ∀ (C : General.StageChain78 W hμ hκ X p seq ρ {a // a < k}) (Xu Yu : W.Object κ hκ)
          (lX : ∀ a, SystemArrow K S (W.asSystem hκ (C.st a).Xo) (W.asSystem hκ Xu))
          (lY : ∀ a, SystemArrow K S (W.asSystem hκ (C.st a).Yo) (W.asSystem hκ Yu))
          (ju : SystemArrow K S (W.asSystem hκ Xu) (W.asSystem hκ Yu))
          (hlX : ∀ a, W.permitted (X := (C.st a).Xo) (Y := Xu) (lX a))
          (hlY : ∀ a, W.permitted (X := (C.st a).Yo) (Y := Yu) (lY a))
          (hju : W.permitted (X := Xu) (Y := Yu) ju),
          (∀ a b (h : a ≤ b), SystemArrow.comp (C.arr a b h).fX (lX b) = lX a) →
          (∀ a b (h : a ≤ b), SystemArrow.comp (C.arr a b h).fY (lY b) = lY a) →
          (∀ a, SystemArrow.comp (C.st a).j (lY a) = SystemArrow.comp (lX a) ju) →
          (∀ x : Occurrence K S (W.asSystem hκ Xu), ∃ a y, (lX a).mapOcc y = x) →
          ∀ a0, General.IsTiedFreeMixed (SystemArrow.comp (C.st a0).ι (lX a0)) p
            (asTuple ju hju ((lY a0).mapOcc ∘ (C.st a0).b)) (Equiv.refl _) := by
  obtain ⟨T1, h1, H1⟩ := infra_78s_el_inv5_fin W hW T5 hT5 Cl
  obtain ⟨T2, h2, H2⟩ := infra_78s_el_inv5_tied W hW T5 hT5 Cl
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  intro μ κ ρ hμT hκT hμ hκ hμρ hρκ X p θ hθ hθμ hp
  rcases hp with hp | hp
  · exact H1 μ κ ρ hμT.1 hκT.1 hμ hκ hμρ hρκ X p θ hθ hθμ hp
  · exact H2 μ κ ρ hμT.2 hκT.2 hμ hκ hμρ hρκ X p θ hθ hθμ hp

end
end AEC
end

/-! ### From infra_78s_el_galois -/
section
/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the mark keeps realizing p at a limit stage — the Galois type of b over X is unchanged when the pair X_a ≤ Y_a is moved into the union pair
- excerpt: aec.tex 2948 "with a single fixed b in all the upper objects"; 2944 "a realization b of the free lift of p"
- note: piece of `infra_78s_eb_limit`; the diagrams over small queries in X are preserved by the leg Y_a → Y_∞ (`infra_78s_es_galois`). Proved (Dec 8): the stage's mark type gives the diagrams of p over small queries (`infra_612s_dEq_of_sameGalois`), the leg preserves them (`diagram_preserved`), and `infra_78s_es_galois` concludes. Not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **The mark type at a union.** -/
theorem infra_78s_el_galois (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ κ, μ ∈ T → κ ∈ T → μ < κ → ∀ (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible)
        {X : W.Object μ hμ} (p : GaloisTypeRep K S W hμ X), p.ν = μ → #p.idx < μ →
        ∀ {X0 Y0 Xu Yu : W.Object κ hκ}
          (ι0 : SystemArrow K S (W.asSystem hμ X) (W.asSystem hκ X0))
          (hι0 : W.permitted (X := X) (Y := X0) ι0)
          (j0 : SystemArrow K S (W.asSystem hκ X0) (W.asSystem hκ Y0))
          (hj0 : W.permitted (X := X0) (Y := Y0) j0)
          (b0 : p.idx → Occurrence K S (W.asSystem hκ Y0))
          (lX : SystemArrow K S (W.asSystem hκ X0) (W.asSystem hκ Xu))
          (hlX : W.permitted (X := X0) (Y := Xu) lX)
          (lY : SystemArrow K S (W.asSystem hκ Y0) (W.asSystem hκ Yu))
          (hlY : W.permitted (X := Y0) (Y := Yu) lY)
          (ju : SystemArrow K S (W.asSystem hκ Xu) (W.asSystem hκ Yu))
          (hju : W.permitted (X := Xu) (Y := Yu) ju),
          SystemArrow.comp j0 lY = SystemArrow.comp lX ju →
          SameGaloisType p ((asTuple j0 hj0 b0).restrict ι0 hι0) (Equiv.refl _) (Equiv.refl _) →
          SameGaloisType p ((asTuple ju hju (lY.mapOcc ∘ b0)).restrict (SystemArrow.comp ι0 lX)
            (W.comp _ _ hι0 hlX)) (Equiv.refl _) (Equiv.refl _) := by
  obtain ⟨T, hT, H⟩ := infra_78s_es_galois W hW T5 hT5
  refine ⟨T, hT, ?_⟩
  intro μ κ hμT hκT hμκ hμ hκ X p hν hpμ X0 Y0 Xu Yu ι0 hι0 j0 hj0 b0 lX hlX lY hlY ju hju hsq hg
  have hsqv : ∀ v x, lY.onVertex v (j0.onVertex v x) = ju.onVertex v (lX.onVertex v x) :=
    fun v x => DFunLike.congr_fun (congrArg (fun e => e.onVertex v) hsq) x
  refine H μ κ hμT hκT hμκ hμ p ((asTuple ju hju (lY.mapOcc ∘ b0)).restrict
    (SystemArrow.comp ι0 lX) (W.comp _ _ hι0 hlX)) (Equiv.refl _) hν rfl hpμ (fun {β} Z hβ => ?_)
  have hκ0 := W.eligible_infinite κ hκ
  have hs : #(p.idx ⊕ β) < κ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hκ0 (hpμ.trans hμκ) (hβ.trans hμκ)
  have D1 := infra_612s_dEq_of_sameGalois hg Z hpμ hβ
  have D2 := W.diagram_preserved Y0 Yu lY hlY
    (alignJoint (Equiv.refl _) (typeJoint (p := (asTuple j0 hj0 b0).restrict ι0 hι0) Z)) hs hs
  have D3 := W.diagram_trans _ _ _ _ _ _ D1 D2
  refine infra_613s_diagramEq_of_eq D3 (fun t => ?_) (fun t => ?_)
  · rcases t with t | t <;> rfl
  · rcases t with t | t
    · rfl
    · show (⟨(Z t).1, lY.onVertex (Z t).1 (j0.onVertex (Z t).1 (ι0.onVertex (Z t).1 (Z t).2))⟩ :
          Occurrence K S (W.asSystem hκ Yu)) =
        ⟨(Z t).1, ju.onVertex (Z t).1 (lX.onVertex (Z t).1 (ι0.onVertex (Z t).1 (Z t).2))⟩
      rw [hsqv]

end
end AEC
end

/-! ### From infra_78s_en_seed -/
section
/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the seed (X_0, Y_0 and the mark b)
- excerpt: aec.tex 2942 "Extend X by a presentation arrow to a level-κ object X_0, and choose Y_0 ≥ X_0 containing a realization b of the free lift of p."
- note: piece of `infra_78s_engine` (input of `infra_78s_en_build`); general-scheme counterpart of SeedStage.lean. Interpretation: `p` is at `X`'s level (`p.ν = λ`, Section 7 preamble 2802 "All objects and extensions in a displayed type are at one eligible level"). Assembled (Dec 8) from `infra_78s_es_present` (the presentation arrow X → X_0, Definition 5.2(2)), Theorem 6.10 existence across levels (`infra_610s_exist`, aec.tex 2710 "There is a specified actual type p_B over B, called its free lift, extending p") and `infra_78s_es_galois` (the realization has the type p over X). Interpretation (not a repair): "a realization b of the free lift of p" is the tied free lift (`General.IsTiedFreeMixed`) realized in Y_0 ≥ X_0, with tp(b/X) = p.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **The seed.** At the levels of an eligible subclass, a level-`λ` `X` has a presentation arrow
`X → X_0` to a level-`κ` object and `X_0 ≤ Y_0` containing a realization `b` of the tied free lift
of `p`. -/
theorem infra_78s_en_seed {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ κ, μ ∈ T → κ ∈ T → μ < κ → ∀ (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible)
        (X : W.Object μ hμ) (p : GaloisTypeRep K S W hμ X), #p.idx < μ → p.ν = μ →
        ∃ (X0 Y0 : W.Object κ hκ)
          (ι0 : SystemArrow K S (W.asSystem hμ X) (W.asSystem hκ X0))
          (hι0 : W.permitted (X := X) (Y := X0) ι0)
          (j0 : SystemArrow K S (W.asSystem hκ X0) (W.asSystem hκ Y0))
          (hj0 : W.permitted (X := X0) (Y := Y0) j0)
          (b0 : p.idx → Occurrence K S (W.asSystem hκ Y0)),
          SameGaloisType p ((asTuple j0 hj0 b0).restrict ι0 hι0) (Equiv.refl _) (Equiv.refl _) ∧
          General.IsTiedFreeMixed ι0 p (asTuple j0 hj0 b0) (Equiv.refl _) := by
  obtain ⟨Te, he, Hex⟩ := infra_610s_exist W hW T5 hT5
  obtain ⟨Tg, hg, Hg⟩ := infra_78s_es_galois W hW T5 hT5
  refine ⟨Te ∩ Tg, he.inter hg, ?_⟩
  rintro μ κ ⟨me, mg⟩ ⟨ke, kg⟩ hμκ hμ hκ X p hidx hpν
  -- "Extend X by a presentation arrow to a level-κ object X_0"
  obtain ⟨X0, ι0, hι0⟩ := infra_78s_es_present W hW hμ hκ hμκ.le X
  -- "choose Y_0 ≥ X_0 containing a realization b of the free lift of p" (Theorem 6.10)
  obtain ⟨qB, eB, hqν, hD, hT⟩ := Hex μ κ me ke hμ hκ hμκ.le ι0 hι0 p hpν hidx
  rcases qB with ⟨ν', hν', host, incl, hincl, idx, val⟩
  dsimp only at hqν eB hD hT
  subst hqν
  refine ⟨X0, host, ι0, hι0, incl, hincl, fun a => val (eB a), ?_, ?_⟩
  · -- the free lift extends p: the mark has the type p over X
    apply Hg μ ν' mg kg hμκ hμ p ((asTuple incl hincl (fun a => val (eB a))).restrict ι0 hι0)
      (Equiv.refl _) hpν rfl hidx
    intro β Z hβ
    refine infra_79s_dEq_transport (hD Z hβ) (Equiv.refl _) (fun _ => rfl) ?_
    rintro (k | x) <;> rfl
  · exact hT

end
end AEC
end

/-! ### From infra_78s_shrink -/
section
/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: shrink — level-λ pair A ≤ U inside X_i ≤ Y_i containing I_p and b, with freeness and
  isolation transferred to A
- excerpt: aec.tex 2985-2999 "We next shrink, and this step must preserve freeness for the tuples
  on which isolation will be transferred. Construct increasing pairs ... A = ⋃_{α<θ^+} A_α,
  U = ⋃_{α<θ^+} U_α. Because λ is strong limit and θ < λ, we have θ^+ < λ. Both unions are
  level-λ objects, and the common upper bound clause gives A ≤ U. Let c have length at most θ in
  U. ... The majority characterization of free extension now says that
  tp(b, c/X_i) = tp(b, c/A)^fr_{X_i}. ... The large type is isolated by the choice of i. Its
  uniform fragment has size at most h(|b,c| + ℵ_0) < λ, so Lemma 7.6 gives isolation over A."
- note: piece of `infra_78s_pair`; general-scheme counterpart of `infra_78_isolation_over_A`
  (ThetaShrink.lean, IsolationTransfer.lean). Assembled (Dec 8) from `infra_78s_sh_build` (the θ⁺-chain
  of pairs and its union, with bounded copies inside A) and `infra_78s_sh_majority` (the majority
  characterization). The isolation over X_i is the choice of the stage (2999 "The large type is
  isolated by the choice of i"); the transfer to A by Lemma 7.6 is done downstream
  (`general_proposition_7_8_scheme`).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Shrink.** -/
theorem infra_78s_shrink {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (κ ρ : Cardinal.{u}) (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible),
        μ < ρ → ρ ^ μ = ρ → Order.succ ρ < κ →
        ∀ (X : W.Object μ hμ) (p : GaloisTypeRep K S W hμ X) (θ : Cardinal.{u}), ℵ₀ ≤ θ → θ < μ →
        #p.idx ≤ θ →
        ∀ (seq : ApproximationSequence p) (M : General.Matrix78 W hμ hκ X p seq ρ) i,
          μ < General.stageCof78 i → M.Req1 i → M.Req2 i → M.Isolated i →
          ∃ (A U : W.Object μ hμ)
            (incl : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ U))
            (hincl : W.permitted (X := A) (Y := U) incl)
            (fa : SystemArrow K S (W.asSystem hμ A) (W.asSystem hκ (M.Xs i)))
            (hfa : W.permitted (X := A) (Y := M.Xs i) fa)
            (fu : SystemArrow K S (W.asSystem hμ U) (W.asSystem hκ (M.Ys i)))
            (hfu : W.permitted (X := U) (Y := M.Ys i) fu)
            (b : p.idx → Occurrence K S (W.asSystem hμ U)),
            SystemArrow.comp incl fu = SystemArrow.comp fa (M.j i) ∧
            (∀ a k, ∃ y, fa.mapOcc y = (M.ι i).mapOcc (seq.family a k)) ∧
            (∀ a, fu.mapOcc (b a) = M.b i a) ∧
            ∀ {J : Type u} (c : J → Occurrence K S (W.asSystem hμ U)), #J ≤ θ →
              SameGaloisType (asTuple incl hincl (seqJoint b c))
                ((asTuple (M.j i) (M.j_arrow i) (fu.mapOcc ∘ seqJoint b c)).restrict fa hfa)
                (Equiv.refl _) (Equiv.refl _) ∧
              General.IsTiedFreeMixed fa (asTuple incl hincl (seqJoint b c))
                (asTuple (M.j i) (M.j_arrow i) (fu.mapOcc ∘ seqJoint b c)) (Equiv.refl _) ∧
              IsRelativelyIsolated (uIdx := p.idx) (cIdx := J)
                (asTuple (M.j i) (M.j_arrow i) (fu.mapOcc ∘ seqJoint b c)) (Equiv.refl _) := by
  obtain ⟨Tb, hb, Hb⟩ := infra_78s_sh_build W hW T5 hT5
  refine ⟨Tb, hb, ?_⟩
  intro μ hμT κ ρ hμ hκ hμρ hpow hρκ X p θ hθ hθμ hpθ seq M i hi h1 h2 hiso
  obtain ⟨A, U, incl, hincl, fa, hfa, fu, hfu, b, hsq, hanch, hbm, hrange, hcop⟩ :=
    Hb μ hμT κ ρ hμ hκ hμρ hpow hρκ X p θ hθ hθμ hpθ seq M i hi h1 h2
  have hμκ : μ ≤ κ := hμρ.le.trans ((Order.le_succ ρ).trans hρκ.le)
  refine ⟨A, U, incl, hincl, fa, hfa, fu, hfu, b, hsq, hanch, hbm, fun {J} c hJ => ⟨?_, ?_, ?_⟩⟩
  · -- the type over A is the restriction of the type over X_i (A ≤ U inside X_i ≤ Y_i)
    refine ⟨κ, hκ, M.Ys i, fu, SystemArrow.refl _, hfu,
      W.structural_iso _ _ _ (W.isStructIso_refl _), fun v => ?_, fun t => rfl⟩
    exact congrArg (fun e => e.onVertex v) hsq
  · -- "tp(b, c/X_i) = tp(b, c/A)^fr_{X_i}"
    have hN : #(p.idx ⊕ J) < μ := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      exact (Cardinal.add_le_of_le hθ hpθ hJ).trans_lt hθμ
    exact infra_78s_sh_majority hW hμκ incl hincl fa hfa fu hfu (M.j i) (M.j_arrow i) hsq
      (seqJoint b c) hN (hcop c hJ)
  · -- "The large type is isolated by the choice of i."
    have hd := hiso (fu.mapOcc ∘ c) (hJ.trans hθμ.le) (fun a => hrange ⟨_, rfl⟩)
    have heq : seqJoint (M.b i) (fu.mapOcc ∘ c) = fu.mapOcc ∘ seqJoint b c := by
      funext t
      rcases t with a | t
      · exact (hbm a).symm
      · rfl
    simp only [General.Matrix78.joint] at hd
    rw [heq] at hd
    exact hd

end
end AEC
end

/-! ### From infra_78s_st_free -/
section
/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: eventual freeness of a fixed list along the matrix (local character in the final union)
- excerpt: aec.tex 2983 "In the final union, the tuple (b, d) has length at most λ < ρ^+. Local character makes its type free from some X_j. Its restrictions at every later successor are then free from their preceding base"
- note: piece of `infra_78s_stage`; general-scheme counterpart of `infra_78_matrix_eventually_free` (IsolatedStage.lean): Proposition 6.13 (`infra_613s_local`) on the whole ρ⁺-chain, then base monotonicity and restriction. The level κ is drawn from an eligible subclass (local character and Lemma 6.9 at κ). Proved (Dec 8): the final union (`infra_78s_st_union`) as a `LevelKChain`, `infra_613s_local`, `infra_78s_tied_base_mono`, `infra_78s_tied_restrict`, and the reading of the type over `X_k` in `Y_k` (right/left congruence, `infra_79s_tiedFreeMixed_*_congr`). Not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Tied freeness depends on the arrow only through its value. -/
theorem infra_78s_tied_arrow_congr {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A B : W.Object μ hμ}
    {f f' : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B)}
    (hf : W.permitted (X := A) (Y := B) f) (hf' : W.permitted (X := A) (Y := B) f')
    (q : GaloisTypeRep K S W hμ B) (heq : f = f')
    (h : General.IsTiedFree f (q.restrict f hf) q (Equiv.refl _)) :
    General.IsTiedFree f' (q.restrict f' hf') q (Equiv.refl _) := by
  subst heq; exact h

/-- Tied freeness over `X_i → X_k` moves along an arrow of hosts `Y_k → Y` commuting over `X_k`
(the same type over `X_k`, read in the final union or in `Y_k`). -/
theorem infra_78s_tied_host_pull {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {κ : Cardinal.{u}} {hκ : κ ∈ W.eligible}
    {Xi Xk Yk Xu Yu : W.Object κ hκ}
    (f : SystemArrow K S (W.asSystem hκ Xi) (W.asSystem hκ Xk))
    (hf : W.permitted (X := Xi) (Y := Xk) f)
    (jk : SystemArrow K S (W.asSystem hκ Xk) (W.asSystem hκ Yk))
    (hjk : W.permitted (X := Xk) (Y := Yk) jk)
    (lXk : SystemArrow K S (W.asSystem hκ Xk) (W.asSystem hκ Xu))
    (hlXk : W.permitted (X := Xk) (Y := Xu) lXk)
    (lYk : SystemArrow K S (W.asSystem hκ Yk) (W.asSystem hκ Yu))
    (hlYk : W.permitted (X := Yk) (Y := Yu) lYk)
    (ju : SystemArrow K S (W.asSystem hκ Xu) (W.asSystem hκ Yu))
    (hju : W.permitted (X := Xu) (Y := Yu) ju)
    (hsq : SystemArrow.comp jk lYk = SystemArrow.comp lXk ju) {I : Type u}
    (V : I → Occurrence K S (W.asSystem hκ Yk)) (hI : #I < κ)
    (h : General.IsTiedFree f
      (((asTuple ju hju (lYk.mapOcc ∘ V)).restrict lXk hlXk).restrict f hf)
      ((asTuple ju hju (lYk.mapOcc ∘ V)).restrict lXk hlXk) (Equiv.refl _)) :
    General.IsTiedFree f ((asTuple jk hjk V).restrict f hf) (asTuple jk hjk V)
      (Equiv.refl _) := by
  classical
  have hsqv : ∀ v (x : ((W.asSystem hκ Xk).obj v).carrier),
      lYk.onVertex v (jk.onVertex v x) = ju.onVertex v (lXk.onVertex v x) := fun v x =>
    DFunLike.congr_fun (congrArg (fun e => e.onVertex v) hsq) x
  -- right congruence: the type over `X_k` read in `Y_k`
  have hS : SameGaloisType ((asTuple ju hju (lYk.mapOcc ∘ V)).restrict lXk hlXk)
      (asTuple jk hjk V) (Equiv.refl _) (Equiv.refl _) := by
    refine ⟨κ, hκ, Yu, SystemArrow.refl _, lYk,
      W.structural_iso Yu Yu _ (W.isStructIso_refl Yu), hlYk, fun v => ?_, fun t => rfl⟩
    ext x
    exact (hsqv v x).symm
  have h' : General.IsTiedFreeMixed f
      (((asTuple ju hju (lYk.mapOcc ∘ V)).restrict lXk hlXk).restrict f hf)
      ((asTuple ju hju (lYk.mapOcc ∘ V)).restrict lXk hlXk) (Equiv.refl _) := h
  have hR := infra_79s_tiedFreeMixed_right_congr
    (q := ((asTuple ju hju (lYk.mapOcc ∘ V)).restrict lXk hlXk).restrict f hf)
    (qB := (asTuple ju hju (lYk.mapOcc ∘ V)).restrict lXk hlXk) (qB' := asTuple jk hjk V)
    f (Equiv.refl _) (Equiv.refl _) h' hS hI (le_refl κ) (le_refl κ)
  -- left congruence: the restricted types agree on small tests (`lYk` preserves diagrams)
  have hL := infra_79s_tiedFreeMixed_left_congr
    (q := ((asTuple ju hju (lYk.mapOcc ∘ V)).restrict lXk hlXk).restrict f hf)
    (q' := (asTuple jk hjk V).restrict f hf) (qB := asTuple jk hjk V)
    f ((Equiv.refl _).trans (Equiv.refl _)) (Equiv.refl _) hR (fun {β} Z hβ => by
      have hs : #(I ⊕ β) < κ := by
        rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
        exact Cardinal.add_lt_of_lt (W.eligible_infinite κ hκ) hI hβ
      have D := W.diagram_preserved Yk Yu lYk hlYk
        (typeJoint (p := (asTuple jk hjk V).restrict f hf) Z) hs hs
      refine infra_613s_diagramEq_of_eq D (fun t => rfl) ?_
      rintro (t | b)
      · rfl
      · show (⟨(Z b).1, lYk.onVertex (Z b).1 (jk.onVertex (Z b).1 (f.onVertex (Z b).1 (Z b).2))⟩ :
          Occurrence K S (W.asSystem hκ Yu)) =
          ⟨(Z b).1, ju.onVertex (Z b).1 (lXk.onVertex (Z b).1 (f.onVertex (Z b).1 (Z b).2))⟩
        rw [hsqv])
  have key : ∀ e' : I ≃ I, e' = Equiv.refl _ →
      General.IsTiedFreeMixed f ((asTuple jk hjk V).restrict f hf) (asTuple jk hjk V) e' →
      General.IsTiedFree f ((asTuple jk hjk V).restrict f hf) (asTuple jk hjk V) (Equiv.refl _) := by
    rintro e' rfl h'
    exact h'
  exact key _ (by ext t; rfl) hL

/-- **Eventual freeness along the matrix.** A list `v` of length `≤ λ` in `Y_j`, joined with the
mark and moved to `Y_k`, is tied free over `X_i → X_k` for all `j* ≤ i ≤ k` (some `j*`). -/
theorem infra_78s_st_free {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ (μ κ ρ : Cardinal.{u}) (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible), κ ∈ T →
        ℵ₀ ≤ μ → μ < ρ → Order.succ ρ < κ →
        ∀ (X : W.Object μ hμ) (p : GaloisTypeRep K S W hμ X) (seq : ApproximationSequence p)
          (M : General.Matrix78 W hμ hκ X p seq ρ), #p.idx < μ →
        ∀ (j : (Order.succ ρ).ord.ToType) {I : Type u}
          (v : I → Occurrence K S (W.asSystem hκ (M.Ys j))), #I ≤ μ →
        ∃ jstar : (Order.succ ρ).ord.ToType, ∀ (i k : (Order.succ ρ).ord.ToType) (hji : j ≤ i),
          jstar ≤ i → ∀ hik : i ≤ k,
          General.IsTiedFree (M.stX i k hik)
            ((asTuple (M.j k) (M.j_arrow k)
              ((M.stY j k (hji.trans hik)).mapOcc ∘ seqJoint (M.b j) v)).restrict
              (M.stX i k hik) (M.stX_arrow i k hik))
            (asTuple (M.j k) (M.j_arrow k)
              ((M.stY j k (hji.trans hik)).mapOcc ∘ seqJoint (M.b j) v))
            (Equiv.refl _) := by
  classical
  obtain ⟨T1, h1, Hloc⟩ := infra_613s_local W hW T5 hT5
  obtain ⟨T2, h2, Hseq⟩ := infra_69s_exists_seq W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  rintro μ κ ρ hμ hκ ⟨hκ1, hκ2⟩ hμ0 hμρ hρκ X p seq M hp j I v hI
  have hρ : ℵ₀ ≤ ρ := hμ0.trans hμρ.le
  have hμκ : μ < κ := hμρ.trans ((Order.lt_succ_of_not_isMax (not_isMax ρ)).trans hρκ)
  obtain ⟨Xu, Yu, lX, lY, ju, hlX, hlY, hju, hlXc, hlYc, hsq, hcov⟩ :=
    infra_78s_st_union hW hρ hρκ M
  -- the whole `ρ⁺`-chain of bases, with union `X_∞`
  let C : General.LevelKChain W hκ :=
    { δ := (Order.succ ρ).ord
      hlim := ⟨by simp, Cardinal.isSuccLimit_ord (hρ.trans (Order.le_succ ρ))⟩
      obj := fun α hα => M.Xs (Ordinal.ToType.mk ⟨α, hα⟩)
      le := fun hα hβ h => M.stX _ _ (Ordinal.ToType.mk.le_iff_le.2
        (show (⟨_, hα⟩ : Set.Iio (Order.succ ρ).ord) ≤ ⟨_, hβ⟩ from h))
      le_arrow := fun _ _ _ => M.stX_arrow _ _ _
      le_comp := fun _ _ _ _ _ => M.stX_comp _ _ _ _ _
      unionObj := Xu
      toUnion := fun α hα => lX _
      toUnion_arrow := fun _ _ => hlX _
      toUnion_comp := fun _ _ _ => hlXc _ _ _
      joint := fun x => by
        obtain ⟨i, y, hy⟩ := hcov x
        obtain ⟨⟨α, hα⟩, rfl⟩ := Ordinal.ToType.mk.surjective i
        exact ⟨α, hα, y, hy⟩ }
  -- "In the final union, the tuple (b, d) has length at most λ < ρ^+."
  let q : GaloisTypeRep K S W hκ C.unionObj := asTuple ju hju ((lY j).mapOcc ∘ seqJoint (M.b j) v)
  have hqμ : #q.idx ≤ μ := by
    show #(p.idx ⊕ I) ≤ μ
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_le_of_le hμ0 hp.le hI
  have hqκ : #q.idx < κ := hqμ.trans_lt hμκ
  have hcof : #q.idx < C.δ.cof := by
    show #q.idx < (Order.succ ρ).ord.cof
    rw [(Cardinal.isRegular_succ hρ).cof_ord]
    exact (hqμ.trans hμρ.le).trans_lt (Order.lt_succ_of_not_isMax (not_isMax ρ))
  -- "Local character makes its type free from some X_j."
  obtain ⟨jo, hjo, hF⟩ := Hloc κ hκ1 hκ C q rfl hqκ hcof
  refine ⟨Ordinal.ToType.mk ⟨jo, hjo⟩, ?_⟩
  intro i k hji hsi hik
  obtain ⟨⟨io, hio⟩, rfl⟩ := Ordinal.ToType.mk.surjective i
  obtain ⟨⟨ko, hko⟩, rfl⟩ := Ordinal.ToType.mk.surjective k
  have hjoi : jo ≤ io := Ordinal.ToType.mk.le_iff_le.1 hsi
  have hiok : io ≤ ko := Ordinal.ToType.mk.le_iff_le.1 hik
  have hS : ∀ {A : W.Object κ hκ} (q' : GaloisTypeRep K S W hκ A),
      q'.ν = κ → #q'.idx < κ → ∀ lam, lam < κ →
      ∃ seq : ApproximationSequence q',
        lam ≤ seq.τ ∧ seq.τ + ℵ₀ < #(seq.κIndex) ∧ seq.τ < κ ∧ seq.τ = max lam ℵ₀ :=
    fun q' => Hseq κ hκ2 hκ q'
  -- "Its restrictions at every later successor are then free from their preceding base"
  have e1 := infra_78s_tied_arrow_congr (C.toUnion_arrow jo hjo)
    (W.comp _ _ (C.le_arrow hjo hio hjoi) (C.toUnion_arrow io hio)) q
    (C.toUnion_comp hjo hio hjoi).symm hF
  have e2 := infra_78s_tied_base_mono hW hS (C.le hjo hio hjoi) (C.le_arrow hjo hio hjoi)
    (C.toUnion io hio) (C.toUnion_arrow io hio) q rfl hqκ e1
  have e3 := infra_78s_tied_arrow_congr (C.toUnion_arrow io hio)
    (W.comp _ _ (C.le_arrow hio hko hiok) (C.toUnion_arrow ko hko)) q
    (C.toUnion_comp hio hko hiok).symm e2
  have e4 := infra_78s_tied_restrict (C.le hio hko hiok) (C.le_arrow hio hko hiok)
    (C.toUnion ko hko) (C.toUnion_arrow ko hko) q e3
  -- read the type over `X_k` in `Y_k`
  have hV : (lY j).mapOcc ∘ seqJoint (M.b j) v =
      (lY _).mapOcc ∘ ((M.stY j _ (hji.trans hik)).mapOcc ∘ seqJoint (M.b j) v) := by
    funext t
    simp only [Function.comp_apply]
    rw [← SystemArrow.mapOcc_comp, hlYc]
  have hI' : #(p.idx ⊕ I) < κ := hqκ
  refine infra_78s_tied_host_pull (M.stX _ _ hik) (M.stX_arrow _ _ hik) (M.j _) (M.j_arrow _)
    (lX _) (hlX _) (lY _) (hlY _) ju hju (hsq _) _ hI' ?_
  rw [← hV]
  exact e4

end
end AEC
end

/-! ### From infra_78s_eb_limit -/
section
/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the limit step of the recursion — the union of a chain of stages below a limit stage is a stage (unions of the pairs and of the bookkeeping sets, invariant (5) preserved)
- excerpt: aec.tex 2973-2975 "At limits use the working scheme's unions; Definition 7.7 preserves the marginal invariant. All these unions have size κ, since ρ^+ < κ."
- note: piece of `infra_78s_eb_matrix`; general-scheme counterpart of the single-model LimitStep / `infra_78_limSpec_exists`. The levels are drawn from an eligible subclass (unions and Definition 7.7 at κ). Pre-decomposed (Dec 8) into `infra_78s_el_cocone` (the union pair), `infra_78s_el_galois` (the mark type) and `infra_78s_el_inv5` (invariant (5)); the union stage (R_∞ = ⋃ R_a, S_∞ = ⋃ S_a, |·| ≤ |k|·ρ = ρ) is assembled here sorry-free. Interpretation, not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **The limit step.** -/
theorem infra_78s_eb_limit (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ κ ρ, μ ∈ T → κ ∈ T → ∀ (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible),
        μ < ρ → Order.succ ρ < κ →
        ∀ (X : W.Object μ hμ) (p : GaloisTypeRep K S W hμ X) (θ : Cardinal.{u}), ℵ₀ ≤ θ → θ < μ →
        (Finite p.idx ∨ (#p.idx ≤ θ ∧ General.ContinuityTiedAt p hκ)) → p.ν = μ →
        ∀ (seq : ApproximationSequence p) (k : (Order.succ ρ).ord.ToType), Order.IsSuccLimit k →
        ∀ C : General.StageChain78 W hμ hκ X p seq ρ {a // a < k},
          ∃ u, ∃ g : ∀ a, General.StageArr78 (C.st a) u, General.IsUnion78 C u g := by
  obtain ⟨T1, h1, HG⟩ := infra_78s_el_galois W hW T5 hT5
  obtain ⟨T2, h2, HI⟩ := infra_78s_el_inv5 W hW T5 hT5 Cl
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  intro μ κ ρ hμT hκT hμ hκ hμρ hρκ X p θ hθ hθμ hp hν seq k hk C
  classical
  have hμ0 : ℵ₀ ≤ μ := W.eligible_infinite μ hμ
  have hρ : ℵ₀ ≤ ρ := hμ0.trans hμρ.le
  have hμκ : μ < κ := hμρ.trans ((Order.lt_succ_of_not_isMax (not_isMax ρ)).trans hρκ)
  have hpμ : #p.idx < μ := by
    rcases hp with hfin | ⟨hle, -⟩
    · exact (Cardinal.lt_aleph0_of_finite _).trans_le hμ0
    · exact hle.trans_lt hθμ
  obtain ⟨Xu, Yu, lX, lY, ju, hlX, hlY, hju, hlXc, hlYc, hsq, hcX, hcY⟩ :=
    infra_78s_el_cocone hW hρ hρκ hk C
  obtain ⟨a0⟩ : Nonempty {a // a < k} := by
    obtain ⟨a, ha⟩ := not_isMin_iff.1 hk.not_isMin
    exact ⟨⟨a, ha⟩⟩
  have eY : ∀ a b (h : a ≤ b) y, (lY a).mapOcc y = (lY b).mapOcc ((C.arr a b h).fY.mapOcc y) :=
    fun a b h y => by rw [← hlYc a b h]; rfl
  have hιc : ∀ a, SystemArrow.comp (C.st a).ι (lX a) = SystemArrow.comp (C.st a0).ι (lX a0) := by
    intro a
    have h1 : ∀ c (h : c ≤ max a a0), SystemArrow.comp (C.st c).ι (lX c) =
        SystemArrow.comp (C.st (max a a0)).ι (lX (max a a0)) := by
      intro c h
      rw [← hlXc c _ h, ← SystemArrow.comp_assoc, (C.arr c _ h).ι_comp]
    rw [h1 a (le_max_left _ _), h1 a0 (le_max_right _ _)]
  have hbc : ∀ a x, (lY a).mapOcc ((C.st a).b x) = (lY a0).mapOcc ((C.st a0).b x) := by
    intro a x
    have h1 : ∀ c (h : c ≤ max a a0), (lY c).mapOcc ((C.st c).b x) =
        (lY (max a a0)).mapOcc ((C.st (max a a0)).b x) := by
      intro c h
      rw [eY c _ h, ← (C.arr c _ h).b_comp]
    rw [h1 a (le_max_left _ _), h1 a0 (le_max_right _ _)]
  -- "All these unions have size κ, since ρ^+ < κ"; the bookkeeping unions have size ≤ |k|·ρ = ρ
  have hkc : #{a // a < k} ≤ ρ := by
    have h := Cardinal.mk_Iio_lt k (by rw [mk_ord_toType, Ordinal.type_toType])
    rw [mk_ord_toType] at h
    exact Order.lt_succ_iff.1 h
  let R : Set (Occurrence K S (W.asSystem hκ Xu)) := ⋃ a, (lX a).mapOcc '' (C.st a).R
  let Sb : Set (Occurrence K S (W.asSystem hκ Yu)) := ⋃ a, (lY a).mapOcc '' (C.st a).Sb
  have hRc : #R ≤ ρ := (Cardinal.mk_iUnion_le _).trans (Cardinal.mul_le_of_le hρ hkc
    (ciSup_le' fun a => Cardinal.mk_image_le.trans (C.st a).R_card))
  have hSc : #Sb ≤ ρ := (Cardinal.mk_iUnion_le _).trans (Cardinal.mul_le_of_le hρ hkc
    (ciSup_le' fun a => Cardinal.mk_image_le.trans (C.st a).S_card))
  let u : General.Stage78 W hμ hκ X p seq ρ :=
    { Xo := Xu
      Yo := Yu
      j := ju
      j_arrow := hju
      ι := SystemArrow.comp (C.st a0).ι (lX a0)
      ι_arrow := W.comp _ _ (C.st a0).ι_arrow (hlX a0)
      b := (lY a0).mapOcc ∘ (C.st a0).b
      R := R
      Sb := Sb
      R_card := hRc
      S_card := hSc
      R_sub_S := by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨a, y, hy, rfl⟩ := Set.mem_iUnion.1 hx
        refine Set.mem_iUnion.2 ⟨a, (C.st a).j.mapOcc y, (C.st a).R_sub_S ⟨y, hy, rfl⟩, ?_⟩
        show (SystemArrow.comp (C.st a).j (lY a)).mapOcc y = _
        rw [hsq]; rfl
      anchors := fun x i => Set.mem_iUnion.2 ⟨a0, _, (C.st a0).anchors x i, rfl⟩
      b_mem := fun x => Set.mem_iUnion.2 ⟨a0, _, (C.st a0).b_mem x, rfl⟩
      mark_type := HG μ κ hμT.1 hκT.1 hμκ hμ hκ p hν hpμ (C.st a0).ι (C.st a0).ι_arrow
        (C.st a0).j (C.st a0).j_arrow (C.st a0).b (lX a0) (hlX a0) (lY a0) (hlY a0) ju hju (hsq a0)
        (C.st a0).mark_type
      inv5 := HI μ κ ρ hμT.2 hκT.2 hμ hκ hμρ hρκ X p θ hθ hθμ hp hν seq k hk C Xu Yu lX lY ju
        hlX hlY hju hlXc hlYc hsq hcX a0 }
  let g : ∀ a, General.StageArr78 (C.st a) u := fun a =>
    { fX := lX a
      fY := lY a
      hfX := hlX a
      hfY := hlY a
      sq := (hsq a).symm
      ι_comp := hιc a
      b_comp := fun x => (hbc a x).symm
      R_mono := fun x hx => Set.mem_iUnion.2 ⟨a, hx⟩
      S_mono := fun x hx => Set.mem_iUnion.2 ⟨a, hx⟩ }
  refine ⟨u, g, hlXc, hlYc, hcX, hcY, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨a, y, hy, rfl⟩ := Set.mem_iUnion.1 hx
    exact ⟨a, y, hy, rfl⟩
  · obtain ⟨a, y, hy, rfl⟩ := Set.mem_iUnion.1 hx
    exact ⟨a, y, hy, rfl⟩

end
end AEC
end

/-! ### From infra_78s_sc_dich -/
section
/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the successor extension — if some list d of length ≤ λ from S_i makes tp(b, d/X_i) nonisolated relative to b, a new base where this joint type has a nonfree extension while the b-marginal stays free, and Y_{i+1} by type-identifying amalgamation; otherwise a compatible extension
- excerpt: aec.tex 2969-2973 "At any such stage, if some list d of length at most λ from S_i makes tp(b, d/X_i) nonisolated relative to b, apply Proposition 7.3. It gives a same-level extension of X_i in which this joint type has a nonfree extension while the b-marginal remains free. By type-identifying amalgamation, extend Y_i into a common Y_{i+1}, identifying the old (b, d) with that realization. The new base is the extension just chosen. Transitivity preserves (5). At other stages use compatible extensions"
- note: piece of `infra_78s_eb_succ`; general-scheme counterpart of the single-model SuccessorStep. Proved (Dec 8).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
  {W : WorkingScheme K S} {μ κ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
  {hκ : κ ∈ W.eligible} {X : W.Object μ hμ} {p : GaloisTypeRep K S W hμ X}
  {seq : ApproximationSequence p} {ρ : Cardinal.{u}}

/-- **The successor extension and the dichotomy.** -/
theorem infra_78s_sc_dich (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ κ ρ, μ ∈ T → κ ∈ T → ∀ (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible),
        μ < ρ → ρ ^ μ = ρ → Order.succ ρ < κ →
        ∀ (X : W.Object μ hμ) (p : GaloisTypeRep K S W hμ X) (θ : Cardinal.{u}), ℵ₀ ≤ θ → θ < μ →
        (Finite p.idx ∨ (#p.idx ≤ θ ∧ General.ContinuityTiedAt p hκ)) → p.ν = μ →
        ∀ (seq : ApproximationSequence p) (s : General.Stage78 W hμ hκ X p seq ρ),
          ∃ t, ∃ f : General.StageArr78 s t, General.DichS78 s t f := by
  classical
  obtain ⟨h73, T1, h1, H73⟩ := general_proposition_7_3 W hW T5 hT5
  obtain ⟨T2, h2, HG⟩ := infra_78s_el_galois W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  intro μ κ ρ hμT hκT hμ hκ hμρ hpow hρκ X p θ hθ hθμ hp hν seq s
  have hμκ : μ < κ := hμρ.trans ((Order.lt_succ_of_not_isMax (not_isMax ρ)).trans hρκ)
  have hκ0 := W.eligible_infinite κ hκ
  have hpμ : #p.idx < μ := by
    rcases hp with hfin | ⟨hle, -⟩
    · exact (Cardinal.lt_aleph0_of_finite p.idx).trans_le (hθ.trans hθμ.le)
    · exact hle.trans_lt hθμ
  -- "At other stages use compatible extensions": no failing list, keep the stage
  by_cases hfail : ∃ (J : Type u) (d : J → Occurrence K S (W.asSystem hκ s.Yo)), #J ≤ μ ∧
      (∀ a, d a ∈ s.Sb) ∧
      ¬ IsRelativelyIsolated (asTuple s.j s.j_arrow (seqJoint s.b d)) (Equiv.refl _)
  swap
  · exact ⟨s, General.StageArr78.refl s, fun h => absurd h hfail⟩
  obtain ⟨J, d, hJ, hdS, hni⟩ := hfail
  let q := asTuple s.j s.j_arrow (seqJoint s.b d)
  have hqκ : #q.idx < κ := by
    show #(p.idx ⊕ J) < κ
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hκ0 (hpμ.trans hμκ) (hJ.trans_lt hμκ)
  -- "apply Proposition 7.3": a same-level extension with a nonfree extension of tp(b, d/X_i),
  -- the b-marginal staying free
  obtain ⟨B, f, hf, qB, eB, hqBν, hS, hmarg, hnf⟩ : ∃ (B : W.Object κ hκ)
      (f : SystemArrow K S (W.asSystem hκ s.Xo) (W.asSystem hκ B))
      (hf : W.permitted (X := s.Xo) (Y := B) f) (qB : GaloisTypeRep K S W hκ B)
      (eB : q.idx ≃ qB.idx),
      qB.ν = κ ∧ SameGaloisType q (qB.restrict f hf) eB (Equiv.refl qB.idx) ∧
      General.IsTiedFreeMixed f (q.marginal (Equiv.refl _))
        (qB.marginal (eB.symm.trans (Equiv.refl _))) (Equiv.refl _) ∧
      ¬ General.IsTiedFreeMixed f q qB eB := by
    rcases H73 κ hκT.1 hκ q (Equiv.refl _) rfl hqκ with ⟨⟨ι, Z, -, hZ⟩, -⟩ | ⟨hb, -⟩
    · exact absurd (IsRelativelyIsolated.of_fragment hZ) hni
    · exact hb
  -- "By type-identifying amalgamation, extend Y_i into a common Y_{i+1}"
  obtain ⟨top, f1, f2, hf1, hf2, hcomm, hvals⟩ :=
    infra_75s_type_amalgam hW q (qB.restrict f hf) eB (Equiv.refl _) rfl hqBν hS
  have hv : ∀ k : q.idx, f1.mapOcc (q.val k) = f2.mapOcc (qB.val (eB k)) := by
    intro k; have h := hvals (eB k); rw [Equiv.symm_apply_apply] at h; exact h
  let jt : SystemArrow K S (W.asSystem hκ B) (W.asSystem hκ top) := SystemArrow.comp qB.incl f2
  have hjt : W.permitted (X := B) (Y := top) jt := W.comp _ _ qB.incl_arrow hf2
  have hsqv : ∀ v x, f1.onVertex v (s.j.onVertex v x) =
      jt.onVertex v (f.onVertex v x) := fun v x => DFunLike.congr_fun (hcomm v) x
  have hsq : SystemArrow.comp f jt = SystemArrow.comp s.j f1 :=
    SystemArrow.ext fun v => by ext x; exact (hsqv v x).symm
  have hRS : jt.mapOcc '' (f.mapOcc '' s.R) ⊆ f1.mapOcc '' s.Sb := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨s.j.mapOcc x, s.R_sub_S ⟨x, hx, rfl⟩, ?_⟩
    show (⟨x.1, f1.onVertex x.1 (s.j.onVertex x.1 x.2)⟩ : Occurrence K S (W.asSystem hκ top)) =
      ⟨x.1, jt.onVertex x.1 (f.onVertex x.1 x.2)⟩
    rw [hsqv]
  -- "The new base is the extension just chosen": the mark type is kept
  have hmt := HG μ κ hμT.2 hκT.2 hμκ hμ hκ p hν hpμ s.ι s.ι_arrow s.j s.j_arrow s.b f hf f1 hf1
    jt hjt hsq.symm s.mark_type
  -- "Transitivity preserves (5)"
  have hm := infra_79s_tied_trans hW s.ι s.ι_arrow f hf p (asTuple s.j s.j_arrow s.b)
    (qB.marginal (eB.symm.trans (Equiv.refl _))) (Equiv.refl _) (Equiv.refl _) hμκ.le le_rfl
    s.inv5 hmarg
  have hSm : SameGaloisType (qB.marginal (eB.symm.trans (Equiv.refl _)))
      (asTuple jt hjt (f1.mapOcc ∘ s.b)) (Equiv.refl _) (Equiv.refl _) := by
    refine ⟨κ, hκ, top, f2, SystemArrow.refl _, hf2,
      W.structural_iso top top _ (W.isStructIso_refl top), fun v => ?_, fun a => ?_⟩
    · ext x; rfl
    · exact (hv (Sum.inl a)).symm
  have hm2 := infra_79s_tiedFreeMixed_right_congr (q := p)
    (qB := qB.marginal (eB.symm.trans (Equiv.refl _)))
    (qB' := asTuple jt hjt (f1.mapOcc ∘ s.b)) (SystemArrow.comp s.ι f)
    ((Equiv.refl _).trans (Equiv.refl _)) (Equiv.refl _) hm hSm hpμ
    (by show μ ≤ qB.ν; rw [hqBν]; exact hμκ.le) hμκ.le
  have key : ∀ e' : p.idx ≃ p.idx, e' = Equiv.refl _ →
      General.IsTiedFreeMixed (SystemArrow.comp s.ι f) p (asTuple jt hjt (f1.mapOcc ∘ s.b)) e' →
      General.IsTiedFreeMixed (SystemArrow.comp s.ι f) p (asTuple jt hjt (f1.mapOcc ∘ s.b))
        (Equiv.refl _) := by
    rintro e' rfl h; exact h
  have hinv := key _ (by ext t; rfl) hm2
  let t : General.Stage78 W hμ hκ X p seq ρ :=
    { Xo := B, Yo := top, j := jt, j_arrow := hjt, ι := SystemArrow.comp s.ι f,
      ι_arrow := W.comp _ _ s.ι_arrow hf, b := f1.mapOcc ∘ s.b,
      R := f.mapOcc '' s.R, Sb := f1.mapOcc '' s.Sb,
      R_card := Cardinal.mk_image_le.trans s.R_card,
      S_card := Cardinal.mk_image_le.trans s.S_card,
      R_sub_S := hRS,
      anchors := fun a k => ⟨_, s.anchors a k, rfl⟩,
      b_mem := fun a => ⟨_, s.b_mem a, rfl⟩,
      mark_type := hmt, inv5 := hinv }
  refine ⟨t, ⟨f, f1, hf, hf1, hsq, rfl, fun a => rfl, fun _ hx => hx, fun _ hx => hx⟩,
    fun _ => ⟨J, d, hJ, hdS, hni, fun H => ?_⟩⟩
  -- the joint type has a nonfree extension: transfer `¬ free` from Proposition 7.3
  let r := asTuple jt hjt (f1.mapOcc ∘ seqJoint s.b d)
  have H' : General.IsTiedFreeMixed f (r.restrict f hf) r (Equiv.refl _) := H
  have hL := infra_79s_tiedFreeMixed_left_congr (q := r.restrict f hf) (q' := q) (qB := r) f
    (Equiv.refl _) (Equiv.refl _) H' (fun {β} Z hβ => by
      have hs : #(q.idx ⊕ β) < κ := by
        rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
        exact Cardinal.add_lt_of_lt hκ0 hqκ hβ
      have D := W.diagram_preserved s.Yo top f1 hf1 (typeJoint (p := q) Z) hs hs
      refine infra_613s_diagramEq_of_eq D (fun _ => rfl) (fun x => ?_)
      rcases x with x | x
      · rfl
      · show (⟨(Z x).1, f1.onVertex (Z x).1 (s.j.onVertex (Z x).1 (Z x).2)⟩ :
            Occurrence K S (W.asSystem hκ top)) =
          ⟨(Z x).1, jt.onVertex (Z x).1 (f.onVertex (Z x).1 (Z x).2)⟩
        rw [hsqv])
  have hSr : SameGaloisType r qB eB (Equiv.refl _) :=
    ⟨κ, hκ, top, SystemArrow.refl _, f2, W.structural_iso top top _ (W.isStructIso_refl top), hf2,
      fun v => by ext x; rfl, fun i => hvals i⟩
  have hR := infra_79s_tiedFreeMixed_right_congr (q := q) (qB := r) (qB' := qB) f
    ((Equiv.refl _).trans (Equiv.refl _)) eB hL hSr hqκ le_rfl (by rw [hqBν])
  have key2 : ∀ e' : q.idx ≃ qB.idx, e' = eB → General.IsTiedFreeMixed f q qB e' →
      General.IsTiedFreeMixed f q qB eB := by
    rintro e' rfl h; exact h
  exact hnf (key2 _ (by ext t; rfl) hR)

end
end AEC
end

/-! ### From infra_78s_stage -/
section
/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: stage choice — some stage of cofinality > λ has all required lists isolated
- excerpt: aec.tex 2977-2985 "This process must reach an indicated stage at which every list in
  the second closure requirement is isolated jointly with b. Suppose not, and choose a failing list
  d_i at every stage with cf(i) > λ. The set of these stages is stationary in the regular cardinal
  ρ^+. ... Fodor's pressing-down argument [Fod56] makes j(i) constant on a stationary subset. ...
  Consequently one fixed list d witnesses nonfree extensions at stationarily many stages. In the
  final union, the tuple (b, d) has length at most λ < ρ^+. Local character makes its type free
  from some X_j. Its restrictions at every later successor are then free from their preceding
  base, contradicting the chosen stationarily many nonfree extensions. Fix a stage i at which all
  the required lists are isolated."
- note: piece of `infra_78s_pair`; general-scheme counterpart of `infra_78_isolated_stage`
  (IsolatedStage.lean, MixedDescent.lean: Fodor, stationary fixed list). The levels κ of the
  local-character step form an eligible subclass of T5. Assembled (Dec 8) from
  `infra_78s_st_fodor` (one fixed list on a stationary set), `infra_78s_st_free` (local character
  in the final union) and `infra_78s_tied_reindex`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Stage choice.** -/
theorem infra_78s_stage {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ (μ κ ρ : Cardinal.{u}) (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible), κ ∈ T →
        ℵ₀ ≤ μ → μ < ρ → ρ ^ μ = ρ → Order.succ ρ < κ →
        ∀ (X : W.Object μ hμ) (p : GaloisTypeRep K S W hμ X), #p.idx < μ →
        ∀ (seq : ApproximationSequence p) (M : General.Matrix78 W hμ hκ X p seq ρ),
          (∀ i, μ < General.stageCof78 i → M.Dich i) →
          ∃ i, μ < General.stageCof78 i ∧ M.Isolated i := by
  obtain ⟨Tf, hf, Hf⟩ := infra_78s_st_free W hW T5 hT5
  refine ⟨Tf, hf, ?_⟩
  intro μ κ ρ hμ hκ hκT hμ0 hμρ hpow hρκ X p hp seq M hD
  by_contra hcon
  push Not at hcon
  -- "Suppose not, and choose a failing list d_i at every stage with cf(i) > λ."
  have hfail : ∀ i, μ < General.stageCof78 i →
      ∃ (J : Type u) (d : J → Occurrence K S (W.asSystem hκ (M.Ys i))), #J ≤ μ ∧
        (∀ a, d a ∈ M.Sb i) ∧
        ∃ k, ∃ hk : i ⋖ k, ¬ General.IsTiedFree (M.stX i k hk.le)
          ((asTuple (M.j k) (M.j_arrow k) ((M.stY i k hk.le).mapOcc ∘ seqJoint (M.b i) d)).restrict
            (M.stX i k hk.le) (M.stX_arrow i k hk.le))
          (asTuple (M.j k) (M.j_arrow k) ((M.stY i k hk.le).mapOcc ∘ seqJoint (M.b i) d))
          (Equiv.refl _) := by
    intro i hi
    have hn := hcon i hi
    simp only [General.Matrix78.Isolated, not_forall] at hn
    obtain ⟨J, d, hJ, hd, hiso⟩ := hn
    obtain ⟨J', d', hJ', hd', -, k, hk, hnf⟩ := hD i hi ⟨J, d, hJ, hd, hiso⟩
    exact ⟨J', d', hJ', hd', k, hk, hnf⟩
  -- Fodor and `ρ^λ = ρ`: one fixed list on a stationary set.
  obtain ⟨j, T, w, hstat⟩ := infra_78s_st_fodor M hμ0 hμρ hpow
    (fun i J d => ∃ k, ∃ hk : i ⋖ k, ¬ General.IsTiedFree (M.stX i k hk.le)
          ((asTuple (M.j k) (M.j_arrow k) ((M.stY i k hk.le).mapOcc ∘ seqJoint (M.b i) d)).restrict
            (M.stX i k hk.le) (M.stX_arrow i k hk.le))
          (asTuple (M.j k) (M.j_arrow k) ((M.stY i k hk.le).mapOcc ∘ seqJoint (M.b i) d))
          (Equiv.refl _)) hfail
  have hcard : #T ≤ μ := (Cardinal.mk_set_le T).trans (Cardinal.mk_ord_toType μ).le
  -- "Local character makes its type free from some X_j."
  obtain ⟨jstar, hjs⟩ := Hf μ κ ρ hμ hκ hκT hμ0 hμρ hρκ X p seq M hp j w hcard
  obtain ⟨i, ⟨hji, -, J, e, k, hk, hnf⟩, hi⟩ := infra_78_stationary_unbounded hstat (max j jstar)
  -- "Its restrictions at every later successor are then free from their preceding base"
  apply hnf
  have hfree := hjs i k hji ((le_max_right _ _).trans hi) hk.le
  have hidx : #(p.idx ⊕ T) < κ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    have hμκ : μ < κ := hμρ.trans ((Order.lt_succ_of_not_isMax (not_isMax ρ)).trans hρκ)
    exact Cardinal.add_lt_of_lt (W.eligible_infinite κ hκ) (hp.trans hμκ) (hcard.trans_lt hμκ)
  refine infra_78s_tied_reindex (M.stX i k hk.le) (M.stX_arrow i k hk.le) (M.j k) (M.j_arrow k)
    _ _ (Equiv.sumCongr (Equiv.refl _) e) ?_ hidx hfree
  rintro (a | t)
  · simp only [Function.comp_apply, seqJoint, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.refl_apply]
    rw [M.b_comp j i hji a, ← SystemArrow.mapOcc_comp, M.stY_comp]
  · simp only [Function.comp_apply, seqJoint, Equiv.sumCongr_apply, Sum.map_inr]
    rw [← SystemArrow.mapOcc_comp, M.stY_comp]


end
end AEC
end

/-! ### From infra_78s_eb_succ -/
section
/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the successor step of the recursion — the next stage serves the at-most-λ requests of the current one (level-λ pairs, Lemma 6.9 copies over the new base) and, if some list is nonisolated relative to b, carries a nonfree extension of it
- excerpt: aec.tex 2969-2973 "At successor stages, process all at-most-λ lists in the current parameter sets. There are at most ρ^λ = ρ of them. Mixed Löwenheim--Skolem supplies the requested level-λ pairs. Lemma 6.9 supplies copies of each top list in the current base, at the test sizes below λ and with the displayed exception estimate. Their total number of coordinates is at most ρ. ... At any such stage, if some list d of length at most λ from S_i makes tp(b, d/X_i) nonisolated relative to b, apply Proposition 7.3. It gives a same-level extension of X_i in which this joint type has a nonfree extension while the b-marginal remains free. By type-identifying amalgamation, extend Y_i into a common Y_{i+1}, identifying the old (b, d) with that realization. The new base is the extension just chosen. Transitivity preserves (5). At other stages use compatible extensions and the bookkeeping closures."
- note: piece of `infra_78s_eb_matrix`; general-scheme counterpart of the single-model SuccessorStep / RnextClosure / Bookkeeping (successor part). The levels are drawn from an eligible subclass (Mixed Löwenheim–Skolem, Lemma 6.9, Proposition 7.3, type-identifying amalgamation at κ). Pre-decomposed (Dec 8) into `infra_78s_sc_dich` (the successor extension with the dichotomy) and `infra_78s_sc_close` (the bookkeeping closure serving the requests, which keeps the pair and hence the dichotomy); assembled sorry-free. The clause definitions `BkS1_78`, `BkS2_78`, `DichS78` moved unchanged to `infra_78s_eb_engine`. Interpretation, not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
  {W : WorkingScheme K S} {μ κ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
  {hκ : κ ∈ W.eligible} {X : W.Object μ hμ} {p : GaloisTypeRep K S W hμ X}
  {seq : ApproximationSequence p} {ρ : Cardinal.{u}}

/-- **The successor step.** -/
theorem infra_78s_eb_succ (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ κ ρ, μ ∈ T → κ ∈ T → ∀ (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible),
        μ < ρ → ρ ^ μ = ρ → Order.succ ρ < κ →
        ∀ (X : W.Object μ hμ) (p : GaloisTypeRep K S W hμ X) (θ : Cardinal.{u}), ℵ₀ ≤ θ → θ < μ →
        (Finite p.idx ∨ (#p.idx ≤ θ ∧ General.ContinuityTiedAt p hκ)) → p.ν = μ →
        ∀ (seq : ApproximationSequence p) (s : General.Stage78 W hμ hκ X p seq ρ),
          ∃ t, ∃ f : General.StageArr78 s t,
            General.BkS1_78 s t f ∧ General.BkS2_78 s t f ∧ General.DichS78 s t f := by
  obtain ⟨T1, h1, H1⟩ := infra_78s_sc_dich W hW T5 hT5 Cl
  obtain ⟨T2, h2, H2⟩ := infra_78s_sc_close W hW T5 hT5 Cl
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  intro μ κ ρ hμT hκT hμ hκ hμρ hρμ hρκ X p θ hθ hθμ hp hν seq s
  obtain ⟨t, f, hd⟩ := H1 μ κ ρ hμT.1 hκT.1 hμ hκ hμρ hρμ hρκ X p θ hθ hθμ hp hν seq s
  obtain ⟨t', f', b1, b2, hd'⟩ := H2 μ κ ρ hμT.2 hκT.2 hμ hκ hμρ hρμ hρκ X p θ hθ hθμ hp hν seq s t f
  exact ⟨t', f', b1, b2, hd' hd⟩

end
end AEC
end

/-! ### From infra_78s_eb_matrix -/
section
/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the recursion proper — continuous pairs X_i ≤ Y_i (i < ρ⁺) from the seed, with bookkeeping sets and invariant (5), whose successor stages serve the at-most-λ requests of the preceding stage and carry the successor dichotomy
- excerpt: aec.tex 2948-2975 "We construct continuous pairs X_i ≤ Y_i (i ≤ ρ^+) at level κ, with a single fixed b in all the upper objects. ... At successor stages, process all at-most-λ lists in the current parameter sets. There are at most ρ^λ = ρ of them. Mixed Löwenheim--Skolem supplies the requested level-λ pairs. Lemma 6.9 supplies copies of each top list in the current base, at the test sizes below λ and with the displayed exception estimate. ... At any such stage, if some list d of length at most λ from S_i makes tp(b, d/X_i) nonisolated relative to b, apply Proposition 7.3. ... At other stages use compatible extensions and the bookkeeping closures. At limits use the working scheme's unions; Definition 7.7 preserves the marginal invariant."
- note: piece of `infra_78s_en_build`; general-scheme counterpart of the single-model MatrixEngine / MatrixOperators / RnextClosure / SuccessorStep / LimitStep. Interpretation (not a repair): "process all at-most-λ lists in the current parameter sets" is recorded as the successor clauses `BkSucc1` (Mixed Löwenheim–Skolem pairs) and `BkSucc2` (Lemma 6.9 copies over the new base) for the requests from `R_i, S_i`, served in `R_{i+1}, S_{i+1}`; this is all the cofinality argument (`infra_78s_eb_req1`, `infra_78s_eb_req2`) uses. Pre-decomposed (Dec 8) into `infra_78s_eb_seed` (the seed stage), `infra_78s_eb_succ` (the successor step: `BkS1_78`, `BkS2_78`, `DichS78`), `infra_78s_eb_limit` (unions at limit stages) and `infra_78s_eb_engine` (the transfinite recursion, with the stage data `General.Stage78`); assembled sorry-free. Interpretation, not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

namespace General.Matrix78

variable {W : WorkingScheme K S} {μ κ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
  {hκ : κ ∈ W.eligible} {X : W.Object μ hμ} {p : GaloisTypeRep K S W hμ X}
  {seq : ApproximationSequence p} {ρ : Cardinal.{u}}

/-- **Successor bookkeeping, pairs** (aec.tex 2969 "At successor stages, process all at-most-λ lists
in the current parameter sets ... Mixed Löwenheim--Skolem supplies the requested level-λ pairs"):
at-most-λ sets from `R_i, S_i` are held, after moving to the successor `k`, by a level-λ pair
`A ≤ V` of `X_k ≤ Y_k` with `A ⊆ R_k`, `V ⊆ S_k`. -/
def BkSucc1 (M : General.Matrix78 W hμ hκ X p seq ρ) (i : (Order.succ ρ).ord.ToType) : Prop :=
  ∀ k (hk : i ⋖ k) (A0 : Set (Occurrence K S (W.asSystem hκ (M.Xs i))))
    (B0 : Set (Occurrence K S (W.asSystem hκ (M.Ys i)))),
    A0 ⊆ M.R i → B0 ⊆ M.Sb i → #A0 ≤ μ → #B0 ≤ μ →
    ∃ (A V : W.Object μ hμ)
      (fa : SystemArrow K S (W.asSystem hμ A) (W.asSystem hκ (M.Xs k)))
      (fv : SystemArrow K S (W.asSystem hμ V) (W.asSystem hκ (M.Ys k)))
      (incl : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ V)),
      W.permitted (X := A) (Y := M.Xs k) fa ∧ W.permitted (X := V) (Y := M.Ys k) fv ∧
      W.permitted (X := A) (Y := V) incl ∧
      SystemArrow.comp incl fv = SystemArrow.comp fa (M.j k) ∧
      (M.stX i k hk.le).mapOcc '' A0 ⊆ Set.range fa.mapOcc ∧
      (M.stY i k hk.le).mapOcc '' B0 ⊆ Set.range fv.mapOcc ∧
      Set.range fa.mapOcc ⊆ M.R k ∧ Set.range fv.mapOcc ⊆ M.Sb k

/-- **Successor bookkeeping, copies** (aec.tex 2969 "Lemma 6.9 supplies copies of each top list in
the current base, at the test sizes below λ and with the displayed exception estimate"): every list
of length at most `λ` from `S_i`, moved to the successor `k`, has at least `λ` copies inside `R_k`
computing its type over `X_k` on tests of size below `λ`, with the exception estimate. -/
def BkSucc2 (M : General.Matrix78 W hμ hκ X p seq ρ) (i : (Order.succ ρ).ord.ToType) : Prop :=
  ∀ k (hk : i ⋖ k) {J : Type u} (d : J → Occurrence K S (W.asSystem hκ (M.Ys i))), #J ≤ μ →
    (∀ a, d a ∈ M.Sb i) →
    ∃ (κI : Type u) (fam : κI → J → Occurrence K S (W.asSystem hκ (M.Xs k))),
      μ ≤ #κI ∧ #(κI × J) < κ ∧ (∀ l a, fam l a ∈ M.R k) ∧
      ∀ {ι : Type u} (Z : ι → Occurrence K S (W.asSystem hκ (M.Xs k))), #ι < μ →
        #{l : κI // ¬ W.DiagramEq (X := M.Ys k) (Y := M.Xs k)
          (typeJoint (p := asTuple (M.j k) (M.j_arrow k) ((M.stY i k hk.le).mapOcc ∘ d)) Z)
          (seqJoint (fam l) Z)} ≤ #ι + ℵ₀

end General.Matrix78

/-- **The recursion proper.** From the seed, a matrix whose successor stages serve the requests of
the preceding stage and carry the successor dichotomy. -/
theorem infra_78s_eb_matrix {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ κ ρ, μ ∈ T → κ ∈ T → ∀ (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible),
        μ < ρ → ρ ^ μ = ρ → Order.succ ρ < κ →
        ∀ (X : W.Object μ hμ) (p : GaloisTypeRep K S W hμ X) (θ : Cardinal.{u}), ℵ₀ ≤ θ → θ < μ →
        (Finite p.idx ∨ (#p.idx ≤ θ ∧ General.ContinuityTiedAt p hκ)) → p.ν = μ →
        ∀ (seq : ApproximationSequence p) (X0 Y0 : W.Object κ hκ)
          (ι0 : SystemArrow K S (W.asSystem hμ X) (W.asSystem hκ X0))
          (hι0 : W.permitted (X := X) (Y := X0) ι0)
          (j0 : SystemArrow K S (W.asSystem hκ X0) (W.asSystem hκ Y0))
          (hj0 : W.permitted (X := X0) (Y := Y0) j0)
          (b0 : p.idx → Occurrence K S (W.asSystem hκ Y0)),
          SameGaloisType p ((asTuple j0 hj0 b0).restrict ι0 hι0) (Equiv.refl _) (Equiv.refl _) →
          General.IsTiedFreeMixed ι0 p (asTuple j0 hj0 b0) (Equiv.refl _) →
          ∃ M : General.Matrix78 W hμ hκ X p seq ρ,
            ∀ i, M.BkSucc1 i ∧ M.BkSucc2 i ∧ M.Dich i := by
  obtain ⟨T1, h1, H1⟩ := infra_78s_eb_succ W hW T5 hT5 Cl
  obtain ⟨T2, h2, H2⟩ := infra_78s_eb_limit W hW T5 hT5 Cl
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  intro μ κ ρ hμT hκT hμ hκ hμρ hρμ hρκ X p θ hθ hθμ hp hν seq X0 Y0 ι0 hι0 j0 hj0 b0 hg hf
  have hμ0 : ℵ₀ ≤ μ := W.eligible_infinite μ hμ
  have hρ : ℵ₀ ≤ ρ := hμ0.trans hμρ.le
  have hpρ : #p.idx ≤ ρ := by
    rcases hp with hfin | ⟨hle, -⟩
    · exact ((Cardinal.lt_aleph0_of_finite _).le.trans hμ0).trans hμρ.le
    · exact (hle.trans hθμ.le).trans hμρ.le
  obtain ⟨s0⟩ := infra_78s_eb_seed hμρ hpρ seq X0 Y0 ι0 hι0 j0 hj0 b0 hg hf
  obtain ⟨M, hM, hcov⟩ := infra_78s_eb_engine hρ s0
    (fun s t f => General.BkS1_78 s t f ∧ General.BkS2_78 s t f ∧ General.DichS78 s t f)
    (H1 μ κ ρ hμT.1 hκT.1 hμ hκ hμρ hρμ hρκ X p θ hθ hθμ hp hν seq)
    (H2 μ κ ρ hμT.2 hκT.2 hμ hκ hμρ hρκ X p θ hθ hθμ hp hν seq)
  refine ⟨M, fun i => ⟨fun k hk => (hM i k hk).1, fun k hk => (hM i k hk).2.1, fun hd => ?_⟩⟩
  obtain ⟨k, hk⟩ := hcov i
  obtain ⟨J, d, h1, h2, h3, h4⟩ := (hM i k hk).2.2 hd
  exact ⟨J, d, h1, h2, h3, k, hk, h4⟩

end
end AEC
end

/-! ### From infra_78s_eb_req1 -/
section
/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: closure requirement 1 at every stage of cofinality > λ, from the successor bookkeeping
- excerpt: aec.tex 2969 "At a limit i of cofinality greater than λ, every requested list was contained at an earlier stage. ... The same cofinality argument places every small-hull request in an earlier closure. This proves both requirements at the indicated limits."
- note: piece of `infra_78s_en_build`; general-scheme counterpart of `infra_78_bookkeeping_req1_high_cof` (Bookkeeping.lean). Planned proof: by continuity of `R_i, S_i` and `|A0|, |B0| ≤ λ < cf(i)` the requested sets come from `R_j, S_j` for one `j < i`; the successor pair at `j + 1 < i` (`BkSucc1`) moved along the chain to `i`. Proved (Dec 8) along this plan (`infra_78s_eb_req1_bound`: fewer than cf(i) stages below i are bounded below i). Stages of cofinality > λ are limits (cf of 0 is 0, of a successor 1; when λ = 0 the requested sets are empty and the successor pair serves). Not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- Fewer than `cf(i)` stages below `i` are bounded below `i`. -/
theorem infra_78s_eb_req1_bound {o : Ordinal.{u}} {ι : Type u} (i : o.ToType) (f : ι → o.ToType)
    (hf : ∀ x, f x < i) (hc : #ι < (Ordinal.ToType.toOrd i).1.cof) :
    ∃ j, j < i ∧ ∀ x, f x ≤ j := by
  have hlt : ∀ a b : o.ToType, a < b ↔ (Ordinal.ToType.toOrd a).1 < (Ordinal.ToType.toOrd b).1 :=
    fun a b => by rw [← Ordinal.ToType.mk.symm.lt_iff_lt]; rfl
  have hval : ∀ z : Set.Iio o, (Ordinal.ToType.toOrd (Ordinal.ToType.mk z)).1 = z.1 := fun z => by
    show (Ordinal.ToType.mk.symm (Ordinal.ToType.mk z)).1 = z.1
    rw [OrderIso.symm_apply_apply]
  have hs := Ordinal.iSup_lt_of_lt_cof (f := fun x => (Ordinal.ToType.toOrd (f x)).1) hc
    (fun x => (hlt _ _).1 (hf x))
  refine ⟨Ordinal.ToType.mk ⟨_, hs.trans (Ordinal.ToType.toOrd i).2⟩, ?_, fun x => ?_⟩
  · rw [hlt, hval]; exact hs
  · rw [← not_lt, hlt, hval, not_lt]
    exact le_ciSup (f := fun x => (Ordinal.ToType.toOrd (f x)).1)
      (Ordinal.bddAbove_of_small (s := Set.range _)) x

/-- **Closure requirement 1 at the indicated limits.** -/
theorem infra_78s_eb_req1 {W : WorkingScheme K S} {μ κ ρ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {hκ : κ ∈ W.eligible} {X : W.Object μ hμ}
    {p : GaloisTypeRep K S W hμ X} {seq : ApproximationSequence p}
    (M : General.Matrix78 W hμ hκ X p seq ρ) (hbk : ∀ i, M.BkSucc1 i)
    (i : (Order.succ ρ).ord.ToType) (hi : μ < General.stageCof78 i) : M.Req1 i := by
  classical
  have hlt : ∀ a b : (Order.succ ρ).ord.ToType,
      a < b ↔ (Ordinal.ToType.toOrd a).1 < (Ordinal.ToType.toOrd b).1 :=
    fun a b => by rw [← Ordinal.ToType.mk.symm.lt_iff_lt]; rfl
  have hval : ∀ z : Set.Iio (Order.succ ρ).ord,
      (Ordinal.ToType.toOrd (Ordinal.ToType.mk z)).1 = z.1 := fun z => by
    show (Ordinal.ToType.mk.symm (Ordinal.ToType.mk z)).1 = z.1
    rw [OrderIso.symm_apply_apply]
  have hmvX : ∀ a b c (h1 : a ≤ b) (h2 : b ≤ c) y, (M.stX a c (h1.trans h2)).mapOcc y =
      (M.stX b c h2).mapOcc ((M.stX a b h1).mapOcc y) := fun a b c h1 h2 y => by
    rw [← M.stX_comp a b c h1 h2]; rfl
  have hmvY : ∀ a b c (h1 : a ≤ b) (h2 : b ≤ c) y, (M.stY a c (h1.trans h2)).mapOcc y =
      (M.stY b c h2).mapOcc ((M.stY a b h1).mapOcc y) := fun a b c h1 h2 y => by
    rw [← M.stY_comp a b c h1 h2]; rfl
  -- the successor pair at `k ≤ i`, moved along the chain to `i`
  have hlift : ∀ j k (hjk : j ⋖ k) (hki : k ≤ i) (A1 : Set (Occurrence K S (W.asSystem hκ (M.Xs j))))
      (B1 : Set (Occurrence K S (W.asSystem hκ (M.Ys j)))),
      A1 ⊆ M.R j → B1 ⊆ M.Sb j → #A1 ≤ μ → #B1 ≤ μ →
      ∃ (A V : W.Object μ hμ)
        (fa : SystemArrow K S (W.asSystem hμ A) (W.asSystem hκ (M.Xs i)))
        (fv : SystemArrow K S (W.asSystem hμ V) (W.asSystem hκ (M.Ys i)))
        (incl : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ V)),
        W.permitted (X := A) (Y := M.Xs i) fa ∧ W.permitted (X := V) (Y := M.Ys i) fv ∧
        W.permitted (X := A) (Y := V) incl ∧
        SystemArrow.comp incl fv = SystemArrow.comp fa (M.j i) ∧
        (M.stX j i (hjk.le.trans hki)).mapOcc '' A1 ⊆ Set.range fa.mapOcc ∧
        (M.stY j i (hjk.le.trans hki)).mapOcc '' B1 ⊆ Set.range fv.mapOcc ∧
        Set.range fa.mapOcc ⊆ M.R i ∧ Set.range fv.mapOcc ⊆ M.Sb i := by
    intro j k hjk hki A1 B1 hA1 hB1 hcA1 hcB1
    obtain ⟨A, V, fa, fv, incl, hfa, hfv, hincl, hsq, hA', hB', hrA, hrV⟩ :=
      hbk j k hjk A1 B1 hA1 hB1 hcA1 hcB1
    refine ⟨A, V, SystemArrow.comp fa (M.stX k i hki), SystemArrow.comp fv (M.stY k i hki), incl,
      W.comp _ _ hfa (M.stX_arrow k i hki), W.comp _ _ hfv (M.stY_arrow k i hki), hincl,
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [← SystemArrow.comp_assoc, hsq, SystemArrow.comp_assoc, ← M.j_sq k i hki,
        ← SystemArrow.comp_assoc]
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨w, hw⟩ := hA' ⟨y, hy, rfl⟩
      exact ⟨w, by rw [SystemArrow.mapOcc_comp, hw, ← hmvX]⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨w, hw⟩ := hB' ⟨y, hy, rfl⟩
      exact ⟨w, by rw [SystemArrow.mapOcc_comp, hw, ← hmvY]⟩
    · rintro _ ⟨w, rfl⟩
      exact M.R_mono k i hki ⟨fa.mapOcc w, hrA ⟨w, rfl⟩, rfl⟩
    · rintro _ ⟨w, rfl⟩
      exact M.S_mono k i hki ⟨fv.mapOcc w, hrV ⟨w, rfl⟩, rfl⟩
  intro A0 B0 hA hB hcA hcB
  by_cases hlim : Order.IsSuccLimit i
  · have hRA : ∀ x : A0, ∃ k, ∃ hk : k < i, ∃ y ∈ M.R k, (M.stX k i hk.le).mapOcc y = x.1 :=
      fun x => M.R_cont i hlim x.1 (hA x.2)
    have hSB : ∀ x : B0, ∃ k, ∃ hk : k < i, ∃ y ∈ M.Sb k, (M.stY k i hk.le).mapOcc y = x.1 :=
      fun x => M.S_cont i hlim x.1 (hB x.2)
    choose kA hkA yA hyA hyA' using hRA
    choose kB hkB yB hyB hyB' using hSB
    obtain ⟨jA, hjA, hjA'⟩ := infra_78s_eb_req1_bound i kA hkA (hcA.trans_lt hi)
    obtain ⟨jB, hjB, hjB'⟩ := infra_78s_eb_req1_bound i kB hkB (hcB.trans_lt hi)
    have hj : max jA jB < i := max_lt hjA hjB
    obtain ⟨k, hk1, hk2⟩ := wellFounded_lt.has_min (Set.Ioi (max jA jB)) ⟨i, hj⟩
    have hcov : max jA jB ⋖ k := ⟨hk1, fun c hjc hck => hk2 c hjc hck⟩
    have hki : k ≤ i := not_lt.1 (hk2 i hj)
    obtain ⟨A, V, fa, fv, incl, hfa, hfv, hincl, hsq, h1, h2, h3, h4⟩ := hlift _ k hcov hki
      (Set.range (fun x : A0 =>
        (M.stX (kA x) (max jA jB) ((hjA' x).trans (le_max_left _ _))).mapOcc (yA x)))
      (Set.range (fun x : B0 =>
        (M.stY (kB x) (max jA jB) ((hjB' x).trans (le_max_right _ _))).mapOcc (yB x)))
      (by rintro _ ⟨x, rfl⟩; exact M.R_mono _ _ _ ⟨_, hyA x, rfl⟩)
      (by rintro _ ⟨x, rfl⟩; exact M.S_mono _ _ _ ⟨_, hyB x, rfl⟩)
      (Cardinal.mk_range_le.trans hcA) (Cardinal.mk_range_le.trans hcB)
    refine ⟨A, V, fa, fv, incl, hfa, hfv, hincl, hsq, fun x hx => h1 ⟨_, ⟨⟨x, hx⟩, rfl⟩, ?_⟩,
      fun x hx => h2 ⟨_, ⟨⟨x, hx⟩, rfl⟩, ?_⟩, h3, h4⟩
    · rw [← hmvX]; exact hyA' ⟨x, hx⟩
    · rw [← hmvY]; exact hyB' ⟨x, hx⟩
  · rcases Order.not_isSuccLimit_iff.1 hlim with hmin | hpre
    · exfalso
      have h0 : (Ordinal.ToType.toOrd i).1 = 0 := by
        by_contra hne
        have hpos : (0 : Ordinal) < (Ordinal.ToType.toOrd i).1 := pos_iff_ne_zero.2 hne
        have hc : Ordinal.ToType.mk ⟨0, hpos.trans (Ordinal.ToType.toOrd i).2⟩ < i := by
          rw [hlt, hval]; exact hpos
        exact hmin.not_lt hc
      have hc0 : General.stageCof78 i = 0 := by
        unfold General.stageCof78; rw [h0, Ordinal.cof_zero]
      rw [hc0] at hi
      simp at hi
    · obtain ⟨i', hi'⟩ : ∃ i', i' ⋖ i := by
        by_contra hne
        push Not at hne
        exact hpre (fun b hb => hne b hb)
      have hs : (Ordinal.ToType.toOrd i).1 = Order.succ (Ordinal.ToType.toOrd i').1 := by
        have h1 : (Ordinal.ToType.toOrd i').1 < (Ordinal.ToType.toOrd i).1 := (hlt _ _).1 hi'.lt
        refine le_antisymm ?_ (Order.succ_le_of_lt h1)
        by_contra hne
        push Not at hne
        have hc1 : i' < Ordinal.ToType.mk ⟨_, hne.trans (Ordinal.ToType.toOrd i).2⟩ := by
          rw [hlt, hval]; exact Order.lt_succ _
        have hc2 : Ordinal.ToType.mk ⟨_, hne.trans (Ordinal.ToType.toOrd i).2⟩ < i := by
          rw [hlt, hval]; exact hne
        exact hi'.2 hc1 hc2
      have hμ0 : μ = 0 := by
        have hc1 : General.stageCof78 i = 1 := by
          unfold General.stageCof78; rw [hs, Order.succ_eq_add_one, Ordinal.cof_add_one]
        rw [hc1] at hi
        by_contra hne
        exact absurd hi (not_lt.2 (Cardinal.one_le_iff_ne_zero.2 hne))
      have hA0 : A0 = ∅ := Set.isEmpty_coe_sort.1 <| Cardinal.mk_eq_zero_iff.1 <|
        (nonpos_iff_eq_zero.1 (by rw [← hμ0]; exact hcA))
      have hB0 : B0 = ∅ := Set.isEmpty_coe_sort.1 <| Cardinal.mk_eq_zero_iff.1 <|
        (nonpos_iff_eq_zero.1 (by rw [← hμ0]; exact hcB))
      obtain ⟨A, V, fa, fv, incl, hfa, hfv, hincl, hsq, -, -, h3, h4⟩ :=
        hlift i' i hi' le_rfl ∅ ∅ (Set.empty_subset _) (Set.empty_subset _) (by simp) (by simp)
      subst hA0 hB0
      exact ⟨A, V, fa, fv, incl, hfa, hfv, hincl, hsq, Set.empty_subset _, Set.empty_subset _,
        h3, h4⟩

end
end AEC
end

/-! ### From infra_78s_er_local -/
section
/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: local character at a matrix stage of cofinality > λ: a list of length at most λ from an earlier top has its actual type over X_i free from some earlier stage, and from every later stage up to i
- excerpt: aec.tex 2969 "At a limit i of cofinality greater than λ, every requested list was contained at an earlier stage. Local character applied to that list, whose length is at most λ < cf(i), says that its actual type over X_i is free from some earlier stage."
- note: piece of `infra_78s_eb_req2`; the stage-`i` counterpart of `infra_78s_st_free` (which works over the final union): Proposition 6.13 (`infra_613s_local`) on the chain below `i` (continuous by `contX`), then base monotonicity (`infra_78s_tied_base_mono`). The level κ is drawn from an eligible subclass (local character at κ). Proved (Dec 8): the bases below `i` form a `LevelKChain` with union `X_i` (`contX`), Proposition 6.13 gives `j_o`, and `infra_78s_tied_base_mono` moves freeness up to every `k < i`. REPAIR OF STUB DECOMPOSITION: the conclusion is stated for `k < i` (the stub had `k ≤ i`); the only use (`infra_78s_eb_req2`) takes `k` the cover of `j1 < i`, which is `< i` since `i` is a limit.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Local character at a stage of cofinality `> λ`.** -/
theorem infra_78s_er_local {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ κ ρ, κ ∈ T → ∀ (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible),
        μ < ρ → Order.succ ρ < κ →
        ∀ {X : W.Object μ hμ} {p : GaloisTypeRep K S W hμ X} {seq : ApproximationSequence p}
          (M : General.Matrix78 W hμ hκ X p seq ρ) (i : (Order.succ ρ).ord.ToType),
          μ < General.stageCof78 i → ∀ (j0 : (Order.succ ρ).ord.ToType) (hj0 : j0 < i)
          {J : Type u} (v : J → Occurrence K S (W.asSystem hκ (M.Ys j0))), #J ≤ μ →
          ∃ j1, j0 ≤ j1 ∧ j1 < i ∧ ∀ k (h1 : j1 ≤ k) (h2 : k < i),
            General.IsTiedFree (M.stX k i h2.le)
              ((asTuple (M.j i) (M.j_arrow i) ((M.stY j0 i hj0.le).mapOcc ∘ v)).restrict
                (M.stX k i h2.le) (M.stX_arrow k i h2.le))
              (asTuple (M.j i) (M.j_arrow i) ((M.stY j0 i hj0.le).mapOcc ∘ v)) (Equiv.refl _) := by
  classical
  obtain ⟨T1, h1, Hloc⟩ := infra_613s_local W hW T5 hT5
  obtain ⟨T2, h2, Hseq⟩ := infra_69s_exists_seq W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  rintro μ κ ρ ⟨hκ1, hκ2⟩ hμ hκ hμρ hρκ X p seq M i hi j0 hj0 J v hJ
  have hμ0 : ℵ₀ ≤ μ := W.eligible_infinite μ hμ
  have hμκ : μ < κ := hμρ.trans ((Order.lt_succ_of_not_isMax (not_isMax ρ)).trans hρκ)
  have hlt : ∀ a b : (Order.succ ρ).ord.ToType,
      a < b ↔ (Ordinal.ToType.toOrd a).1 < (Ordinal.ToType.toOrd b).1 :=
    fun a b => by rw [← Ordinal.ToType.mk.symm.lt_iff_lt]; rfl
  have hval : ∀ z : Set.Iio (Order.succ ρ).ord,
      (Ordinal.ToType.toOrd (Ordinal.ToType.mk z)).1 = z.1 := fun z => by
    show (Ordinal.ToType.mk.symm (Ordinal.ToType.mk z)).1 = z.1
    rw [OrderIso.symm_apply_apply]
  let oi := (Ordinal.ToType.toOrd i).1
  have hoi : oi < (Order.succ ρ).ord := (Ordinal.ToType.toOrd i).2
  have hcof : μ < oi.cof := hi
  have hL : Order.IsSuccLimit oi :=
    Ordinal.one_lt_cof_iff.1 (Cardinal.one_lt_aleph0.trans_le (hμ0.trans hcof.le))
  -- `i` is a limit stage
  have hlim : Order.IsSuccLimit i := by
    by_contra hnl
    rcases Order.not_isSuccLimit_iff.1 hnl with hmin | hpre
    · have hpos : (0 : Ordinal) < oi := pos_iff_ne_zero.2 (Ordinal.isSuccLimit_iff.1 hL).1
      have hc : Ordinal.ToType.mk ⟨0, hpos.trans hoi⟩ < i := by
        rw [hlt, hval]; exact hpos
      exact hmin.not_lt hc
    · obtain ⟨i', hi'⟩ : ∃ i', i' ⋖ i := by
        by_contra hne
        push Not at hne
        exact hpre (fun b hb => hne b hb)
      have h1' : (Ordinal.ToType.toOrd i').1 < oi := (hlt _ _).1 hi'.lt
      have hs : Order.succ (Ordinal.ToType.toOrd i').1 < oi := hL.succ_lt h1'
      have hc1 : i' < Ordinal.ToType.mk ⟨_, hs.trans hoi⟩ := by
        rw [hlt, hval]; exact Order.lt_succ _
      have hc2 : Ordinal.ToType.mk ⟨_, hs.trans hoi⟩ < i := by
        rw [hlt, hval]; exact hs
      exact hi'.2 hc1 hc2
  have hmk : ∀ α (hα : α < oi), Ordinal.ToType.mk ⟨α, hα.trans hoi⟩ < i := fun α hα => by
    rw [hlt, hval]; exact hα
  -- the bases below `i`, with union `X_i`
  let C : General.LevelKChain W hκ :=
    { δ := oi
      hlim := ⟨pos_iff_ne_zero.2 (Ordinal.isSuccLimit_iff.1 hL).1, hL⟩
      obj := fun α hα => M.Xs (Ordinal.ToType.mk ⟨α, hα.trans hoi⟩)
      le := fun hα hβ h => M.stX _ _ (Ordinal.ToType.mk.le_iff_le.2
        (show (⟨_, hα.trans hoi⟩ : Set.Iio (Order.succ ρ).ord) ≤ ⟨_, hβ.trans hoi⟩ from h))
      le_arrow := fun _ _ _ => M.stX_arrow _ _ _
      le_comp := fun _ _ _ _ _ => M.stX_comp _ _ _ _ _
      unionObj := M.Xs i
      toUnion := fun α hα => M.stX _ i (hmk α hα).le
      toUnion_arrow := fun _ _ => M.stX_arrow _ _ _
      toUnion_comp := fun _ _ _ => M.stX_comp _ _ _ _ _
      joint := fun x => by
        obtain ⟨k, hk, y, hy⟩ := M.contX i hlim x
        obtain ⟨⟨α, hα⟩, rfl⟩ := Ordinal.ToType.mk.surjective k
        have hαi : α < oi := by
          have := (hlt _ _).1 hk
          rwa [hval] at this
        exact ⟨α, hαi, y, hy⟩ }
  let q : GaloisTypeRep K S W hκ C.unionObj :=
    asTuple (M.j i) (M.j_arrow i) ((M.stY j0 i hj0.le).mapOcc ∘ v)
  have hqκ : #q.idx < κ := hJ.trans_lt hμκ
  have hqc : #q.idx < C.δ.cof := hJ.trans_lt hcof
  -- "Local character ... says that its actual type over X_i is free from some earlier stage."
  obtain ⟨jo, hjo, hF⟩ := Hloc κ hκ1 hκ C q rfl hqκ hqc
  have hS : ∀ {A : W.Object κ hκ} (q' : GaloisTypeRep K S W hκ A),
      q'.ν = κ → #q'.idx < κ → ∀ lam, lam < κ →
      ∃ seq : ApproximationSequence q',
        lam ≤ seq.τ ∧ seq.τ + ℵ₀ < #(seq.κIndex) ∧ seq.τ < κ ∧ seq.τ = max lam ℵ₀ :=
    fun q' => Hseq κ hκ2 hκ q'
  refine ⟨max j0 (Ordinal.ToType.mk ⟨jo, hjo.trans hoi⟩), le_max_left _ _,
    max_lt hj0 (hmk jo hjo), ?_⟩
  intro k hk1 hk2
  obtain ⟨⟨ko, hko'⟩, rfl⟩ := Ordinal.ToType.mk.surjective k
  have hko : ko < oi := by
    have := (hlt _ _).1 hk2
    rwa [hval] at this
  have hjoko : jo ≤ ko := Ordinal.ToType.mk.le_iff_le.1 ((le_max_right _ _).trans hk1)
  have e1 := infra_78s_tied_arrow_congr (C.toUnion_arrow jo hjo)
    (W.comp _ _ (C.le_arrow hjo hko hjoko) (C.toUnion_arrow ko hko)) q
    (C.toUnion_comp hjo hko hjoko).symm hF
  exact infra_78s_tied_base_mono hW hS (C.le hjo hko hjoko) (C.le_arrow hjo hko hjoko)
    (C.toUnion ko hko) (C.toUnion_arrow ko hko) q rfl hqκ e1

end
end AEC
end

/-! ### From infra_78s_er_transfer -/
section
/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the free-extension transfer: copies computing a list's type over a base A (tests below λ, exception estimate) still compute it over a larger base B, with the same estimate, when its type over B is free from A
- excerpt: aec.tex 2969 "Approximations placed in a later intervening successor base still compute it over X_i by the free-extension theorem. Their copies lie in R_i."
- note: piece of `infra_78s_eb_req2`. Planned proof: if `|κI| ≤ |Z| + ℵ₀` the bound is trivial; otherwise the copies form an approximation sequence over A at test size `|Z|` (the exception estimate, `|κI × J| < κ`), a query `Z` from B has a sequence-move `Z₀` in A (`infra_613s_common_move`), tied freeness answers `Z` as the type answers `Z₀`, and every copy good at `Z₀` is good at `Z` (the move, read in `Y_B` along `g`, `W.diagram_preserved`). Proved (Dec 8) along this plan. Not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Free-extension transfer of copies.** -/
theorem infra_78s_er_transfer {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {μ κ : Cardinal.{u}}
    {hκ : κ ∈ W.eligible} (hμκ : μ ≤ κ) {A B YA YB : W.Object κ hκ}
    (f : SystemArrow K S (W.asSystem hκ A) (W.asSystem hκ B)) (hf : W.permitted (X := A) (Y := B) f)
    (jA : SystemArrow K S (W.asSystem hκ A) (W.asSystem hκ YA))
    (hjA : W.permitted (X := A) (Y := YA) jA)
    (jB : SystemArrow K S (W.asSystem hκ B) (W.asSystem hκ YB))
    (hjB : W.permitted (X := B) (Y := YB) jB)
    (g : SystemArrow K S (W.asSystem hκ YA) (W.asSystem hκ YB))
    (hg : W.permitted (X := YA) (Y := YB) g)
    (hsq : SystemArrow.comp f jB = SystemArrow.comp jA g)
    {J : Type u} (v : J → Occurrence K S (W.asSystem hκ YA))
    (hfree : General.IsTiedFree f ((asTuple jB hjB (g.mapOcc ∘ v)).restrict f hf)
      (asTuple jB hjB (g.mapOcc ∘ v)) (Equiv.refl _))
    {κI : Type u} (fam : κI → J → Occurrence K S (W.asSystem hκ A)) (hcb : #(κI × J) < κ)
    (hexc : ∀ {ι : Type u} (Z : ι → Occurrence K S (W.asSystem hκ A)), #ι < μ →
      #{l : κI // ¬ W.DiagramEq (X := YA) (Y := A)
        (typeJoint (p := asTuple jA hjA v) Z) (seqJoint (fam l) Z)} ≤ #ι + ℵ₀)
    {ι : Type u} (Z : ι → Occurrence K S (W.asSystem hκ B)) (hι : #ι < μ) :
    #{l : κI // ¬ W.DiagramEq (X := YB) (Y := B)
      (typeJoint (p := asTuple jB hjB (g.mapOcc ∘ v)) Z) (seqJoint (f.mapOcc ∘ fam l) Z)} ≤
      #ι + ℵ₀ := by
  classical
  by_cases htriv : #κI ≤ #ι + ℵ₀
  · exact (Cardinal.mk_subtype_le _).trans htriv
  push Not at htriv
  have hinf : ℵ₀ ≤ κ := W.eligible_infinite κ hκ
  obtain ⟨l0⟩ := Cardinal.mk_ne_zero_iff.1 (pos_of_gt htriv).ne'
  have hJ : #J < κ :=
    (Cardinal.mk_le_of_injective (f := fun a : J => (l0, a)) (fun a b h => (Prod.mk.inj h).2)).trans_lt hcb
  -- the copies' answers, read in `Y_B` along `g`
  have hpush : ∀ {β : Type u} (Z0 : β → Occurrence K S (W.asSystem hκ A)), #β < μ → ∀ l,
      W.DiagramEq (X := YA) (Y := A) (typeJoint (p := asTuple jA hjA v) Z0) (seqJoint (fam l) Z0) →
      W.DiagramEq (X := YB) (Y := A)
        (typeJoint (p := (asTuple jB hjB (g.mapOcc ∘ v)).restrict f hf) Z0) (seqJoint (fam l) Z0) := by
    intro β Z0 hβ l h
    have hc : #(J ⊕ β) < κ := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      exact Cardinal.add_lt_of_lt hinf hJ (hβ.trans_le hμκ)
    have hp := W.diagram_preserved YA YB g hg (typeJoint (p := asTuple jA hjA v) Z0) hc hc
    have heq : (fun i => (⟨(typeJoint (p := asTuple jA hjA v) Z0 i).1,
          g.onVertex _ (typeJoint (p := asTuple jA hjA v) Z0 i).2⟩ :
          Occurrence K S (W.asSystem hκ YB))) =
        typeJoint (p := (asTuple jB hjB (g.mapOcc ∘ v)).restrict f hf) Z0 := by
      funext x
      cases x with
      | inl a => rfl
      | inr b =>
        change _ = (⟨(Z0 b).1, (SystemArrow.comp f jB).onVertex (Z0 b).1 (Z0 b).2⟩ :
          Occurrence K S (W.asSystem hκ YB))
        rw [hsq]; rfl
    rw [heq] at hp
    exact W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ hp) h
  let seq0 : ApproximationSequence ((asTuple jB hjB (g.mapOcc ∘ v)).restrict f hf) :=
    { τ := #ι
      κIndex := κI
      family := fam
      concat_bounded := hcb
      few_exceptions := fun Z' hZ' =>
        (Cardinal.mk_subtype_mono (fun l hb hgd => hb (hpush Z' (hZ'.trans_lt hι) l hgd))).trans
          (hexc Z' (hZ'.trans_lt hι)) }
  obtain ⟨Z1, hm1, -⟩ := infra_613s_common_move hW f hf seq0 seq0 Z (hι.trans_le hμκ)
  have hT := hfree seq0 Z Z1 htriv le_rfl (hι.trans_le hμκ) hm1
  have hT' : W.DiagramEq (X := YB) (Y := YB)
      (typeJoint (p := (asTuple jB hjB (g.mapOcc ∘ v)).restrict f hf) Z1)
      (typeJoint (p := asTuple jB hjB (g.mapOcc ∘ v)) Z) := by
    exact infra_79s_dEq_transport hT (Equiv.refl _) (fun b => rfl) (fun b => by cases b <;> rfl)
  refine (Cardinal.mk_subtype_mono (fun l hbad hgd => hbad ?_)).trans (seq0.few_exceptions Z1 le_rfl)
  exact W.diagram_trans _ _ _ _ _ _
    (W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ hT') hgd) (hm1 l)

end
end AEC
end

/-! ### From infra_78s_eb_req2 -/
section
/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: closure requirement 2 at every stage of cofinality > λ, from the successor bookkeeping, local character and the free-extension theorem
- excerpt: aec.tex 2969 "At a limit i of cofinality greater than λ, every requested list was contained at an earlier stage. Local character applied to that list, whose length is at most λ < cf(i), says that its actual type over X_i is free from some earlier stage. Approximations placed in a later intervening successor base still compute it over X_i by the free-extension theorem. Their copies lie in R_i. ... This proves both requirements at the indicated limits."
- note: piece of `infra_78s_en_build`; general-scheme counterpart of `infra_78_bookkeeping_req2_high_cof` / `infra_78_bookkeeping_req2_list_high_cof` (Bookkeeping.lean). The level κ is drawn from an eligible subclass (local character, Proposition 6.13, and the free-extension theorem at κ). Planned proof: continuity puts the list in `S_j`, `j < i`; local character (`infra_613s_local`) gives freeness from some `X_{j'}`, `j' < i`; the copies at the successor of `max j j'` (`BkSucc2`) moved to `X_i` compute the type over `X_i` (free-extension / majority characterization), and lie in `R_i` by `R_mono`. Pre-decomposed (Dec 8) into `infra_78s_er_local` (local character at stage i) and `infra_78s_er_transfer` (free-extension transfer of the copies); assembled sorry-free: continuity and `infra_78s_eb_req1_bound` put the list in `S_{j0}`, local character gives `j1`, the copies at the cover of `j1` (`BkSucc2`) are moved to `X_i` (in `R_i` by `R_mono`). For λ = 0 the list is empty and no copies are needed. REPAIR OF STUB DECOMPOSITION: `[CategoricalInUnboundedlyMany K]` added (a standing assumption of `infra_78s_en_build`, needed by Proposition 6.13).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Closure requirement 2 at the indicated limits.** -/
theorem infra_78s_eb_req2 {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ κ ρ, μ ∈ T → κ ∈ T → ∀ (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible),
        μ < ρ → Order.succ ρ < κ →
        ∀ {X : W.Object μ hμ} {p : GaloisTypeRep K S W hμ X} {seq : ApproximationSequence p}
          (M : General.Matrix78 W hμ hκ X p seq ρ), (∀ i, M.BkSucc2 i) →
          ∀ i, μ < General.stageCof78 i → M.Req2 i := by
  obtain ⟨T, hT, Hloc⟩ := infra_78s_er_local W hW T5 hT5
  refine ⟨T, hT, ?_⟩
  intro μ κ ρ hμT hκT hμ hκ hμρ hρκ X p seq M hbk i hi J d hJ hd
  have hκ0 : (0 : Cardinal) < κ := pos_of_gt hρκ
  rcases eq_or_ne μ 0 with hμ0 | hμ0
  · subst hμ0
    refine ⟨PEmpty, fun l => PEmpty.elim l, by simp, by simpa using hκ0,
      fun l => PEmpty.elim l, fun Z _ => by simp⟩
  have hlt : ∀ a b : (Order.succ ρ).ord.ToType,
      a < b ↔ (Ordinal.ToType.toOrd a).1 < (Ordinal.ToType.toOrd b).1 :=
    fun a b => by rw [← Ordinal.ToType.mk.symm.lt_iff_lt]; rfl
  have hval : ∀ z : Set.Iio (Order.succ ρ).ord,
      (Ordinal.ToType.toOrd (Ordinal.ToType.mk z)).1 = z.1 := fun z => by
    show (Ordinal.ToType.mk.symm (Ordinal.ToType.mk z)).1 = z.1
    rw [OrderIso.symm_apply_apply]
  have hmvY : ∀ a b c (h1 : a ≤ b) (h2 : b ≤ c) y, (M.stY a c (h1.trans h2)).mapOcc y =
      (M.stY b c h2).mapOcc ((M.stY a b h1).mapOcc y) := fun a b c h1 h2 y => by
    rw [← M.stY_comp a b c h1 h2]; rfl
  -- a stage of cofinality `> λ > 0` is a limit
  have hlim : Order.IsSuccLimit i := by
    by_contra hnl
    rcases Order.not_isSuccLimit_iff.1 hnl with hmin | hpre
    · have h0 : (Ordinal.ToType.toOrd i).1 = 0 := by
        by_contra hne
        have hpos : (0 : Ordinal) < (Ordinal.ToType.toOrd i).1 := pos_iff_ne_zero.2 hne
        have hc : Ordinal.ToType.mk ⟨0, hpos.trans (Ordinal.ToType.toOrd i).2⟩ < i := by
          rw [hlt, hval]; exact hpos
        exact hmin.not_lt hc
      have hc0 : General.stageCof78 i = 0 := by
        unfold General.stageCof78; rw [h0, Ordinal.cof_zero]
      rw [hc0] at hi
      simp at hi
    · obtain ⟨i', hi'⟩ : ∃ i', i' ⋖ i := by
        by_contra hne
        push Not at hne
        exact hpre (fun b hb => hne b hb)
      have hs : (Ordinal.ToType.toOrd i).1 = Order.succ (Ordinal.ToType.toOrd i').1 := by
        have h1 : (Ordinal.ToType.toOrd i').1 < (Ordinal.ToType.toOrd i).1 := (hlt _ _).1 hi'.lt
        refine le_antisymm ?_ (Order.succ_le_of_lt h1)
        by_contra hne
        push Not at hne
        have hc1 : i' < Ordinal.ToType.mk ⟨_, hne.trans (Ordinal.ToType.toOrd i).2⟩ := by
          rw [hlt, hval]; exact Order.lt_succ _
        have hc2 : Ordinal.ToType.mk ⟨_, hne.trans (Ordinal.ToType.toOrd i).2⟩ < i := by
          rw [hlt, hval]; exact hne
        exact hi'.2 hc1 hc2
      have hc1 : General.stageCof78 i = 1 := by
        unfold General.stageCof78; rw [hs, Order.succ_eq_add_one, Ordinal.cof_add_one]
      rw [hc1] at hi
      exact hμ0 (by by_contra hne; exact absurd hi (not_lt.2 (Cardinal.one_le_iff_ne_zero.2 hne)))
  -- the list comes from one earlier top `S_{j0}`
  have hSB : ∀ a : J, ∃ k, ∃ hk : k < i, ∃ y ∈ M.Sb k, (M.stY k i hk.le).mapOcc y = d a :=
    fun a => M.S_cont i hlim (d a) (hd a)
  choose kd hkd yd hyd hyd' using hSB
  obtain ⟨j0, hj0, hj0'⟩ := infra_78s_eb_req1_bound i kd hkd (hJ.trans_lt hi)
  let d' : J → Occurrence K S (W.asSystem hκ (M.Ys j0)) :=
    fun a => (M.stY (kd a) j0 (hj0' a)).mapOcc (yd a)
  have hdd : d = (M.stY j0 i hj0.le).mapOcc ∘ d' := by
    funext a
    show d a = (M.stY j0 i hj0.le).mapOcc ((M.stY (kd a) j0 (hj0' a)).mapOcc (yd a))
    rw [← hmvY]; exact (hyd' a).symm
  -- local character, then the copies at the cover of `j1`
  obtain ⟨j1, hj01, hj1, hfree⟩ := Hloc μ κ ρ hκT hμ hκ hμρ hρκ M i hi j0 hj0 d' hJ
  obtain ⟨kc, hk1, hk2⟩ := wellFounded_lt.has_min (Set.Ioi j1) ⟨i, hj1⟩
  have hcov : j1 ⋖ kc := ⟨hk1, fun c hjc hck => hk2 c hjc hck⟩
  have hki' : kc ≤ i := not_lt.1 (hk2 i hj1)
  have hkci : kc < i := lt_of_le_of_ne hki' (fun h => hlim.isSuccPrelimit j1 (h ▸ hcov))
  have hki : kc ≤ i := hkci.le
  obtain ⟨κI, fam, hκI, hcb, hR, hexc⟩ := hbk j1 kc hcov ((M.stY j0 j1 hj01).mapOcc ∘ d') hJ
    (fun a => M.S_mono j0 j1 hj01 ⟨d' a, M.S_mono _ _ _ ⟨yd a, hyd a, rfl⟩, rfl⟩)
  have hfun : (M.stY kc i hki).mapOcc ∘ ((M.stY j1 kc hcov.le).mapOcc ∘
      ((M.stY j0 j1 hj01).mapOcc ∘ d')) = (M.stY j0 i hj0.le).mapOcc ∘ d' := by
    funext a
    show (M.stY kc i hki).mapOcc ((M.stY j1 kc hcov.le).mapOcc ((M.stY j0 j1 hj01).mapOcc (d' a)))
      = (M.stY j0 i hj0.le).mapOcc (d' a)
    rw [← hmvY, ← hmvY]
  have hfr := hfree kc (hcov.le) hkci
  rw [← hfun] at hfr
  have hμκ : μ ≤ κ := (hμρ.trans ((Order.lt_succ_of_not_isMax (not_isMax ρ)).trans hρκ)).le
  refine ⟨κI, fun l a => (M.stX kc i hki).mapOcc (fam l a), hκI, hcb,
    fun l a => M.R_mono kc i hki ⟨fam l a, hR l a, rfl⟩, fun Z hZ => ?_⟩
  rw [hdd, ← hfun]
  exact infra_78s_er_transfer hW hμκ (M.stX kc i hki) (M.stX_arrow kc i hki) (M.j kc) (M.j_arrow kc)
    (M.j i) (M.j_arrow i) (M.stY kc i hki) (M.stY_arrow kc i hki) (M.j_sq kc i hki) _ hfr fam hcb
    hexc Z hZ

end
end AEC
end

/-! ### From infra_78s_en_build -/
section
/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the recursion — continuous pairs X_i ≤ Y_i (i < ρ⁺) from the seed, with bookkeeping sets, invariant (5), closure requirements 1, 2 and the successor dichotomy at every stage of cofinality > λ
- excerpt: aec.tex 2948-2975 "We construct continuous pairs X_i ≤ Y_i (i ≤ ρ^+) at level κ, with a single fixed b in all the upper objects. ... At successor stages, process all at-most-λ lists in the current parameter sets. There are at most ρ^λ = ρ of them. Mixed Löwenheim--Skolem supplies the requested level-λ pairs. Lemma 6.9 supplies copies of each top list in the current base ... Close the sets under these operations for λ^+ steps ... At a limit i of cofinality greater than λ, every requested list was contained at an earlier stage. Local character ... This proves both requirements at the indicated limits. At any such stage, if some list d of length at most λ from S_i makes tp(b, d/X_i) nonisolated relative to b, apply Proposition 7.3. ... By type-identifying amalgamation, extend Y_i into a common Y_{i+1} ... Transitivity preserves (5). At other stages use compatible extensions and the bookkeeping closures. At limits use the working scheme's unions; Definition 7.7 preserves the marginal invariant."
- note: piece of `infra_78s_engine`; general-scheme counterpart of the single-model MatrixEngine / MatrixOperators / RnextClosure / RecursionOutputs / Bookkeeping / SuccessorStep / LimitStep. The level κ is drawn from an eligible subclass (Lemma 6.9, Proposition 7.3, local character and Definition 7.7 at κ). Pre-decomposed (Dec 8) into `infra_78s_eb_matrix` (the recursion, with the successor bookkeeping clauses and the dichotomy), `infra_78s_eb_req1` and `infra_78s_eb_req2` (the two closure requirements at stages of cofinality > λ, aec.tex 2969 "This proves both requirements at the indicated limits"); assembled sorry-free. Interpretation, not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **The recursion.** From the seed, the matrix exists with closure requirements 1, 2 and the
successor dichotomy at every stage of cofinality `> λ`. -/
theorem infra_78s_en_build {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ κ ρ, μ ∈ T → κ ∈ T → ∀ (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible),
        μ < ρ → ρ ^ μ = ρ → Order.succ ρ < κ →
        ∀ (X : W.Object μ hμ) (p : GaloisTypeRep K S W hμ X) (θ : Cardinal.{u}), ℵ₀ ≤ θ → θ < μ →
        (Finite p.idx ∨ (#p.idx ≤ θ ∧ General.ContinuityTiedAt p hκ)) → p.ν = μ →
        ∀ (seq : ApproximationSequence p) (X0 Y0 : W.Object κ hκ)
          (ι0 : SystemArrow K S (W.asSystem hμ X) (W.asSystem hκ X0))
          (hι0 : W.permitted (X := X) (Y := X0) ι0)
          (j0 : SystemArrow K S (W.asSystem hκ X0) (W.asSystem hκ Y0))
          (hj0 : W.permitted (X := X0) (Y := Y0) j0)
          (b0 : p.idx → Occurrence K S (W.asSystem hκ Y0)),
          SameGaloisType p ((asTuple j0 hj0 b0).restrict ι0 hι0) (Equiv.refl _) (Equiv.refl _) →
          General.IsTiedFreeMixed ι0 p (asTuple j0 hj0 b0) (Equiv.refl _) →
          ∃ M : General.Matrix78 W hμ hκ X p seq ρ,
            ∀ i, μ < General.stageCof78 i → M.Req1 i ∧ M.Req2 i ∧ M.Dich i := by
  obtain ⟨T1, h1, H1⟩ := infra_78s_eb_matrix W hW T5 hT5 Cl
  obtain ⟨T2, h2, H2⟩ := infra_78s_eb_req2 W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  intro μ κ ρ hμT hκT hμ hκ hμρ hρμ hρκ X p θ hθ hθμ hp hν seq X0 Y0 ι0 hι0 j0 hj0 b0 hg hf
  obtain ⟨M, hM⟩ := H1 μ κ ρ hμT.1 hκT.1 hμ hκ hμρ hρμ hρκ X p θ hθ hθμ hp hν seq X0 Y0 ι0 hι0
    j0 hj0 b0 hg hf
  exact ⟨M, fun i hi => ⟨infra_78s_eb_req1 M (fun i => (hM i).1) i hi,
    H2 μ κ ρ hμT.2 hκT.2 hμ hκ hμρ hρκ M (fun i => (hM i).2.1) i hi, (hM i).2.2⟩⟩

end
end AEC
end

/-! ### From infra_78s_engine -/
section
/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: engine instantiation — the levels ρ, κ, the seed and the recursion producing the matrix
- excerpt: aec.tex 2938-2981 "Choose a much larger eligible level κ and a cardinal ρ such that
  λ < ρ = ρ^λ, ρ^+ < κ. ... Extend X by a presentation arrow to a level-κ object X_0, and choose
  Y_0 ≥ X_0 containing a realization b of the free lift of p. We construct continuous pairs
  X_i ≤ Y_i (i ≤ ρ^+) at level κ ... At successor stages, process all at-most-λ lists in the
  current parameter sets ... At any such stage, if some list d of length at most λ from S_i makes
  tp(b, d/X_i) nonisolated relative to b, apply Proposition 7.3 ... At limits use the working
  scheme's unions; Definition 7.7 preserves the marginal invariant."
- note: piece of `infra_78s_pair`; general-scheme counterpart of the single-model
  `infra_78_pairMatrix` / `infra_78_matrix_operators` / `infra_78_rc_*` (MatrixEngine,
  MatrixOperators, RnextClosure, RecursionOutputs). κ is chosen in the given eligible subclass T'
  (Section 7 preamble, aec.tex 2802: "every larger auxiliary sufficiently closed level below is
  chosen in its unbounded refined subclass"). Assembled (Dec 8) from `infra_78s_en_levels` (ρ, κ),
  `infra_78s_en_seed` (X_0, Y_0, b) and `infra_78s_en_build` (the recursion).
- interpretation (Dec 8): added the hypothesis `p.ν = λ` (p is at X's level), already a hypothesis of
  `infra_78s_pair` and `general_proposition_7_8_scheme` (2802 "All objects and extensions in a displayed
  type are at one eligible level"); used for the free lift of the seed.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Engine instantiation.** The matrix exists, with closure requirements 1, 2 and the successor
dichotomy at every stage of cofinality `> λ`. -/
theorem infra_78s_engine {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ T' : Set Cardinal.{u}, EligibleSubclass T5 T' →
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ) (p : GaloisTypeRep K S W hμ X)
        (θ : Cardinal.{u}), ℵ₀ ≤ θ → θ < μ →
        (Finite p.idx ∨ (#p.idx ≤ θ ∧ General.SatisfiesContinuityTied Cl p)) → p.ν = μ →
        ∀ seq : ApproximationSequence p,
        ∃ (ρ κ : Cardinal.{u}) (hκ : κ ∈ W.eligible), κ ∈ T' ∧ μ < ρ ∧ ρ ^ μ = ρ ∧
          Order.succ ρ < κ ∧
          ∃ M : General.Matrix78 W hμ hκ X p seq ρ,
            ∀ i, μ < General.stageCof78 i → M.Req1 i ∧ M.Req2 i ∧ M.Dich i := by
  obtain ⟨Ts, hs, Hs⟩ := infra_78s_en_seed W hW T5 hT5
  obtain ⟨Tb, hb, Hb⟩ := infra_78s_en_build W hW T5 hT5 Cl
  refine ⟨Ts ∩ Tb, hs.inter hb, ?_⟩
  rintro T' hT' μ ⟨ms, mb⟩ hμ X p θ hθ hθμ hp hpν seq
  have hidx : #p.idx < μ := by
    rcases hp with hfin | ⟨hle, -⟩
    · exact (Cardinal.lt_aleph0_of_finite p.idx).trans_le (hθ.trans hθμ.le)
    · exact hle.trans_lt hθμ
  -- "Choose a much larger eligible level κ and a cardinal ρ such that λ < ρ = ρ^λ, ρ^+ < κ."
  -- aec.tex 2946 "Choose a much larger eligible level κ": κ is chosen after `p`, so for a bounded
  -- mark also inside the refined class on which `p` satisfies Definition 7.7 (2928 "at every
  -- sufficiently closed eligible level"; REPAIR OF STUB DECOMPOSITION)
  obtain ⟨Tq, hTq, Hq⟩ : ∃ Tq, EligibleSubclass T5 Tq ∧ ∀ κ (hκ : κ ∈ W.eligible), κ ∈ Tq →
      μ ≤ κ → (Finite p.idx ∨ (#p.idx ≤ θ ∧ General.ContinuityTiedAt p hκ)) := by
    rcases hp with hfin | ⟨hle, T, hT, hTE, -, H⟩
    · exact ⟨T5, ⟨subset_rfl, hT5.2.1, hT5.2.2⟩, fun _ _ _ _ => Or.inl hfin⟩
    · exact ⟨T, hTE, fun κ hκ hκT hμκ => Or.inr ⟨hle, H κ hκT hμκ⟩⟩
  have hT'' : EligibleSubclass T5 (T' ∩ (Ts ∩ Tb) ∩ Tq) := (hT'.inter (hs.inter hb)).inter hTq
  obtain ⟨ρ, κ, ⟨⟨kT', ks, kb⟩, kq⟩, hμρ, hpow, hρκ⟩ :=
    infra_78s_en_levels (T' ∩ (Ts ∩ Tb) ∩ Tq) hT''.2.1 μ (hθ.trans hθμ.le)
  have hκ : κ ∈ W.eligible := hT5.1 (hT'.1 kT')
  have hμκ : μ < κ := hμρ.trans ((Order.lt_succ_of_not_isMax (not_isMax ρ)).trans hρκ)
  -- "Extend X by a presentation arrow to a level-κ object X_0, and choose Y_0 ≥ X_0 containing a
  -- realization b of the free lift of p."
  obtain ⟨X0, Y0, ι0, hι0, j0, hj0, b0, hgal, htied⟩ := Hs μ κ ms ks hμκ hμ hκ X p hidx hpν
  obtain ⟨M, hM⟩ := Hb μ κ ρ mb kb hμ hκ hμρ hpow hρκ X p θ hθ hθμ (Hq κ hκ kq hμκ.le) hpν seq X0 Y0 ι0 hι0 j0 hj0
    b0 hgal htied
  exact ⟨ρ, κ, hκ, kT', hμρ, hpow, hρκ, M, hM⟩

end
end AEC
end

/-! ### From infra_78s_pair -/
section
/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the matrix at a much larger level κ and the shrink to a level-λ pair A ≤ U, with an isomorphism X ≃ A carrying p to tp(b/A)
- excerpt: aec.tex 2948-3001 "Extend X by a presentation arrow to a level-κ object X_0, and choose Y_0 ≥ X_0 containing a realization b of the free lift of p. ... Fix a stage i at which all the required lists are isolated. ... tp(b, c/X_i) = tp(b, c/A)^fr_{X_i}. ... The large type is isolated by the choice of i. ... Bounded diagram homogeneity gives an isomorphism A ≃ X carrying these anchors to themselves. Transport of approximation evaluations carries tp(b/A) to p."
- note: piece of `general_proposition_7_8_scheme`. Pre-decomposed (Dec 8) into `infra_78s_anchors`
  (I_p), `infra_78s_engine` (levels, seed and the matrix of `General.Matrix78`), `infra_78s_stage`
  (the stationary/Fodor stage choice), `infra_78s_shrink` (A ≤ U) and `infra_78s_return`
  (A ≃ X); assembled below.
- interpretation (not a repair): the outer class `T'` from which κ is drawn is an eligible
  subclass of `T5` (it was only assumed unbounded). Section 7 preamble (aec.tex 2802): "every
  larger auxiliary sufficiently closed level below is chosen in its unbounded refined subclass";
  κ must be sufficiently closed for Lemma 6.9 and Proposition 7.3 at level κ ("Lemma 6.9 supplies
  copies of each top list in the current base", "apply Proposition 7.3"), and the only caller
  (`general_proposition_7_8_scheme`) passes the eligible subclass of `infra_79s_mixed_76`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The output of the matrix and shrinking steps of Proposition 7.8: at a level `κ` of any given
unbounded class, `X_i ≤ Y_i`, and a level-`λ` pair `A ≤ U` inside it with `X ≃ A` carrying `p` to
`tp(b/A)`; every `(b, c)` with `|c| ≤ θ` from `U` has an isolated tied-free lift to `X_i`. -/
theorem infra_78s_pair {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ T' : Set Cardinal.{u}, EligibleSubclass T5 T' →
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ) (p : GaloisTypeRep K S W hμ X)
        (θ : Cardinal.{u}), ℵ₀ ≤ θ → θ < μ →
        (Finite p.idx ∨ (#p.idx ≤ θ ∧ General.SatisfiesContinuityTied Cl p)) → p.ν = μ →
        ∃ (κ : Cardinal.{u}) (hκ : κ ∈ W.eligible), κ ∈ T' ∧ μ ≤ κ ∧
        ∃ (A U : W.Object μ hμ) (Xi Yi : W.Object κ hκ)
          (φ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ A))
          (hφ : W.IsStructIso (X := X) (Y := A) φ)
          (incl : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ U))
          (hincl : W.permitted (X := A) (Y := U) incl)
          (fa : SystemArrow K S (W.asSystem hμ A) (W.asSystem hκ Xi))
          (hfa : W.permitted (X := A) (Y := Xi) fa)
          (fu : SystemArrow K S (W.asSystem hμ U) (W.asSystem hκ Yi))
          (j : SystemArrow K S (W.asSystem hκ Xi) (W.asSystem hκ Yi))
          (hj : W.permitted (X := Xi) (Y := Yi) j)
          (b : p.idx → Occurrence K S (W.asSystem hμ U)),
          SystemArrow.comp incl fu = SystemArrow.comp fa j ∧
          SameGaloisType p (asTuple (SystemArrow.comp φ incl)
            (W.comp φ incl (W.structural_iso X A φ hφ) hincl) b) (Equiv.refl _) (Equiv.refl _) ∧
          ∀ {J : Type u} (c : J → Occurrence K S (W.asSystem hμ U)), #J ≤ θ →
            SameGaloisType (asTuple incl hincl (seqJoint b c))
              ((asTuple j hj (fu.mapOcc ∘ seqJoint b c)).restrict fa hfa)
              (Equiv.refl _) (Equiv.refl _) ∧
            General.IsTiedFreeMixed fa (asTuple incl hincl (seqJoint b c))
              (asTuple j hj (fu.mapOcc ∘ seqJoint b c)) (Equiv.refl _) ∧
            IsRelativelyIsolated (uIdx := p.idx) (cIdx := J)
              (asTuple j hj (fu.mapOcc ∘ seqJoint b c)) (Equiv.refl _) := by
  obtain ⟨Ta, ha, Ha⟩ := infra_78s_anchors W hW T5 hT5 Cl
  obtain ⟨Te, he, He⟩ := infra_78s_engine W hW T5 hT5 Cl
  obtain ⟨Ts, hs, Hs⟩ := infra_78s_stage W hW T5 hT5 Cl
  obtain ⟨Tk, hk, Hk⟩ := infra_78s_shrink W hW T5 hT5 Cl
  obtain ⟨Tr, hr, Hr⟩ := infra_78s_return W hW T5 hT5 Cl
  refine ⟨Ta ∩ Te ∩ Tk ∩ Tr, ((ha.inter he).inter hk).inter hr, ?_⟩
  rintro T' hT' μ ⟨⟨⟨ma, me⟩, mk⟩, mr⟩ hμ X p θ hθ hθμ hp hpν
  have hpθ : #p.idx ≤ θ := by
    rcases hp with hfin | ⟨hle, -⟩
    · exact (Cardinal.lt_aleph0_of_finite p.idx).le.trans hθ
    · exact hle
  -- "Fix a bounded approximation list I_p in X which determines p at a sufficient testing arity."
  obtain ⟨seq, hdet⟩ := Ha μ ma hμ X p θ hθ hθμ hpθ hpν
  -- levels, seed and the matrix
  obtain ⟨ρ, κ, hκ, ⟨kT', ks⟩, hμρ, hpow, hρκ, M, hM⟩ :=
    He (T' ∩ Ts) (hT'.inter hs) μ me hμ X p θ hθ hθμ hp hpν seq
  -- "Fix a stage i at which all the required lists are isolated."
  obtain ⟨i, hi, hiso⟩ := Hs μ κ ρ hμ hκ ks (W.eligible_infinite μ hμ) hμρ hpow hρκ X p
    (hpθ.trans_lt hθμ) seq M (fun i h => (hM i h).2.2)
  -- "We next shrink"
  obtain ⟨A, U, incl, hincl, fa, hfa, fu, hfu, b, hsq, hanch, hb, hall⟩ :=
    Hk μ mk κ ρ hμ hκ hμρ hpow hρκ X p θ hθ hθμ hpθ seq M i hi (hM i hi).1 (hM i hi).2.1 hiso
  have hμκ : μ ≤ κ := hμρ.le.trans ((Order.le_succ ρ).trans hρκ.le)
  -- "Bounded diagram homogeneity gives an isomorphism A ≃ X ... carries tp(b/A) to p."
  obtain ⟨φ, hφ, hgal⟩ := Hr μ mr κ ρ hμ hκ hμκ X p θ hθ hθμ hpθ hpν seq hdet M i A U incl hincl
    fa hfa fu hfu b hsq hanch hb
  exact ⟨κ, hκ, kT', hμκ, A, U, M.Xs i, M.Ys i, φ, hφ, incl, hincl, fa, hfa, fu, M.j i,
    M.j_arrow i, b, hsq, hgal, hall⟩

end
end AEC
end
