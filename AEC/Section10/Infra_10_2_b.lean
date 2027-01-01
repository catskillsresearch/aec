module

public import AEC.Section10.infra_10_6_pB_seed_lift
public import AEC.Section10.MinimalTypeDefs
public import AEC.Section2.DirectedLimit
public import AEC.Section10.Infra_10_2_a
public import AEC.Section10.ResultsSupport

@[expose] public section
/-! ### From infra_10_2_seed_at -/
section
/-!
- result: Proposition 10.2 (A minimal type)
- source: source/openai-tex/build/sections/10-geometry.tex:70-73
- step: Freely extend each of the two split types to that base. Their restrictions to the splitting model are different, so they remain different, and Lemma 10.1 keeps them nonalgebraic.
- note: `infra_10_6_pB_seed_lift` stated for any sufficiently closed single-model level λ₀ in place of the
  level of a `MinimalTypeData` (its proof uses only `D.lam0` and `D.LamClosed`). The mixed free extension
  of a nonalgebraic singleton `tp(a/A)` over a λ₀-model `A` strong in `Bm` at a larger sufficiently
  closed level µ, realized outside `Bm`, with the joint diagrams of `a` over `A` below λ₀.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_2_seed_at (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (lam0 : Cardinal.{u}) (hD0 : LamClosedLevel K lam0)
    (μ : Cardinal.{u}) (hμ : LamClosedLevel K μ) (hlμ : lam0 < μ)
    (Bm : Model K.τ) (hBm : K.Mem Bm) (hBc : Model.card Bm = μ)
    (A : Model K.τ) (sA : Language.Embedding K.τ A.carrier Bm.carrier) (hA : K.Mem A)
    (hsA : K.Strong sA) (hAc : Model.card A = lam0)
    (N₀ : Model K.τ) (gN : Language.Embedding K.τ A.carrier N₀.carrier) (a : N₀.carrier)
    (hN₀ : K.Mem N₀) (hgN : K.Strong gN) (hN₀c : Model.card N₀ = lam0)
    (ha : ∀ y, gN y ≠ a) :
    ∃ (H : Model K.τ) (g : Language.Embedding K.τ Bm.carrier H.carrier) (b : H.carrier),
      K.Mem H ∧ K.Strong g ∧ Model.card H = μ ∧ (∀ y, g y ≠ b) ∧
      ∀ (β : Type u), #β < lam0 → ∀ Z : β → A.carrier,
        JointAgree (singleModelData_of_categorical K).D lam0
          (fun _ : Fin 1 => b) (fun _ : Fin 1 => a) (g ∘ sA ∘ Z) (gN ∘ Z) := by
  classical
  -- the levels: λ₀ and µ are sufficiently closed single-model levels
  have hrecl : lam0 ∈ recursionClosedLevels (singleModelData_of_categorical K) aleph0 :=
    (hD0.2.2.1 aleph0 le_rfl hD0.1).1
  have hrecm : μ ∈ recursionClosedLevels (singleModelData_of_categorical K) aleph0 :=
    (hμ.2.2.1 aleph0 le_rfl hμ.1).1
  have hl : lam0 ∈ (singleModelData_of_categorical K).eligible := hrecl.1
  have hm : μ ∈ (singleModelData_of_categorical K).eligible := hrecm.1
  have hσl : Order.succ aleph0 ≤ lam0 :=
    (Order.succ_le_succ (le_max_left _ _)).trans (hD0.2.2.1 aleph0 le_rfl hD0.1).2
  have hlsl : lsNumber K < lam0 := hD0.closedLevel.ls_lt
  -- the single-model objects coding `A`, `Bm`, `N₀`
  let Ao : SMObject K lam0 := SMObject.ofModel A hA hAc
  let eA := SMObject.ofModelEquiv A hA hAc
  let Bo : SMObject K μ := SMObject.ofModel Bm hBm hBc
  let eB := SMObject.ofModelEquiv Bm hBm hBc
  let No : SMObject K lam0 := SMObject.ofModel N₀ hN₀ hN₀c
  let eN := SMObject.ofModelEquiv N₀ hN₀ hN₀c
  have heA' : K.Strong eA.symm.toEmbedding := strong_of_equiv K eA.symm Ao.mem
  have heB : K.Strong eB.toEmbedding := strong_of_equiv K eB hBm
  have heN : K.Strong eN.toEmbedding := strong_of_equiv K eN hN₀
  let fE : Language.Embedding K.τ Ao.model.carrier Bo.model.carrier :=
    (eB.toEmbedding.comp sA).comp eA.symm.toEmbedding
  have hfE : K.Strong fE := K.strong_trans _ _ heA' (K.strong_trans _ _ hsA heB)
  let gE : Language.Embedding K.τ Ao.model.carrier No.model.carrier :=
    (eN.toEmbedding.comp gN).comp eA.symm.toEmbedding
  have hgE : K.Strong gE := K.strong_trans _ _ heA' (K.strong_trans _ _ hgN heN)
  let f : SystemArrow K oneVertexShape ((singleModelData_of_categorical K).scheme.asSystem hl Ao)
      ((singleModelData_of_categorical K).scheme.asSystem hm Bo) := oneVertexArrow fE hfE
  -- `tp(a/A)` as a tuple over `A` at level λ₀
  let p : GaloisTypeRep K oneVertexShape (singleModelData_of_categorical K).scheme hl Ao :=
    { ν := lam0, hν := hl, host := No, incl := oneVertexArrow gE hgE, incl_arrow := trivial,
      idx := PUnit.{u + 1}, val := fun _ => No.occ (eN a) }
  -- its mixed tied free extension to `Bm` (Theorem 6.10, mixed levels)
  obtain ⟨qB, eq, hqν, hDg, hT⟩ := infra_78_tied_free_lift_mixed (singleModelData_of_categorical K)
    aleph0 le_rfl hl hrecl hσl hm hrecm hlμ.le f trivial p rfl Cardinal.mk_le_aleph0
  rcases qB with ⟨ν', hν', host, incl, hincl, idx, val⟩
  dsimp only at hqν
  subst hqν
  let g : Language.Embedding K.τ Bm.carrier host.model.carrier :=
    (incl.onVertex PUnit.unit).comp eB.toEmbedding
  have hg : K.Strong g := K.strong_trans _ _ heB (incl.onVertex_strong PUnit.unit)
  refine ⟨host.model, g, host.val (val (eq PUnit.unit)), host.mem, hg, host.card, ?_, ?_⟩
  · -- Lemma 10.1 (mixed): equality with a point of `Bm` is moved into `A`, where it fails for `p`
    intro y hy
    have hsucc : Order.succ aleph0 < lam0 := by
      have h1 := (singleModelData_of_categorical K).D.above aleph0 le_rfl
      exact (Order.succ_le_of_lt (le_add_self.trans_lt h1)).trans_lt
        (hD0.closedLevel.t_lt le_rfl hD0.1)
    obtain ⟨seq, hτ, hκ⟩ := (singleModelData_of_categorical K).exists_approximationSequence hl Ao p
      rfl aleph0 aleph0 (Order.succ aleph0) le_rfl hD0.1 Cardinal.mk_le_aleph0 le_rfl hD0.1
      (Order.le_succ _) hsucc (by
        show Order.succ aleph0 * #PUnit.{u + 1} < lam0
        rw [Cardinal.mk_punit, mul_one]; exact hsucc)
      (hrecl.2 _ (max_lt (max_lt hD0.1 hD0.1) (max_lt hlsl hD0.1)))
    let Z : PUnit.{u + 1} → Occurrence K oneVertexShape
        ((singleModelData_of_categorical K).scheme.asSystem hm Bo) := fun _ => ⟨PUnit.unit, eB y⟩
    have hι : #PUnit.{u + 1} < lam0 := by
      rw [Cardinal.mk_punit]; exact Cardinal.one_lt_aleph0.trans hD0.1
    obtain ⟨Z0, hmv⟩ := infra_78_move_query_mixed f trivial hlμ.le seq Z hι
    have hd := hT seq Z Z0 (by
        rw [hτ, hκ, Cardinal.add_eq_self le_rfl]; exact Order.lt_succ aleph0)
      (by rw [hτ]; exact Cardinal.mk_le_aleph0) hι hmv
    have h2 : #(PUnit.{u + 1} ⊕ PUnit.{u + 1}) < lam0 := by
      rw [Cardinal.mk_sum, Cardinal.mk_punit, Cardinal.lift_one]
      exact (Cardinal.add_lt_aleph0 Cardinal.one_lt_aleph0 Cardinal.one_lt_aleph0).trans hD0.1
    have hd' := (SingleModelData.diagramEq_iff_sameD hl hm No host _ _ h2 (h2.trans hlμ)).mp hd
    obtain ⟨hM1, hN1, hMc1, hNc1, hs⟩ := hd'
    have hat := ((singleModelData_of_categorical K).D.preserves_atomic _ _ _ _ _ _ _ hs
      (Sum.inl PUnit.unit : PUnit.{u + 1} ⊕ PUnit.{u + 1})
      (Sum.inr PUnit.unit : PUnit.{u + 1} ⊕ PUnit.{u + 1})).mpr (by
        show host.val (val (eq PUnit.unit)) = incl.onVertex PUnit.unit (eB y)
        exact hy.symm)
    change eN a = eN (gN (eA.symm (Z0 PUnit.unit).2)) at hat
    exact ha _ (eN.injective hat).symm
  · -- the restriction of the lift to `A` has the joint diagrams of `tp(a/A)` below λ₀
    intro β hβ Z'
    let Zo : β → Occurrence K oneVertexShape
        ((singleModelData_of_categorical K).scheme.asSystem hl Ao) := fun z => ⟨PUnit.unit, eA (Z' z)⟩
    have hd := hDg Zo hβ
    have hsz : #(PUnit.{u + 1} ⊕ β) < lam0 := by
      rw [Cardinal.mk_sum, Cardinal.mk_punit, Cardinal.lift_one, Cardinal.lift_id]
      exact Cardinal.add_lt_of_lt hD0.1.le (Cardinal.one_lt_aleph0.trans hD0.1) hβ
    have hd' := (SingleModelData.diagramEq_iff_sameD hl hm No host _ _ hsz (hsz.trans hlμ)).mp hd
    have J1 := infra_10_6_jointAgree_of_sameD (singleModelData_of_categorical K).D lam0 hlsl
      (fun _ : Fin 1 => eN a) (fun _ : Fin 1 => host.val (val (eq PUnit.unit)))
      (eN ∘ gN ∘ Z') (g ∘ sA ∘ Z') _ _ (Sum.map (fun _ => PUnit.unit) id)
      (by
        rintro (i | z)
        · rfl
        · show eN (gN (eA.symm (eA (Z' z)))) = eN (gN (Z' z))
          rw [FirstOrder.Language.Equiv.symm_apply_apply])
      (by
        rintro (i | z)
        · rfl
        · show incl.onVertex PUnit.unit (eB (sA (eA.symm (eA (Z' z))))) =
            incl.onVertex PUnit.unit (eB (sA (Z' z)))
          rw [FirstOrder.Language.Equiv.symm_apply_apply])
      hsz
      (fun κ h0 hκ => by rw [No.card]; exact (hD0.closedLevel.t_lt h0 hκ).le)
      (fun κ h0 hκ => by rw [host.card]; exact (hD0.closedLevel.t_lt h0 hκ).le.trans hlμ.le) hd'
    have J0 := JointAgree.of_strong (SD := (singleModelData_of_categorical K).D) lam0
      eN.toEmbedding heN (fun _ : Fin 1 => a) (fun _ : Fin 1 => eN a) (fun _ => rfl)
      (gN ∘ Z') (eN ∘ gN ∘ Z') (fun _ => rfl)
    exact (J0.trans No.mem
      (fun ρ h0 hρ => by rw [No.card]; exact (hD0.closedLevel.t_lt h0 hρ).le) J1).symm

end
end AEC
end

/-! ### From infra_10_2_union -/
section
/-!
- result: Proposition 10.2 (A minimal type)
- source: source/openai-tex/build/sections/10-geometry.tex:77-82
- step: At a limit take the unions of the common bases and, separately on each branch, of its coherent witness models.
- excerpt: Along each branch retain a witness model and the same distinguished realization. ... At a limit take the unions of the common bases and, separately on each branch, of its coherent witness models. The realization is outside every base stage, so it is outside the union base. All these unions have size \(λ_{0}\) because the construction has length at most \(λ_{0}.\)
- note: the limit of a countable chain of bases, and for every coherent sequence of witnessed types
  along it, the union of the witness models with the image of the realization.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Composite of a countable chain of embeddings, `A n → A m` for `n ≤ m`. -/
noncomputable def chainMap102 {τ : Vocabulary.{u}} (A : ℕ → Model τ)
    (e : ∀ n, Language.Embedding τ (A n).carrier (A (n + 1)).carrier) (n : ℕ) :
    ∀ {m : ℕ}, n ≤ m → Language.Embedding τ (A n).carrier (A m).carrier :=
  fun h => Nat.leRec (motive := fun m _ => Language.Embedding τ (A n).carrier (A m).carrier)
    (Language.Embedding.refl τ _) (fun k _ f => (e k).comp f) h

theorem chainMap102_self {τ : Vocabulary.{u}} (A : ℕ → Model τ)
    (e : ∀ n, Language.Embedding τ (A n).carrier (A (n + 1)).carrier) (n : ℕ) (h : n ≤ n) (x) :
    chainMap102 A e n h x = x := by
  unfold chainMap102; rw [Nat.leRec_self]; rfl

theorem chainMap102_succ {τ : Vocabulary.{u}} (A : ℕ → Model τ)
    (e : ∀ n, Language.Embedding τ (A n).carrier (A (n + 1)).carrier) (n m : ℕ) (h : n ≤ m)
    (h' : n ≤ m + 1) (x) : chainMap102 A e n h' x = e m (chainMap102 A e n h x) := by
  unfold chainMap102; rw [Nat.leRec_succ _ _ h]; rfl

/-- A cocone of the chain commutes with every composite. -/
theorem chainMap102_cocone {τ : Vocabulary.{u}} (A : ℕ → Model τ)
    (e : ∀ n, Language.Embedding τ (A n).carrier (A (n + 1)).carrier) {N : Model τ}
    (g : ∀ n, Language.Embedding τ (A n).carrier N.carrier)
    (hg : ∀ n x, g (n + 1) (e n x) = g n x) (n : ℕ) :
    ∀ m (h : n ≤ m) x, g m (chainMap102 A e n h x) = g n x := by
  intro m h
  induction m, h using Nat.le_induction with
  | base => intro x; rw [chainMap102_self]
  | succ k hk ih => intro x; rw [chainMap102_succ A e n k hk, hg, ih]

theorem chainMap102_trans {τ : Vocabulary.{u}} (A : ℕ → Model τ)
    (e : ∀ n, Language.Embedding τ (A n).carrier (A (n + 1)).carrier) (n m : ℕ) (hnm : n ≤ m) :
    ∀ k (hmk : m ≤ k) (hnk : n ≤ k) x,
      chainMap102 A e n hnk x = chainMap102 A e m hmk (chainMap102 A e n hnm x) := by
  intro k hmk
  induction k, hmk using Nat.le_induction with
  | base => intro hnk x; rw [chainMap102_self]
  | succ k hk ih =>
    intro hnk x
    rw [chainMap102_succ A e n k (hnm.trans hk), chainMap102_succ A e m k hk, ih]

/-- The union of a countable strong chain of λ₀-models: a λ₀-model, every stage strong in it,
covered by the stages, with the universal property of Lemma 2.1. -/
theorem chainLimit102 (K : AbstractElementaryClass.{u}) {lam0 : Cardinal.{u}}
    (hinf : aleph0 ≤ lam0) (A : ℕ → Model K.τ)
    (hA : ∀ n, K.Mem (A n)) (hAc : ∀ n, Model.card (A n) = lam0)
    (e : ∀ n, Language.Embedding K.τ (A n).carrier (A (n + 1)).carrier) (he : ∀ n, K.Strong (e n)) :
    ∃ (Aw : Model K.τ) (a : ∀ n, Language.Embedding K.τ (A n).carrier Aw.carrier),
      K.Mem Aw ∧ Model.card Aw = lam0 ∧ (∀ n, K.Strong (a n)) ∧ (∀ n x, a (n + 1) (e n x) = a n x) ∧
      (∀ x, ∃ n y, a n y = x) ∧
      ∀ (N : Model K.τ) (g : ∀ n, Language.Embedding K.τ (A n).carrier N.carrier),
        K.Mem N → (∀ n, K.Strong (g n)) → (∀ n x, g (n + 1) (e n x) = g n x) →
        ∃ f : Language.Embedding K.τ Aw.carrier N.carrier, K.Strong f ∧ ∀ n x, f (a n x) = g n x := by
  classical
  have hstr : ∀ n m (h : n ≤ m), K.Strong (chainMap102 A e n h) := by
    intro n m h
    induction m, h using Nat.le_induction with
    | base =>
      have : chainMap102 A e n (le_refl n) = Language.Embedding.refl K.τ _ := by
        ext x; exact chainMap102_self A e n _ x
      rw [this]; exact K.strong_refl _ (hA n)
    | succ k hk ih =>
      have : chainMap102 A e n (hk.trans (Nat.le_succ k)) = (e k).comp (chainMap102 A e n hk) := by
        ext x; exact chainMap102_succ A e n k hk _ x
      rw [this]; exact K.strong_trans _ _ ih (he k)
  let S : DirectedSystem K.τ :=
    { ι := ULift.{u} ℕ
      nonempty := ⟨⟨0⟩⟩
      rel := fun i j => i.down ≤ j.down
      refl := fun i => le_refl i.down
      trans := fun h1 h2 => le_trans h1 h2
      directed := fun i j => ⟨⟨max i.down j.down⟩, le_max_left _ _, le_max_right _ _⟩
      obj := fun i => A i.down
      map := fun {i j} h => chainMap102 A e i.down h
      map_refl := fun i => by ext x; exact chainMap102_self A e _ _ x
      map_trans := fun {i j k} hij hjk => by
        ext x; exact chainMap102_trans A e i.down j.down hij k.down hjk _ x }
  obtain ⟨L, hLmem, hLs, hLu⟩ := directLimit_of_countable K S (fun i => hA i.down)
    (fun {i j} h => hstr i.down j.down h) (by simp [Index, S])
  let a : ∀ n, Language.Embedding K.τ (A n).carrier L.obj.carrier := fun n => L.canon ⟨n⟩
  have hsucc : ∀ n x, a (n + 1) (e n x) = a n x := by
    intro n x
    have h := congrArg (fun f => f x) (L.compat (i := ⟨n⟩) (j := ⟨n + 1⟩) (Nat.le_succ n))
    simp only [Language.Embedding.comp_apply] at h
    rw [← h]
    show a (n + 1) (e n x) = a (n + 1) (chainMap102 A e n (Nat.le_succ n) x)
    rw [chainMap102_succ A e n n le_rfl, chainMap102_self]
  have hcov : ∀ x, ∃ n y, a n y = x := fun x => by
    obtain ⟨i, y, hy⟩ := L.joint x; exact ⟨i.down, y, hy⟩
  have hcard : Model.card L.obj = lam0 := by
    apply le_antisymm
    · have hφ : ∀ n, Nonempty (TCar lam0 ≃ (A n).carrier) := fun n => by
        apply Cardinal.eq.1
        rw [Cardinal.mk_toType, Cardinal.card_ord]; exact (hAc n).symm
      let φ := fun n => Classical.choice (hφ n)
      have hs : Function.Surjective (fun p : ULift.{u} ℕ × TCar lam0 => a p.1.down (φ p.1.down p.2)) := by
        intro x
        obtain ⟨n, y, hy⟩ := hcov x
        exact ⟨(⟨n⟩, (φ n).symm y), by simp [hy]⟩
      refine (Cardinal.mk_le_of_surjective hs).trans ?_
      simp only [Cardinal.mk_prod, Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0,
        Cardinal.mk_toType, Cardinal.card_ord, Cardinal.lift_id]
      exact (Cardinal.aleph0_mul_eq hinf).le
    · rw [← hAc 0]; exact Cardinal.mk_le_of_injective (a 0).injective
  refine ⟨L.obj, a, hLmem, hcard, fun n => hLs ⟨n⟩, hsucc, hcov, ?_⟩
  intro N g hN hg hgc
  obtain ⟨f, hf, hfc⟩ := hLu N (fun i => g i.down) hN (fun i => hg i.down) (fun {i j} hij => by
    ext x
    exact chainMap102_cocone A e g hgc i.down j.down hij x)
  exact ⟨f, hf, fun n x => congrArg (fun h => h x) (hfc ⟨n⟩)⟩

/-- The union of a countable chain of λ₀-models, and the union type of every branch of witnessed
extensions along it. -/
theorem infra_10_2_union (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    {lam0 : Cardinal.{u}} (hL : LamClosedLevel K lam0) (A : ℕ → Model K.τ)
    (hA : ∀ n, K.Mem (A n)) (hAc : ∀ n, Model.card (A n) = lam0)
    (e : ∀ n, Language.Embedding K.τ (A n).carrier (A (n + 1)).carrier) (he : ∀ n, K.Strong (e n)) :
    ∃ (Aw : Model K.τ) (a : ∀ n, Language.Embedding K.τ (A n).carrier Aw.carrier),
      K.Mem Aw ∧ Model.card Aw = lam0 ∧ (∀ n, K.Strong (a n)) ∧ (∀ n x, a (n + 1) (e n x) = a n x) ∧
      ∀ (r : ∀ n, SingletonGaloisType K lam0 (A n)), (∀ n, SingletonGaloisType.WExt (e n) (r n) (r (n + 1))) →
        ∃ rw : SingletonGaloisType K lam0 Aw, ∀ n, SingletonGaloisType.WExt (a n) (r n) rw := by
  classical
  have hinf : aleph0 ≤ lam0 := hL.1.le
  obtain ⟨Aw, a, hAw, hAwc, ha, hac, hcov, hu⟩ := chainLimit102 K hinf A hA hAc e he
  refine ⟨Aw, a, hAw, hAwc, ha, hac, ?_⟩
  intro r hr
  choose m hm hmg hmc using hr
  obtain ⟨Nw, b, hNw, hNwc, hb, hbc, -, -⟩ := chainLimit102 K hinf (fun n => (r n).N)
    (fun n => (r n).mem) (fun n => (r n).card) m hm
  obtain ⟨gw, hgw, hgwc⟩ := hu Nw (fun n => (b n).comp (r n).g) hNw
    (fun n => K.strong_trans _ _ (r n).strong (hb n)) (fun n x => by
      simp only [Language.Embedding.comp_apply]
      rw [← hmg, hbc])
  have hcc : ∀ n, b n (r n).c = b 0 (r 0).c := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [← hmc, hbc, ih]
  refine ⟨⟨Nw, gw, b 0 (r 0).c, hNw, hgw, hNwc, fun y hy => ?_⟩, fun n => ⟨b n, hb n, fun x => ?_, hcc n⟩⟩
  · obtain ⟨n, z, rfl⟩ := hcov y
    rw [hgwc, ← hcc n] at hy
    exact (r n).out z ((b n).injective hy)
  · show b n ((r n).g x) = gw (a n x)
    rw [hgwc]; rfl

end
end AEC
end

/-! ### From infra_10_2_free_ext -/
section
/-!
- result: Proposition 10.2 (A minimal type)
- source: source/openai-tex/build/sections/10-geometry.tex:57-58
- step: A nonalgebraic type always has a nonalgebraic free extension by Lemma 10.1.
- excerpt: Suppose that no nonalgebraic singleton type at this level is minimal in the stated sense. A nonalgebraic type always has a nonalgebraic free extension by Lemma 10.1. ... Freely extend each of the two split types to that base. Their restrictions to the splitting model are different, so they remain different, and Lemma 10.1 keeps them nonalgebraic.
- note: the free extension of `p` to `B` is taken at a larger sufficiently closed level µ (mixed
  free extension, `infra_10_2_seed_at`, realized outside `B`), cut to a λ₀-section, and identified
  with `p` over `A` by bounded testing at the closed level λ₀ (`infra_10_2_testing_at`).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Every nonalgebraic λ₀-type over `A` has a nonalgebraic extension over any strong λ₀-extension
`B` of `A`, witnessed by a map of realizing models. -/
theorem infra_10_2_free_ext (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    {lam0 : Cardinal.{u}} (hL : LamClosedLevel K lam0) {A B : Model K.τ} (hA : K.Mem A)
    (hB : K.Mem B) (hAc : Model.card A = lam0) (hBc : Model.card B = lam0)
    (e : Language.Embedding K.τ A.carrier B.carrier) (he : K.Strong e) (p : SingletonGaloisType K lam0 A) :
    ∃ q : SingletonGaloisType K lam0 B, SingletonGaloisType.WExt e p q := by
  classical
  have hCL := hL.closedLevel
  have hinf : aleph0 ≤ lam0 := hL.1.le
  have hls0 : lsNumber K ≤ lam0 := hCL.ls_lt.le
  obtain ⟨μ, hμle, hμ⟩ := exists_lamClosedLevel K (Order.succ lam0)
  have hlμ : lam0 < μ := (Order.lt_succ lam0).trans_le hμle
  obtain ⟨Bm, ι, hBm, hι, hBmc⟩ := exists_extend_to_card K (singleModelData_of_categorical K).E
    lam0 μ hinf hls0 hlμ.le hCL.cat B hB hBc
  obtain ⟨H, g, b, hH, hg, hHc, hout, hJ⟩ := infra_10_2_seed_at K lam0 hL μ hμ hlμ Bm hBm hBmc A
    (ι.comp e) hA (K.strong_trans _ _ he hι) hAc p.N p.g p.c p.mem p.strong p.card p.out
  -- a λ₀-section of `H` containing the image of `B` and the realization (aec.tex 2802)
  obtain ⟨S, t, hS, ht, hSc, hcovS⟩ := exists_strong_hull_exact_card K lam0 hls0 hinf H hH
    (by rw [hHc]; exact hlμ.le) (Set.range (g.comp ι) ∪ {b}) (by
      refine (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hinf ?_ ?_)
      · exact Cardinal.mk_range_le.trans hBc.le
      · rw [Cardinal.mk_singleton]; exact Cardinal.one_le_aleph0.trans hinf)
  have hk : ∀ y, ∃ z, t z = (g.comp ι) y := fun y => hcovS _ (Or.inl ⟨y, rfl⟩)
  obtain ⟨b', hb'⟩ := hcovS b (Or.inr rfl)
  let k := factorEmbedding (g.comp ι) t hk
  have hks : K.Strong k := strongFactorEmbedding (g.comp ι) t (K.strong_trans _ _ hι hg) ht hk
  have htk : ∀ y, t (k y) = g (ι y) := fun y =>
    congrArg (fun f => f y) (factorEmbedding_comp (g.comp ι) t hk)
  let q : SingletonGaloisType K lam0 B := ⟨S, k, b', hS, hks, hSc, fun y hy => hout (ι y) (by
    rw [← htk, hy, hb'])⟩
  -- bounded testing at λ₀ identifies the realizations over `A`
  have hsmall : (singleModelData_of_categorical K).g aleph0 + lsNumber K < lam0 :=
    Cardinal.add_lt_of_lt hinf (hCL.g_lt le_rfl hL.1) hCL.ls_lt
  obtain ⟨P, h, h₀, hP, hh, hh₀, -, hcomm, hc⟩ := infra_10_2_testing_at K lam0 hL lam0 hCL A S p.N
    hAc hSc p.card hA (k.comp e) p.g hS p.mem (K.strong_trans _ _ he hks) p.strong 1
    (fun _ => b') (fun _ => p.c) (fun β hβ Z => by
      have JA := JointAgree.of_strong (SD := (singleModelData_of_categorical K).D) lam0 t ht
        (fun _ : Fin 1 => b') (fun _ : Fin 1 => b) (fun _ => hb')
        ((k.comp e) ∘ Z) (g ∘ (ι.comp e) ∘ Z) (fun z => by
          simp only [Function.comp_apply, Language.Embedding.comp_apply]; exact htk _)
      exact JA.trans hH (fun ρ h0 hρ => by rw [hHc]; exact (hCL.t_lt h0 hρ).le.trans hlμ.le)
        (hJ β (lt_of_le_of_lt hβ hsmall) Z))
  have hext : SingletonGaloisType.Extends e p q :=
    ⟨P, h₀, h, hP, hh₀, hh, fun x => (hcomm x).symm, (hc 0).symm⟩
  obtain ⟨q', hq', -⟩ := hext.toWExt hL
  exact ⟨q', hq'⟩

end
end AEC
end

/-! ### From infra_10_2_level -/
section
/-!
- result: Proposition 10.2 (A minimal type)
- source: source/openai-tex/build/sections/10-geometry.tex:66-73
- step: At a successor step, split every current p_η over a model extending A_i.
- excerpt: At a successor step, split every current $ p_{η}$ over a model extending $ A_{i}.$ There are at most \(λ_{0}\) such models. Successive amalgamation over $ A_{i},$ followed by unions, puts all of them into one next base $ A_{i+1}$ of size \(λ_{0}.\) Freely extend each of the two split types to that base. Their restrictions to the splitting model are different, so they remain different, and Lemma 10.1 keeps them nonalgebraic.
- note: since λ₀ has countable cofinality the tree is taken of height ω with λ₀-fold branching
  (λ₀^ℵ₀ > λ₀ branches, the same count as 2^ϵ > λ₀): each node is split λ₀ times along one
  continuous chain of length λ₀ (`infra_10_2_chain`), every successor stage splitting the current
  spine of one node over a model extending the current base (no type is minimal), the other spines
  freely extended (`infra_10_2_free_ext`); the λ₀ split-off types of a node are pairwise different,
  being different from the spine at their first splitting stage.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

namespace Level102

variable {K : AbstractElementaryClass.{u}} {lam0 : Cardinal.{u}}

/-- The λ₀-type of a valid type on the fixed carrier. -/
noncomputable def lam {sA : K.τ.Structure (TCar lam0)} (t : TType K lam0) (hv : t.Valid sA) :
    SingletonGaloisType K lam0 (TM K sA) :=
  ⟨TM K t.s, Classical.choose hv.2.1, t.c, hv.1, (Classical.choose_spec hv.2.1).2,
    Cardinal.mk_ord_toType lam0, fun y => by
      rw [show (Classical.choose hv.2.1) y = t.g y from
        congrFun (Classical.choose_spec hv.2.1).1 y]
      exact hv.2.2 y⟩

theorem lam_g {sA : K.τ.Structure (TCar lam0)} (t : TType K lam0) (hv : t.Valid sA) (x) :
    (lam t hv).g x = t.g x := congrFun (Classical.choose_spec hv.2.1).1 x

theorem carrier_iso (B : Model K.τ) (hB : K.Mem B) (hBc : Model.card B = lam0) :
    ∃ s : K.τ.Structure (TCar lam0), K.Mem (TM K s) ∧
      Nonempty (B.carrier ≃[K.τ] (TM K s).carrier) := by
  let φ : B.carrier ≃ TCar lam0 :=
    Classical.choice (Cardinal.eq.1 (hBc.trans (Cardinal.mk_ord_toType lam0).symm))
  exact ⟨φ.inducedStructure, K.iso_closed ⟨φ.inducedStructureEquiv⟩ hB, ⟨φ.inducedStructureEquiv⟩⟩

/-- Rebase a type along an isomorphism of bases. -/
noncomputable def rebase {B B' : Model K.τ} (ψ : B.carrier ≃[K.τ] B'.carrier) (hB' : K.Mem B')
    (q : SingletonGaloisType K lam0 B) : SingletonGaloisType K lam0 B' :=
  ⟨q.N, q.g.comp ψ.symm.toEmbedding, q.c, q.mem,
    K.strong_trans _ _ (strong_of_equiv K ψ.symm hB') q.strong, q.card, fun y => q.out _⟩

theorem rebase_g {B B' : Model K.τ} (ψ : B.carrier ≃[K.τ] B'.carrier) (hB' : K.Mem B')
    (q : SingletonGaloisType K lam0 B) (x : B.carrier) : (rebase ψ hB' q).g (ψ x) = q.g x := by
  show q.g (ψ.symm (ψ x)) = q.g x
  rw [ψ.symm_apply_apply]

/-- A λ₀-type over a carrier model, moved onto the fixed carrier. -/
theorem to_carrier [CategoricalInUnboundedlyMany K] {sA : K.τ.Structure (TCar lam0)}
    (r : SingletonGaloisType K lam0 (TM K sA)) :
    ∃ (t : TType K lam0) (hv : t.Valid sA) (φ : Language.Embedding K.τ r.N.carrier (TM K t.s).carrier),
      K.Strong φ ∧ (∀ x, φ (r.g x) = t.g x) ∧ φ r.c = t.c ∧ SingletonGaloisType.Same r (lam t hv) := by
  obtain ⟨s, hs, ⟨φ⟩⟩ := carrier_iso r.N r.mem r.card
  let t : TType K lam0 := ⟨s, φ ∘ r.g, φ r.c⟩
  have hv : t.Valid sA := ⟨hs, ⟨φ.toEmbedding.comp r.g, rfl, K.transport_strong _ φ r.strong⟩,
    fun y h => r.out y (φ.injective h)⟩
  refine ⟨t, hv, φ.toEmbedding, strong_of_equiv K φ r.mem, fun x => rfl, rfl, ?_⟩
  exact SingletonGaloisType.WExt.toExtends ⟨φ.toEmbedding, strong_of_equiv K φ r.mem,
    fun x => (lam_g t hv x).symm, rfl⟩

end Level102

/-- Successor level of the splitting tree: over one strong λ₀-extension of the base, every node
gets λ₀ pairwise different nonalgebraic extensions, each witnessed from the node. -/
theorem infra_10_2_level (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    {lam0 : Cardinal.{u}} (hL : LamClosedLevel K lam0)
    (hno : ∀ (A' : Model K.τ) (p' : SingletonGaloisType K lam0 A'), K.Mem A' → Model.card A' = lam0 →
      ¬ p'.Minimal)
    {A : Model K.τ} (hA : K.Mem A) (hAc : Model.card A = lam0) {Λ : Type u} [Nonempty Λ]
    (hΛ : #Λ ≤ lam0) (p : Λ → SingletonGaloisType K lam0 A) :
    ∃ (B : Model K.τ) (e : Language.Embedding K.τ A.carrier B.carrier)
      (q : Λ → TCar lam0 → SingletonGaloisType K lam0 B),
      K.Mem B ∧ K.Strong e ∧ Model.card B = lam0 ∧ (∀ η t, SingletonGaloisType.WExt e (p η) (q η t)) ∧
      ∀ η t t', t ≠ t' → ¬ (q η t).Same (q η t') := by
  classical
  have hinf : aleph0 ≤ lam0 := hL.1.le
  -- the base on the fixed carrier
  obtain ⟨sA0, hsA0, ⟨ψA⟩⟩ := Level102.carrier_iso A hA hAc
  -- every node is split at λ₀ distinct stages
  have hcardI : #(Λ × TCar lam0) ≤ #(TCar lam0) := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_ord_toType]
    calc #Λ * lam0 ≤ lam0 * lam0 := by gcongr
      _ = lam0 := Cardinal.mul_eq_self hinf
  obtain ⟨ι0⟩ := Cardinal.le_def _ _ |>.1 hcardI
  let stage : Λ × TCar lam0 → Ordinal.{u} := fun x => Ordinal.typein (α := TCar lam0) (· < ·) (ι0 x)
  have hstage : ∀ x, stage x < lam0.ord := fun x => Ordinal.typein_lt_self _
  have hstinj : Function.Injective stage := fun x y h => ι0.injective (Ordinal.typein_inj _ |>.1 h)
  let ηj : Ordinal.{u} → Λ := fun j =>
    if h : ∃ x, stage x = j then (Classical.choose h).1 else Classical.arbitrary Λ
  have hηj : ∀ x, ηj (stage x) = x.1 := by
    intro x
    have h : ∃ y, stage y = stage x := ⟨x, rfl⟩
    simp only [ηj, dite_eq_left h]
    rw [hstinj (Classical.choose_spec h)]
  let Good : Ordinal.{u} → TFan K lam0 Λ → TFan K lam0 Λ → (TCar lam0 → TCar lam0) →
      (Λ → TCar lam0 → TCar lam0) → Prop := fun j F F' e m =>
    ∀ (hv : (F.ty (ηj j)).Valid F.sA) (hv' : (F'.ty (ηj j)).Valid F'.sA) (hE : SR K F.sA F'.sA e),
      ∃ off : SingletonGaloisType K lam0 (TM K F'.sA),
        SingletonGaloisType.Extends (Classical.choose hE) (Level102.lam _ hv) off ∧
        ¬ (Level102.lam _ hv').Same off
  -- the initial fan: the given types on the fixed carrier
  have hty0 : ∀ η, ∃ (t : TType K lam0) (hv : t.Valid sA0),
      SingletonGaloisType.Same (Level102.rebase ψA hsA0 (p η)) (Level102.lam t hv) := fun η => by
    obtain ⟨t, hv, -, -, -, -, hS⟩ := Level102.to_carrier (Level102.rebase ψA hsA0 (p η))
    exact ⟨t, hv, hS⟩
  choose t0 hv0 hS0 using hty0
  let F0 : TFan K lam0 Λ := ⟨sA0, t0⟩
  have hF0 : F0.Valid := ⟨hsA0, hv0⟩
  have step : ∀ j, j < lam0.ord → ∀ F : TFan K lam0 Λ, F.Valid →
      ∃ (F' : TFan K lam0 Λ) (e : TCar lam0 → TCar lam0) (m : Λ → TCar lam0 → TCar lam0),
        F'.Valid ∧ F.Map F' e m ∧ Good j F F' e m := by
    intro j _ F hF
    let η := ηj j
    let P := Level102.lam (F.ty η) (hF.2 η)
    have hnm := hno _ P hF.1 (Cardinal.mk_ord_toType lam0)
    unfold SingletonGaloisType.Minimal at hnm
    push Not at hnm
    obtain ⟨B, e', hB, he', hBc, q1, q2, hq1, hq2, hne⟩ := hnm
    obtain ⟨s', hs', ⟨ψ⟩⟩ := Level102.carrier_iso B hB hBc
    let E := ψ.toEmbedding.comp e'
    have hE : K.Strong E := K.transport_strong _ ψ he'
    have hreb : ∀ q, SingletonGaloisType.Extends e' P q → SingletonGaloisType.Extends E P (Level102.rebase ψ hs' q) := by
      rintro q ⟨Q, k1, k2, hQ, hk1, hk2, hcomm, hc⟩
      exact ⟨Q, k1, k2, hQ, hk1, hk2, fun x => by
        rw [hcomm]; exact (congrArg k2 (Level102.rebase_g ψ hs' q (e' x))).symm, hc⟩
    have hne' : ¬ (Level102.rebase ψ hs' q1).Same (Level102.rebase ψ hs' q2) := by
      rintro ⟨Q, k1, k2, hQ, hk1, hk2, hcomm, hc⟩
      refine hne ⟨Q, k1, k2, hQ, hk1, hk2, fun x => ?_, hc⟩
      have := hcomm (ψ x)
      rw [Level102.rebase_g] at this
      exact this.trans (congrArg k2 (Level102.rebase_g ψ hs' q2 x))
    obtain ⟨r1, hr1, hSr1⟩ := (hreb q1 hq1).toWExt hL
    -- every spine gets a witnessed extension; the split spine gets `q₁`
    have hr : ∀ η', ∃ r : SingletonGaloisType K lam0 (TM K s'), SingletonGaloisType.WExt E (Level102.lam (F.ty η') (hF.2 η')) r ∧
        (η' = η → r = r1) := by
      intro η'
      by_cases h : η' = η
      · subst h; exact ⟨r1, hr1, fun _ => rfl⟩
      · obtain ⟨r, hr⟩ := infra_10_2_free_ext K hL hF.1 hs' (Cardinal.mk_ord_toType lam0)
          (Cardinal.mk_ord_toType lam0) E hE (Level102.lam (F.ty η') (hF.2 η'))
        exact ⟨r, hr, fun h' => absurd h' h⟩
    choose r hrW hrη using hr
    have hc : ∀ η', ∃ (t : TType K lam0) (hv : t.Valid s')
        (φ : Language.Embedding K.τ (r η').N.carrier (TM K t.s).carrier),
        K.Strong φ ∧ (∀ x, φ ((r η').g x) = t.g x) ∧ φ (r η').c = t.c ∧
          SingletonGaloisType.Same (r η') (Level102.lam t hv) := fun η' => Level102.to_carrier (r η')
    choose t hv φ hφ hφg hφc hφS using hc
    choose wm hwm hwmg hwmc using hrW
    refine ⟨⟨s', t⟩, ⇑E, fun η' => ⇑(φ η') ∘ ⇑(wm η'), ⟨hs', hv⟩,
      ⟨⟨E, rfl, hE⟩, fun η' => ⟨⟨(φ η').comp (wm η'), rfl, K.strong_trans _ _ (hwm η') (hφ η')⟩,
        fun x => ?_, ?_⟩⟩, ?_⟩
    · show φ η' (wm η' ((F.ty η').g x)) = (t η').g (E x)
      have h1 := hwmg η' x
      rw [← hφg]
      convert congrArg (φ η') h1 using 3
      exact congrArg (wm η') (Level102.lam_g _ _ x).symm
    · show φ η' (wm η' (F.ty η').c) = (t η').c
      exact (congrArg (φ η') (hwmc η')).trans (hφc η')
    · intro hv1 hv2 hEs
      refine ⟨Level102.rebase ψ hs' q2, SingletonGaloisType.Extends.congr (fun x => ?_) (hreb q2 hq2), ?_⟩
      · exact (congrFun (Classical.choose_spec hEs).1 x).symm
      · intro hS
        apply hne'
        have h1 : (Level102.lam (t η) (hv η)).Same (Level102.rebase ψ hs' q2) := hS
        have h2 : r η = r1 := hrη η rfl
        have h3 := SingletonGaloisType.Same.trans hL (hφS η) h1
        rw [h2] at h3
        exact SingletonGaloisType.Same.trans hL hSr1 h3
  obtain ⟨F, e, m, hFz, hV, hMap, hcoh, hGood⟩ := infra_10_2_chain K hL lam0.ord le_rfl F0 hF0 Good step
  have hδ : lam0.ord ≤ lam0.ord := le_rfl
  let eI : Ordinal.{u} → Ordinal.{u} → TCar lam0 → TCar lam0 := fun i k => if i < k then e i k else id
  have hSR : ∀ i k, i ≤ k → k ≤ lam0.ord → SR K (F i).sA (F k).sA (eI i k) := by
    intro i k hik hk
    rcases hik.lt_or_eq with hlt | rfl
    · simp only [eI, ite_eq_left hlt]; exact (hMap i k hlt hk).1
    · simp only [eI, lt_irrefl, ite_false]; exact Chain102.SR.id (hV i hk).1
  have hcohI : ∀ i k l, i ≤ k → k ≤ l → l ≤ lam0.ord → ∀ x, eI k l (eI i k x) = eI i l x := by
    intro i k l hik hkl hl x
    rcases hik.lt_or_eq with h1 | rfl
    · rcases hkl.lt_or_eq with h2 | rfl
      · simp only [eI, ite_eq_left h1, ite_eq_left h2, ite_eq_left (h1.trans h2)]; exact (hcoh i k l h1 h2 hl).1 x
      · simp [eI, h1]
    · simp [eI]
  let Em : ∀ i k, i ≤ k → k ≤ lam0.ord → Language.Embedding K.τ (TM K (F i).sA).carrier
      (TM K (F k).sA).carrier := fun i k h1 h2 => Classical.choose (hSR i k h1 h2)
  have hEm : ∀ i k h1 h2 x, Em i k h1 h2 x = eI i k x := fun i k h1 h2 x =>
    congrFun (Classical.choose_spec (hSR i k h1 h2)).1 x
  have hEms : ∀ i k h1 h2, K.Strong (Em i k h1 h2) := fun i k h1 h2 =>
    (Classical.choose_spec (hSR i k h1 h2)).2
  let L : ∀ i, i ≤ lam0.ord → Λ → SingletonGaloisType K lam0 (TM K (F i).sA) := fun i hi η =>
    Level102.lam ((F i).ty η) ((hV i hi).2 η)
  have hExt : ∀ i k (h1 : i ≤ k) (h2 : k ≤ lam0.ord) η,
      SingletonGaloisType.Extends (Em i k h1 h2) (L i (h1.trans h2) η) (L k h2 η) := by
    intro i k h1 h2 η
    rcases h1.lt_or_eq with hlt | rfl
    · obtain ⟨⟨M, hM, hMs⟩, hmg, hmc⟩ := (hMap i k hlt h2).2 η
      refine SingletonGaloisType.WExt.toExtends ⟨M, hMs, fun x => ?_, ?_⟩
      · show M ((L i (h1.trans h2) η).g x) = (L k h2 η).g (Em i k h1 h2 x)
        rw [show (L i (h1.trans h2) η).g x = ((F i).ty η).g x from Level102.lam_g _ _ x,
          show (L k h2 η).g (Em i k h1 h2 x) = ((F k).ty η).g (Em i k h1 h2 x) from
            Level102.lam_g _ _ _, hEm i k h1 h2]
        refine (congrFun hM _).trans ?_
        simp only [eI, ite_eq_left hlt]; exact hmg x
      · show M ((F i).ty η).c = ((F k).ty η).c
        exact (congrFun hM _).trans hmc
    · refine SingletonGaloisType.WExt.toExtends ⟨Language.Embedding.refl K.τ _, K.strong_refl _ ((hV i h2).2 η).1,
        fun x => ?_, rfl⟩
      show (L i (h1.trans h2) η).g x = (L i h2 η).g (Em i i h1 h2 x)
      congr 1
      rw [hEm i i h1 h2]; simp [eI]; rfl
  -- the given types sit over stage 0
  have key0 : ∀ G : TFan K lam0 Λ, G = F0 → ∀ hG : G.Valid,
      ∃ ψ0 : Language.Embedding K.τ A.carrier (TM K G.sA).carrier, K.Strong ψ0 ∧
        ∀ η, SingletonGaloisType.Extends ψ0 (p η) (Level102.lam (G.ty η) (hG.2 η)) := by
    rintro G rfl hG
    refine ⟨ψA.toEmbedding, strong_of_equiv K ψA hA, fun η => ?_⟩
    have h1 : SingletonGaloisType.Extends ψA.toEmbedding (p η) (Level102.rebase ψA hsA0 (p η)) :=
      SingletonGaloisType.WExt.toExtends ⟨Language.Embedding.refl K.τ _, K.strong_refl _ (p η).mem,
        fun x => (Level102.rebase_g ψA hsA0 (p η) x).symm, rfl⟩
    exact SingletonGaloisType.Extends.congr (fun x => rfl) (SingletonGaloisType.Extends.trans hL h1 (hS0 η))
  obtain ⟨ψ0, hψ0, hψ0E⟩ := key0 (F 0) hFz (hV 0 (zero_le : (0 : Ordinal.{u}) ≤ _))
  -- every pair `(η, t)` gives one witnessed extension over the top base
  have hx : ∀ x : Λ × TCar lam0, ∃ q : SingletonGaloisType K lam0 (TM K (F lam0.ord).sA),
      (∀ i (hi : i ≤ stage x), SingletonGaloisType.Extends (Em i lam0.ord (hi.trans (hstage x).le) le_rfl)
        (L i (hi.trans (hstage x).le) x.1) q) ∧
      ∃ off : SingletonGaloisType K lam0 (TM K (F (stage x + 1)).sA),
        SingletonGaloisType.Extends (Em (stage x + 1) lam0.ord (Order.add_one_le_of_lt (hstage x)) le_rfl) off q ∧
        ¬ (L (stage x + 1) (Order.add_one_le_of_lt (hstage x)) x.1).Same off := by
    intro x
    set j := stage x with hjdef
    have hj : j < lam0.ord := hstage x
    have hj1 : j + 1 ≤ lam0.ord := Order.add_one_le_of_lt hj
    have hjlt : j < j + 1 := Order.lt_add_one_iff.2 le_rfl
    have hG := hGood j hj
    simp only [Good] at hG
    rw [hηj x] at hG
    obtain ⟨off, hoff1, hoff2⟩ := hG ((hV j hj.le).2 x.1) ((hV (j + 1) hj1).2 x.1) (hMap j (j + 1) hjlt hj1).1
    obtain ⟨q, hq⟩ := infra_10_2_free_ext K hL (hV (j + 1) hj1).1 (hV lam0.ord le_rfl).1
      (Cardinal.mk_ord_toType lam0) (Cardinal.mk_ord_toType lam0) (Em (j + 1) lam0.ord hj1 le_rfl)
      (hEms (j + 1) lam0.ord hj1 le_rfl) off
    refine ⟨q, fun i hi => ?_, off, hq.toExtends, hoff2⟩
    have h3 := SingletonGaloisType.Extends.trans hL (SingletonGaloisType.Extends.trans hL (hExt i j hi hj.le x.1) hoff1)
      hq.toExtends
    refine SingletonGaloisType.Extends.congr (fun y => ?_) h3
    show Em (j + 1) lam0.ord hj1 le_rfl (Classical.choose (hMap j (j + 1) hjlt hj1).1
      (Em i j hi hj.le y)) = Em i lam0.ord (hi.trans hj.le) le_rfl y
    rw [hEm (j + 1) lam0.ord hj1 le_rfl, hEm i j hi hj.le, hEm i lam0.ord (hi.trans hj.le) le_rfl, show (Classical.choose (hMap j (j + 1) hjlt hj1).1) (eI i j y) =
      e j (j + 1) (eI i j y) from congrFun (Classical.choose_spec (hMap j (j + 1) hjlt hj1).1).1 _]
    have hejj : eI j (j + 1) = e j (j + 1) := by funext z; simp [eI, hjlt]
    have c1 := hcohI i j (j + 1) hi hjlt.le hj1 y
    rw [hejj] at c1
    rw [c1]; exact hcohI i (j + 1) lam0.ord (hi.trans hjlt.le) hj1 le_rfl y
  choose qx hqx1 hqx2 using hx
  let eF := (Em 0 lam0.ord (zero_le : (0 : Ordinal.{u}) ≤ _) le_rfl).comp ψ0
  have heF : K.Strong eF := K.strong_trans _ _ hψ0 (hEms 0 lam0.ord (zero_le : (0 : Ordinal.{u}) ≤ _) le_rfl)
  have hfin : ∀ x : Λ × TCar lam0, ∃ q : SingletonGaloisType K lam0 (TM K (F lam0.ord).sA),
      SingletonGaloisType.WExt eF (p x.1) q ∧ (qx x).Same q := by
    intro x
    have h := SingletonGaloisType.Extends.trans hL (hψ0E x.1) (hqx1 x 0 (zero_le : (0 : Ordinal.{u}) ≤ _))
    exact (SingletonGaloisType.Extends.congr (fun y => rfl) h).toWExt hL
  choose qf hqfW hqfS using hfin
  refine ⟨TM K (F lam0.ord).sA, eF, fun η t => qf (η, t), (hV _ le_rfl).1, heF,
    Cardinal.mk_ord_toType lam0, fun η t => hqfW (η, t), fun η t t' htt hS => ?_⟩
  have hS' : (qx (η, t)).Same (qx (η, t')) :=
    SingletonGaloisType.Same.trans hL (hqfS (η, t)) (SingletonGaloisType.Same.trans hL hS (hqfS (η, t')).symm)
  have hne : stage (η, t) ≠ stage (η, t') := fun h => htt (congrArg Prod.snd (hstinj h))
  have aux : ∀ x y : Λ × TCar lam0, x.1 = y.1 → stage x < stage y → ¬ (qx x).Same (qx y) := by
    rintro ⟨η1, t1⟩ ⟨η2, t2⟩ h12 hlt hS
    simp only at h12
    subst h12
    obtain ⟨off, hoff, hne⟩ := hqx2 (η1, t1)
    have hy := hqx1 (η1, t2) (stage (η1, t1) + 1) (Order.add_one_le_of_lt hlt)
    exact hne (SingletonGaloisType.Same.symm (SingletonGaloisType.same_of_extends hL hoff hy hS))
  rcases lt_or_gt_of_ne hne with h | h
  · exact aux (η, t) (η, t') rfl h hS'
  · exact aux (η, t') (η, t) rfl h hS'.symm

end
end AEC
end

/-! ### From infra_10_2_transport -/
section
/-!
- result: Proposition 10.2 (A minimal type)
- source: source/openai-tex/build/sections/10-geometry.tex:85-86
- step: A minimal p₀ therefore exists. Its unique nonalgebraic extensions are free by existence of free lifts.
- excerpt: A minimal $ p_{0}$ therefore exists. Its unique nonalgebraic extensions are free by existence of free lifts.
- note: K is categorical in λ₀, so the minimal type found over some λ₀-model is carried to the given
  `M₀` by an isomorphism. Realization of `p₀` is read as in Definition 10.3: "in a strong section
  N ≤_K M of size λ₀ containing M₀ ∪ {a}, the type tp(a/M₀) is p₀". Existence of nonalgebraic
  extensions is `infra_10_2_free_ext`; uniqueness is minimality.
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): the statement also exports that realization is preserved and reflected by strong maps over the copy of M₀ (aec.tex 3963 "These definitions do not depend on the section. Two sections lie in a third section of size \(λ_{0},\) by the Löwenheim--Skolem axiom and coherence. ... Strong embeddings over $ M_{0}$ preserve and reflect both membership in P and finite independence"), needed by `infra_10_3_data`; and that a realization is witnessed in a strong section of size λ₀ (aec.tex 3961 "in a strong section $ N \le\_K M $ of size $\lambda\_0 $ containing $ M\_0 \cup \{a\}$"), which is how `realizes` is built. Forward composes the section with the strong map; backward takes a Löwenheim-Skolem section of the smaller model around M₀ and the point, and identifies the two types in the larger model.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- A minimal λ₀-type over some λ₀-model gives the realization predicate of Proposition 10.2 over
any λ₀-model `M₀`. -/
theorem infra_10_2_transport (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    {lam0 : Cardinal.{u}} (hlam0 : LamClosedLevel K lam0) {As : Model K.τ} (hAs : K.Mem As)
    (hAsc : Model.card As = lam0) (ps : SingletonGaloisType K lam0 As) (hmin : ps.Minimal)
    {M0 : Model K.τ} (hM : K.Mem M0) (hcard : Model.card M0 = lam0) :
    ∃ realizes : (M : Model K.τ) → Language.Embedding K.τ M0.carrier M.carrier → M.carrier → Prop,
      (∀ a : M0.carrier, ¬ realizes M0 (Language.Embedding.refl K.τ M0.carrier) a) ∧
      (∀ (A : Model K.τ) (f : Language.Embedding K.τ M0.carrier A.carrier),
        K.Mem A → K.Strong f → Model.card A = lam0 →
        ∃ (N : Model K.τ) (g : Language.Embedding K.τ A.carrier N.carrier) (a : N.carrier),
          K.Mem N ∧ K.Strong g ∧ Model.card N = lam0 ∧ realizes N (g.comp f) a ∧ ∀ b, g b ≠ a) ∧
      (∀ (A : Model K.τ) (f : Language.Embedding K.τ M0.carrier A.carrier)
        (N1 N2 : Model K.τ)
        (g1 : Language.Embedding K.τ A.carrier N1.carrier)
        (g2 : Language.Embedding K.τ A.carrier N2.carrier)
        (a1 : N1.carrier) (a2 : N2.carrier),
        K.Mem A → K.Strong f → Model.card A = lam0 →
        K.Mem N1 → K.Mem N2 → Model.card N1 = lam0 → Model.card N2 = lam0 →
        K.Strong g1 → K.Strong g2 →
        realizes N1 (g1.comp f) a1 → realizes N2 (g2.comp f) a2 →
        (∀ b, g1 b ≠ a1) → (∀ b, g2 b ≠ a2) →
        ∃ (N : Model K.τ) (h1 : Language.Embedding K.τ N1.carrier N.carrier)
          (h2 : Language.Embedding K.τ N2.carrier N.carrier),
          K.Mem N ∧ K.Strong h1 ∧ K.Strong h2 ∧ h1 a1 = h2 a2 ∧ ∀ x, h1 (g1 x) = h2 (g2 x)) ∧
      (∀ (M N : Model K.τ) (f : Language.Embedding K.τ M0.carrier M.carrier)
        (g : Language.Embedding K.τ M.carrier N.carrier) (a : M.carrier),
        K.Mem M → K.Mem N → K.Strong f → K.Strong g →
        (realizes M f a ↔ realizes N (g.comp f) (g a))) ∧
      (∀ (M : Model K.τ) (f : Language.Embedding K.τ M0.carrier M.carrier) (a : M.carrier),
        realizes M f a →
        ∃ (S : Model K.τ) (s : Language.Embedding K.τ S.carrier M.carrier)
          (fS : Language.Embedding K.τ M0.carrier S.carrier) (b : S.carrier),
          K.Mem S ∧ K.Strong s ∧ K.Strong fS ∧ Model.card S = lam0 ∧ (∀ m, s (fS m) = f m) ∧
          s b = a ∧ realizes S fS b) := by
  classical
  -- K is categorical in λ₀: carry `ps` to `M₀`
  obtain ⟨φ⟩ := hlam0.closedLevel.cat.unique_model M0 As hM hAs hcard hAsc
  have hφ : K.Strong φ.toEmbedding := strong_of_equiv K φ hM
  have hφs : K.Strong φ.symm.toEmbedding := strong_of_equiv K φ.symm hAs
  let p0 : SingletonGaloisType K lam0 M0 := ⟨ps.N, ps.g.comp φ.toEmbedding, ps.c, ps.mem,
    K.strong_trans _ _ hφ ps.strong, ps.card, fun y => ps.out (φ y)⟩
  have hmin0 : p0.Minimal := by
    intro B e hB he hBc q1 q2 h1 h2
    have conv : ∀ q, SingletonGaloisType.Extends e p0 q → SingletonGaloisType.Extends (e.comp φ.symm.toEmbedding) ps q := by
      rintro q ⟨P, k1, k2, hP, hk1, hk2, hcomm, hc⟩
      refine ⟨P, k1, k2, hP, hk1, hk2, fun y => ?_, hc⟩
      have := hcomm (φ.symm y)
      calc k1 (ps.g y) = k1 (ps.g (φ (φ.symm y))) := by rw [φ.apply_symm_apply]
        _ = _ := this
    exact hmin B _ hB (K.strong_trans _ _ hφs he) hBc q1 q2 (conv q1 h1) (conv q2 h2)
  -- Definition 10.3: `a` realizes `p₀` over `M₀` (via `h`) when a λ₀-model of `M₀` and `a`, strong
  -- in `M`, carries a type equal to `p₀`
  let realizes : (M : Model K.τ) → Language.Embedding K.τ M0.carrier M.carrier → M.carrier → Prop :=
    fun M h a => ∃ (q : SingletonGaloisType K lam0 M0) (t : Language.Embedding K.τ q.N.carrier M.carrier),
      K.Strong t ∧ (∀ x, t (q.g x) = h x) ∧ t q.c = a ∧ p0.Same q
  have toExt : ∀ (A : Model K.τ) (f : Language.Embedding K.τ M0.carrier A.carrier)
      (N1 : Model K.τ) (g1 : Language.Embedding K.τ A.carrier N1.carrier) (a1 : N1.carrier)
      (hN1 : K.Mem N1) (hg1 : K.Strong g1) (hN1c : Model.card N1 = lam0) (ho : ∀ b, g1 b ≠ a1),
      K.Strong f → realizes N1 (g1.comp f) a1 →
      SingletonGaloisType.Extends f p0 ⟨N1, g1, a1, hN1, hg1, hN1c, ho⟩ := by
    intro A f N1 g1 a1 hN1 hg1 hN1c ho hf ⟨q, t, ht, htg, htc, hS⟩
    let R : SingletonGaloisType K lam0 M0 := ⟨N1, g1.comp f, a1, hN1, K.strong_trans _ _ hf hg1, hN1c,
      fun y => ho (f y)⟩
    have hW : SingletonGaloisType.WExt (Language.Embedding.refl K.τ M0.carrier) q R :=
      ⟨t, ht, fun x => htg x, htc⟩
    have h2 := SingletonGaloisType.Extends.trans hlam0 hS hW.toExtends
    obtain ⟨P, k1, k2, hP, hk1, hk2, hcomm, hc⟩ := h2
    exact ⟨P, k1, k2, hP, hk1, hk2, fun x => hcomm x, hc⟩
  refine ⟨realizes, ?_, ?_, ?_, ?_, ?_⟩
  · rintro a ⟨q, t, ht, htg, htc, -⟩
    apply q.out a
    apply t.injective
    rw [htc, htg]; rfl
  · intro A f hA hf hAc
    obtain ⟨q, m, hm, hmg, hmc⟩ := infra_10_2_free_ext K hlam0 hM hA hcard hAc f hf p0
    refine ⟨q.N, q.g, q.c, q.mem, q.strong, q.card, ?_, q.out⟩
    let R : SingletonGaloisType K lam0 M0 := ⟨q.N, q.g.comp f, q.c, q.mem, K.strong_trans _ _ hf q.strong,
      q.card, fun y => q.out (f y)⟩
    refine ⟨R, Language.Embedding.refl K.τ q.N.carrier, K.strong_refl _ q.mem, fun x => rfl, rfl, ?_⟩
    exact (show SingletonGaloisType.WExt (Language.Embedding.refl K.τ M0.carrier) p0 R from
      ⟨m, hm, fun x => hmg x, hmc⟩).toExtends
  · intro A f N1 N2 g1 g2 a1 a2 hA hf hAc hN1 hN2 hN1c hN2c hg1 hg2 hr1 hr2 ho1 ho2
    obtain ⟨P, k1, k2, hP, hk1, hk2, hcomm, hc⟩ := hmin0 A f hA hf hAc _ _
      (toExt A f N1 g1 a1 hN1 hg1 hN1c ho1 hf hr1) (toExt A f N2 g2 a2 hN2 hg2 hN2c ho2 hf hr2)
    exact ⟨P, k1, k2, hP, hk1, hk2, hc, fun x => by simpa using hcomm x⟩
  · intro M N f g a hMM hN hf hg
    constructor
    · rintro ⟨q, t, ht, htg, htc, hS⟩
      refine ⟨q, g.comp t, K.strong_trans _ _ ht hg, fun x => ?_, ?_, hS⟩
      · show g (t (q.g x)) = g (f x)
        rw [htg]
      · show g (t q.c) = g a
        rw [htc]
    · rintro ⟨q, t, ht, htg, htc, hS⟩
      have hcl := hlam0.closedLevel
      have hne : ∀ y, f y ≠ a := fun y hy => q.out y (t.injective (by
        rw [htg, htc]
        show g (f y) = g a
        rw [hy]))
      have hMc : lam0 ≤ Model.card M := by
        rw [← hcard]; exact Cardinal.mk_le_of_injective f.injective
      obtain ⟨S, s, hS', hs, hSc, hcov⟩ := exists_strong_hull_exact_card K lam0 hcl.ls_lt.le
        hcl.inf M hMM hMc (Set.range f ∪ {a}) (by
          refine (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hcl.inf ?_ ?_)
          · exact Cardinal.mk_range_le.trans hcard.le
          · rw [Cardinal.mk_singleton]; exact Cardinal.one_le_aleph0.trans hcl.inf)
      have c1 : ∀ x, ∃ y, s y = f x := fun x => hcov _ (Or.inl ⟨x, rfl⟩)
      obtain ⟨a', ha'⟩ := hcov a (Or.inr (Set.mem_singleton a))
      have hf' : ∀ x, s (factorEmbedding f s c1 x) = f x :=
        fun x => congrArg (fun e => e x) (factorEmbedding_comp f s c1)
      let q' : SingletonGaloisType K lam0 M0 := ⟨S, factorEmbedding f s c1, a', hS',
        strongFactorEmbedding f s hf hs c1, hSc, fun y h => hne y (by rw [← hf' y, h, ha'])⟩
      refine ⟨q', s, hs, hf', ha', ?_⟩
      have hSame : SingletonGaloisType.Same q q' := ⟨N, t, g.comp s, hN, ht, K.strong_trans _ _ hs hg,
        fun x => by
          show t (q.g x) = g (s (factorEmbedding f s c1 x))
          rw [htg, hf']; rfl,
        by
          show t q.c = g (s a')
          rw [htc, ha']⟩
      exact SingletonGaloisType.Same.trans hlam0 hS hSame
  · rintro M f a ⟨q, t, ht, htg, htc, hS⟩
    exact ⟨q.N, t, q.g, q.c, q.mem, ht, q.strong, q.card, htg, htc,
      ⟨q, Language.Embedding.refl K.τ q.N.carrier, K.strong_refl _ q.mem, fun x => rfl, rfl, hS⟩⟩

end
end AEC
end

/-! ### From infra_10_2_minimal -/
section
/-!
- result: Proposition 10.2 (A minimal type)
- source: source/openai-tex/build/sections/10-geometry.tex:56-86
- step: A minimal p₀ therefore exists.
- excerpt: Suppose that no nonalgebraic singleton type at this level is minimal in the stated sense. ... Consequently every such type has two distinct nonalgebraic extensions over some model of size \(λ_{0}\) extending its base. ... This gives more than \(λ_{0}\) singleton types over $ A_{ϵ},$ contrary to the type bound. A minimal $ p_{0}$ therefore exists.
- note: the splitting tree has height ω and λ₀-fold branching (`infra_10_2_level`); branches are
  `ℕ → λ₀.ord.ToType`, unions along branches by `infra_10_2_union`, and distinct branches stay
  different at the top (they differ at their first splitting level, `SingletonGaloisType.same_of_extends`), contrary
  to `infra_10_2_count`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- One level of the splitting tree: a λ₀-base with a type for every node of depth `n`. -/
structure Lvl102 (K : AbstractElementaryClass.{u}) (lam0 : Cardinal.{u}) (n : ℕ) where
  A : Model K.τ
  mem : K.Mem A
  card : Model.card A = lam0
  q : (Fin n → TCar lam0) → SingletonGaloisType K lam0 A

/-- By contradiction with the splitting tree, some λ₀-model carries a minimal nonalgebraic type. -/
theorem infra_10_2_minimal (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    {lam0 : Cardinal.{u}} (hL : LamClosedLevel K lam0) {M0 : Model K.τ} (hM : K.Mem M0)
    (hcard : Model.card M0 = lam0) :
    ∃ (As : Model K.τ) (ps : SingletonGaloisType K lam0 As), K.Mem As ∧ Model.card As = lam0 ∧ ps.Minimal := by
  classical
  by_contra hcon
  have hno : ∀ (A' : Model K.τ) (p' : SingletonGaloisType K lam0 A'), K.Mem A' → Model.card A' = lam0 →
      ¬ p'.Minimal := fun A' p' h1 h2 h3 => hcon ⟨A', p', h1, h2, h3⟩
  have hpos : lam0 ≠ 0 := by
    have := hL.1; intro h; rw [h] at this; simp at this
  haveI hTne : Nonempty (TCar lam0) := by
    rw [Ordinal.nonempty_toType_iff]; simpa using hpos
  have hfin : ∀ n : ℕ, #(Fin n → TCar lam0) ≤ lam0 := by
    intro n
    have h1 : #(Fin n → TCar lam0) = #(ULift.{u} (Fin n) → TCar lam0) :=
      Cardinal.mk_congr (Equiv.arrowCongr Equiv.ulift.symm (Equiv.refl _))
    have h2 : #(ULift.{u} (Fin n)) = n := by simp
    rw [h1, ← Cardinal.power_def, Cardinal.mk_toType, Cardinal.card_ord, h2,
      Cardinal.power_natCast]
    exact Cardinal.power_nat_le (le_of_lt hL.1)
  have hstep : ∀ n (L : Lvl102 K lam0 n), ∃ (L' : Lvl102 K lam0 (n + 1))
      (e : Language.Embedding K.τ L.A.carrier L'.A.carrier), K.Strong e ∧
      (∀ s, SingletonGaloisType.WExt e (L.q (Fin.init s)) (L'.q s)) ∧
      ∀ s s', Fin.init s = Fin.init s' → s (Fin.last n) ≠ s' (Fin.last n) →
        ¬ (L'.q s).Same (L'.q s') := by
    intro n L
    obtain ⟨B, e, Q, hB, he, hBc, hW, hD⟩ :=
      infra_10_2_level K hL hno L.mem L.card (Λ := Fin n → TCar lam0) (hfin n) L.q
    refine ⟨⟨B, hB, hBc, fun s => Q (Fin.init s) (s (Fin.last n))⟩, e, he,
      fun s => hW _ _, ?_⟩
    intro s s' hi hl
    simp only
    rw [hi]
    exact hD _ _ _ hl
  obtain ⟨p0⟩ := infra_10_2_nonalg K hL M0 hM hcard
  let next : ∀ n, Lvl102 K lam0 n → Lvl102 K lam0 (n + 1) := fun n L => Classical.choose (hstep n L)
  let L : ∀ n, Lvl102 K lam0 n := fun n =>
    Nat.rec (motive := fun n => Lvl102 K lam0 n) ⟨M0, hM, hcard, fun _ => p0⟩ next n
  have hLs : ∀ n, L (n + 1) = next n (L n) := fun n => rfl
  let e : ∀ n, Language.Embedding K.τ (L n).A.carrier (L (n + 1)).A.carrier := fun n =>
    Classical.choose (Classical.choose_spec (hstep n (L n)))
  have he : ∀ n, K.Strong (e n) ∧
      (∀ s, SingletonGaloisType.WExt (e n) ((L n).q (Fin.init s)) ((L (n + 1)).q s)) ∧
      ∀ s s', Fin.init s = Fin.init s' → s (Fin.last n) ≠ s' (Fin.last n) →
        ¬ ((L (n + 1)).q s).Same ((L (n + 1)).q s') := fun n =>
    Classical.choose_spec (Classical.choose_spec (hstep n (L n)))
  obtain ⟨Aw, a, hAw, hAwc, ha, hac, hrw⟩ :=
    infra_10_2_union K hL (fun n => (L n).A) (fun n => (L n).mem) (fun n => (L n).card) e
      (fun n => (he n).1)
  let r : (ℕ → TCar lam0) → ∀ n, SingletonGaloisType K lam0 (L n).A := fun b n => (L n).q (fun i => b i)
  have hr : ∀ b n, SingletonGaloisType.WExt (e n) (r b n) (r b (n + 1)) := fun b n => (he n).2.1 (fun i : Fin (n + 1) => b i)
  let R : (ℕ → TCar lam0) → SingletonGaloisType K lam0 Aw := fun b => Classical.choose (hrw (r b) (hr b))
  have hR : ∀ b n, SingletonGaloisType.WExt (a n) (r b n) (R b) := fun b =>
    Classical.choose_spec (hrw (r b) (hr b))
  refine infra_10_2_count K hL hAw hAwc R ?_
  intro b b' hbb hS
  have hex : ∃ n, b n ≠ b' n := by
    by_contra h; push Not at h; exact hbb (funext h)
  let n := Nat.find hex
  have hn : b n ≠ b' n := Nat.find_spec hex
  have hlt : ∀ m < n, b m = b' m := fun m hm => not_not.1 (Nat.find_min hex hm)
  have hSn : (r b (n + 1)).Same (r b' (n + 1)) :=
    SingletonGaloisType.same_of_extends hL (hR b (n + 1)).toExtends (hR b' (n + 1)).toExtends hS
  refine (he n).2.2 (fun i : Fin (n + 1) => b i) (fun i : Fin (n + 1) => b' i) ?_ hn hSn
  funext i
  exact hlt i i.isLt

end
end AEC
end

/-! ### From infra_10_2_type -/
section
/-!
- result: Proposition 10.2 (A minimal type)
- source: source/openai-tex/build/sections/10-geometry.tex:31-37
- step: There is a sufficiently closed single-model level $ λ_{0}, a $ model $ M_{0} ∈ K $ of size $ λ_{0}, $ and a nonalgebraic singleton type $ p_{0} $ over $ M_{0} $ such that, over every $ M_{0} ≤_{K} A ∈ K $ of size $ λ_{0}, $ there is exactly one nonalgebraic extension of $ p_{0}. $
- excerpt: There is a sufficiently closed single-model level $ λ_{0}, a $ model $ M_{0} ∈ K $ of size $ λ_{0}, $ and a nonalgebraic singleton type $ p_{0} $ over $ M_{0} $ such that, over every $ M_{0} ≤_{K} A ∈ K $ of size $ λ_{0}, $ there is exactly one nonalgebraic extension of $ p_{0}. $ This extension is its free lift.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The splitting construction: some nonalgebraic type over `M₀` has exactly one nonalgebraic
extension to every model of size `λ₀`, and that extension is realized by a fresh element. -/
theorem infra_10_2_type (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    {lam0 : Cardinal.{u}} (hlam0 : LamClosedLevel K lam0) {M0 : Model K.τ} (hM : K.Mem M0)
    (hcard : Model.card M0 = lam0) :
    ∃ realizes : (M : Model K.τ) → Language.Embedding K.τ M0.carrier M.carrier → M.carrier → Prop,
      (∀ a : M0.carrier, ¬ realizes M0 (Language.Embedding.refl K.τ M0.carrier) a) ∧
      (∀ (A : Model K.τ) (f : Language.Embedding K.τ M0.carrier A.carrier),
        K.Mem A → K.Strong f → Model.card A = lam0 →
        ∃ (N : Model K.τ) (g : Language.Embedding K.τ A.carrier N.carrier) (a : N.carrier),
          K.Mem N ∧ K.Strong g ∧ Model.card N = lam0 ∧ realizes N (g.comp f) a ∧ ∀ b, g b ≠ a) ∧
      (∀ (A : Model K.τ) (f : Language.Embedding K.τ M0.carrier A.carrier)
        (N1 N2 : Model K.τ)
        (g1 : Language.Embedding K.τ A.carrier N1.carrier)
        (g2 : Language.Embedding K.τ A.carrier N2.carrier)
        (a1 : N1.carrier) (a2 : N2.carrier),
        K.Mem A → K.Strong f → Model.card A = lam0 →
        K.Mem N1 → K.Mem N2 → Model.card N1 = lam0 → Model.card N2 = lam0 →
        K.Strong g1 → K.Strong g2 →
        realizes N1 (g1.comp f) a1 → realizes N2 (g2.comp f) a2 →
        (∀ b, g1 b ≠ a1) → (∀ b, g2 b ≠ a2) →
        ∃ (N : Model K.τ) (h1 : Language.Embedding K.τ N1.carrier N.carrier)
          (h2 : Language.Embedding K.τ N2.carrier N.carrier),
          K.Mem N ∧ K.Strong h1 ∧ K.Strong h2 ∧ h1 a1 = h2 a2 ∧ ∀ x, h1 (g1 x) = h2 (g2 x)) ∧
      (∀ (M N : Model K.τ) (f : Language.Embedding K.τ M0.carrier M.carrier)
        (g : Language.Embedding K.τ M.carrier N.carrier) (a : M.carrier),
        K.Mem M → K.Mem N → K.Strong f → K.Strong g →
        (realizes M f a ↔ realizes N (g.comp f) (g a))) ∧
      (∀ (M : Model K.τ) (f : Language.Embedding K.τ M0.carrier M.carrier) (a : M.carrier),
        realizes M f a →
        ∃ (S : Model K.τ) (s : Language.Embedding K.τ S.carrier M.carrier)
          (fS : Language.Embedding K.τ M0.carrier S.carrier) (b : S.carrier),
          K.Mem S ∧ K.Strong s ∧ K.Strong fS ∧ Model.card S = lam0 ∧ (∀ m, s (fS m) = f m) ∧
          s b = a ∧ realizes S fS b) := by
  obtain ⟨As, ps, hAs, hAsc, hmin⟩ := infra_10_2_minimal K hlam0 hM hcard
  exact infra_10_2_transport K hlam0 hAs hAsc ps hmin hM hcard

end
end AEC
end
