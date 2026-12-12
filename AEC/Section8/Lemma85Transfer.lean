module

public import AEC.Section8.Lemma85Union
public import AEC.Section7.GeneralIsolation
public import AEC.Section7.GeneralTheorem79Scheme
public import AEC.Section6.infra_610s_unique
public import AEC.Section6.infra_613s_local
public import AEC.Section8.TiedAlongGeneral

/-!
# The whole-base transfer reduction for Lemma 8.5

For a raw chain union, transfer every bounded tuple, jointly with the mark and
over the entire union base, to an all-dominated comparison object. This supplies
both semantic obligations needed to make the raw union a marked pair.
-/

@[expose] public section

namespace AEC

universe u

open Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
  {W : WorkingScheme K S} {P : StationaryPrescription K S W}

private theorem cofinal_ordinal (I : Type u) [LinearOrder I] [Nonempty I] :
    ∃ δ : Ordinal.{u}, 0 < δ ∧ Order.IsSuccLimit δ ∧
      ∃ f : ∀ i : Ordinal.{u}, i < δ → I,
        (∀ i j hi hj, i ≤ j → f i hi ≤ f j hj) ∧
        ∀ x, ∃ i hi, x ≤ f i hi := by
  classical
  by_cases ht : ∃ t : I, ∀ x, x ≤ t
  · obtain ⟨t, ht⟩ := ht
    exact ⟨Ordinal.omega0, Ordinal.omega0_pos, Ordinal.isSuccLimit_omega0,
      fun _ _ => t, fun _ _ _ _ _ => le_rfl, fun x => ⟨0, Ordinal.omega0_pos, ht x⟩⟩
  have : NoMaxOrder I := ⟨fun x => by
    by_contra! h
    exact ht ⟨x, h⟩⟩
  let r := WellOrderingRel (α := I)
  let s : Set I := {a | ∀ b, r b a → b < a}
  have : WellFounded r := IsWellOrder.wf
  have hc : IsCofinal s := isCofinal_setOfPred_imp_lt r
  have : Nonempty s := hc.nonempty.to_subtype
  have : NoMaxOrder s := hc.noMaxOrder
  have : WellFoundedLT s := (InvImage.wf (fun x : s => x.1) (IsWellOrder.wf (r := r))).mono
    (fun (a b : s) (hab : a < b) => by
      rcases trichotomous_of r a.1 b.1 with h | h | h
      · exact h
      · exact False.elim (ne_of_lt hab (Subtype.ext h))
      · exact False.elim ((a.2 _ h).asymm hab))
  let δ := Ordinal.type (α := s) (· < ·)
  have hδ : 0 < δ := bot_lt_iff_ne_bot.2 (Ordinal.type_ne_zero_of_nonempty _)
  let f : ∀ i : Ordinal.{u}, i < δ → I :=
    fun i hi => (Ordinal.enum (α := s) (· < ·) ⟨i, hi⟩).1
  refine ⟨δ, hδ, Order.isSuccLimit_iff_of_orderBot.2
    ⟨ne_of_gt hδ, Ordinal.isSuccPrelimit_type_lt⟩, f, ?_, ?_⟩
  · intro i j hi hj hij
    have hh : (Ordinal.enum (α := s) (· < ·) ⟨i, hi⟩) ≤
        Ordinal.enum (α := s) (· < ·) ⟨j, hj⟩ :=
      not_lt.1 ((Ordinal.enum_le_enum (· < ·)).2 hij)
    exact hh
  · intro x
    obtain ⟨y, hy, hxy⟩ := hc x
    refine ⟨Ordinal.typein (α := s) (· < ·) ⟨y, hy⟩,
      Ordinal.typein_lt_type _ _, ?_⟩
    simpa only [f, Ordinal.enum_typein] using hxy

/-- Finite stationary continuity for the prescribed mark on an ordinal chain.
The tuple is read in the actual union host, not in a chosen proper stage. -/
theorem infra_85_mark_at_limit [CategoricalUnbounded K]
    (hW : IsWorkingPackage W) (hTA : P.TiedAlongGeneral)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ R, EligibleSubclass T5 R ∧
      ∀ μ, μ ∈ R → ∀ (hμ : μ ∈ W.eligible) (C : General.SameLevelChain W hμ)
        (q : TupleOver K S W hμ C.unionObj), q.ν = μ → Finite q.idx →
        (∀ i (hi : i < C.δ), ∃ e,
          SameGaloisType (q.restrict (C.toUnion i hi) (C.toUnion_arrow i hi))
            (P.assign hμ (C.obj i hi)) e (Equiv.refl _)) →
        ∃ e, SameGaloisType q (P.assign hμ C.unionObj) e (Equiv.refl _) := by
  obtain ⟨R1, h1, hlocal⟩ := infra_613s_local W hW T5 hT5
  obtain ⟨R2, h2, hunique⟩ := infra_610s_unique W hW T5 hT5
  refine ⟨R1 ∩ R2, h1.inter h2, ?_⟩
  rintro μ ⟨hμ1, hμ2⟩ hμ C q hq hfin hstage
  have hqμ : #q.idx < μ :=
    (Cardinal.lt_aleph0_of_finite _).trans_le (W.eligible_infinite μ hμ)
  have hqcf : #q.idx < C.δ.cof :=
    (Cardinal.lt_aleph0_of_finite _).trans_le
      (Ordinal.aleph0_le_cof_iff.2 (Ordinal.one_lt_cof_iff.2 C.hlim.2))
  obtain ⟨i, hi, hfree⟩ := hlocal μ hμ1 hμ C q hq hqμ hqcf
  obtain ⟨e, he⟩ := hstage i hi
  let a := (P.arity hμ (C.obj i hi)).trans (P.arity hμ C.unionObj).symm
  have hpres := (hTA _ _ (C.toUnion i hi) (C.toUnion_arrow i hi)).2
  have hpres' := infra_79s_tiedFreeMixed_left_congr (C.toUnion i hi) a e hpres
    (q' := q.restrict (C.toUnion i hi) (C.toUnion_arrow i hi)) (fun {β} Z hβ => by
      have hs : #(q.idx ⊕ β) < μ :=
        WorkingScheme.sum_mk_lt_of_lt (W.eligible_infinite μ hμ) hqμ hβ
      have hs' : #((P.assign hμ (C.obj i hi)).idx ⊕ β) < μ := by
        rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id,
          ← Cardinal.mk_congr e]
        simpa only [Cardinal.mk_sum, Cardinal.lift_id, TupleOver.restrict] using hs
      have d := infra_79s_diagramEq_of_sameGalois he Z
        (by simpa only [TupleOver.restrict, hq] using hs')
        (by simpa only [P.assign_level] using hs')
      refine infra_79s_dEq_transport d (Equiv.sumCongr e (Equiv.refl β)) ?_ ?_
      · rintro (j | j)
        · change q.val j = q.val (e.symm (e j))
          rw [Equiv.symm_apply_apply]
        · rfl
      · rintro (j | j) <;> rfl)
  have hg := hunique μ μ hμ2 hμ2 hμ hμ le_rfl (C.toUnion i hi) (C.toUnion_arrow i hi)
    (q.restrict (C.toUnion i hi) (C.toUnion_arrow i hi)) q (P.assign hμ C.unionObj)
    (Equiv.refl _) (e.trans a) hq hqμ hq (P.assign_level _ _) hfree hpres'
  exact ⟨e.trans a, SameGaloisType.unswap_refl hg⟩

/-- Finite stationary continuity also applies to a nonempty linear-order chain.
Only the base cocone must cover; the index set need not be bounded by the level. -/
theorem infra_85_mark_on_chain [CategoricalUnbounded K]
    (hW : IsWorkingPackage W) (hTA : P.TiedAlongGeneral)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ R, EligibleSubclass T5 R ∧
      ∀ μ, μ ∈ R → ∀ (hμ : μ ∈ W.eligible) (I : Type u) [LinearOrder I] [Nonempty I]
        (level : I → Cardinal.{u}) (eligible : ∀ i, level i ∈ W.eligible)
        (obj : ∀ i, W.Object (level i) (eligible i)), (∀ i, level i = μ) →
        ∀ (step : ∀ i j, i ≤ j →
          SystemArrow K S (W.asSystem (eligible i) (obj i)) (W.asSystem (eligible j) (obj j))),
        (∀ i j h, W.permitted (X := obj i) (Y := obj j) (step i j h)) →
        (∀ i j k (hij : i ≤ j) (hjk : j ≤ k),
          SystemArrow.comp (step i j hij) (step j k hjk) = step i k (hij.trans hjk)) →
        ∀ (X : W.Object μ hμ)
          (leg : ∀ i, SystemArrow K S (W.asSystem (eligible i) (obj i)) (W.asSystem hμ X))
          (hleg : ∀ i, W.permitted (X := obj i) (Y := X) (leg i)),
        (∀ i j (h : i ≤ j), SystemArrow.comp (step i j h) (leg j) = leg i) →
        (∀ v (x : ((W.asSystem hμ X).obj v).carrier), ∃ i y, (leg i).onVertex v y = x) →
        ∀ q : TupleOver K S W hμ X, q.ν = μ → Finite q.idx →
        (∀ i, ∃ e, SameGaloisType (q.restrict (leg i) (hleg i))
          (P.assign (eligible i) (obj i)) e (Equiv.refl _)) →
        ∃ e, SameGaloisType q (P.assign hμ X) e (Equiv.refl _) := by
  obtain ⟨R, hR, hm⟩ := infra_85_mark_at_limit hW hTA T5 hT5
  refine ⟨R, hR, ?_⟩
  intro μ hμR hμ I _ _ level eligible obj hlevel step hstep hcomp X leg hleg hcompat hcov
    q hq hfin hstage
  have heq : level = fun _ => μ := funext hlevel
  subst level
  obtain ⟨δ, hδ, hlim, f, hf, hcof⟩ := cofinal_ordinal I
  let D : General.SameLevelChain W hμ :=
    { δ := δ
      hlim := ⟨hδ, hlim⟩
      obj := fun i hi => obj (f i hi)
      le := fun hi hj hij => step _ _ (hf _ _ hi hj hij)
      le_arrow := fun _ _ _ => hstep _ _ _
      le_comp := fun _ _ _ _ _ => hcomp _ _ _ _ _
      unionObj := X
      toUnion := fun i hi => leg (f i hi)
      toUnion_arrow := fun _ _ => hleg _
      toUnion_comp := fun _ _ _ => hcompat _ _ _
      joint := fun x => by
        obtain ⟨i, y, hy⟩ := hcov x.1 x.2
        obtain ⟨j, hj, hij⟩ := hcof i
        refine ⟨j, hj, (step i (f j hj) hij).mapOcc ⟨x.1, y⟩, ?_⟩
        change (SystemArrow.comp (step i (f j hj) hij) (leg (f j hj))).mapOcc ⟨x.1, y⟩ = x
        rw [hcompat]
        exact Sigma.ext rfl (heq_of_eq hy) }
  exact hm μ hμR hμ D q hq hfin (fun i hi => hstage (f i hi))

private theorem isolated_of_same_type (hW : IsWorkingPackage W)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (hap : General.AmalgamationAt W hμ)
    {A : W.Object μ hμ} {q r : TupleOver K S W hμ A} {β γ : Type u}
    (e : q.idx ≃ β ⊕ γ) (f : r.idx ≃ β ⊕ γ)
    (hq : q.ν = μ) (hr : r.ν = μ) (hlen : #(β ⊕ γ) < μ)
    (h : SameGaloisType q r e f) (hi : IsRelativelyIsolated r f) :
    IsRelativelyIsolated q e := by
  obtain ⟨ι, Z, hZ, hIso⟩ := hi
  have hm : SameGaloisType (r.marginal f) (q.marginal e)
      (Equiv.refl β) (Equiv.refl β) := by
    obtain ⟨ρ, hρ, H, g, g', hg, hg', hs, hv⟩ := h.symm
    exact ⟨ρ, hρ, H, g, g', hg, hg', hs, fun i => hv (Sum.inl i)⟩
  have hd := General.isolation_diagram hW hr hq h.symm Z
    (WorkingScheme.sum_mk_lt_of_lt (W.eligible_infinite μ hμ) hlen hZ)
  refine ⟨ι, Z, hZ, fun q' e' hq' hm' hd' => ?_⟩
  have hmr := General.isolation_trans hW hap
    (p := r.marginal f) (q := q.marginal e) (r := q'.marginal e') hr hq hq' hm hm'
  have hrr := hIso q' e' hq' hmr (W.diagram_trans _ _ _ _ _ _ hd hd')
  exact General.isolation_trans hW hap hq hr hq' h hrr

namespace MarkedChain85.RawUnion

variable {μ : Cardinal.{u}} {I : Type u} [LinearOrder I] [Nonempty I]
  {C : MarkedChain85 W P μ I} (U : C.RawUnion)

theorem stage_mark_type (hW : IsWorkingPackage W) (i : I)
    (hap : General.AmalgamationAt W (C.pair i).hμ) :
    ∃ e, SameGaloisType
      ((asTuple U.incl U.incl_arrow U.mark).restrict (U.legX i) (U.legX_arrow i))
      (P.assign (C.pair i).hμ (C.pair i).X) e (Equiv.refl _) := by
  let e := (C.markEquiv i).symm.trans (C.pair i).realEq
  have ht : SameGaloisType
      ((asTuple U.incl U.incl_arrow U.mark).restrict (U.legX i) (U.legX_arrow i))
      (asTuple (C.pair i).incl (C.pair i).incl_arrow (C.pair i).b) e (C.pair i).realEq := by
    refine ⟨μ, C.eligible, U.Y, SystemArrow.refl _, U.legY i,
      W.structural_iso _ _ _ (W.isStructIso_refl _), U.legY_arrow i, ?_, ?_⟩
    · intro v
      exact congrArg (fun f => f.onVertex v) (U.square i).symm
    · intro j
      exact (U.preserves_mark i ((C.pair i).realEq.symm j)).symm
  exact ⟨e, General.isolation_trans hW hap
    (p := (asTuple U.incl U.incl_arrow U.mark).restrict (U.legX i) (U.legX_arrow i))
    (q := asTuple (C.pair i).incl (C.pair i).incl_arrow (C.pair i).b)
    (r := P.assign (C.pair i).hμ (C.pair i).X)
    (C.level i).symm rfl (P.assign_level _ _) ht (C.pair i).realizes⟩

/-- The comparison object is over the actual union base; every coordinate of
every bounded joint tuple is matched, including repeated entries. -/
def TransfersTo (B : W.Object μ C.eligible)
    (j : SystemArrow K S (W.asSystem C.eligible U.X) (W.asSystem C.eligible B))
    (hj : W.permitted (X := U.X) (Y := B) j)
    (b : (C.pair C.origin).bIdx → Occurrence K S (W.asSystem C.eligible B)) : Prop :=
  ∀ (α : Type u) (d : α → Occurrence K S (W.asSystem C.eligible U.Y)), #α < μ →
    ∃ d' : α → Occurrence K S (W.asSystem C.eligible B),
      SameGaloisType (asTuple U.incl U.incl_arrow (seqJoint U.mark d))
        (asTuple j hj (seqJoint b d')) (Equiv.refl _) (Equiv.refl _)

theorem dominated_of_transfer (hW : IsWorkingPackage W)
    (hap : General.AmalgamationAt W C.eligible)
    {B : W.Object μ C.eligible}
    {j : SystemArrow K S (W.asSystem C.eligible U.X) (W.asSystem C.eligible B)}
    {hj : W.permitted (X := U.X) (Y := B) j}
    {b : (C.pair C.origin).bIdx → Occurrence K S (W.asSystem C.eligible B)}
    (hd : AllDominated j hj _ b) (ht : U.TransfersTo B j hj b) :
    AllDominated U.incl U.incl_arrow _ U.mark := by
  have : Finite (C.pair C.origin).bIdx := Finite.of_equiv _
    ((C.pair C.origin).realEq.trans (P.arity _ _)).symm
  have hb : #(C.pair C.origin).bIdx < μ :=
    (Cardinal.lt_aleph0_of_finite _).trans_le (W.eligible_infinite μ C.eligible)
  intro α d hα
  obtain ⟨d', hh⟩ := ht α d hα
  exact isolated_of_same_type hW hap
    (q := asTuple U.incl U.incl_arrow (seqJoint U.mark d))
    (r := asTuple j hj (seqJoint b d')) (β := (C.pair C.origin).bIdx) (γ := α)
    (Equiv.refl _) (Equiv.refl _) rfl rfl
    (WorkingScheme.sum_mk_lt_of_lt (W.eligible_infinite μ C.eligible) hb hα) hh (hd α d' hα)

theorem realizes_of_transfer (hW : IsWorkingPackage W)
    (hap : General.AmalgamationAt W C.eligible)
    {B : W.Object μ C.eligible}
    {j : SystemArrow K S (W.asSystem C.eligible U.X) (W.asSystem C.eligible B)}
    {hj : W.permitted (X := U.X) (Y := B) j}
    {b : (C.pair C.origin).bIdx → Occurrence K S (W.asSystem C.eligible B)}
    (e : (C.pair C.origin).bIdx ≃ (P.assign C.eligible U.X).idx)
    (hr : SameGaloisType (asTuple j hj b) (P.assign C.eligible U.X) e (Equiv.refl _))
    (ht : U.TransfersTo B j hj b) :
    SameGaloisType (asTuple U.incl U.incl_arrow U.mark)
      (P.assign C.eligible U.X) e (Equiv.refl _) := by
  have hz : #PEmpty.{u + 1} < μ := by
    rw [Cardinal.mk_pempty]
    exact (Cardinal.aleph0_pos.trans_le (W.eligible_infinite μ C.eligible))
  obtain ⟨d, hd⟩ := ht PEmpty (fun i => i.elim) hz
  have hm : SameGaloisType (asTuple U.incl U.incl_arrow U.mark) (asTuple j hj b) e e := by
    obtain ⟨ρ, hρ, H, g, g', hg, hg', hs, hv⟩ := hd
    exact ⟨ρ, hρ, H, g, g', hg, hg', hs, fun i => hv (Sum.inl (e.symm i))⟩
  exact General.isolation_trans hW hap rfl rfl (P.assign_level _ _) hm hr

theorem hasUnion_of_transfer (hW : IsWorkingPackage W)
    (hap : General.AmalgamationAt W C.eligible)
    {B : W.Object μ C.eligible}
    {j : SystemArrow K S (W.asSystem C.eligible U.X) (W.asSystem C.eligible B)}
    {hj : W.permitted (X := U.X) (Y := B) j}
    {b : (C.pair C.origin).bIdx → Occurrence K S (W.asSystem C.eligible B)}
    (hr : ∃ e, SameGaloisType (asTuple j hj b) (P.assign C.eligible U.X) e (Equiv.refl _))
    (hd : AllDominated j hj _ b) (ht : U.TransfersTo B j hj b) : C.HasUnion := by
  obtain ⟨e, he⟩ := hr
  exact C.hasUnion_of_raw U ⟨e, U.realizes_of_transfer hW hap e he ht⟩
    (U.dominated_of_transfer hW hap hd ht)

end MarkedChain85.RawUnion

/-- The common finite mark of every raw union realizes the prescription on a
tail. This does not use domination of the union. -/
theorem infra_85_union_mark [CategoricalUnbounded K]
    (hW : IsWorkingPackage W) (hTA : P.TiedAlongGeneral)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ R, ∃ _hR : Tail W.eligible R, R ⊆ T5 ∧
      ∀ μ, μ ∈ R → ∀ (I : Type u) [LinearOrder I] [Nonempty I]
        (C : MarkedChain85 W P μ I) (U : C.RawUnion),
        ∃ e, SameGaloisType (asTuple U.incl U.incl_arrow U.mark)
          (P.assign C.eligible U.X) e (Equiv.refl _) := by
  obtain ⟨T1, h1, hm⟩ := infra_85_mark_on_chain hW hTA T5 hT5
  obtain ⟨R, hR, hsub, hap⟩ := retAmalgamationTail W hW T1 (h1.trans hT5)
  refine ⟨R, hR, fun μ hμ => h1.1 (hsub hμ), ?_⟩
  intro μ hμ I _ _ C U
  have : Finite (C.pair C.origin).bIdx := Finite.of_equiv _
    ((C.pair C.origin).realEq.trans (P.arity _ _)).symm
  refine hm μ (hsub hμ) C.eligible I
    (fun i => (C.pair i).μ) (fun i => (C.pair i).hμ) (fun i => (C.pair i).X)
    C.level (fun i j h => (C.step i j h).onX)
    (fun i j h => (C.step i j h).onX_arrow)
    (fun i j k h h' => (C.comp i j k h h').1)
    U.X U.legX U.legX_arrow U.compatX U.coversX
    (asTuple U.incl U.incl_arrow U.mark) rfl
    (by change Finite (C.pair C.origin).bIdx; infer_instance) ?_
  intro i
  apply U.stage_mark_type hW i
  have hlev := C.level i
  generalize (C.pair i).hμ = hi
  generalize (C.pair i).μ = ν at hi hlev ⊢
  subst ν
  exact (hap μ hμ).1

/-- Theorem 7.9 supplies the all-dominated comparison object with the same finite
mark type as the raw union. It does not yet identify tuples extending the mark. -/
theorem infra_85_comparison_object [CategoricalUnbounded K]
    (hW : IsWorkingPackage W) (T5 : Set Cardinal.{u})
    (hT5 : EligibleSubclass W.eligible T5) (Cl : General.LevelClosure W T5) :
    ∃ R, EligibleSubclass T5 R ∧
      ∀ μ, μ ∈ R → ∀ (I : Type u) [LinearOrder I] [Nonempty I]
        (C : MarkedChain85 W P μ I) (U : C.RawUnion),
        ∃ (B : W.Object μ C.eligible)
          (j : SystemArrow K S (W.asSystem C.eligible U.X) (W.asSystem C.eligible B))
          (hj : W.permitted (X := U.X) (Y := B) j)
          (b : (C.pair C.origin).bIdx → Occurrence K S (W.asSystem C.eligible B)),
          AllDominated j hj _ b ∧
          SameGaloisType (asTuple U.incl U.incl_arrow U.mark) (asTuple j hj b)
            (Equiv.refl _) (Equiv.refl _) := by
  obtain ⟨R, hR, hex⟩ := general_theorem_7_9_scheme_exists W hW T5 hT5 Cl
  refine ⟨R, hR, ?_⟩
  intro μ hμ I _ _ C U
  have : Finite (C.pair C.origin).bIdx := Finite.of_equiv _
    ((C.pair C.origin).realEq.trans (P.arity _ _)).symm
  exact hex μ hμ U.X (asTuple U.incl U.incl_arrow U.mark) rfl
    (Or.inl (by change Finite (C.pair C.origin).bIdx; infer_instance))

/-- Once domination is established on an eligible subclass, the finite mark
continuity theorem supplies the other semantic clause on a further tail. -/
theorem infra_85_of_domination [CategoricalUnbounded K]
    (hW : IsWorkingPackage W) (hTA : P.TiedAlongGeneral)
    (hdom : ∃ R, EligibleSubclass W.eligible R ∧
      ∀ μ, μ ∈ R → ∀ (I : Type u) [LinearOrder I] [Nonempty I]
        (C : MarkedChain85 W P μ I) (U : C.RawUnion),
        AllDominated U.incl U.incl_arrow _ U.mark) :
    Lemma85Conclusion W P := by
  obtain ⟨R, hR, hdom⟩ := hdom
  obtain ⟨T, hT, hsub, hm⟩ := infra_85_union_mark hW hTA R hR
  exact infra_85_of_raw_union hW.1 T hT
    (fun μ hμ I _ _ C U => ⟨hm μ hμ I C U, hdom μ (hsub hμ) I C U⟩)

/-- The data needed at the final limit of the small-pair construction. Neither
small-pair chain closure nor isolation of the source union is assumed. -/
structure RetractedComparison85 {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    (hν : ν ∈ W.eligible) {C T B : W.Object μ hμ}
    (cT : SystemArrow K S (W.asSystem hμ C) (W.asSystem hμ T))
    (cB : SystemArrow K S (W.asSystem hμ C) (W.asSystem hμ B)) where
  A : W.Object ν hν
  U : W.Object ν hν
  incl : SystemArrow K S (W.asSystem hν A) (W.asSystem hν U)
  incl_arrow : W.permitted (X := A) (Y := U) incl
  toC : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ C)
  toT : SystemArrow K S (W.asSystem hν U) (W.asSystem hμ T)
  toB : SystemArrow K S (W.asSystem hν U) (W.asSystem hμ B)
  toC_arrow : W.permitted (X := A) (Y := C) toC
  toT_arrow : W.permitted (X := U) (Y := T) toT
  toB_arrow : W.permitted (X := U) (Y := B) toB
  squareT : SystemArrow.comp toC cT = SystemArrow.comp incl toT
  squareB : SystemArrow.comp toC cB = SystemArrow.comp incl toB
  rIdx : Type u
  rCard : #rIdx = ν
  rT : rIdx → SystemArrow K S (W.asSystem hμ T) (W.asSystem hμ C)
  rB : rIdx → SystemArrow K S (W.asSystem hμ B) (W.asSystem hμ C)
  rT_arrow : ∀ i, W.permitted (X := T) (Y := C) (rT i)
  rB_arrow : ∀ i, W.permitted (X := B) (Y := C) (rB i)
  fixesT : ∀ a : Occurrence K S (W.asSystem hμ C),
    Finite {i : rIdx // (rT i).onVertex a.1 (cT.onVertex a.1 a.2) ≠ a.2}
  fixesB : ∀ a : Occurrence K S (W.asSystem hμ C),
    Finite {i : rIdx // (rB i).onVertex a.1 (cB.onVertex a.1 a.2) ≠ a.2}
  imagesT : ∀ v i (x : ((W.asSystem hν U).obj v).carrier),
    ∃ y, toC.onVertex v y = (rT i).onVertex v (toT.onVertex v x)
  imagesB : ∀ v i (x : ((W.asSystem hν U).obj v).carrier),
    ∃ y, toC.onVertex v y = (rB i).onVertex v (toB.onVertex v x)

/-- Equation (9) at a retraction-closed limit follows from the two applications
of Lemma 6.17 and uniqueness of the mixed tied-free lift. -/
theorem infra_85_types_of_retractions [CategoricalUnbounded K]
    (hW : IsWorkingPackage W) (T5 : Set Cardinal.{u})
    (hT5 : EligibleSubclass W.eligible T5) (Cl : General.LevelClosure W T5) :
    ∃ R, EligibleSubclass T5 R ∧
      ∀ {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible},
      ν ∈ R → μ ∈ R → ν ≤ μ → ν ∈ testingClosed Cl Order.succ →
      ∀ {C T B : W.Object μ hμ}
        (cT : SystemArrow K S (W.asSystem hμ C) (W.asSystem hμ T))
        (cB : SystemArrow K S (W.asSystem hμ C) (W.asSystem hμ B))
        (hcT : W.permitted (X := C) (Y := T) cT)
        (hcB : W.permitted (X := C) (Y := B) cB)
        (F : RetractedComparison85 hν cT cB)
        {α : Type u} (d : α → Occurrence K S (W.asSystem hν F.U)), #α < ν →
        SameGaloisType
          (asTuple cT hcT (F.toT.mapOcc ∘ d)) (asTuple cB hcB (F.toB.mapOcc ∘ d))
          (Equiv.refl _) (Equiv.refl _) := by
  obtain ⟨R, hR, hunique⟩ := infra_610s_unique W hW T5 hT5
  refine ⟨R, hR, ?_⟩
  intro μ ν hμ hν hνR hμR hνμ hνCl C T B cT cB hcT hcB F α d hd
  have hT := general_lemma_6_17_at hW Cl hνCl C T F.A F.U F.toC F.toT cT F.incl
    hνμ F.toC_arrow F.toT_arrow hcT F.incl_arrow
    (fun v => congrArg (fun f => f.onVertex v) F.squareT)
    F.rT F.rCard F.rT_arrow F.fixesT F.imagesT d hd
  have hB := general_lemma_6_17_at hW Cl hνCl C B F.A F.U F.toC F.toB cB F.incl
    hνμ F.toC_arrow F.toB_arrow hcB F.incl_arrow
    (fun v => congrArg (fun f => f.onVertex v) F.squareB)
    F.rB F.rCard F.rB_arrow F.fixesB F.imagesB d hd
  exact hunique ν μ hνR hμR hν hμ hνμ F.toC F.toC_arrow
    (asTuple F.incl F.incl_arrow d)
    (asTuple cT hcT (F.toT.mapOcc ∘ d)) (asTuple cB hcB (F.toB.mapOcc ∘ d))
    (Equiv.refl _) (Equiv.refl _) rfl hd rfl rfl hT hB

end AEC
