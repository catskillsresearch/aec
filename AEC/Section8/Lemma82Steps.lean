module

public import AEC.Section8.MarkedPair
public import AEC.Section8.ReflectSingle
public import AEC.Section8.Lemma82PointedGeneral
public import AEC.Section8.MarkedPairExistsGeneral
public import AEC.Section5.Results
public import AEC.Section7.GeneralPackage

/-!
# Lemma 8.2 English proof-step stubs

Sentence-level infra tips matching the English proof in `AEC/Section8/text.md`
(Existence via Thm 7.9 → pointed via Prop 7.5 → iso extend → same-level orbits →
mixed preservation → mixed reflection → closure bounds → assemble). Path A
`infra_82_*_single` tips are hard predecessors of the corresponding general-port
tips; proofs stay `sorry` until scaffolding for this tip is complete and work
begins in dependency order.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.2 proof): "Existence is Theorem 7.9 applied to the finite
prescription." General-`W` port of `infra_82_marked_pair_exists` / `theorem_7_9`.
Board: **Blocked (IDK)** — finite all-dominated realization (Thm 7.9) is Path A only;
`infra_82_exists_general_of_finite_realization` reduces the tip, but arbitrary-`W`
Prop 7.8 / retraction / descent are unported. Partial reductions in
`AEC/Section8/MarkedPairExistsGeneral.lean`. -/
theorem infra_82_exists_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) (_harr : Section8Arrows W) (_hiso : P.CommutesWithIso) :
    ∃ T, ∃ hT : Tail W.eligible T,
      ∀ μ (hμ : μ ∈ T) (X : W.Object μ (Tail.mem hT hμ)),
        ∃ M : MarkedPair K S W P, M.μ = μ ∧
          ∃ e : SystemArrow K S (W.asSystem _ X) (W.asSystem _ M.X),
            W.permitted (X := X) (Y := M.X) e ∧ ∀ v, Function.Bijective (e.onVertex v) := by
  sorry

/-- English (Lemma 8.2 proof): "The pointed existence and uniqueness assertions
follow from Proposition 7.5: its back-and-forth form retains prescribed bounded
tuples with the same type together with the mark. Necessity of the displayed type
condition follows from invariance." General-`W` port of `infra_82_pointed_single`.
Necessity (`→`) is `infra_82_pointed_necessity` (proved, scheme-general). Sufficiency
(`←`) is `infra_82_pointed_sufficiency_general`; Prop 7.5(2) on arbitrary `W` is the
paper leaf `infra_75_iso_arbitrary` (board tip `infra_82_prop75_baf_arbitrary`).
Section 8 hyps (`Section8Arrows`, prescription iso) stay on this tip; ordinary +
package hyps on the leaf. Path A remains `infra_82_prop75_iso_general`. -/
theorem infra_82_pointed_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) (harr : Section8Arrows W) (_hiso : P.CommutesWithIso)
    (hord : IsOrdinaryScheme W)
    (hElig : EligibleSubclass W.eligible W.eligible) :
    ∃ T, ∃ hT : Tail W.eligible T,
      ∀ (M N : MarkedPair K S W P)
        (e : SystemArrow K S (W.asSystem M.hμ M.X) (W.asSystem N.hμ N.X)),
        M.μ ∈ T → N.μ ∈ T →
        (∀ v, Function.Bijective (e.onVertex v)) →
        ∀ (he : W.permitted (X := M.X) (Y := N.X) e) (σ : M.bIdx ≃ N.bIdx)
          {ι : Type u} (t : ι → Occurrence K S (W.asSystem M.hμ M.Y))
          (t' : ι → Occurrence K S (W.asSystem N.hμ N.Y)), #ι < M.μ →
          ((∃ arr : MarkedArrow K S W P M N, arr.onX = e ∧ arr.markMap = σ ∧
              (∀ v, Function.Bijective (arr.onY.onVertex v)) ∧
              ∀ i, arr.onY.mapOcc (t i) = t' i) ↔
            ((∀ i (x : Occurrence K S (W.asSystem M.hμ M.X)), t i = M.incl.mapOcc x →
                t' i = N.incl.mapOcc (e.mapOcc x)) ∧
              SameGaloisType (asTuple M.incl M.incl_arrow (Sum.elim t M.b))
                (markedJointOver M N e he σ t') (Equiv.refl _) (Equiv.refl _))) := by
  obtain ⟨T, hTElig, h75leaf⟩ := infra_75_iso_arbitrary W hpack hord hElig
  let hT : Tail W.eligible T := ⟨hTElig.1, hTElig.2.1⟩
  refine ⟨T, hT, fun M N e hM _hN hbij he σ _ t t' hι => ?_⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨arr, hX, hσ, -, hmap⟩
    exact infra_82_pointed_necessity M N e he σ t t' arr hX hσ hmap
  · intro h
    exact infra_82_pointed_sufficiency_general harr M N e hbij he σ t t' hι h
      (fun {X Y Y₂} incl hincl incl₂ hincl₂ {bIdx} b b₂ hb hAll hAll₂ hGal =>
        (h75leaf M.μ hM (X := X) (Y := Y) incl hincl b hb hAll).1
          Y₂ incl₂ hincl₂ b₂ hAll₂ hGal)

/-- English (Lemma 8.2 proof): "An isomorphism of the two bases matching these lists
exists by bounded diagram homogeneity in C. ... The first part of the Lemma gives
an isomorphism of the pairs taking the old tuple to its image." Base iso extends
to a pair iso. Port of `infra_82_iso_single` / `infra_82_pair_extend`.

Specializes the pointed test at the empty extra tuple (`PEmpty`), after matching marks
along the free-extension identification from `P.along`. Prop 7.5(2) enters through
`infra_82_pointed_general`. -/
theorem infra_82_iso_extend_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K]
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) (harr : Section8Arrows W) (hiso : P.CommutesWithIso)
    (hord : IsOrdinaryScheme W)
    (hElig : EligibleSubclass W.eligible W.eligible) :
    ∃ T, ∃ hT : Tail W.eligible T,
      ∀ (M N : MarkedPair K S W P)
        (e : SystemArrow K S (W.asSystem M.hμ M.X) (W.asSystem N.hμ N.X)),
        M.μ ∈ T → N.μ ∈ T →
        (∀ v, Function.Bijective (e.onVertex v)) →
        W.permitted (X := M.X) (Y := N.X) e →
        ∃ arr : MarkedArrow K S W P M N, arr.onX = e ∧
          ∀ v, Function.Bijective (arr.onY.onVertex v) := by
  classical
  -- Nest amalgamation under the Prop 7.5 eligible subclass, then specialize the
  -- pointed test at the empty extra tuple.
  obtain ⟨Tpt, hTptElig, h75leaf⟩ := infra_75_iso_arbitrary W hpack hord hElig
  obtain ⟨Tam, hTam, hsub, hAm⟩ := retAmalgamationTail W hpack Tpt hTptElig
  -- Rebuild the pointed test on `Tam ⊆ Tpt` via the leaf (same as `pointed_general`).
  refine ⟨Tam, hTam, fun M N e hM hN hbij he => ?_⟩
  have hMpt : M.μ ∈ Tpt := hsub hM
  have hNpt : N.μ ∈ Tpt := hsub hN
  have hap : General.AmalgamationAt W M.hμ := by
    have := (hAm M.μ hM).1
    convert this
  have hι : #(PEmpty.{u + 1}) < M.μ := by
    rw [Cardinal.mk_eq_zero]
    exact Cardinal.aleph0_pos.trans_le (W.eligible_infinite M.μ M.hμ)
  let tEmpty : PEmpty.{u + 1} → Occurrence K S (W.asSystem M.hμ M.Y) := fun i => i.elim
  let tEmpty' : PEmpty.{u + 1} → Occurrence K S (W.asSystem N.hμ N.Y) := fun i => i.elim
  have hbase : ∀ i (x : Occurrence K S (W.asSystem M.hμ M.X)),
      tEmpty i = M.incl.mapOcc x → tEmpty' i = N.incl.mapOcc (e.mapOcc x) :=
    fun i => i.elim
  by_cases hv : Nonempty S.Vertex
  · obtain ⟨v0⟩ := hv
    have hlev : M.μ = N.μ := by
      have h1 : #((W.asSystem M.hμ M.X).obj v0).carrier = M.μ := W.vertex_card M.hμ M.X v0
      have h2 : #((W.asSystem N.hμ N.X).obj v0).carrier = N.μ := W.vertex_card N.hμ N.X v0
      rw [← h1, ← h2]
      exact Cardinal.mk_congr (Equiv.ofBijective _ (hbij v0))
    obtain ⟨σ, hMark⟩ := infra_82_mark_galois_along hpack e he hlev hap
    have hGal := infra_82_sgt_pempty_of_marks e he σ hMark
    -- Pointed sufficiency via the nested Prop 7.5 leaf.
    have hPoint :=
      infra_82_pointed_sufficiency_general harr M N e hbij he σ tEmpty tEmpty' hι
        ⟨hbase, hGal⟩
        (fun {X Y Y₂} incl hincl incl₂ hincl₂ {bIdx} b b₂ hb hAll hAll₂ hGal' =>
          (h75leaf M.μ hMpt (X := X) (Y := Y) incl hincl b hb hAll).1
            Y₂ incl₂ hincl₂ b₂ hAll₂ hGal')
    obtain ⟨arr, hX, -, hY, -⟩ := hPoint
    exact ⟨arr, hX, hY⟩
  · obtain ⟨e0, -, -⟩ := P.along e he
    let σ : M.bIdx ≃ N.bIdx := M.realEq.trans (e0.trans N.realEq.symm)
    have hGal : SameGaloisType
        (asTuple M.incl M.incl_arrow (Sum.elim tEmpty M.b))
        (markedJointOver M N e he σ tEmpty') (Equiv.refl _) (Equiv.refl _) := by
      let φ : SystemArrow K S (W.asSystem M.hμ M.Y) (W.asSystem N.hμ N.Y) :=
        ⟨fun v => (hv ⟨v⟩).elim, fun v => (hv ⟨v⟩).elim, fun {i} _ _ => (hv ⟨i⟩).elim⟩
      refine ⟨N.μ, N.hμ, N.Y, φ, SystemArrow.refl _,
        (harr (X := M.Y) (Y := N.Y) φ).mpr fun v => (hv ⟨v⟩).elim,
        W.structural_iso _ _ _ (W.isStructIso_refl _), fun v => (hv ⟨v⟩).elim,
        fun i => (hv ⟨((asTuple M.incl M.incl_arrow (Sum.elim tEmpty M.b)).val
          ((Equiv.refl _).symm i)).1⟩).elim⟩
    have hPoint :=
      infra_82_pointed_sufficiency_general harr M N e hbij he σ tEmpty tEmpty' hι
        ⟨hbase, hGal⟩
        (fun {X Y Y₂} incl hincl incl₂ hincl₂ {bIdx} b b₂ hb hAll hAll₂ hGal' =>
          (h75leaf M.μ hMpt (X := X) (Y := Y) incl hincl b hb hAll).1
            Y₂ incl₂ hincl₂ b₂ hAll₂ hGal')
    obtain ⟨arr, hX, -, hY, -⟩ := hPoint
    exact ⟨arr, hX, hY⟩

/-- English (Lemma 8.2 proof): "Suppose first that a pair maps to another pair at the
same level. ... Lemma 7.2 therefore says that its joint type with the mark in the
second base is the free extension of its old joint type." Same-level orbit
preservation via Lem 7.2 + homogeneity. Port of
`infra_82_orbit_preservation_single`.

Board: **Blocked (IDK)** — Path A needs `TiedAlong` + Lem 7.2 isolation; general
`StationaryPrescription.along` is only untied `IsFreeLift`. `general_lemma_7_2` needs
`CategoricalUnbounded` + EligibleSubclass packaging on this tip's hyps. -/
theorem infra_82_orbit_same_level_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) (_harr : Section8Arrows W) (_hiso : P.CommutesWithIso) :
    ∃ T, ∃ hT : Tail W.eligible T,
      ∀ (M N : MarkedPair K S W P) (f : MarkedArrow K S W P M N), M.μ ∈ T → M.μ = N.μ →
        ∀ {ι : Type u} (t₁ t₂ : ι → Occurrence K S (W.asSystem M.hμ M.Y)), #ι < M.μ →
          (PairOrbitEq M M (Equiv.refl _) t₁ t₂ →
            PairOrbitEq N N (Equiv.refl _) (fun i => f.onY.mapOcc (t₁ i))
              (fun i => f.onY.mapOcc (t₂ i))) := by
  sorry

/-- English (Lemma 8.2 proof): "The argument also proves preservation when two small
pairs with a bounded match are mapped to a common larger level. Their joint types
with the marks lift freely by the mixed-level form of Lemma 7.2." Mixed-level
preservation half. Fragment of `infra_82_comparison_single`.
Board: **Blocked (IDK)** — same TiedAlong + Lem 7.2 gap as `orbit_same_level_general`. -/
theorem infra_82_mixed_preserve_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) (_harr : Section8Arrows W) (_hiso : P.CommutesWithIso) :
    ∃ T, ∃ hT : Tail W.eligible T,
      ∀ (M₁ M₂ N₁ N₂ : MarkedPair K S W P) (f₁ : MarkedArrow K S W P M₁ N₁)
          (f₂ : MarkedArrow K S W P M₂ N₂),
        M₁.μ ∈ T → M₁.μ = M₂.μ → N₁.μ ∈ T → N₁.μ = N₂.μ → M₁.μ < N₁.μ →
        ∀ {ι : Type u} (t₁ : ι → Occurrence K S (W.asSystem M₁.hμ M₁.Y))
          (t₂ : ι → Occurrence K S (W.asSystem M₂.hμ M₂.Y)), #ι < M₁.μ →
          ∀ σ : M₁.bIdx ≃ M₂.bIdx,
          (PairOrbitEq M₁ M₂ σ t₁ t₂ →
            PairOrbitEq N₁ N₂ (f₁.markMap.symm.trans (σ.trans f₂.markMap))
              (fun i => f₁.onY.mapOcc (t₁ i)) (fun i => f₂.onY.mapOcc (t₂ i))) := by
  sorry

/-- English (Lemma 8.2 proof): "For reflection, let a large pair isomorphism match
the two images. ... Realize a copy of this list ... mixed saturation ... Theorem 6.6
identifies the whole types. Apply the small pair isomorphism test." Mixed
reflection half (realize list + saturation + Thm 6.6).
Board: **Blocked (IDK)** — converse half of the TiedAlong + Lem 7.2 comparison package. -/
theorem infra_82_mixed_reflect_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) (_harr : Section8Arrows W) (_hiso : P.CommutesWithIso) :
    ∃ T, ∃ hT : Tail W.eligible T,
      ∀ (M₁ M₂ N₁ N₂ : MarkedPair K S W P) (f₁ : MarkedArrow K S W P M₁ N₁)
          (f₂ : MarkedArrow K S W P M₂ N₂),
        M₁.μ ∈ T → M₁.μ = M₂.μ → N₁.μ ∈ T → N₁.μ = N₂.μ → M₁.μ < N₁.μ →
        ∀ {ι : Type u} (t₁ : ι → Occurrence K S (W.asSystem M₁.hμ M₁.Y))
          (t₂ : ι → Occurrence K S (W.asSystem M₂.hμ M₂.Y)), #ι < M₁.μ →
          ∀ σ : M₁.bIdx ≃ M₂.bIdx,
          (PairOrbitEq N₁ N₂ (f₁.markMap.symm.trans (σ.trans f₂.markMap))
              (fun i => f₁.onY.mapOcc (t₁ i)) (fun i => f₂.onY.mapOcc (t₂ i)) →
            PairOrbitEq M₁ M₂ σ t₁ t₂) := by
  sorry

/-- English (Lemma 8.2 proof): "All lists used have bounds in the input arities;
closure puts them below the small level." Given a uniform bound and the input
subclass `R` from Convention 5.3, refine `R` so each bounded arity and its bound
fit in a smaller level of `R`. The smaller level cannot be required to lie in
the output subclass `T`: its least member would have no such witness.
The working-package clauses alone do not supply a countably closed `R`. -/
theorem infra_82_closure_bounds {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) (_harr : Section8Arrows W) (_hiso : P.CommutesWithIso)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R)
    (bound : Cardinal.{u} → Cardinal.{u}) :
    ∃ T, EligibleSubclass R T ∧
      ∀ μ ∈ T, ∀ κ < μ, ∃ ν ∈ R, κ ⊔ bound κ ≤ ν ∧ ν < μ := by
  let T : Set Cardinal.{u} :=
    {μ ∈ R | ∀ κ < μ, ∃ ν ∈ R, κ ⊔ bound κ ≤ ν ∧ ν < μ}
  refine ⟨T, ⟨fun _ hμ => hμ.1, ?_, ⟨?_⟩⟩, fun _ hμ => hμ.2⟩
  · intro θ
    -- Choose each next level past all bounds below the preceding level.
    let b (x : Cardinal.{u}) := x ⊔ ⨆ κ : Set.Iio x, bound κ.1
    let next (x : Cardinal.{u}) := Classical.choose (hR.2.1 (Order.succ (b x)))
    have hnext (x : Cardinal.{u}) : b x < next x ∧ next x ∈ R := by
      obtain ⟨hle, hmem⟩ := Classical.choose_spec (hR.2.1 (Order.succ (b x)))
      exact ⟨(Order.lt_succ _).trans_le hle, hmem⟩
    let f : ℕ → Cardinal.{u} :=
      fun n => Nat.rec (Classical.choose (hR.2.1 θ)) (fun _ x => next x) n
    have hstrict : StrictMono f :=
      strictMono_nat_of_lt_succ fun n => le_sup_left.trans_lt (hnext (f n)).1
    have hf (n : ℕ) : f n ∈ R := by
      cases n with
      | zero => exact (Classical.choose_spec (hR.2.1 θ)).2
      | succ n => exact (hnext (f n)).2
    have hle (n : ℕ) : f n ≤ ⨆ n, f n := le_ciSup bddAbove_of_small n
    refine ⟨⨆ n, f n, (Classical.choose_spec (hR.2.1 θ)).1.trans (hle 0),
      hR.2.2.sup f hf hstrict, ?_⟩
    intro κ hκ
    obtain ⟨n, hn⟩ := (lt_ciSup_iff' (f := f) bddAbove_of_small).mp hκ
    let costs : Set.Iio (f n) → Cardinal.{u} := fun x => bound x.1
    have hsmall : Small.{u} ↥(Set.Iio (f n)) := small_Iio (f n)
    have hbound : bound κ ≤ ⨆ x, costs x :=
      le_ciSup (f := costs) (bddAbove_of_small (h := @small_range _ _ costs hsmall)) ⟨κ, hn⟩
    have hb : κ ⊔ bound κ ≤ b (f n) := sup_le_sup hn.le hbound
    exact ⟨f (n + 1), hf (n + 1), hb.trans (hnext (f n)).1.le,
      (hstrict (Nat.lt_succ_self (n + 1))).trans_le (hle (n + 2))⟩
  · intro f hf hstrict
    refine ⟨hR.2.2.sup f (fun n => (hf n).1) hstrict, ?_⟩
    intro κ hκ
    obtain ⟨n, hn⟩ := (lt_ciSup_iff' (f := f) bddAbove_of_small).mp hκ
    obtain ⟨ν, hν, hbound, hνn⟩ := (hf n).2 κ hn
    exact ⟨ν, hν, hbound, hνn.trans_le (le_ciSup bddAbove_of_small n)⟩

/-- Remaining hole extracted from `infra_82_assemble`: tip-only `sorry` upstream of assemble.
Board: **Blocked (IDK)** — packages five English clauses; upstream exists/orbit/mixed are IDK. -/
theorem infra_82_remaining {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) (harr : Section8Arrows W) (hiso : P.CommutesWithIso) :
    ∃ T, ∃ hT : Tail W.eligible T,
      (∀ μ (hμ : μ ∈ T) (X : W.Object μ (Tail.mem hT hμ)),
        ∃ M : MarkedPair K S W P, M.μ = μ ∧
          ∃ e : SystemArrow K S (W.asSystem _ X) (W.asSystem _ M.X),
            W.permitted (X := X) (Y := M.X) e ∧ ∀ v, Function.Bijective (e.onVertex v)) ∧
      (∀ (M N : MarkedPair K S W P)
        (e : SystemArrow K S (W.asSystem M.hμ M.X) (W.asSystem N.hμ N.X)),
        M.μ ∈ T → N.μ ∈ T →
        (∀ v, Function.Bijective (e.onVertex v)) →
        W.permitted (X := M.X) (Y := N.X) e →
        ∃ arr : MarkedArrow K S W P M N, arr.onX = e ∧
          ∀ v, Function.Bijective (arr.onY.onVertex v)) ∧
      (∀ (M N : MarkedPair K S W P)
        (e : SystemArrow K S (W.asSystem M.hμ M.X) (W.asSystem N.hμ N.X)),
        M.μ ∈ T → N.μ ∈ T →
        (∀ v, Function.Bijective (e.onVertex v)) →
        ∀ (he : W.permitted (X := M.X) (Y := N.X) e) (σ : M.bIdx ≃ N.bIdx)
          {ι : Type u} (t : ι → Occurrence K S (W.asSystem M.hμ M.Y))
          (t' : ι → Occurrence K S (W.asSystem N.hμ N.Y)), #ι < M.μ →
          ((∃ arr : MarkedArrow K S W P M N, arr.onX = e ∧ arr.markMap = σ ∧
              (∀ v, Function.Bijective (arr.onY.onVertex v)) ∧
              ∀ i, arr.onY.mapOcc (t i) = t' i) ↔
            ((∀ i (x : Occurrence K S (W.asSystem M.hμ M.X)), t i = M.incl.mapOcc x →
                t' i = N.incl.mapOcc (e.mapOcc x)) ∧
              SameGaloisType (asTuple M.incl M.incl_arrow (Sum.elim t M.b))
                (markedJointOver M N e he σ t') (Equiv.refl _) (Equiv.refl _)))) ∧
      (∀ (M N : MarkedPair K S W P) (f : MarkedArrow K S W P M N), M.μ ∈ T → M.μ = N.μ →
        ∀ {ι : Type u} (t₁ t₂ : ι → Occurrence K S (W.asSystem M.hμ M.Y)), #ι < M.μ →
          (PairOrbitEq M M (Equiv.refl _) t₁ t₂ →
            PairOrbitEq N N (Equiv.refl _) (fun i => f.onY.mapOcc (t₁ i))
              (fun i => f.onY.mapOcc (t₂ i)))) ∧
      (∀ (M₁ M₂ N₁ N₂ : MarkedPair K S W P) (f₁ : MarkedArrow K S W P M₁ N₁)
          (f₂ : MarkedArrow K S W P M₂ N₂),
        M₁.μ ∈ T → M₁.μ = M₂.μ → N₁.μ ∈ T → N₁.μ = N₂.μ → M₁.μ < N₁.μ →
        ∀ {ι : Type u} (t₁ : ι → Occurrence K S (W.asSystem M₁.hμ M₁.Y))
          (t₂ : ι → Occurrence K S (W.asSystem M₂.hμ M₂.Y)), #ι < M₁.μ →
          ∀ σ : M₁.bIdx ≃ M₂.bIdx,
          (PairOrbitEq M₁ M₂ σ t₁ t₂ ↔
            PairOrbitEq N₁ N₂ (f₁.markMap.symm.trans (σ.trans f₂.markMap))
              (fun i => f₁.onY.mapOcc (t₁ i)) (fun i => f₂.onY.mapOcc (t₂ i)))) := by
  sorry

/-- English (Lemma 8.2): assemble clauses (1)–(5) of the pair isomorphism test from
the English proof-step tips. The remaining hole must obtain a common suitable tail
and package the five conjuncts; arbitrary unbounded tails need not intersect. -/
theorem infra_82_assemble {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K]
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) (harr : Section8Arrows W) (hiso : P.CommutesWithIso)
    (hord : IsOrdinaryScheme W)
    (hElig : EligibleSubclass W.eligible W.eligible) :
    ∃ T, ∃ hT : Tail W.eligible T,
      (∀ μ (hμ : μ ∈ T) (X : W.Object μ (Tail.mem hT hμ)),
        ∃ M : MarkedPair K S W P, M.μ = μ ∧
          ∃ e : SystemArrow K S (W.asSystem _ X) (W.asSystem _ M.X),
            W.permitted (X := X) (Y := M.X) e ∧ ∀ v, Function.Bijective (e.onVertex v)) ∧
      (∀ (M N : MarkedPair K S W P)
        (e : SystemArrow K S (W.asSystem M.hμ M.X) (W.asSystem N.hμ N.X)),
        M.μ ∈ T → N.μ ∈ T →
        (∀ v, Function.Bijective (e.onVertex v)) →
        W.permitted (X := M.X) (Y := N.X) e →
        ∃ arr : MarkedArrow K S W P M N, arr.onX = e ∧
          ∀ v, Function.Bijective (arr.onY.onVertex v)) ∧
      (∀ (M N : MarkedPair K S W P)
        (e : SystemArrow K S (W.asSystem M.hμ M.X) (W.asSystem N.hμ N.X)),
        M.μ ∈ T → N.μ ∈ T →
        (∀ v, Function.Bijective (e.onVertex v)) →
        ∀ (he : W.permitted (X := M.X) (Y := N.X) e) (σ : M.bIdx ≃ N.bIdx)
          {ι : Type u} (t : ι → Occurrence K S (W.asSystem M.hμ M.Y))
          (t' : ι → Occurrence K S (W.asSystem N.hμ N.Y)), #ι < M.μ →
          ((∃ arr : MarkedArrow K S W P M N, arr.onX = e ∧ arr.markMap = σ ∧
              (∀ v, Function.Bijective (arr.onY.onVertex v)) ∧
              ∀ i, arr.onY.mapOcc (t i) = t' i) ↔
            ((∀ i (x : Occurrence K S (W.asSystem M.hμ M.X)), t i = M.incl.mapOcc x →
                t' i = N.incl.mapOcc (e.mapOcc x)) ∧
              SameGaloisType (asTuple M.incl M.incl_arrow (Sum.elim t M.b))
                (markedJointOver M N e he σ t') (Equiv.refl _) (Equiv.refl _)))) ∧
      (∀ (M N : MarkedPair K S W P) (f : MarkedArrow K S W P M N), M.μ ∈ T → M.μ = N.μ →
        ∀ {ι : Type u} (t₁ t₂ : ι → Occurrence K S (W.asSystem M.hμ M.Y)), #ι < M.μ →
          (PairOrbitEq M M (Equiv.refl _) t₁ t₂ →
            PairOrbitEq N N (Equiv.refl _) (fun i => f.onY.mapOcc (t₁ i))
              (fun i => f.onY.mapOcc (t₂ i)))) ∧
      (∀ (M₁ M₂ N₁ N₂ : MarkedPair K S W P) (f₁ : MarkedArrow K S W P M₁ N₁)
          (f₂ : MarkedArrow K S W P M₂ N₂),
        M₁.μ ∈ T → M₁.μ = M₂.μ → N₁.μ ∈ T → N₁.μ = N₂.μ → M₁.μ < N₁.μ →
        ∀ {ι : Type u} (t₁ : ι → Occurrence K S (W.asSystem M₁.hμ M₁.Y))
          (t₂ : ι → Occurrence K S (W.asSystem M₂.hμ M₂.Y)), #ι < M₁.μ →
          ∀ σ : M₁.bIdx ≃ M₂.bIdx,
          (PairOrbitEq M₁ M₂ σ t₁ t₂ ↔
            PairOrbitEq N₁ N₂ (f₁.markMap.symm.trans (σ.trans f₂.markMap))
              (fun i => f₁.onY.mapOcc (t₁ i)) (fun i => f₂.onY.mapOcc (t₂ i)))) := by
  have := infra_82_exists_general W P hpack harr hiso
  have := infra_82_pointed_general W P hpack harr hiso hord hElig
  have := infra_82_iso_extend_general W P hpack harr hiso hord hElig
  have := infra_82_orbit_same_level_general W P hpack harr hiso
  have := infra_82_mixed_preserve_general W P hpack harr hiso
  have := infra_82_mixed_reflect_general W P hpack harr hiso
  have hclosure := infra_82_closure_bounds W P hpack harr hiso
  exact infra_82_remaining W P hpack harr hiso

end
end AEC
