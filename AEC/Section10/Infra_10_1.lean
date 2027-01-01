module

public import AEC.Section10.ResultsSupport
public import AEC.Section7.GeneralVocabulary

@[expose] public section
/-! ### From infra_10_1_diag_eq_transfer -/
section
/-!
- result: Lemma 10.1 (Preservation of nonalgebraicity)
- source: source/openai-tex/build/sections/10-geometry.tex:23-25
- step: "Its value is then the value of equality with an element of A. Every such equality has
  value false for p, whereas equality with its alleged realization c has value true."
- Equality between two entries of a bounded list is part of its diagram: equal diagrams of
  bounded lists agree on which entries coincide (Definition 5.2(3): homogeneity `diagram_iso`
  at one level, the mixed downward clause to reach one level).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Equal diagrams of lists bounded at both levels agree on equalities of entries. -/
theorem infra_10_1_diag_eq_transfer {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : HasMixedDownward W)
    {α : Type u} {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    (X : W.Object μ hμ) (Y : W.Object ν hν)
    (xs : α → Occurrence K S (W.asSystem hμ X)) (ys : α → Occurrence K S (W.asSystem hν Y))
    (h : W.DiagramEq (X := X) (Y := Y) xs ys) (hαμ : #α < μ) (hαν : #α < ν) (a b : α) :
    xs a = xs b ↔ ys a = ys b := by
  classical
  -- one-level case: `μ ≤ ν`; drop `ys` to level `μ` and use homogeneity there
  have key : ∀ {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
      (X : W.Object μ hμ) (Y : W.Object ν hν)
      (xs : α → Occurrence K S (W.asSystem hμ X)) (ys : α → Occurrence K S (W.asSystem hν Y)),
      W.DiagramEq (X := X) (Y := Y) xs ys → #α < μ → #α < ν → μ ≤ ν →
      (xs a = xs b ↔ ys a = ys b) := by
    intro μ ν hμ hν X Y xs ys h hαμ hαν hle
    obtain ⟨Y', g, hg, hys⟩ := hW.downward hν hμ Y α ys hle hαμ.le
    choose ys' hys' using hys
    have hpush : W.DiagramEq (X := Y') (Y := Y) ys' ys := by
      have := W.diagram_preserved Y' Y g hg ys' hαμ hαν
      have heq : (fun i => (⟨(ys' i).1, g.onVertex (ys' i).1 (ys' i).2⟩ :
          Occurrence K S (W.asSystem hν Y))) = ys := funext fun i => (hys' i).symm
      rwa [heq] at this
    have hxy' : W.DiagramEq (X := X) (Y := Y') xs ys' :=
      W.diagram_trans X Y Y' xs ys ys' h (W.diagram_symm Y' Y ys' ys hpush)
    obtain ⟨φ, hφ, hφys⟩ := (W.diagram_iso X Y' xs ys' hαμ).mp hxy'
    have hbij := W.isStructIso_bijective X Y' φ hφ
    have occ_inj : ∀ {X₁ X₂ : SystemObject K S} (k : SystemArrow K S X₁ X₂)
        (o o' : Occurrence K S X₁),
        (⟨o.1, k.onVertex o.1 o.2⟩ : Occurrence K S X₂) = ⟨o'.1, k.onVertex o'.1 o'.2⟩ →
        o = o' := by
      intro X₁ X₂ k o o' hoo
      obtain ⟨v, x⟩ := o
      obtain ⟨v', x'⟩ := o'
      simp only [Sigma.mk.injEq] at hoo
      obtain ⟨rfl, hx⟩ := hoo
      have := (k.onVertex v).injective (eq_of_heq hx)
      subst this; rfl
    constructor
    · intro hab
      rw [hys' a, hys' b, hφys a, hφys b, hab]
    · intro hab
      rw [hys' a, hys' b] at hab
      have h1 := occ_inj g _ _ hab
      rw [hφys a, hφys b] at h1
      exact occ_inj φ _ _ h1
  rcases le_total μ ν with hle | hle
  · exact key X Y xs ys h hαμ hαν hle
  · exact (key Y X ys xs (W.diagram_symm X Y xs ys h) hαν hαμ hle).symm

end
end AEC
end

/-! ### From infra_10_1_move -/
section
/-!
- result: Lemma 10.1 (Preservation of nonalgebraicity)
- source: source/openai-tex/build/sections/10-geometry.tex:21-23
- step: "To evaluate that test, the free-extension construction moves c into A, over enough of
  the chosen approximations for p." ... "The mixed-level construction uses the same rule with the
  bounds taken below the input level."
- The move for an arbitrary working scheme (Definition 5.2(3) saturation, then homogeneity at the
  level of `A`); the single-model form is `infra_78_move_mixed`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- A list `Z` from `B`, bounded at the level `ν` of `A`, has a copy in `A` with the same joint
diagram over a bounded list `xs` of `A` pushed along the arrow `A → B` (`ν ≤ μ`). -/
theorem infra_10_1_move {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hsat : IsSaturated W)
    {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f) (hνμ : ν ≤ μ)
    {α ι : Type u}
    (xs : α → Occurrence K S (W.asSystem hν A))
    (Z : ι → Occurrence K S (W.asSystem hμ B))
    (hα : #α < ν) (hι : #ι < ν) :
    ∃ Z' : ι → Occurrence K S (W.asSystem hν A),
      W.DiagramEq (X := A) (Y := B) (Sum.elim xs Z')
        (Sum.elim (fun a => ⟨(xs a).1, f.onVertex (xs a).1 (xs a).2⟩) Z) := by
  classical
  let base : α → Occurrence K S (W.asSystem hμ B) :=
    fun a => ⟨(xs a).1, f.onVertex (xs a).1 (xs a).2⟩
  let ext : α ⊕ ι → Occurrence K S (W.asSystem hμ B) := Sum.elim base Z
  have hEqPush : W.DiagramEq (X := A) (Y := B) xs base :=
    W.diagram_preserved A B f hf xs hα (hα.trans_le hνμ)
  obtain ⟨Zext, g, zs, hg, hzs, hzsEq⟩ :=
    hsat.saturated A B xs base ext hα hι (fun _ => rfl) hEqPush
  have hPushG : W.DiagramEq (X := A) (Y := Zext) xs
      (fun a => ⟨(xs a).1, g.onVertex (xs a).1 (xs a).2⟩) :=
    W.diagram_preserved A Zext g hg xs hα hα
  have hxsZs : (fun a => (⟨(xs a).1, g.onVertex (xs a).1 (xs a).2⟩ :
      Occurrence K S (W.asSystem hν Zext))) = fun a => zs (Sum.inl a) :=
    funext fun a => (hzs a).symm
  have hEqZsInl : W.DiagramEq (X := A) (Y := Zext) xs (fun a => zs (Sum.inl a)) := by
    rw [← hxsZs]; exact hPushG
  obtain ⟨φ, hφiso, hφ⟩ := (W.diagram_iso A Zext xs (fun a => zs (Sum.inl a)) hα).mp hEqZsInl
  have hφbij := W.isStructIso_bijective A Zext φ hφiso
  have hφperm : W.permitted (X := A) (Y := Zext) φ := W.structural_iso A Zext φ hφiso
  let inv : ∀ v, ((W.asSystem hν Zext).obj v).carrier → ((W.asSystem hν A).obj v).carrier :=
    fun v z => (Equiv.ofBijective _ (hφbij v)).symm z
  have hinv : ∀ v z, φ.onVertex v (inv v z) = z :=
    fun v z => (Equiv.ofBijective _ (hφbij v)).apply_symm_apply z
  let Z' : ι → Occurrence K S (W.asSystem hν A) :=
    fun j => ⟨(zs (Sum.inr j)).1, inv _ (zs (Sum.inr j)).2⟩
  let jointA : α ⊕ ι → Occurrence K S (W.asSystem hν A) := Sum.elim xs Z'
  have hφjoint : ∀ t, zs t = ⟨(jointA t).1, φ.onVertex (jointA t).1 (jointA t).2⟩ := by
    intro t
    cases t with
    | inl a => exact hφ a
    | inr j =>
      simp only [jointA, Sum.elim_inr, Z']
      exact (congrArg (Sigma.mk (zs (Sum.inr j)).1) (hinv _ (zs (Sum.inr j)).2)).symm
  have hcard : #(α ⊕ ι) < ν := by
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt (W.eligible_infinite ν hν) hα hι
  have hPushφ : W.DiagramEq (X := A) (Y := Zext) jointA zs := by
    have h := W.diagram_preserved A Zext φ hφperm jointA hcard hcard
    have heq : (fun t => (⟨(jointA t).1, φ.onVertex (jointA t).1 (jointA t).2⟩ :
        Occurrence K S (W.asSystem hν Zext))) = zs := funext fun t => (hφjoint t).symm
    rwa [heq] at h
  exact ⟨Z', W.diagram_trans A Zext B jointA zs ext hPushφ hzsEq⟩

end
end AEC
end

/-! ### From infra_10_1_move_query -/
section
/-!
- result: Lemma 10.1 (Preservation of nonalgebraicity)
- source: source/openai-tex/build/sections/10-geometry.tex:21-23
- step: "the free-extension construction moves c into A, over enough of the chosen
  approximations for p"
- One move of a bounded query over the whole concatenated approximation sequence is a
  sequence-move (`General.infra_78_isMoveMixed`); single-model form `infra_78_move_query_mixed`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Every query from `B` bounded below the level of `A` has a sequence-move into `A`. -/
theorem infra_10_1_move_query {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hsat : IsSaturated W)
    {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f) (hνμ : ν ≤ μ)
    {p : TupleOver K S W hν A} (seq : ApproximationSequence p) {ι : Type u}
    (Z : ι → Occurrence K S (W.asSystem hμ B)) (hιν : #ι < ν) :
    ∃ Z0 : ι → Occurrence K S (W.asSystem hν A),
      General.infra_78_isMoveMixed f seq Z Z0 := by
  classical
  let xs : seq.κIndex × p.idx → Occurrence K S (W.asSystem hν A) :=
    fun ij => seq.family ij.1 ij.2
  obtain ⟨Z0, hZ0⟩ := infra_10_1_move W hsat f hf hνμ xs Z seq.concat_bounded hιν
  refine ⟨Z0, fun i => ?_⟩
  let ρ : p.idx ⊕ ι → (seq.κIndex × p.idx) ⊕ ι := fun t =>
    match t with
    | Sum.inl j => Sum.inl (i, j)
    | Sum.inr k => Sum.inr k
  have hρ : Function.Injective ρ := by
    intro x y hxy
    cases x <;> cases y <;> simp_all [ρ]
  have hpre := WorkingScheme.diagramEq_precomp (W := W) A B _ _ ρ hρ hZ0
  convert hpre using 1 <;> funext t <;> cases t <;> rfl

end
end AEC
end

/-! ### From infra_10_1_moved_realization -/
section
/-!
- result: Lemma 10.1 (Preservation of nonalgebraicity)
- source: source/openai-tex/build/sections/10-geometry.tex:20-24
- step: "Suppose that the free lift were realized by c ∈ B. Include equality with c among its
  tests. To evaluate that test, the free-extension construction moves c into A, over enough of the
  chosen approximations for p. Its value is then the value of equality with an element of A."
- The free lift is the tied free lift of Theorem 6.10 (2710 "it is computed by transporting
  sufficiently long approximations in A"; `General.IsTiedFreeMixed`), evaluated on the one-point
  query `c` (`infra_10_1_move_query`); equality with `c` is read off the diagram
  (`infra_10_1_diag_eq_transfer`).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- If the free lift `qB` is realized in `B`, Theorem 6.10's evaluation moves that realization
into `A` along the approximation sequence for `p`: `p` is then realized in `A`. -/
theorem infra_10_1_moved_realization {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f) (hνμ : ν ≤ μ)
    (p : TupleOver K S W hν A) (qB : TupleOver K S W hμ B) (e : p.idx ≃ qB.idx)
    (hsingle : Nonempty (p.idx ≃ PUnit.{u + 1}))
    (seq : ApproximationSequence p) (hlong : seq.τ + ℵ₀ < #seq.κIndex) (hτ : 1 ≤ seq.τ)
    (hfree : General.IsTiedFreeMixed f p qB e)
    (j : qB.idx) (y : ((W.asSystem hμ B).obj (qB.val j).1).carrier)
    (hy : qB.incl.onVertex (qB.val j).1 y = (qB.val j).2) :
    ∃ i, ∃ x : ((W.asSystem hν A).obj (p.val i).1).carrier,
      p.incl.onVertex (p.val i).1 x = (p.val i).2 := by
  classical
  have hνinf : ℵ₀ ≤ ν := W.eligible_infinite ν hν
  -- the one test: equality with `c = qB.incl y`
  let Z : PUnit.{u + 1} → Occurrence K S (W.asSystem hμ B) := fun _ => ⟨(qB.val j).1, y⟩
  have h1 : #PUnit.{u + 1} = 1 := Cardinal.mk_punit
  have hιν : #PUnit.{u + 1} < ν := by rw [h1]; exact one_lt_aleph0.trans_le hνinf
  obtain ⟨Z0, hmove⟩ := infra_10_1_move_query W hW.2.2.1 f hf hνμ seq Z hιν
  have hD := hfree seq Z Z0 hlong (by rw [h1]; exact hτ) hιν hmove
  set i := e.symm j with hi
  -- in the free lift, the lifted coordinate equals the query point
  have hR : General.infra_612_anchored e qB.incl qB.val Z (Sum.inl i) =
      General.infra_612_anchored e qB.incl qB.val Z (Sum.inr PUnit.unit) := by
    simp only [General.infra_612_anchored, infra_612_anchored, Z, hi, Equiv.apply_symm_apply]
    exact (congrArg (Sigma.mk (qB.val j).1) hy).symm
  have h2 : ∀ ρ (hρ : ρ ∈ W.eligible), #(p.idx ⊕ PUnit.{u + 1}) < ρ := by
    intro ρ hρ
    obtain ⟨eP⟩ := hsingle
    rw [mk_sum, lift_id, lift_id, h1, Cardinal.mk_congr eP, h1]
    exact lt_of_lt_of_le (by norm_num) (W.eligible_infinite ρ hρ)
  have hL := (infra_10_1_diag_eq_transfer W hW.2.1 p.host qB.host _ _ hD (h2 _ p.hν) (h2 _ qB.hν)
    (Sum.inl i) (Sum.inr PUnit.unit)).mpr hR
  simp only [typeJoint] at hL
  refine ⟨i, ?_⟩
  rw [hL]
  exact ⟨(Z0 PUnit.unit).2, rfl⟩

end
end AEC
end

/-! ### From infra_10_1_remaining -/
section
/-!
# Lemma 10.1

A realization of the free lift in `B` moves into `A` (`infra_10_1_moved_realization`) and then
contradicts nonalgebraicity of `p`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Remaining hole extracted from `infra_10_1_assemble`: the free lift of a nonalgebraic
singleton is nonalgebraic. -/
theorem infra_10_1_remaining {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f) (hνμ : ν ≤ μ)
    (p : TupleOver K S W hν A) (qB : TupleOver K S W hμ B) (e : p.idx ≃ qB.idx)
    (hsingle : Nonempty (p.idx ≃ PUnit.{u + 1}))
    (hp : ∀ i (x : ((W.asSystem hν A).obj (p.val i).1).carrier),
      p.incl.onVertex (p.val i).1 x ≠ (p.val i).2)
    (seq : ApproximationSequence p) (hlong : seq.τ + ℵ₀ < #seq.κIndex) (hτ : 1 ≤ seq.τ)
    (hfree : General.IsTiedFreeMixed f p qB e) :
    ∀ j (y : ((W.asSystem hμ B).obj (qB.val j).1).carrier),
      qB.incl.onVertex (qB.val j).1 y ≠ (qB.val j).2 := by
  intro j y hy
  obtain ⟨i, x, hx⟩ :=
    infra_10_1_moved_realization W hW f hf hνμ p qB e hsingle seq hlong hτ hfree j y hy
  exact (hp i x hx).elim

end
end AEC
end
