module

public import AEC.Section7.GeneralPackage
public import AEC.Section7.Infra_72

@[expose] public section
/-! ### From infra_610s_move_mixed -/
section
/-!
- result: Theorem 6.10 (stationary free extension), arbitrary working scheme, mixed levels
- step: a bounded query from `B` is moved into `A` over any bounded list of `A`
- excerpt: aec.tex 2710 "At every desired query size whose approximation and testing costs are bounded at the originating level, it is computed by transporting sufficiently long approximations in A."
- note: piece of `infra_610s_exist`; the transport of a query is a move into `A` (Definition 5.2(3) saturation, aec.tex 2389, and the one-level diagram criterion of Definition 5.2(3)); single-model source `infra_78_move_mixed`. Interpretation, not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Mixed move (any scheme).** For an arrow `f : A → B` from level `ν` to level `μ ≥ ν`, a list
`xs` in `A` and a query `Z` in `B`, both bounded below `ν`, there is `Z0` in `A` with the joint
diagram of `(xs, Z0)` equal to that of `(f xs, Z)`. -/
theorem infra_610s_move_mixed {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W)
    {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f) (hνμ : ν ≤ μ)
    {α ι : Type u}
    (xs : α → Occurrence K S (W.asSystem hν A))
    (Z : ι → Occurrence K S (W.asSystem hμ B))
    (hα : #α < ν) (hι : #ι < ν) :
    ∃ Z0 : ι → Occurrence K S (W.asSystem hν A),
      W.DiagramEq (X := A) (Y := B) (Sum.elim xs Z0)
        (Sum.elim (fun a => f.mapOcc (xs a)) Z) := by
  classical
  have hsat : IsSaturated W := hW.2.2.1
  let base : α → Occurrence K S (W.asSystem hμ B) := fun a => f.mapOcc (xs a)
  have hEqPush : W.DiagramEq (X := A) (Y := B) xs base :=
    W.diagram_preserved A B f hf xs hα (hα.trans_le hνμ)
  -- saturation (Definition 5.2(3)) realizes the joint diagram of `(f xs, Z)` over `xs` at `ν`
  obtain ⟨Zext, g, zs, hg, hzs, hzsEq⟩ :=
    hsat.saturated A B xs base (Sum.elim base Z) hα hι (fun _ => rfl) hEqPush
  have hEqZsInl : W.DiagramEq (X := A) (Y := Zext) xs (fun a => zs (Sum.inl a)) := by
    have h := W.diagram_preserved A Zext g hg xs hα hα
    have e : (fun a => zs (Sum.inl a)) = fun i => ⟨(xs i).1, g.onVertex (xs i).1 (xs i).2⟩ :=
      funext hzs
    rw [e]; exact h
  -- one level: equal diagrams are matched by a structural isomorphism `A ≃ Zext`
  obtain ⟨φ, hφiso, hφ⟩ := (W.diagram_iso A Zext xs (fun a => zs (Sum.inl a)) hα).mp hEqZsInl
  have hbij := W.isStructIso_bijective A Zext φ hφiso
  let Z0 : ι → Occurrence K S (W.asSystem hν A) := fun j =>
    ⟨(zs (Sum.inr j)).1, Function.surjInv (hbij (zs (Sum.inr j)).1).2 (zs (Sum.inr j)).2⟩
  have hφjoint : ∀ t, zs t = φ.mapOcc (Sum.elim xs Z0 t) := by
    rintro (a | j)
    · exact hφ a
    · show zs (Sum.inr j) = ⟨(zs (Sum.inr j)).1, φ.onVertex (zs (Sum.inr j)).1
        (Function.surjInv (hbij (zs (Sum.inr j)).1).2 (zs (Sum.inr j)).2)⟩
      rw [Function.surjInv_eq (hbij (zs (Sum.inr j)).1).2]
  have hcard : #(α ⊕ ι) < ν := by
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt (W.eligible_infinite ν hν) hα hι
  have hPushφ : W.DiagramEq (X := A) (Y := Zext) (Sum.elim xs Z0) zs := by
    have h := W.diagram_preserved A Zext φ (W.structural_iso A Zext φ hφiso) (Sum.elim xs Z0)
      hcard hcard
    have heq : (fun t => (⟨(Sum.elim xs Z0 t).1, φ.onVertex _ (Sum.elim xs Z0 t).2⟩ :
        Occurrence K S (W.asSystem hν Zext))) = zs := funext fun t => (hφjoint t).symm
    rwa [heq] at h
  exact ⟨Z0, W.diagram_trans _ _ _ _ _ _ hPushφ hzsEq⟩

end
end AEC
end

/-! ### From infra_610s_ta_chart -/
section
/-!
- result: Theorem 6.10 (stationary free extension), arbitrary working scheme
- step: B has a well-ordered chart
- excerpt: eventual.pdf p. 45 "In a well-ordered chart of B prescribe the majority answers on every query of size at most τ"; p. 44 "The presentation is an object of the current scheme; categoricity in the package gives an isomorphism with A."
- note: piece of `infra_610s_tied_at`. The chart is the padded well-order `RetWell μ` of the natural presentation (Definition 5.2(3) homogeneity on the empty list gives the structural isomorphism). Not an interpretation, not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **A well-ordered chart (Theorem 6.10 proof).** -/
theorem infra_610s_ta_chart {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {R : Set Cardinal.{u}} (tail : Infra72TestingTail W R)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (B : W.Object μ hμ) :
    ∃ (I : Type u) (_ : LinearOrder I) (_ : Nonempty I) (_ : Fact (IsPadded I))
      (_ : WellFoundedLT I) (hI : #I = μ)
      (ψ : SystemArrow K S (W.asSystem hμ B) (W.asSystem hμ ((tail.N.atLevel hμ).pres I hI))),
      W.IsStructIso (X := B) (Y := (tail.N.atLevel hμ).pres I hI) ψ := by
  classical
  have hμinf := W.eligible_infinite μ hμ
  have hR := retWell_card hμinf
  haveI : Fact (IsPadded (RetWell μ)) := ⟨ret_padded _⟩
  haveI hne : Nonempty (RetWell μ) :=
    mk_ne_zero_iff.mp (by rw [hR]; exact (aleph0_pos.trans_le hμinf).ne')
  have h0 : #PEmpty.{u + 1} < μ := by rw [mk_eq_zero]; exact aleph0_pos.trans_le hμinf
  let P := (tail.N.atLevel hμ).pres (RetWell μ) hR
  obtain ⟨ψ, hψ, -⟩ := (W.diagram_iso B P _ _ h0).1 (W.diagram_empty B P)
  exact ⟨RetWell μ, inferInstance, hne, inferInstance, inferInstance, hR, ψ, hψ⟩

end
end AEC
end

/-! ### From infra_610s_ta_answer -/
section
/-!
- result: Theorem 6.10 (stationary free extension), arbitrary working scheme, mixed levels
- step: the majority answer on a query of B does not depend on the chosen good row
- excerpt: eventual.pdf p. 45 "Define the answer on Z to be the majority of D(v_i, Z), equivalently the answer p↾Z0. Equation (3) preserves every entry of the sequence, so this definition is independent of the chosen Z0 and retains the same exception estimate."
- note: piece of `infra_610s_tied_at`. Not an interpretation, not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Independence of the row (Theorem 6.10 proof).** On a move `Z0` into `A` of a query `Z`
of `B`, two rows that answer `Z0` as `p` have the same diagram with `Z` in `B`. -/
theorem infra_610s_ta_answer {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S}
    {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    {p : GaloisTypeRep K S W hν A} (seq : ApproximationSequence p) {ι : Type u}
    (Z : ι → Occurrence K S (W.asSystem hμ B)) (Z0 : ι → Occurrence K S (W.asSystem hν A))
    (h : General.infra_78_isMoveMixed f seq Z Z0) (i k : seq.κIndex)
    (hi : W.DiagramEq (X := p.host) (Y := A) (typeJoint (p := p) Z0) (seqJoint (seq.family i) Z0))
    (hk : W.DiagramEq (X := p.host) (Y := A) (typeJoint (p := p) Z0) (seqJoint (seq.family k) Z0)) :
    W.DiagramEq (X := B) (Y := B)
      (seqJoint (fun j => ⟨(seq.family i j).1, f.onVertex (seq.family i j).1 (seq.family i j).2⟩) Z)
      (seqJoint (fun j => ⟨(seq.family k j).1, f.onVertex (seq.family k j).1 (seq.family k j).2⟩) Z) := by
  have hik := W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ hi) hk
  exact W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ (h i))
    (W.diagram_trans _ _ _ _ _ _ hik (h k))

end
end AEC
end

/-! ### From infra_610s_ta_good -/
section
/-!
- result: Theorem 6.10 (stationary free extension), arbitrary working scheme
- step: a long approximation sequence has a row good for any two queries of size at most τ
- excerpt: eventual.pdf p. 45 "For each single query these are realized by some v_i ∈ A ⊆ B, since fewer than κ indices are exceptional."
- note: piece of `infra_610s_tied_at`. Not an interpretation, not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **A common good row (Theorem 6.10 proof).** For two queries in `A` of size at most `τ`,
some row of a long approximation sequence answers both as `p`. -/
theorem infra_610s_ta_good {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {ν : Cardinal.{u}} {hν : ν ∈ W.eligible} {A : W.Object ν hν}
    {p : GaloisTypeRep K S W hν A} (seq : ApproximationSequence p)
    (hlong : seq.τ + ℵ₀ < #seq.κIndex) {ι ι' : Type u}
    (Z0 : ι → Occurrence K S (W.asSystem hν A)) (Z0' : ι' → Occurrence K S (W.asSystem hν A))
    (hι : #ι ≤ seq.τ) (hι' : #ι' ≤ seq.τ) :
    ∃ j : seq.κIndex,
      W.DiagramEq (X := p.host) (Y := A) (typeJoint (p := p) Z0) (seqJoint (seq.family j) Z0) ∧
      W.DiagramEq (X := p.host) (Y := A) (typeJoint (p := p) Z0') (seqJoint (seq.family j) Z0') := by
  classical
  let E := {i : seq.κIndex // ¬ W.DiagramEq (X := p.host) (Y := A)
    (typeJoint Z0) (seqJoint (seq.family i) Z0)}
  let E' := {i : seq.κIndex // ¬ W.DiagramEq (X := p.host) (Y := A)
    (typeJoint Z0') (seqJoint (seq.family i) Z0')}
  by_contra hno
  push Not at hno
  let F : seq.κIndex → E ⊕ E' := fun i =>
    if h : W.DiagramEq (X := p.host) (Y := A) (typeJoint Z0) (seqJoint (seq.family i) Z0)
    then Sum.inr ⟨i, hno i h⟩ else Sum.inl ⟨i, h⟩
  have hF : Function.Injective F := by
    intro a b hab
    simp only [F] at hab
    split_ifs at hab <;> first
      | exact congrArg Subtype.val (Sum.inl_injective hab)
      | exact congrArg Subtype.val (Sum.inr_injective hab)
      | cases hab
  have h0 : ℵ₀ ≤ seq.τ + ℵ₀ := le_add_self
  have hle : #seq.κIndex ≤ seq.τ + ℵ₀ := by
    refine (mk_le_of_injective hF).trans ?_
    rw [mk_sum, lift_id, lift_id]
    exact (add_le_add ((seq.few_exceptions Z0 hι).trans (add_le_add hι le_rfl))
      ((seq.few_exceptions Z0' hι').trans (add_le_add hι' le_rfl))).trans (add_eq_self h0).le
  exact absurd hle (not_le.mpr hlong)

end
end AEC
end
