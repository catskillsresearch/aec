module

public import AEC.Section6.StationaryFreeExtension

@[expose] public section

/-!
# Proposition 6.13 — local character and continuity

Same-level `SingleModelData`. An increasing ordinal chain at one eligible level, with a
joint cover of the union in the sense of `exists_directed_union` (not `HasChainUnions`).
A tuple over the union of length `< cf(δ)` is free from some stage: a Lemma 6.9 code is
trapped in that stage and Lemma 6.11 supplies `IsFreeFrom`. Continuity along a base
`X ≤ A₀` is transitivity of that freeness.

Deferred: mixed levels `ν < μ`, and Section 7 `SatisfiesContinuity`.
-/

namespace AEC
section

universe u

open Cardinal Ordinal FirstOrder Function Set

set_option linter.unusedVariables false

variable {K : AbstractElementaryClass.{u}}

/-! ## Arrows and restrictions -/

theorem SystemArrow.comp_assoc {S : SystemShape.{u}}
    {W X Y Z : SystemObject K S}
    (f : SystemArrow K S W X) (g : SystemArrow K S X Y) (h : SystemArrow K S Y Z) :
    SystemArrow.comp (SystemArrow.comp f g) h =
      SystemArrow.comp f (SystemArrow.comp g h) := by
  apply SystemArrow.ext
  intro _v
  rfl

/-- Push an occurrence along a one-vertex arrow. -/
abbrev pushOcc {X Y : SystemObject K oneVertexShape}
    (f : SystemArrow K oneVertexShape X Y) (x : Occurrence K oneVertexShape X) :
    Occurrence K oneVertexShape Y :=
  ⟨x.1, f.onVertex x.1 x.2⟩

theorem pushOcc_comp {X Y Z : SystemObject K oneVertexShape}
    (f : SystemArrow K oneVertexShape X Y) (g : SystemArrow K oneVertexShape Y Z)
    (x : Occurrence K oneVertexShape X) :
    pushOcc (SystemArrow.comp f g) x = pushOcc g (pushOcc f x) :=
  rfl

theorem seqJoint_pushOcc {idx ι : Type u} {X Y : SystemObject K oneVertexShape}
    (f : SystemArrow K oneVertexShape X Y)
    (v : idx → Occurrence K oneVertexShape X)
    (Z : ι → Occurrence K oneVertexShape X) :
    (fun t => pushOcc f (seqJoint v Z t)) =
      seqJoint (fun j => pushOcc f (v j)) (fun b => pushOcc f (Z b)) := by
  funext t
  cases t <;> rfl


/-! ## Same-level chains -/

/-- An increasing chain of objects at one eligible level, indexed by a nonzero limit
ordinal, together with a cocone whose legs jointly cover the union. -/
structure SameLevelChain (P : SingleModelData K) {μ : Cardinal.{u}}
    (hμ : μ ∈ P.eligible) where
  δ : Ordinal.{u}
  hlim : (0 : Ordinal.{u}) < δ ∧ Order.IsSuccLimit δ
  obj : (i : Ordinal.{u}) → i < δ → P.scheme.Object μ hμ
  le : ∀ {i j : Ordinal.{u}} (hi : i < δ) (hj : j < δ), i ≤ j →
    SystemArrow K oneVertexShape
      (P.scheme.asSystem hμ (obj i hi)) (P.scheme.asSystem hμ (obj j hj))
  le_arrow : ∀ {i j : Ordinal.{u}} (hi : i < δ) (hj : j < δ) (hij : i ≤ j),
    P.scheme.permitted (X := obj i hi) (Y := obj j hj) (le hi hj hij)
  le_comp : ∀ {i j k : Ordinal.{u}} (hi : i < δ) (hj : j < δ) (hk : k < δ)
    (hij : i ≤ j) (hjk : j ≤ k),
    SystemArrow.comp (le hi hj hij) (le hj hk hjk) = le hi hk (hij.trans hjk)
  unionObj : P.scheme.Object μ hμ
  toUnion : ∀ (i : Ordinal.{u}) (hi : i < δ),
    SystemArrow K oneVertexShape
      (P.scheme.asSystem hμ (obj i hi)) (P.scheme.asSystem hμ unionObj)
  toUnion_arrow : ∀ i (hi : i < δ),
    P.scheme.permitted (X := obj i hi) (Y := unionObj) (toUnion i hi)
  toUnion_comp : ∀ {i j : Ordinal.{u}} (hi : i < δ) (hj : j < δ) (hij : i ≤ j),
    SystemArrow.comp (le hi hj hij) (toUnion j hj) = toUnion i hi
  joint : ∀ x : Occurrence K oneVertexShape (P.scheme.asSystem hμ unionObj),
    ∃ i : Ordinal.{u}, ∃ hi : i < δ,
      ∃ y : Occurrence K oneVertexShape (P.scheme.asSystem hμ (obj i hi)),
        pushOcc (toUnion i hi) y = x

namespace SameLevelChain

variable {P : SingleModelData K} {μ : Cardinal.{u}} {hμ : μ ∈ P.eligible}

theorem cof_aleph0 (C : SameLevelChain P hμ) : aleph0 ≤ C.δ.cof :=
  aleph0_le_cof_iff.mpr (one_lt_cof_iff.mpr C.hlim.2)

theorem toUnion_le_apply (C : SameLevelChain P hμ)
    {i j : Ordinal.{u}} (hi : i < C.δ) (hj : j < C.δ) (hij : i ≤ j)
    (y : Occurrence K oneVertexShape (P.scheme.asSystem hμ (C.obj i hi))) :
    pushOcc (C.toUnion j hj) (pushOcc (C.le hi hj hij) y) =
      pushOcc (C.toUnion i hi) y := by
  rw [← pushOcc_comp]
  exact congrArg (fun e => pushOcc e y) (C.toUnion_comp hi hj hij)

/-- A stage and a preimage for one union element. -/
structure PointPre (C : SameLevelChain P hμ)
    (x : Occurrence K oneVertexShape (P.scheme.asSystem hμ C.unionObj)) where
  i : Ordinal.{u}
  hi : i < C.δ
  y : Occurrence K oneVertexShape (P.scheme.asSystem hμ (C.obj i hi))
  push_eq : pushOcc (C.toUnion i hi) y = x

theorem PointPre.nonempty (C : SameLevelChain P hμ)
    (x : Occurrence K oneVertexShape (P.scheme.asSystem hμ C.unionObj)) :
    Nonempty (C.PointPre x) := by
  obtain ⟨i, hi, y, hy⟩ := C.joint x
  exact ⟨⟨i, hi, y, hy⟩⟩

/-- One stage containing a whole row of the chain, with chosen preimages. -/
structure RowPre (C : SameLevelChain P hμ) {idx : Type u}
    (fam : idx → Occurrence K oneVertexShape (P.scheme.asSystem hμ C.unionObj)) where
  i : Ordinal.{u}
  hi : i < C.δ
  pre : idx → Occurrence K oneVertexShape (P.scheme.asSystem hμ (C.obj i hi))
  push_eq : ∀ j, pushOcc (C.toUnion i hi) (pre j) = fam j

end SameLevelChain

/-- Fewer than `cf(δ)` union elements lie in a single stage. -/
theorem infra_613_bounded_in_stage
    {P : SingleModelData K} {μ : Cardinal.{u}} {hμ : μ ∈ P.eligible}
    (C : SameLevelChain P hμ) {ι : Type u}
    (t : ι → Occurrence K oneVertexShape (P.scheme.asSystem hμ C.unionObj))
    (hι : #ι < C.δ.cof) :
    ∃ i : Ordinal.{u}, ∃ hi : i < C.δ,
      ∃ t0 : ι → Occurrence K oneVertexShape (P.scheme.asSystem hμ (C.obj i hi)),
        ∀ j, pushOcc (C.toUnion i hi) (t0 j) = t j := by
  classical
  let pp : ∀ j, SameLevelChain.PointPre C (t j) :=
    fun j => Classical.choice (SameLevelChain.PointPre.nonempty C (t j))
  let iFun : ι → Ordinal.{u} := fun j => (pp j).i
  have hs : iSup iFun < C.δ :=
    Ordinal.iSup_lt_of_lt_cof hι (fun j => (pp j).hi)
  refine ⟨iSup iFun, hs, fun j =>
    pushOcc (C.le (pp j).hi hs (Ordinal.le_iSup iFun j)) (pp j).y, fun j => ?_⟩
  rw [← (pp j).push_eq]
  exact C.toUnion_le_apply (pp j).hi hs (Ordinal.le_iSup iFun j) (pp j).y

theorem SameLevelChain.rowPre_nonempty
    {P : SingleModelData K} {μ : Cardinal.{u}} {hμ : μ ∈ P.eligible}
    (C : SameLevelChain P hμ) {idx : Type u}
    (fam : idx → Occurrence K oneVertexShape (P.scheme.asSystem hμ C.unionObj))
    (hidx : #idx < C.δ.cof) : Nonempty (C.RowPre fam) := by
  obtain ⟨i, hi, t0, ht0⟩ := infra_613_bounded_in_stage C fam hidx
  exact ⟨⟨i, hi, t0, ht0⟩⟩

/-! ## Ordinal spine -/

theorem infra_613_toType_lt {o : Ordinal.{u}} (x : o.ToType) : (x : Ordinal) < o :=
  (ToType.toOrd x).2

theorem infra_613_toType_le {o : Ordinal.{u}} {x y : o.ToType} (h : x ≤ y) :
    (x : Ordinal) ≤ (y : Ordinal) :=
  (ToType.mk (o := o)).symm.le_iff_le.mpr h

theorem infra_613_mk_coe {o : Ordinal.{u}} (i : Set.Iio o) :
    ((ToType.mk i : o.ToType) : Ordinal) = i.1 := by
  change (ToType.toOrd (ToType.mk i)).1 = i.1
  rw [show ToType.toOrd (ToType.mk i) = i from (ToType.mk (o := o)).symm_apply_apply i]

/-! ## Pulling a sequence into a stage -/


/-- Majority values of the pulled stage sequence on queries from the union. -/
theorem infra_613_stage_majority
    {P : SingleModelData K} {μ : Cardinal.{u}} {hμ : μ ∈ P.eligible}
    {A B : P.scheme.Object μ hμ}
    (f : SystemArrow K oneVertexShape (P.scheme.asSystem hμ A) (P.scheme.asSystem hμ B))
    (hf : P.scheme.permitted (X := A) (Y := B) f)
    (p : TupleOver K oneVertexShape P.scheme hμ B)
    (seq : ApproximationSequence p)
    (seq' : ApproximationSequence (p.restrict f hf))
    (emb : seq'.κIndex ↪ seq.κIndex)
    (hτ : seq'.τ = seq.τ)
    (hpush : ∀ s j, pushOcc f (seq'.family s j) = seq.family (emb s) j)
    {ι : Type u}
    (Z : ι → Occurrence K oneVertexShape (P.scheme.asSystem hμ B))
    (hι : #ι ≤ seq'.τ) (hιμ : #ι < μ) :
    ∃ Z0 : ι → Occurrence K oneVertexShape (P.scheme.asSystem hμ A),
      IsMajorityValue seq' Z0 p.hν p.host (typeJoint (p := p) Z) := by
  classical
  obtain ⟨Z0, hmove⟩ := infra_610_move_query f hf seq' Z hι hιμ
  have hιseq : #ι ≤ seq.τ := hτ ▸ hι
  let φ :
      {s : seq'.κIndex // ¬ P.scheme.DiagramEq (X := A) (Y := p.host)
          (seqJoint (seq'.family s) Z0) (typeJoint (p := p) Z)} →
      {k : seq.κIndex // ¬ P.scheme.DiagramEq (X := p.host) (Y := B)
          (typeJoint (p := p) Z) (seqJoint (seq.family k) Z)} :=
    fun ⟨s, hs⟩ => ⟨emb s, by
      intro hgood
      apply hs
      have hfam : (fun j => pushOcc f (seq'.family s j)) = seq.family (emb s) :=
        funext fun j => hpush s j
      have hmove' : P.scheme.DiagramEq (X := A) (Y := B)
          (seqJoint (seq'.family s) Z0) (seqJoint (seq.family (emb s)) Z) := by
        have hrew := hmove s
        have hseq : seqJoint
            (fun j => ⟨(seq'.family s j).1,
              f.onVertex (seq'.family s j).1 (seq'.family s j).2⟩) Z =
            seqJoint (seq.family (emb s)) Z := by
          congr 1
        rw [hseq] at hrew
        exact hrew
      exact P.scheme.diagram_trans A B p.host
        (seqJoint (seq'.family s) Z0) (seqJoint (seq.family (emb s)) Z)
        (typeJoint (p := p) Z) hmove'
        (P.scheme.diagram_symm p.host B _ _ hgood)⟩
  have hφ : Injective φ := by
    rintro ⟨s, _⟩ ⟨s', _⟩ h
    exact Subtype.ext (emb.inj' (congrArg Subtype.val h))
  refine ⟨Z0, ?_⟩
  exact (Cardinal.mk_le_of_injective hφ).trans (seq.few_exceptions Z hιseq)

/-! ## Trap -/

theorem infra_613_trap_in_stage
    {P : SingleModelData K} {μ : Cardinal.{u}} {hμ : μ ∈ P.eligible}
    (C : SameLevelChain P hμ)
    (p : TupleOver K oneVertexShape P.scheme hμ C.unionObj)
    (seq : ApproximationSequence p)
    (hidxCof : #p.idx < C.δ.cof) (hidxμ : #p.idx < μ) (hτμ : seq.τ < μ)
    (hprod : #seq.κIndex * #p.idx < μ) (hlen : seq.τ + aleph0 < #seq.κIndex)
    (hκμ : #seq.κIndex < μ) (hreg : (#seq.κIndex).IsRegular)
    (hside : #seq.κIndex < C.δ.cof ∨ C.δ.cof < #seq.κIndex) :
    ∃ i : Ordinal.{u}, ∃ hi : i < C.δ,
      ∃ seq' : ApproximationSequence
        (p.restrict (C.toUnion i hi) (C.toUnion_arrow i hi)),
        ∃ emb : seq'.κIndex ↪ seq.κIndex,
          seq'.τ = seq.τ ∧
          seq.τ + aleph0 < #seq'.κIndex ∧
          #seq'.κIndex < μ ∧
          ∀ s j, pushOcc (C.toUnion i hi) (seq'.family s j) = seq.family (emb s) j := by
  have infra_613_pull_exceptions
      {P : SingleModelData K} {μ : Cardinal.{u}} {hμ : μ ∈ P.eligible}
      {A B : P.scheme.Object μ hμ}
      (f : SystemArrow K oneVertexShape (P.scheme.asSystem hμ A) (P.scheme.asSystem hμ B))
      (hf : P.scheme.permitted (X := A) (Y := B) f)
      (p : TupleOver K oneVertexShape P.scheme hμ B)
      (seq : ApproximationSequence p)
      {S : Set seq.κIndex}
      (family' : ↥S → p.idx → Occurrence K oneVertexShape (P.scheme.asSystem hμ A))
      (hpush : ∀ s j, pushOcc f (family' s j) = seq.family s.1 j)
      (hidxμ : #p.idx < μ) (hτμ : seq.τ < μ)
      {β : Type u}
      (Z0 : β → Occurrence K oneVertexShape (P.scheme.asSystem hμ A))
      (hβ : #β ≤ seq.τ) :
      # {s : ↥S //
          ¬ P.scheme.DiagramEq (X := (p.restrict f hf).host) (Y := A)
            (typeJoint (p := p.restrict f hf) Z0) (seqJoint (family' s) Z0)} ≤
        #β + aleph0 := by
    classical
    let pR := p.restrict f hf
    let Zb : β → Occurrence K oneVertexShape (P.scheme.asSystem hμ B) :=
      fun b => pushOcc f (Z0 b)
    have hjoint : #(p.idx ⊕ β) < μ := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      exact Cardinal.add_lt_of_lt (P.aleph0_le hμ) hidxμ (hβ.trans_lt hτμ)
    have htype : typeJoint (p := pR) Z0 = typeJoint (p := p) Zb := by
      funext t
      cases t <;> rfl
    have hpres : ∀ s : ↥S,
        P.scheme.DiagramEq (X := A) (Y := B)
          (seqJoint (family' s) Z0) (seqJoint (seq.family s.1) Zb) := by
      intro s
      have hraw := P.scheme.diagram_preserved A B f hf (seqJoint (family' s) Z0) hjoint hjoint
      have hseq : seqJoint (fun j => pushOcc f (family' s j)) Zb =
          seqJoint (seq.family s.1) Zb := by
        have hfam : (fun j => pushOcc f (family' s j)) = seq.family s.1 :=
          funext fun j => hpush s j
        rw [hfam]
      have hform : (fun i =>
          ⟨(seqJoint (family' s) Z0 i).1,
            f.onVertex (seqJoint (family' s) Z0 i).1 (seqJoint (family' s) Z0 i).2⟩) =
          fun i => pushOcc f (seqJoint (family' s) Z0 i) := by
        funext i; rfl
      rw [hform, seqJoint_pushOcc, hseq] at hraw
      exact hraw
    let φ :
        {s : ↥S // ¬ P.scheme.DiagramEq (X := pR.host) (Y := A)
            (typeJoint (p := pR) Z0) (seqJoint (family' s) Z0)} →
        {k : seq.κIndex // ¬ P.scheme.DiagramEq (X := p.host) (Y := B)
            (typeJoint (p := p) Zb) (seqJoint (seq.family k) Zb)} :=
      fun ⟨s, hs⟩ => ⟨s.1, by
        intro hgood
        apply hs
        have hback : P.scheme.DiagramEq (X := p.host) (Y := A)
            (typeJoint (p := p) Zb) (seqJoint (family' s) Z0) :=
          P.scheme.diagram_trans p.host B A
            (typeJoint (p := p) Zb) (seqJoint (seq.family s.1) Zb)
            (seqJoint (family' s) Z0) hgood
            (P.scheme.diagram_symm A B _ _ (hpres s))
        rw [← htype] at hback
        exact hback⟩
    have hφ : Injective φ := by
      rintro ⟨s, hs⟩ ⟨s', hs'⟩ h
      have hv : (φ ⟨s, hs⟩).1 = (φ ⟨s', hs'⟩).1 := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext hv)
    exact (Cardinal.mk_le_of_injective hφ).trans (seq.few_exceptions Zb hβ)
  classical
  rcases hside with hsmall | hbig
  · -- The whole concatenation is shorter than the cofinality.
    let t : seq.κIndex × p.idx →
        Occurrence K oneVertexShape (P.scheme.asSystem hμ C.unionObj) :=
      fun ij => seq.family ij.1 ij.2
    have hpair : #(seq.κIndex × p.idx) < C.δ.cof := by
      rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
      exact Cardinal.mul_lt_of_lt C.cof_aleph0 hsmall hidxCof
    obtain ⟨i, hi, t0, ht0⟩ := infra_613_bounded_in_stage C t hpair
    let S : Set seq.κIndex := univ
    let family' : ↥S → p.idx →
        Occurrence K oneVertexShape (P.scheme.asSystem hμ (C.obj i hi)) :=
      fun s j => t0 ⟨s.1, j⟩
    have hpush : ∀ s j, pushOcc (C.toUnion i hi) (family' s j) = seq.family s.1 j :=
      fun s j => ht0 ⟨s.1, j⟩
    have hSmk : #↥S = #seq.κIndex := Cardinal.mk_univ
    let seq' : ApproximationSequence
        (p.restrict (C.toUnion i hi) (C.toUnion_arrow i hi)) :=
      { τ := seq.τ
        κIndex := ↥S
        family := family'
        concat_bounded := by
          rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, hSmk]
          exact hprod
        few_exceptions := fun {β} Z0 hβ =>
          infra_613_pull_exceptions (C.toUnion i hi) (C.toUnion_arrow i hi) p seq
            family' hpush hidxμ hτμ Z0 hβ }
    let emb : seq'.κIndex ↪ seq.κIndex := Embedding.subtype (· ∈ S)
    refine ⟨i, hi, seq', emb, rfl, ?_, ?_, ?_⟩
    · rw [hSmk]; exact hlen
    · rw [hSmk]; exact hκμ
    · intro s j
      have hs : emb s = s.1 := rfl
      have hf : seq'.family s j = family' s j := rfl
      rw [hs, hf]
      exact hpush s j
  · -- Cofinality is small: pigeonhole the copies along a cofinal spine.
    let rp : ∀ k : seq.κIndex, C.RowPre (seq.family k) :=
      fun k => Classical.choice (C.rowPre_nonempty (seq.family k) hidxCof)
    obtain ⟨spineSet, hcofSet, hcardSet⟩ := Order.exists_cof_eq C.δ.ToType
    have hcardCof : #spineSet = C.δ.cof := by
      rw [hcardSet, cof_toType]
    have hreach : ∀ x : C.δ.ToType, ∃ y : ↥spineSet, x ≤ y.1 := fun x => by
      obtain ⟨y, hy, hle⟩ := hcofSet x
      exact ⟨⟨y, hy⟩, hle⟩
    choose spine hge using fun k =>
      hreach (ToType.mk ⟨(rp k).i, (rp k).hi⟩)
    have hspineCard : #↥spineSet < (#seq.κIndex).ord.cof := by
      rw [hcardCof, hreg.cof_ord]
      exact hbig
    obtain ⟨a, ha⟩ :=
      infinite_pigeonhole spine hreg.aleph0_le hspineCard
    let S : Set seq.κIndex := spine ⁻¹' {a}
    have hSmk : #↥S = #seq.κIndex := ha
    let i : Ordinal.{u} := (a.1 : Ordinal)
    have hi : i < C.δ := infra_613_toType_lt a.1
    have hle_stage : ∀ s : ↥S, (rp s.1).i ≤ i := by
      intro s
      have hsp : spine s.1 = a := s.2
      have hord : ((spine s.1).1 : Ordinal) = i := by
        have hv : (spine s.1).1 = a.1 := congrArg Subtype.val hsp
        exact congrArg (fun z : C.δ.ToType => (z : Ordinal)) hv
      have hcoe := infra_613_toType_le (hge s.1)
      have hmk := infra_613_mk_coe ⟨(rp s.1).i, (rp s.1).hi⟩
      calc (rp s.1).i
          = ((ToType.mk ⟨(rp s.1).i, (rp s.1).hi⟩ : C.δ.ToType) : Ordinal) := hmk.symm
        _ ≤ ((spine s.1).1 : Ordinal) := hcoe
        _ = i := hord
    let family' : ↥S → p.idx →
        Occurrence K oneVertexShape (P.scheme.asSystem hμ (C.obj i hi)) :=
      fun s j =>
        pushOcc (C.le (rp s.1).hi hi (hle_stage s)) ((rp s.1).pre j)
    have hpush : ∀ s j, pushOcc (C.toUnion i hi) (family' s j) = seq.family s.1 j := by
      intro s j
      rw [show family' s j =
          pushOcc (C.le (rp s.1).hi hi (hle_stage s)) ((rp s.1).pre j) from rfl]
      rw [C.toUnion_le_apply (rp s.1).hi hi (hle_stage s)]
      exact (rp s.1).push_eq j
    let seq' : ApproximationSequence
        (p.restrict (C.toUnion i hi) (C.toUnion_arrow i hi)) :=
      { τ := seq.τ
        κIndex := ↥S
        family := family'
        concat_bounded := by
          rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, hSmk]
          exact hprod
        few_exceptions := fun {β} Z0 hβ =>
          infra_613_pull_exceptions (C.toUnion i hi) (C.toUnion_arrow i hi) p seq
            family' hpush hidxμ hτμ Z0 hβ }
    let emb : seq'.κIndex ↪ seq.κIndex := Embedding.subtype (· ∈ S)
    refine ⟨i, hi, seq', emb, rfl, ?_, ?_, ?_⟩
    · rw [hSmk]; exact hlen
    · rw [hSmk]; exact hκμ
    · intro s j
      have hs : emb s = s.1 := rfl
      have hf : seq'.family s j = family' s j := rfl
      rw [hs, hf]
      exact hpush s j

/-! ## Local character -/

/-! ## Transitivity -/


theorem infra_613_cocone_arrow
    {P : SingleModelData K} {μ : Cardinal.{u}} {hμ : μ ∈ P.eligible}
    (C : SameLevelChain P hμ)
    {X : P.scheme.Object μ hμ}
    (g : SystemArrow K oneVertexShape
      (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ (C.obj 0 C.hlim.1)))
    {i : Ordinal.{u}} (hi : i < C.δ) :
    SystemArrow.comp
        (SystemArrow.comp g (C.le C.hlim.1 hi (bot_le : (0 : Ordinal.{u}) ≤ i)))
        (C.toUnion i hi) =
      SystemArrow.comp g (C.toUnion 0 C.hlim.1) := by
  rw [SystemArrow.comp_assoc, C.toUnion_comp C.hlim.1 hi (bot_le : (0 : Ordinal.{u}) ≤ i)]

end
end AEC
