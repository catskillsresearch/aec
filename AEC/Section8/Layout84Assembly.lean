module

public import AEC.Section8.TermGen84Single
public import AEC.Section8.Layout84MarkFragment
public import AEC.Section8.Results
public import AEC.Section8.Lemma83ListStages

@[expose] public section

/-!
# Lemma 8.4 for the Prop 5.6 scheme: assembly of the layout argument (cycle 102)

English (Lemma 8.4): "Let ν < µ be sufficiently closed levels where Lemma 8.3 holds. Suppose
A ≤ U, A ≤ C, C ≤ T, T′ are underlying arrows, A, U are at level ν, and C, T, T′ are at level µ.
Suppose (A, U, b) is a small marked pair inside T, its specified image (A, U′, b′) is inside T′, and
the map U ≃ U′ fixes A. Suppose further that b/C and b′/C are the prescribed free extensions and
corresponding bounded tuples of U, U′, jointly with the marks, have equal types over C. For each
σ < ν there is a bound k(σ) < ν, uniform in these objects, with the following property. If v ∈ T
and v′ ∈ T′ have length at most σ, their comparisons on joint tests from U and C of total size at
most k(σ) determine their comparisons on all such tests of total size < ν. Tests in U′ are read by
the specified map."

Proof (paper). "Present (A, U, b) as F^b(H) on a well-order of size ν. Given a questioned bounded
tuple from C, include it over A in a level-ν subobject V ≤ C. Append a universal strip to H,
retaining size ν, to obtain H′. The base presentation of the pair template is a natural term
presentation into the already working scheme C. The presentation-invariant universal-strip result
embeds V over A into A_{H′}. Corollary 6.7 then embeds A_{H′} into C over this copy of V. The joint
bounded diagrams of U and A_{H′} inside T are the diagrams of the natural layout U_H ∪ A_{H′} inside
U_{H′}. (8) Indeed, each bounded tuple of U, together with b, is isolated over A, whereas the
marginal of b over A_{H′} is the prescribed free extension. Lemma 7.2 determines its joint type. The
argument applies both to (8) and to the specified image inside T′. It includes equalities between
the two parts of the layout; an additional actual overlap is not ignored. For a bounded candidate
tuple in either ambient, each bounded test over the layout has a local realization in U_{H′}, by
mixed diagram saturation in C. Apply Lemma 6.4 to lift its comparisons to a placed comparison over
(8). The layout has two well-ordered horizontal segments with designated term parts. Proposition 6.3
gives a bound depending on the candidate arity and the fixed template, not on H, H′ or V. If the
two candidates disagree on the questioned test, their placed comparisons disagree and yield a
witness within that bound. Its second-part parameters lie in A_{H′}, already embedded into C; its
first-part parameters lie in the original U. This is the required small witness."

Fidelity note (cycle 102). The paper never builds a *common object* `D` below `T` and `T′`: it only
matches *bounded joint diagrams* of the layout `U_H ∪ A_{H′}` inside `U_{H′}` with those inside `T`
and inside `T′` ((8)). So the old node wording "common object D" was over-strong; the diagram-level
statement is `infra_84_layout_amalgam` below. The structures `Layout84Setup` / `Layout84Layout` record
the objects of the paper's proof.
-/

universe u

open Cardinal FirstOrder

namespace AEC

variable {K : AbstractElementaryClass.{u}}

/-- **The configuration of Lemma 8.4 for the Prop 5.6 scheme** (hypotheses of
`Lemma84Conclusion P.scheme Pr`, for fixed levels `ν < μ`, before the candidates and tests). -/
structure Layout84Setup (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme)
    (ν μ : Cardinal.{u}) (hμ : μ ∈ P.eligible) where
  M : MarkedPair K oneVertexShape P.scheme Pr
  M' : MarkedPair K oneVertexShape P.scheme Pr
  hM : M.μ = ν
  hM' : M'.μ = ν
  iso : MarkedArrow K oneVertexShape P.scheme Pr M M'
  iso_X : ∀ v, Function.Bijective (iso.onX.onVertex v)
  iso_Y : ∀ v, Function.Bijective (iso.onY.onVertex v)
  C : P.scheme.Object μ hμ
  Tt : P.scheme.Object μ hμ
  Tt' : P.scheme.Object μ hμ
  aC : SystemArrow K oneVertexShape (P.scheme.asSystem M.hμ M.X) (P.scheme.asSystem hμ C)
  aC' : SystemArrow K oneVertexShape (P.scheme.asSystem M'.hμ M'.X) (P.scheme.asSystem hμ C)
  cT : SystemArrow K oneVertexShape (P.scheme.asSystem hμ C) (P.scheme.asSystem hμ Tt)
  cT' : SystemArrow K oneVertexShape (P.scheme.asSystem hμ C) (P.scheme.asSystem hμ Tt')
  uT : SystemArrow K oneVertexShape (P.scheme.asSystem M.hμ M.Y) (P.scheme.asSystem hμ Tt)
  uT' : SystemArrow K oneVertexShape (P.scheme.asSystem M'.hμ M'.Y) (P.scheme.asSystem hμ Tt')
  haC : P.scheme.permitted (X := M.X) (Y := C) aC
  haC' : P.scheme.permitted (X := M'.X) (Y := C) aC'
  hcT : P.scheme.permitted (X := C) (Y := Tt) cT
  hcT' : P.scheme.permitted (X := C) (Y := Tt') cT'
  huT : P.scheme.permitted (X := M.Y) (Y := Tt) uT
  huT' : P.scheme.permitted (X := M'.Y) (Y := Tt') uT'
  iso_fix : SystemArrow.comp iso.onX aC' = aC
  comm : SystemArrow.comp M.incl uT = SystemArrow.comp aC cT
  comm' : SystemArrow.comp M'.incl uT' = SystemArrow.comp aC' cT'
  /-- `b/C` is the prescribed free extension. -/
  hb : ∃ e, SameGaloisType
    (⟨μ, hμ, Tt, cT, hcT, M.bIdx, fun j => uT.mapOcc (M.b j)⟩ :
      TupleOver K oneVertexShape P.scheme hμ C) (Pr.assign hμ C) e (Equiv.refl _)
  /-- `b′/C` is the prescribed free extension. -/
  hb' : ∃ e, SameGaloisType
    (⟨μ, hμ, Tt', cT', hcT', M.bIdx, fun j => uT'.mapOcc (iso.onY.mapOcc (M.b j))⟩ :
      TupleOver K oneVertexShape P.scheme hμ C) (Pr.assign hμ C) e (Equiv.refl _)
  /-- Corresponding bounded tuples of `U`, `U′`, jointly with the marks, have equal types over `C`. -/
  htypes : ∀ {ι : Type u} (t : ι → Occurrence K oneVertexShape (P.scheme.asSystem M.hμ M.Y)),
    #ι < ν →
    SameGaloisType
      (⟨μ, hμ, Tt, cT, hcT, ι ⊕ M.bIdx,
        Sum.elim (fun i => uT.mapOcc (t i)) (fun j => uT.mapOcc (M.b j))⟩ :
        TupleOver K oneVertexShape P.scheme hμ C)
      (⟨μ, hμ, Tt', cT', hcT', ι ⊕ M.bIdx,
        Sum.elim (fun i => uT'.mapOcc (iso.onY.mapOcc (t i)))
          (fun j => uT'.mapOcc (iso.onY.mapOcc (M.b j)))⟩ :
        TupleOver K oneVertexShape P.scheme hμ C)
      (Equiv.refl _) (Equiv.refl _)


/-- **The layout objects of the paper's proof** (the natural layout `U_H ∪ A_{H′}` inside `U_{H′}`).
`VH = F^b(H)` and `VH′ = F^b(H′)` are marked pairs at level `ν` (Lemma 8.3), `φ′ : M′ ≅ VH` is the
presentation of the specified image `(A, U′, b′)` as `F^b(H)` (clause (3) of Lemma 8.3; `φ := iso ≫ φ′`
is the presentation of `(A, U, b)`), `arr : VH → VH′` is the marked arrow `F^b(H ↪ H′)` adding the
universal strip, and `sT : A_{H′} → C` is the embedding of `A_{H′}` into `C` (Corollary 6.7) over the
copy of `V ≤ C`, so that `sT ∘ arr.onX ∘ φ′.onX = aC′` (the strip embedding is over `A`). -/
structure Layout84Layout (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme)
    {ν μ : Cardinal.{u}} {hμ : μ ∈ P.eligible} (S : Layout84Setup P Pr ν μ hμ) where
  VH : MarkedPair K oneVertexShape P.scheme Pr
  VH' : MarkedPair K oneVertexShape P.scheme Pr
  hVH : VH.μ = ν
  hVH' : VH'.μ = ν
  φ' : MarkedArrow K oneVertexShape P.scheme Pr S.M' VH
  φ'_X : ∀ v, Function.Bijective (φ'.onX.onVertex v)
  φ'_Y : ∀ v, Function.Bijective (φ'.onY.onVertex v)
  arr : MarkedArrow K oneVertexShape P.scheme Pr VH VH'
  sT : SystemArrow K oneVertexShape (P.scheme.asSystem VH'.hμ VH'.X) (P.scheme.asSystem hμ S.C)
  sT_comm : SystemArrow.comp (SystemArrow.comp φ'.onX arr.onX) sT = S.aC'

/-- The cut-off `k(σ)` of Lemma 8.4 for the Prop 5.6 scheme: the template-only bound `g` of
Proposition 6.3 at the candidate arity `max σ ℵ₀`, plus `LS(K)`. It is `< ν` for eligible `ν > σ`
(`infra_84_C_tests_single`), and it does not depend on `H`, `H′`, `V`, or the objects. -/
noncomputable def bound84 (P : SingleModelData K) (σ : Cardinal.{u}) : Cardinal.{u} :=
  P.g (max σ ℵ₀) + ls K

/-! ## Leaves of `infra_84_layout_amalgam` -/

/-- **Leaf L1 (universal strip, presentation-invariant).** English (Lemma 8.4 proof): "Append a
universal strip to H, retaining size ν, to obtain H′. ... The presentation-invariant universal-strip
result embeds V over A into A_{H′}." Here only the marked arrow and its base triangle are required.
Present `VH.X` on a well-order and append the strip of Proposition 6.15. By categoricity the
enlarged base has a chart into `VH.X` again, so the target can be represented by `VH` itself.
Lift the transported strip inclusion by Lemma 8.2; this gives a single marked arrow independent
of `V`, not necessarily an isomorphism. -/
theorem infra_84_strip_extension (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) {ν : Cardinal.{u}}
    (hν : ν ∈ infra_615_closed P) (VH : MarkedPair K oneVertexShape P.scheme Pr)
    (hVH : VH.μ = ν) (V : P.scheme.Object VH.μ VH.hμ)
    (aV : SystemArrow K oneVertexShape (P.scheme.asSystem VH.hμ VH.X)
      (P.scheme.asSystem VH.hμ V)) :
    ∃ (VH' : MarkedPair K oneVertexShape P.scheme Pr) (_ : VH'.μ = ν)
      (arr : MarkedArrow K oneVertexShape P.scheme Pr VH VH')
      (e : SystemArrow K oneVertexShape (P.scheme.asSystem VH.hμ V)
        (P.scheme.asSystem VH'.hμ VH'.X)),
      SystemArrow.comp aV e = arr.onX := by
  subst ν
  let J := lvlOrder VH.μ
  have hJ : #J = VH.μ := mk_lvlOrder (P.aleph0_le VH.hμ)
  obtain ⟨J', _, _, i, _, _, hJ', _, _, _, _, hstrip⟩ :=
    infra_615_strip_enlargement P hν J hJ
  obtain ⟨c⟩ := P.exists_present_equiv VH.hμ VH.X J hJ
  obtain ⟨c'⟩ := P.exists_present_equiv VH.hμ VH.X J' hJ'
  have hc' := strong_of_equiv K c' (P.hE J')
  let base : SystemArrow K oneVertexShape (P.scheme.asSystem VH.hμ VH.X)
      (P.scheme.asSystem VH.hμ VH.X) :=
    oneVertexArrow (c'.toEmbedding.comp ((P.E.map i).comp c.symm.toEmbedding))
      (K.strong_trans _ _ (K.strong_trans _ _ (strong_of_equiv K c.symm VH.X.mem)
        (P.E.map_strong i)) hc')
  obtain ⟨arr, harr⟩ := infra_82_pair_extend_same_level P Pr VH VH rfl base trivial
  obtain ⟨g, hg, hfix⟩ := hstrip V.model ((aV.onVertex PUnit.unit).comp c.toEmbedding) V.mem
    (K.strong_trans _ _ (strong_of_equiv K c (P.hE J)) (aV.onVertex_strong PUnit.unit)) V.card
  refine ⟨VH, rfl, arr, oneVertexArrow (c'.toEmbedding.comp g) (K.strong_trans _ _ hg hc'), ?_⟩
  rw [harr]
  apply SystemArrow.ext
  rintro ⟨⟩
  ext x
  obtain ⟨y, rfl⟩ := c.surjective x
  change c' (g (aV.onVertex PUnit.unit (c y))) = c' (P.E.map i (c.symm (c y)))
  rw [c.symm_apply_apply]
  exact congrArg c' (hfix y)

/-- **Leaf L2 (Corollary 6.7, arrow form).** English (Lemma 8.4 proof): "Corollary 6.7 then embeds
A_{H′} into C over this copy of V." For a level-`ν` object `B = A_{H′}` extending `V ≤ C` (level
`μ > ν`, closed), there is an arrow `B → C` over `V`. (The diagram-level form is
`infra_84_strip_realize_single`.) -/
theorem infra_84_strip_into_C (P : SingleModelData K) {ν μ : Cardinal.{u}}
    (hν : ν ∈ infra_615_closed P) (hμ : μ ∈ infra_615_closed P) (hνμ : ν < μ)
    (V B : P.scheme.Object ν hν.1) (C : P.scheme.Object μ hμ.1)
    (e : SystemArrow K oneVertexShape (P.scheme.asSystem hν.1 V) (P.scheme.asSystem hν.1 B))
    (vC : SystemArrow K oneVertexShape (P.scheme.asSystem hν.1 V) (P.scheme.asSystem hμ.1 C)) :
    ∃ sT : SystemArrow K oneVertexShape (P.scheme.asSystem hν.1 B) (P.scheme.asSystem hμ.1 C),
      SystemArrow.comp e sT = vC := by
  have hνc := infra_84_closedLevel_single P hν.1
  have hμc := infra_84_closedLevel_single P hμ.1
  have := P.D.categoricalUnbounded
  obtain ⟨F, hF, hFe⟩ := exists_strong_embedding_into_larger_base (E := P.E) (D := P.D)
    (g := P.g) hνc hμc hνμ (P.scheme.asSystem hν.1 V |>.obj PUnit.unit)
    (P.scheme.asSystem hν.1 B |>.obj PUnit.unit) (P.scheme.asSystem hμ.1 C |>.obj PUnit.unit)
    (e.onVertex PUnit.unit) (vC.onVertex PUnit.unit)
    ((P.scheme.asSystem hν.1 V).inK PUnit.unit) ((P.scheme.asSystem hν.1 B).inK PUnit.unit)
    ((P.scheme.asSystem hμ.1 C).inK PUnit.unit)
    (e.onVertex_strong PUnit.unit) (vC.onVertex_strong PUnit.unit)
    (P.scheme.vertex_card hν.1 V PUnit.unit) (P.scheme.vertex_card hν.1 B PUnit.unit)
    (P.scheme.vertex_card hμ.1 C PUnit.unit)
  refine ⟨⟨fun _ => F, fun _ => hF, fun h => h.elim⟩, ?_⟩
  cases e with | mk eo es ec => ?_
  cases vC with | mk vo vs vc => ?_
  have h1 : (fun v : oneVertexShape.Vertex => F.comp (eo v)) = vo := by
    funext v
    cases v
    ext a
    exact hFe a
  subst h1
  rfl

/-- **Leaf L3 (isolation of the bounded tuples of `U` with the mark).** English (Lemma 8.4 proof):
"each bounded tuple of U, together with b, is isolated over A" — this is all-domination of the
small marked pair (`MarkedPair.dominated`), repackaged as an isolating fragment for the tuple
`(b, t)` with `u`-part the mark and `c`-part `t`. -/
theorem infra_84_marked_tuple_isolated (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme)
    (M : MarkedPair K oneVertexShape P.scheme Pr) {ι : Type u}
    (t : ι → Occurrence K oneVertexShape (P.scheme.asSystem M.hμ M.Y)) (ht : #ι < M.μ) :
    ∃ (wι : Type u) (W : wι → Occurrence K oneVertexShape (P.scheme.asSystem M.hμ M.X)),
      IsIsolatingFragment
        (asTuple M.incl M.incl_arrow (seqJoint M.b t)) (Equiv.refl (M.bIdx ⊕ ι)) W := by
  obtain ⟨wι, W, h1, h2⟩ := M.dominated ι t ht
  exact ⟨wι, W, h1, h2⟩

/-- **Leaf L4 (free amalgam of the layout over the strip).** English (Lemma 8.4 proof): "the
marginal of b over A_{H′} is the prescribed free extension." For the marked pair `VH′` at level `ν`
and `sT : A_{H′} → C` (level `μ > ν`): there is an object `T₃` at level `μ` with arrows `c₃ : C → T₃`
and `g : U_{H′} → T₃` amalgamating `C` and `U_{H′}` over `A_{H′}`, such that the marginal of the mark
over `C` in `T₃` is the prescribed free extension `Pr.assign C`. -/
theorem infra_84_layout_free_amalgam (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) {μ : Cardinal.{u}}
    (hμ : μ ∈ infra_615_closed P) (VH' : MarkedPair K oneVertexShape P.scheme Pr)
    (hVH' : VH'.μ < μ) (C : P.scheme.Object μ hμ.1)
    (sT : SystemArrow K oneVertexShape (P.scheme.asSystem VH'.hμ VH'.X)
      (P.scheme.asSystem hμ.1 C)) :
    ∃ (T₃ : P.scheme.Object μ hμ.1)
      (c₃ : SystemArrow K oneVertexShape (P.scheme.asSystem hμ.1 C) (P.scheme.asSystem hμ.1 T₃))
      (hc₃ : P.scheme.permitted (X := C) (Y := T₃) c₃)
      (g : SystemArrow K oneVertexShape (P.scheme.asSystem VH'.hμ VH'.Y)
        (P.scheme.asSystem hμ.1 T₃)),
      SystemArrow.comp sT c₃ = SystemArrow.comp VH'.incl g ∧
      ∃ e, SameGaloisType
        (⟨μ, hμ.1, T₃, c₃, hc₃, VH'.bIdx, fun j => g.mapOcc (VH'.b j)⟩ :
          TupleOver K oneVertexShape P.scheme hμ.1 C) (Pr.assign hμ.1 C) e (Equiv.refl _) := by
  let q := Pr.assign hμ.1 C
  obtain ⟨e, hres, -⟩ := Pr.along sT trivial
  haveI : Finite q.idx := Finite.of_equiv _ (Pr.arity hμ.1 C).symm
  -- Compare over the strip base, with the marked pair as the base-level last host.
  have hmatch := infra_612_galois_trans_last_base hres.symm.unswap_refl VH'.realizes.symm
    ℵ₀ le_rfl (P.aleph0_lt VH'.hμ) (Cardinal.lt_aleph0_of_finite q.idx).le rfl
  have h : SameGaloisType (asTuple VH'.incl VH'.incl_arrow VH'.b) (q.restrict sT trivial)
      (VH'.realEq.trans e) (Equiv.refl _) := hmatch.symm.unswap_refl
  obtain ⟨ρ, hρ, top, f, k, hf, hk, hbase, hmark⟩ := h
  -- The type witness may be larger than μ. Take a level-μ copy over C
  -- containing the entire image of the small host, not just its marked tuple.
  let t : TupleOver K oneVertexShape P.scheme hμ.1 C :=
    ⟨ρ, hρ, top, q.incl.comp k, trivial, VH'.Y.model.carrier, fun y => f.mapOcc (VH'.Y.occ y)⟩
  obtain ⟨T₃, c₃, hc₃, ys, j, hj, hc, hys⟩ :=
    infra_612_exists_level_copy_arrow t (VH'.Y.card.le.trans hVH'.le)
  obtain ⟨g, -, hg⟩ := infra_78_factor_arrow (P := P) f j hf hj (by
    rintro _ ⟨y, rfl⟩
    exact ⟨(ys y).2, hys PUnit.unit y⟩)
  refine ⟨T₃, c₃, hc₃, g, ?_, VH'.realEq.trans e, ρ, hρ, top, j, k, hj, hk, ?_, ?_⟩
  · apply infra_78_arrow_cancel _ _ j
    change sT.comp (c₃.comp j) = VH'.incl.comp (g.comp j)
    rw [hc, hg]
    exact SystemArrow.ext (fun v => (hbase v).symm)
  · exact fun v => congrArg (fun a => a.onVertex v) hc
  · intro i
    change (g.comp j).mapOcc _ = _
    rw [hg]
    exact hmark i


/-- The left segment of a two-segment order. -/
def lexInl (I₁ I₂ : Type u) [LinearOrder I₁] [LinearOrder I₂] : I₁ ↪o Lex (I₁ ⊕ I₂) :=
  OrderEmbedding.ofStrictMono (fun i => toLex (Sum.inl i)) Sum.Lex.inl_strictMono

/-- The right segment of a two-segment order. -/
def lexInr (I₁ I₂ : Type u) [LinearOrder I₁] [LinearOrder I₂] : I₂ ↪o Lex (I₁ ⊕ I₂) :=
  OrderEmbedding.ofStrictMono (fun i => toLex (Sum.inr i)) Sum.Lex.inr_strictMono

/-- `bound84 P σ < ν` for an eligible `ν > σ` (Prop 6.3's `g` is below every eligible level above
its argument). -/
theorem bound84_lt (P : SingleModelData K) {ν σ : Cardinal.{u}} (hν : ν ∈ P.eligible)
    (hσ : σ < ν) : bound84 P σ < ν := by
  have hσ' : max σ ℵ₀ < ν := max_lt hσ (P.aleph0_lt hν)
  have hg : P.g (max σ ℵ₀) < ν :=
    (hν.1.closed P.g (Set.mem_insert_of_mem _ rfl)).below (max σ ℵ₀) (le_max_right _ _) hσ'
  exact add_lt_of_lt (P.aleph0_le hν) hg hν.2

/-- **Layout (8), `T′` side (the layout amalgam, diagram level).** English (Lemma 8.4 proof): "The
joint bounded diagrams of U and A_{H′} inside T are the diagrams of the natural layout
U_H ∪ A_{H′} inside U_{H′}. (8) Indeed, each bounded tuple of U, together with b, is isolated over
A, whereas the marginal of b over A_{H′} is the prescribed free extension. Lemma 7.2 determines its
joint type. The argument applies both to (8) and to the specified image inside T′. It includes
equalities between the two parts of the layout; an additional actual overlap is not ignored."
Lean: for bounded `ZU` from `U′` (which may contain the marks) and bounded `ZS` from `A_{H′}`, the
joint list `φ′ ≫ arr (ZU) ⌢ incl (ZS)` of `U_{H′}` has the same diagram as the joint list
`uT′ (ZU) ⌢ cT′ (sT (ZS))` of `T′`. We use the finite-mark form of the isolation argument:
choose a chart of the strip base agreeing with the original arrow on the isolating and
permutation-detecting fragment (`infra_84_marked_chart_fragment`). Both ambients then read
the pulled-back strip test as the very same test in `M′.Y`. -/
theorem infra_84_layout_amalgam (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) {ν μ : Cardinal.{u}}
    (hν : ν ∈ infra_615_closed P) (hμ : μ ∈ infra_615_closed P) (hνμ : ν < μ)
    (S : Layout84Setup P Pr ν μ hμ.1) (L : Layout84Layout P Pr S)
    {ι κ : Type u} (ZU : ι → Occurrence K oneVertexShape (P.scheme.asSystem S.M'.hμ S.M'.Y))
    (ZS : κ → Occurrence K oneVertexShape (P.scheme.asSystem L.VH'.hμ L.VH'.X))
    (hι : #ι < ν) (hκ : #κ < ν) :
    P.scheme.DiagramEq (X := L.VH'.Y) (Y := S.Tt')
      (Sum.elim (fun i => (SystemArrow.comp L.φ'.onY L.arr.onY).mapOcc (ZU i))
        (fun j => L.VH'.incl.mapOcc (ZS j)))
      (Sum.elim (fun i => S.uT'.mapOcc (ZU i)) (fun j => S.cT'.mapOcc (L.sT.mapOcc (ZS j)))) := by
  -- The bounded comparison itself uses only eligibility and the same-level strip.
  clear hν hνμ
  let a := infra_82_markedComp L.φ' L.arr
  have hl := S.hM'.trans L.hVH'.symm
  obtain ⟨γ, W, hγ, read⟩ := infra_84_marked_chart_fragment S.M' ZU (S.hM'.symm ▸ hι)
  obtain ⟨p, hp, -, hpW⟩ := infra_82_diagram_iso_cross hl S.M'.X L.VH'.X W
    (fun j => a.onX.mapOcc (W j)) hγ (P.scheme.diagram_preserved _ _ a.onX trivial W hγ (hl ▸ hγ))
  have hpre (j : κ) : ∃ x, p.mapOcc x = ZS j := by
    obtain ⟨v, y⟩ := ZS j
    obtain ⟨x, rfl⟩ := (hp v).surjective y
    exact ⟨⟨v, x⟩, rfl⟩
  choose Z hZ using hpre
  have left := read L.VH'.X L.VH'.Y p L.VH'.incl a.onY (by
    refine ⟨a.markMap.trans L.VH'.realEq, ?_⟩
    have he : (fun j => a.onY.mapOcc (S.M'.b j)) = fun j => L.VH'.b (a.markMap j) :=
      funext a.preserves_mark
    rw [he]
    exact infra_82_markImage_realizes a) (fun j => by
      exact (congrArg (fun g => g.mapOcc (W j)) a.comm).trans
        (congrArg L.VH'.incl.mapOcc (hpW j))) Z (S.hM'.symm ▸ hκ)
  have right := read S.C S.Tt' (p.comp L.sT) S.cT' S.uT' (by
    obtain ⟨e, ρ, hρ, top, g, k, hg, hk, hc, hv⟩ := S.hb'
    refine ⟨S.iso.markMap.symm.trans e, ρ, hρ, top, g, k, hg, hk, hc, fun j => ?_⟩
    change g.mapOcc (S.uT'.mapOcc (S.M'.b (S.iso.markMap (e.symm j)))) = _
    rw [← S.iso.preserves_mark]
    exact hv j) (fun j => by
      calc S.uT'.mapOcc (S.M'.incl.mapOcc (W j)) = S.cT'.mapOcc (S.aC'.mapOcc (W j)) :=
             congrArg (fun g => g.mapOcc (W j)) S.comm'
           _ = S.cT'.mapOcc (L.sT.mapOcc (a.onX.mapOcc (W j))) :=
             congrArg (fun g => S.cT'.mapOcc (g.mapOcc (W j))) L.sT_comm.symm
           _ = _ := congrArg (fun z => S.cT'.mapOcc (L.sT.mapOcc z)) (hpW j))
    Z (S.hM'.symm ▸ hκ)
  have h := P.scheme.diagram_trans _ _ _ _ _ _ (P.scheme.diagram_symm _ _ _ _ left) right
  exact infra_73_diagramEq_of_eq h (fun k => by
    rcases k with i | j
    · rfl
    · exact congrArg L.VH'.incl.mapOcc (hZ j)) (fun k => by
    rcases k with i | j
    · rfl
    · exact congrArg (fun z => S.cT'.mapOcc (L.sT.mapOcc z)) (hZ j))

/-- **Layout (8), `T` side.** The `T`-side reading follows from the `T′`-side (8) and the hypothesis
that corresponding bounded tuples of `U`, `U′` with the marks have equal types over `C`
(`infra_84_layout_diagrams_single`, Theorem 6.6) by transitivity of diagram equality. -/
theorem infra_84_layout_amalgam_T (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) {ν μ : Cardinal.{u}}
    (hν : ν ∈ infra_615_closed P) (hμ : μ ∈ infra_615_closed P) (hνμ : ν < μ)
    (S : Layout84Setup P Pr ν μ hμ.1) (L : Layout84Layout P Pr S)
    {ι κ : Type u} (ZU : ι → Occurrence K oneVertexShape (P.scheme.asSystem S.M.hμ S.M.Y))
    (ZS : κ → Occurrence K oneVertexShape (P.scheme.asSystem L.VH'.hμ L.VH'.X))
    (hι : #ι < ν) (hκ : #κ < ν) :
    P.scheme.DiagramEq (X := L.VH'.Y) (Y := S.Tt)
      (Sum.elim (fun i => (SystemArrow.comp (SystemArrow.comp S.iso.onY L.φ'.onY)
          L.arr.onY).mapOcc (ZU i)) (fun j => L.VH'.incl.mapOcc (ZS j)))
      (Sum.elim (fun i => S.uT.mapOcc (ZU i)) (fun j => S.cT.mapOcc (L.sT.mapOcc (ZS j)))) := by
  have h1 := infra_84_layout_amalgam P Pr hν hμ hνμ S L
    (fun i => S.iso.onY.mapOcc (ZU i)) ZS hι hκ
  have hι' : #ι < S.M.μ := by rw [S.hM]; exact hι
  have hνμ' : S.M.μ < μ := by rw [S.hM]; exact hνμ
  have h2 := infra_84_layout_diagrams_single P hμ.1 S.M S.M' hνμ' S.iso S.C S.Tt S.Tt'
    S.cT S.cT' S.hcT S.hcT' S.uT S.uT' (fun t ht => S.htypes t (by rwa [S.hM] at ht))
    ZU (fun j => L.sT.mapOcc (ZS j)) hι' (hκ.trans hνμ)
  -- drop the marks from the joint lists of `h2`
  have h3 := (P.scheme.diagram_reindex S.Tt S.Tt'
    ((Equiv.sumAssoc ι S.M.bIdx κ).trans ((Equiv.sumCongr (Equiv.refl ι)
      (Equiv.sumComm S.M.bIdx κ)).trans (Equiv.sumAssoc ι κ S.M.bIdx).symm)) _ _).mp h2
  have h3' : P.scheme.DiagramEq (X := S.Tt) (Y := S.Tt')
      (Sum.elim (Sum.elim (fun i => S.uT.mapOcc (ZU i)) (fun j => S.cT.mapOcc (L.sT.mapOcc (ZS j))))
        (fun j => S.uT.mapOcc (S.M.b j)))
      (Sum.elim (Sum.elim (fun i => S.uT'.mapOcc (S.iso.onY.mapOcc (ZU i)))
        (fun j => S.cT'.mapOcc (L.sT.mapOcc (ZS j))))
        (fun j => S.uT'.mapOcc (S.iso.onY.mapOcc (S.M.b j)))) :=
    infra_73_diagramEq_of_eq h3 (fun t => by rcases t with (i | j) | b <;> rfl)
      (fun t => by rcases t with (i | j) | b <;> rfl)
  have h5 := (P.scheme.diagram_restrict S.Tt S.Tt' _ _ _ _ h3').1
  exact P.scheme.diagram_trans _ _ _ _ _ _
    (infra_73_diagramEq_of_eq h1 (fun t => by rcases t with i | j <;> rfl)
      (fun t => by rcases t with i | j <;> rfl))
    (P.scheme.diagram_symm _ _ _ _ h5)

/-- **Leaf L5 (two-segment chart of the layout object).** English (Lemma 8.4 proof): "The layout has
two well-ordered horizontal segments with designated term parts." There are well-orders `I₁`, `I₂`
with `#(I₁ +lex I₂) = ν` and a chart `c : P.E(I₁ +lex I₂) ≅ U_{H′}`.

**Restated (obstruction 2026-12-05):** the old surjective segment-cover clauses
(`∀ y, ∃ x, c(E(segment) x) = …`) are false for every `Layout84Layout` — both segment images would
need an injective copy of a base of size `ν > LS(K)`, while disjoint-support term representatives
intersect in at most `LS(K)` points. Segment *compatibility* for bounded lists is
`infra_84_segment_chart_of_diagramEq` (applied after layout (8) diagrams); this leaf only supplies
the two-segment order and a chart of `U_{H′}`. -/
theorem infra_84_layout_chart (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) {ν μ : Cardinal.{u}}
    (hν : ν ∈ infra_615_closed P) (hμ : μ ∈ infra_615_closed P)
    (S : Layout84Setup P Pr ν μ hμ.1) (L : Layout84Layout P Pr S) :
    ∃ (I₁ I₂ : Type u) (_ : LinearOrder I₁) (_ : WellFoundedLT I₁) (_ : LinearOrder I₂)
      (_ : WellFoundedLT I₂) (_ : Nonempty I₁) (_ : Nonempty I₂) (_ : #(Lex (I₁ ⊕ I₂)) = ν)
      (_c : (P.E.obj (Lex (I₁ ⊕ I₂))).carrier ≃[K.τ]
        ((P.scheme.asSystem L.VH'.hμ L.VH'.Y).obj PUnit.unit).carrier), True := by
  classical
  let I₁ : Type u := lvlOrder ν
  let I₂ : Type u := lvlOrder ν
  have hν0 : ℵ₀ ≤ ν := P.aleph0_le hν.1
  have hI : #(Lex (I₁ ⊕ I₂)) = ν := by
    change #(I₁ ⊕ I₂) = ν
    have hsum : #(I₁ ⊕ I₂) = #I₁ + #I₂ := by
      simpa [lift_id] using (mk_sum I₁ I₂)
    rw [hsum, mk_lvlOrder hν0]
    exact add_eq_self hν0
  haveI : Nonempty (Lex (I₁ ⊕ I₂)) := ⟨toLex (Sum.inl (Classical.arbitrary I₁))⟩
  have hIμ : #(Lex (I₁ ⊕ I₂)) = L.VH'.μ := L.hVH'.symm ▸ hI
  obtain ⟨c⟩ := P.exists_present_equiv L.VH'.hμ L.VH'.Y (Lex (I₁ ⊕ I₂)) hIμ
  exact ⟨I₁, I₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hI, c, trivial⟩

/-- Corollary 6.7 for occurrence lists: a bounded tuple whose joint diagrams agree
on all bounded base tests can be matched by an arrow fixing the *entire* base. -/
theorem infra_84_arrow_over_of_bounded_tests (P : SingleModelData K) {ν μ : Cardinal.{u}}
    {hν : ν ∈ P.eligible} {hμ : μ ∈ P.eligible} (hνμ : ν < μ)
    {A B : P.scheme.Object ν hν} {N : P.scheme.Object μ hμ}
    (f : SystemArrow K oneVertexShape (P.scheme.asSystem hν A) (P.scheme.asSystem hν B))
    (i : SystemArrow K oneVertexShape (P.scheme.asSystem hν A) (P.scheme.asSystem hμ N))
    {ι : Type u} (d : ι → Occurrence K oneVertexShape (P.scheme.asSystem hν B))
    (z : ι → Occurrence K oneVertexShape (P.scheme.asSystem hμ N)) (hι : #ι < ν)
    (htest : ∀ {κ : Type u} (p : κ → Occurrence K oneVertexShape (P.scheme.asSystem hν A)),
      #κ < ν → P.scheme.DiagramEq (X := B) (Y := N)
        (Sum.elim d (fun j => f.mapOcc (p j))) (Sum.elim z (fun j => i.mapOcc (p j)))) :
    ∃ g : SystemArrow K oneVertexShape (P.scheme.asSystem hν B) (P.scheme.asSystem hμ N),
      f.comp g = i ∧ ∀ j, g.mapOcc (d j) = z j := by
  haveI := P.D.categoricalUnbounded
  obtain ⟨F, hF, hbase, htuple⟩ := exists_strong_embedding_into_larger
    (infra_84_closedLevel_single P hν) (infra_84_closedLevel_single P hμ) hνμ
    A.model B.model N.model (f.onVertex PUnit.unit) (i.onVertex PUnit.unit)
    A.mem B.mem N.mem (f.onVertex_strong _) (i.onVertex_strong _) A.card B.card N.card
    (fun j => B.val (d j)) (fun j => N.val (z j)) hι (fun {κ} _ ρ hρinf hρ p hj hB hN => by
      have hsum := hj.trans_lt hρ
      have hκ : #κ < ν := (mk_le_of_injective (Sum.inr_injective (α := ι))).trans_lt hsum
      have he := htest (fun j => A.occ (p j)) hκ
      have h := infra_78_test_of_diagram_ge _ _ he hsum (hsum.trans hνμ) ν hν B.card.ge
        (hνμ.le.trans N.card.ge) hρinf hρ hj id hj hB hN
      convert h using 1 <;> funext j <;> cases j <;> rfl)
  refine ⟨oneVertexArrow F hF, ?_, fun j => congrArg N.occ (htuple j)⟩
  apply SystemArrow.ext
  rintro ⟨⟩
  ext x
  exact hbase x

/-- **Leaf L6, `T′` (bounded first leg).** For each `< ν` list from `U′`, one strong arrow
matches the list and the entire strip `A_{H′}` simultaneously.

The former conclusion asked for the same arrow for *every* list. (8) compares only bounded
lists, and `Layout84Layout` does not identify a term presentation generated by these two
images. Choosing an arrow at each stage of an exhaustion does not give compatibility on
the other elements of the stage. The paper only uses local realizations on bounded tests. -/
theorem infra_84_layout_arrow (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) {ν μ : Cardinal.{u}}
    (hν : ν ∈ infra_615_closed P) (hμ : μ ∈ infra_615_closed P) (hνμ : ν < μ)
    (S : Layout84Setup P Pr ν μ hμ.1) (L : Layout84Layout P Pr S)
    {ι : Type u} (ZU : ι → Occurrence K oneVertexShape (P.scheme.asSystem S.M'.hμ S.M'.Y))
    (hι : #ι < ν) :
    ∃ g' : SystemArrow K oneVertexShape (P.scheme.asSystem L.VH'.hμ L.VH'.Y)
        (P.scheme.asSystem hμ.1 S.Tt'),
      L.VH'.incl.comp g' = L.sT.comp S.cT' ∧
      ∀ j, g'.mapOcc ((L.φ'.onY.comp L.arr.onY).mapOcc (ZU j)) = S.uT'.mapOcc (ZU j) := by
  apply infra_84_arrow_over_of_bounded_tests P (L.hVH'.trans_lt hνμ) L.VH'.incl
    (L.sT.comp S.cT') _ _ (hι.trans_eq L.hVH'.symm)
  exact fun ZS hκ => infra_84_layout_amalgam P Pr hν hμ hνμ S L ZU ZS hι (hκ.trans_eq L.hVH')

/-- **Leaf L6, `T` (bounded first leg).** The same strip-fixing arrow for a prescribed
bounded list from `U`, read in the layout via `iso ≫ φ′ ≫ arr`. -/
theorem infra_84_layout_arrow_T (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) {ν μ : Cardinal.{u}}
    (hν : ν ∈ infra_615_closed P) (hμ : μ ∈ infra_615_closed P) (hνμ : ν < μ)
    (S : Layout84Setup P Pr ν μ hμ.1) (L : Layout84Layout P Pr S)
    {ι : Type u} (ZU : ι → Occurrence K oneVertexShape (P.scheme.asSystem S.M.hμ S.M.Y))
    (hι : #ι < ν) :
    ∃ g : SystemArrow K oneVertexShape (P.scheme.asSystem L.VH'.hμ L.VH'.Y)
        (P.scheme.asSystem hμ.1 S.Tt),
      L.VH'.incl.comp g = L.sT.comp S.cT ∧
      ∀ j, g.mapOcc (((S.iso.onY.comp L.φ'.onY).comp L.arr.onY).mapOcc (ZU j)) =
        S.uT.mapOcc (ZU j) := by
  apply infra_84_arrow_over_of_bounded_tests P (L.hVH'.trans_lt hνμ) L.VH'.incl
    (L.sT.comp S.cT) _ _ (hι.trans_eq L.hVH'.symm)
  exact fun ZS hκ => infra_84_layout_amalgam_T P Pr hν hμ hνμ S L ZU ZS hι (hκ.trans_eq L.hVH')

/-- **Layout existence (S1).** English (Lemma 8.4 proof): "Present (A, U, b) as F^b(H) on a
well-order of size ν. Given a questioned bounded tuple from C, include it over A in a level-ν
subobject V ≤ C. Append a universal strip to H, retaining size ν, to obtain H′. ... Corollary 6.7
then embeds A_{H′} into C over this copy of V." On a tail `T` inside the closed levels where
Lemma 8.3 holds: every setup and every bounded list `ZC` from `C` has a layout whose strip embedding
`sT` contains `ZC` in its image. Assembled from Lemma 8.3(3) (`φ′`), `infra_84_local_realization_single`
(`V`), `infra_84_strip_extension` (L1) and `infra_84_strip_into_C` (L2). -/
theorem infra_84_layout_exists (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) :
    ∃ T, ∃ _ : Tail P.eligible T, T ⊆ infra_615_closed P ∧
      ∀ ν ∈ T, ∀ μ (hμ : μ ∈ T), ν < μ →
      ∀ (S : Layout84Setup P Pr ν μ (Tail.mem ‹_› hμ)) {κ : Type u}
        (ZC : κ → Occurrence K oneVertexShape (P.scheme.asSystem (Tail.mem ‹_› hμ) S.C)),
        #κ < ν → ∃ L : Layout84Layout P Pr S, ∀ i, ∃ y, ZC i = L.sT.mapOcc y := by
  obtain ⟨_, T, hT, val, _, _, hclosed, hval, _, hpresent⟩ :=
    infra_83_lemma_8_3_full_single_closed P Pr
  refine ⟨T, hT, hclosed, ?_⟩
  intro ν hν μ hμ hνμ S κ ZC hκ
  obtain ⟨I, _, _, _, hI, hcard, φ', hX, hY⟩ :=
    hpresent S.M' (S.hM'.symm ▸ hν)
  let VH := val I hI
  have hVH : VH.μ = ν := (hval I hI).1.trans (hcard.trans S.hM')
  obtain ⟨inv, _, hleft⟩ := infra_82_inverse_arrow φ'.onX hX
  -- Read the common base in the presentation coordinates before taking the hull.
  obtain ⟨V, aV, vC, ZV, hbase, hZ, _⟩ := infra_84_local_realization_single P
    (hVH.trans_le hνμ.le) VH.X S.C (inv.comp S.aC') ZC (hκ.trans_eq hVH.symm)
  obtain ⟨VH', hVH', arr, e, harr⟩ :=
    infra_84_strip_extension P Pr (hclosed hν) VH hVH V aV
  obtain ⟨sT, hsT⟩ : ∃ sT : SystemArrow K oneVertexShape (P.scheme.asSystem VH'.hμ VH'.X)
      (P.scheme.asSystem (Tail.mem hT hμ) S.C), e.comp sT = vC := by
    obtain ⟨ρ, hρ, B, rest⟩ := VH'
    have hρeq : ρ = VH.μ := hVH'.trans hVH.symm
    subst ρ
    exact infra_84_strip_into_C P (hVH.symm ▸ hclosed hν) (hclosed hμ)
      (hVH.trans_lt hνμ) V B S.C e vC
  refine ⟨⟨VH, VH', hVH, hVH', φ', hX, hY, arr, sT, ?_⟩, ?_⟩
  · rw [← harr, SystemArrow.comp_assoc, SystemArrow.comp_assoc, hsT]
    apply SystemArrow.ext
    rintro ⟨⟩
    ext a
    change vC.onVertex _ (aV.onVertex _ (φ'.onX.onVertex _ a)) = _
    rw [hbase]
    exact congrArg (S.aC'.onVertex _) (hleft _ a)
  · intro i
    refine ⟨e.mapOcc (ZV i), ?_⟩
    change ZC i = (e.comp sT).mapOcc (ZV i)
    rw [hsT]
    exact hZ i


/-- Agreement on an actual joint test of Lemma 8.4: read its first part through the
specified marked-pair map and its second part through the common object `C`. -/
def Layout84Setup.JointAgrees {P : SingleModelData K}
    {Pr : StationaryPrescription K oneVertexShape P.scheme}
    {ν μ : Cardinal.{u}} {hμ : μ ∈ P.eligible} (S : Layout84Setup P Pr ν μ hμ)
    {α ι κ : Type u}
    (v : α → Occurrence K oneVertexShape (P.scheme.asSystem hμ S.Tt))
    (v' : α → Occurrence K oneVertexShape (P.scheme.asSystem hμ S.Tt'))
    (ZU : ι → Occurrence K oneVertexShape (P.scheme.asSystem S.M.hμ S.M.Y))
    (ZC : κ → Occurrence K oneVertexShape (P.scheme.asSystem hμ S.C)) : Prop :=
  P.scheme.DiagramEq (X := S.Tt) (Y := S.Tt')
    (Sum.elim v (Sum.elim (fun i => S.uT.mapOcc (ZU i)) (fun j => S.cT.mapOcc (ZC j))))
    (Sum.elim v' (Sum.elim (fun i => S.uT'.mapOcc (S.iso.onY.mapOcc (ZU i)))
      (fun j => S.cT'.mapOcc (ZC j))))

/-- Read the layout host in both ambients. The arrows fix the entire strip but are chosen
*after* the first-leg list `ZU`; nothing fixes their images on the rest of the host. -/
structure Layout84Reading {P : SingleModelData K}
    {Pr : StationaryPrescription K oneVertexShape P.scheme}
    {ν μ : Cardinal.{u}} {hμ : μ ∈ P.eligible} {S : Layout84Setup P Pr ν μ hμ}
    (L : Layout84Layout P Pr S) {ι : Type u}
    (ZU : ι → Occurrence K oneVertexShape (P.scheme.asSystem S.M.hμ S.M.Y)) where
  g : SystemArrow K oneVertexShape (P.scheme.asSystem L.VH'.hμ L.VH'.Y) (P.scheme.asSystem hμ S.Tt)
  g' : SystemArrow K oneVertexShape (P.scheme.asSystem L.VH'.hμ L.VH'.Y) (P.scheme.asSystem hμ S.Tt')
  strip : L.VH'.incl.comp g = L.sT.comp S.cT
  strip' : L.VH'.incl.comp g' = L.sT.comp S.cT'
  list : ∀ i, g.mapOcc (((S.iso.onY.comp L.φ'.onY).comp L.arr.onY).mapOcc (ZU i)) =
    S.uT.mapOcc (ZU i)
  list' : ∀ i, g'.mapOcc (((S.iso.onY.comp L.φ'.onY).comp L.arr.onY).mapOcc (ZU i)) =
    S.uT'.mapOcc (S.iso.onY.mapOcc (ZU i))

/-- Along either arrow of a bounded reading, a placement over any chart of the host lifts
the candidate's actual bounded diagrams. Take a level-sized hull over the *chosen* arrow,
lift there, then transport along the hull inclusion without changing the placement. -/
theorem layout84_lift_along {P : SingleModelData K} {ν μ σ : Cardinal.{u}}
    {hν : ν ∈ P.eligible} {hμ : μ ∈ P.eligible} {X : P.scheme.Object ν hν}
    {T : P.scheme.Object μ hμ}
    (g : SystemArrow K oneVertexShape (P.scheme.asSystem hν X) (P.scheme.asSystem hμ T))
    {I : Type u} [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I = ν)
    (c : (P.E.obj I).carrier ≃[K.τ] X.model.carrier)
    {α : Type u} (v : α → Occurrence K oneVertexShape (P.scheme.asSystem hμ T))
    (hα : #α ≤ σ) (hσ : σ < ν) :
    ∃ Q : Placement P.E.lab P.E.arity I α, Q.LiftsBounded P.E P.D T.mem
      ((g.onVertex PUnit.unit).comp c.toEmbedding) (fun a => T.val (v a)) ν := by
  haveI := P.D.categoricalUnbounded
  have hL := infra_84_closedLevel_single P hν
  obtain ⟨B, f, j, w, hbase, hw⟩ := infra_72_level_hull g v (hα.trans_lt hσ)
  obtain ⟨Q, hQ⟩ := exists_placedComparison (hB₀ := B.mem) hL hI
    (K.strong_trans _ _ (strong_of_equiv K c (P.hE I)) (f.onVertex_strong PUnit.unit))
    B.card (le_max_right σ ℵ₀) (max_lt hσ (P.aleph0_lt hν)) (hα.trans (le_max_left _ _))
    (fun a => B.val (w a))
  exact ⟨Q, hQ.of_amalgam (fun ρ hi hρ => (hL.t_lt hi hρ).le.trans B.card.ge)
    T.mem (j.onVertex PUnit.unit) (Language.Embedding.refl K.τ T.model.carrier)
    (j.onVertex_strong _) (K.strong_refl _ T.mem) (fun x => hbase (c x))
    (fun a => (congrArg T.val (hw a)).symm)⟩

/-- The two candidates have placements in the *same* chart of the host. A later choice of
chart (for example the two-segment chart) does not require changing either reading arrow. -/
def Layout84Reading.LiftsCandidates {P : SingleModelData K}
    {Pr : StationaryPrescription K oneVertexShape P.scheme}
    {ν μ : Cardinal.{u}} {hμ : μ ∈ P.eligible} {S : Layout84Setup P Pr ν μ hμ}
    {L : Layout84Layout P Pr S} {ι α : Type u}
    {ZU : ι → Occurrence K oneVertexShape (P.scheme.asSystem S.M.hμ S.M.Y)}
    (R : Layout84Reading L ZU)
    (v : α → Occurrence K oneVertexShape (P.scheme.asSystem hμ S.Tt))
    (v' : α → Occurrence K oneVertexShape (P.scheme.asSystem hμ S.Tt')) : Prop :=
  ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I], #I = ν →
    ∀ c : (P.E.obj I).carrier ≃[K.τ] L.VH'.Y.model.carrier,
      ∃ Q Q' : Placement P.E.lab P.E.arity I α,
        Q.LiftsBounded P.E P.D S.Tt.mem ((R.g.onVertex PUnit.unit).comp c.toEmbedding)
          (fun a => S.Tt.val (v a)) ν ∧
        Q'.LiftsBounded P.E P.D S.Tt'.mem ((R.g'.onVertex PUnit.unit).comp c.toEmbedding)
          (fun a => S.Tt'.val (v' a)) ν

/-- **S4, bounded reading / host-witness form.** For a selected `< ν` list from `U`, choose
one reading on each side. Every strip test with that list is then a test of the same host
(`layout84_lift_along` gives actual candidate placements in a common chart). A disagreement
has a host witness of size `bound84 P σ`. Its entries may be mixed terms in `VH'.Y`; this
does not assert that they come from the selected `U`-list or from the strip. -/
theorem infra_84_joint_tests_single (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) {ν μ σ : Cardinal.{u}}
    (hν : ν ∈ infra_615_closed P) (hμ : μ ∈ infra_615_closed P) (hσ : σ < ν) (hνμ : ν < μ)
    (S : Layout84Setup P Pr ν μ hμ.1) (L : Layout84Layout P Pr S)
    {α : Type u} (v : α → Occurrence K oneVertexShape (P.scheme.asSystem hμ.1 S.Tt))
    (v' : α → Occurrence K oneVertexShape (P.scheme.asSystem hμ.1 S.Tt')) (hα : #α ≤ σ)
    {ι : Type u} (ZU : ι → Occurrence K oneVertexShape (P.scheme.asSystem S.M.hμ S.M.Y))
    (hU : #ι < ν) :
    ∃ R : Layout84Reading L ZU, R.LiftsCandidates v v' ∧ ∀ {κ : Type u}
      (ZS : κ → Occurrence K oneVertexShape (P.scheme.asSystem L.VH'.hμ L.VH'.X)), #κ < ν →
      ¬ S.JointAgrees v v' ZU (fun j => L.sT.mapOcc (ZS j)) →
      ∃ (γ : Type u) (Y : γ → Occurrence K oneVertexShape (P.scheme.asSystem L.VH'.hμ L.VH'.Y)),
        #γ ≤ bound84 P σ ∧ ¬ P.scheme.DiagramEq (X := S.Tt) (Y := S.Tt')
          (Sum.elim v (fun j => R.g.mapOcc (Y j))) (Sum.elim v' (fun j => R.g'.mapOcc (Y j))) := by
  obtain ⟨g, hs, hu⟩ := infra_84_layout_arrow_T P Pr hν hμ hνμ S L ZU hU
  obtain ⟨g', hs', hu'⟩ := infra_84_layout_arrow P Pr hν hμ hνμ S L
    (fun i => S.iso.onY.mapOcc (ZU i)) hU
  let R : Layout84Reading L ZU := ⟨g, g', hs, hs', hu, hu'⟩
  refine ⟨R, ?_, fun {κ} ZS hS hdis => ?_⟩
  · intro I _ _ _ hI c
    have hcard := hI.trans L.hVH'.symm
    have hσ' := hσ.trans_eq L.hVH'.symm
    obtain ⟨Q, hQ⟩ := layout84_lift_along R.g hcard c v hα hσ'
    obtain ⟨Q', hQ'⟩ := layout84_lift_along R.g' hcard c v' hα hσ'
    exact ⟨Q, Q', fun {β} ρ hi hρ => hQ ρ hi (hρ.trans_eq L.hVH'.symm),
      fun {β} ρ hi hρ => hQ' ρ hi (hρ.trans_eq L.hVH'.symm)⟩
  by_contra hn
  apply hdis
  let joint := Sum.elim (fun i => ((S.iso.onY.comp L.φ'.onY).comp L.arr.onY).mapOcc (ZU i))
    (fun j => L.VH'.incl.mapOcc (ZS j))
  have hj : #(α ⊕ (ι ⊕ κ)) < L.VH'.μ := by
    rw [L.hVH']
    simpa only [mk_sum, lift_id] using add_lt_of_lt (P.aleph0_le hν.1) (hα.trans_lt hσ)
      (add_lt_of_lt (P.aleph0_le hν.1) hU hS)
  have d := infra_84_U_tests_single' P L.VH'.hμ hμ.1 (L.hVH'.trans_le hνμ.le)
    L.VH'.Y S.Tt S.Tt' R.g R.g' (le_max_right σ ℵ₀)
    ((max_lt hσ (P.aleph0_lt hν.1)).trans_eq L.hVH'.symm)
    (hα.trans (le_max_left _ _)) v v' (fun {γ} Y hγ => by
      by_contra hdiff
      exact hn ⟨γ, Y, hγ, hdiff⟩) joint hj
  exact infra_73_diagramEq_of_eq d (fun k => by
    rcases k with a | i | j
    · rfl
    · exact R.list i
    · exact congrArg (fun f => f.mapOcc (ZS j)) R.strip) (fun k => by
    rcases k with a | i | j
    · rfl
    · exact R.list' i
    · exact congrArg (fun f => f.mapOcc (ZS j)) R.strip')

/-- **Lemma 8.4 for the Prop 5.6 scheme (the single-scheme tip).** `Lemma84Conclusion P.scheme Pr`
with the uniform bound `k(σ) = bound84 P σ`, on the tail of `infra_84_layout_exists`. The full
statement still requires a small witness in the designated parts, not just in the layout host. -/
theorem infra_84_single (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) :
    Lemma84Conclusion P.scheme Pr := by
  obtain ⟨T, hT, hTc, hlay⟩ := infra_84_layout_exists P Pr
  refine ⟨T, hT, fun _ σ => bound84 P σ, fun ν hνT σ hσ => ⟨bound84_lt P (Tail.mem hT hνT) hσ, ?_⟩⟩
  intro μ hμT hνμ M M' hM hM' iso iso_X iso_Y C Tt Tt' aC aC' cT cT' uT uT' haC haC' hcT hcT'
    huT huT' iso_fix comm comm' hb hb' htypes α v v' hα hsmall ιU ιC ZU ZC hZ
  subst hM
  let S : Layout84Setup P Pr M.μ μ (Tail.mem hT hμT) :=
    ⟨M, M', rfl, hM', iso, iso_X, iso_Y, C, Tt, Tt', aC, aC', cT, cT', uT, uT', haC, haC', hcT, hcT',
      huT, huT', iso_fix, comm, comm', hb, hb', htypes⟩
  have hU : #ιU < M.μ := (self_le_add_right _ _).trans_lt hZ
  have hC : #ιC < M.μ := (self_le_add_left _ _).trans_lt hZ
  obtain ⟨L, hL⟩ := hlay M.μ hνT μ hμT hνμ S ZC hC
  choose ZS hZS using hL
  obtain ⟨R, lift, detect⟩ := infra_84_joint_tests_single P Pr (hTc hνT) (hTc hμT) hσ hνμ
    S L v v' hα ZU hU
  obtain ⟨I, J, _, _, _, _, _, _, hIJ, chart, -⟩ :=
    infra_84_layout_chart P Pr (hTc hνT) (hTc hμT) S L
  obtain ⟨Q, Q', hQ, hQ'⟩ := lift (Lex (I ⊕ J)) hIJ chart
  by_contra hn
  have hdis : ¬ S.JointAgrees v v' ZU ZC := hn
  obtain ⟨γ, Y, hγ, hdiff⟩ := detect ZS hC (funext hZS ▸ hdis)
  -- The host witness Y need not belong to U ∪ A_{H′}. Extract a small *designated*
  -- disagreement before applying hsmall; hdiff alone is not such a disagreement.
  suffices ∃ (ι κ : Type u)
      (U : ι → Occurrence K oneVertexShape (P.scheme.asSystem M.hμ M.Y))
      (Z : κ → Occurrence K oneVertexShape (P.scheme.asSystem (Tail.mem hT hμT) C)),
      #ι + #κ ≤ bound84 P σ ∧ ¬ S.JointAgrees v v' U Z by
    obtain ⟨_, _, U, Z, hk, hbad⟩ := this
    exact hbad (hsmall U Z hk)
  sorry

end AEC
