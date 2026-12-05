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

/-- **Designated testing when one leg has bounded arity.** Freeze that leg alongside the
candidate and apply one-object testing on the other leg. Both lists in every small test are
actual parameters in `U` and `C`; neither is read back from an arbitrary layout-host list. -/
theorem infra_84_one_small_leg {P : SingleModelData K}
    {Pr : StationaryPrescription K oneVertexShape P.scheme} {ν μ σ τ : Cardinal.{u}}
    {hμ : μ ∈ P.eligible} (hνμ : ν < μ) (hσ : σ < ν) (hτ : τ < ν)
    (S : Layout84Setup P Pr ν μ hμ) {α : Type u}
    (v : α → Occurrence K oneVertexShape (P.scheme.asSystem hμ S.Tt))
    (v' : α → Occurrence K oneVertexShape (P.scheme.asSystem hμ S.Tt')) (hα : #α ≤ σ)
    (hsmall : ∀ {ι κ : Type u} (U : ι → _) (Z : κ → _),
      #ι + #κ ≤ τ + bound84 P (max σ τ) → S.JointAgrees v v' U Z)
    {ι κ : Type u} (U : ι → _) (Z : κ → _) (hsum : #ι + #κ < ν)
    (hleg : #ι ≤ τ ∨ #κ ≤ τ) : S.JointAgrees v v' U Z := by
  let θ := max (max σ τ) ℵ₀
  have hν : ν ∈ P.eligible := S.hM ▸ S.M.hμ
  have hθ : θ < ν := max_lt (max_lt hσ hτ) (P.aleph0_lt hν)
  have hi : ℵ₀ ≤ θ := le_max_right _ _
  have joint {β : Type u} (hβ : #β ≤ τ) : #(α ⊕ β) ≤ θ := by
    simpa only [mk_sum, lift_id] using add_le_of_le hi
      (hα.trans ((le_max_left _ _).trans (le_max_left _ _)))
      (hβ.trans ((le_max_right _ _).trans (le_max_left _ _)))
  rcases hleg with hu | hc
  · -- Regard (candidate, U-list) as the candidate over C.
    let e := Equiv.sumAssoc α ι κ
    have d := infra_84_U_tests_single' P hμ hμ le_rfl S.C S.Tt S.Tt' S.cT S.cT' hi
      (hθ.trans hνμ) (joint hu) (Sum.elim v (fun i => S.uT.mapOcc (U i)))
      (Sum.elim v' (fun i => S.uT'.mapOcc (S.iso.onY.mapOcc (U i)))) (fun {β} Y hy => by
        have t := infra_73_scheme_comp (hsmall U Y (add_le_add hu hy)) (Equiv.sumAssoc α ι β)
        exact infra_73_diagramEq_of_eq t (fun k => by rcases k with (a | i) | j <;> rfl)
          (fun k => by rcases k with (a | i) | j <;> rfl)) Z (by
            simpa only [mk_sum, lift_id] using add_lt_of_lt (P.aleph0_le hμ)
              ((joint hu).trans_lt (hθ.trans hνμ))
              (((self_le_add_left _ _).trans_lt hsum).trans hνμ))
    exact infra_73_diagramEq_of_eq (infra_73_scheme_comp d e.symm)
      (fun k => by rcases k with a | i | j <;> rfl) (fun k => by rcases k with a | i | j <;> rfl)
  · -- Regard (candidate, C-list) as the candidate over the original U.
    let perm (β : Type u) := (Equiv.sumAssoc α κ β).trans
      (Equiv.sumCongr (Equiv.refl α) (Equiv.sumComm κ β))
    have d := infra_84_U_tests_single' P S.M.hμ hμ (S.hM.trans_le hνμ.le)
      S.M.Y S.Tt S.Tt' S.uT (S.iso.onY.comp S.uT') hi (hθ.trans_eq S.hM.symm)
      (joint hc) (Sum.elim v (fun j => S.cT.mapOcc (Z j)))
      (Sum.elim v' (fun j => S.cT'.mapOcc (Z j))) (fun {β} Y hy => by
        have t := infra_73_scheme_comp (hsmall Y Z (by rw [add_comm]; exact add_le_add hc hy))
          (perm β)
        exact infra_73_diagramEq_of_eq t (fun k => by rcases k with (a | j) | i <;> rfl)
          (fun k => by rcases k with (a | j) | i <;> rfl)) U (by
            rw [S.hM]
            simpa only [mk_sum, lift_id] using add_lt_of_lt (P.aleph0_le hν)
              ((joint hc).trans_lt hθ) ((self_le_add_right _ _).trans_lt hsum))
    exact infra_73_diagramEq_of_eq (infra_73_scheme_comp d (perm ι).symm)
      (fun k => by rcases k with a | i | j <;> rfl) (fun k => by rcases k with a | i | j <;> rfl)

/-- **Single-model witness theorem for Lemma 8.4 (bounded designated-leg form).** For every
questioned disagreement there is a layout containing the actual `C`-list, a reading matching
the actual `U`-list and a small separating *host* list. The lifts work in every chart, hence
also the common two-segment chart of `infra_84_layout_chart`. If either questioned leg has
size at most `τ`, we also get a small separating test in the designated parts themselves.
The costs precede the choice of objects, candidates, lists, and layout. -/
theorem infra_84_single (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) :
    ∃ T, ∃ hT : Tail P.eligible T, T ⊆ infra_615_closed P ∧
      ∀ ν ∈ T, ∀ σ τ, σ < ν → τ < ν → τ + bound84 P (max σ τ) < ν ∧
        ∀ μ (hμ : μ ∈ T), ν < μ → ∀ (S : Layout84Setup P Pr ν μ (Tail.mem hT hμ))
          {α : Type u} (v : α → _) (v' : α → _), #α ≤ σ →
          ∀ {ι κ : Type u} (U : ι → _) (Z : κ → _), #ι + #κ < ν → ¬ S.JointAgrees v v' U Z →
          (∃ L : Layout84Layout P Pr S, (∀ j, ∃ z, Z j = L.sT.mapOcc z) ∧
            ∃ R : Layout84Reading L U, R.LiftsCandidates v v' ∧
              ∃ (γ : Type u) (Y : γ → _), #γ ≤ bound84 P σ ∧
                ¬ P.scheme.DiagramEq (X := S.Tt) (Y := S.Tt')
                  (Sum.elim v (fun j => R.g.mapOcc (Y j)))
                  (Sum.elim v' (fun j => R.g'.mapOcc (Y j)))) ∧
          ((#ι ≤ τ ∨ #κ ≤ τ) → ∃ (ι' κ' : Type u) (U' : ι' → _) (Z' : κ' → _),
            #ι' + #κ' ≤ τ + bound84 P (max σ τ) ∧ ¬ S.JointAgrees v v' U' Z') := by
  obtain ⟨T, hT, hclosed, layout⟩ := infra_84_layout_exists P Pr
  refine ⟨T, hT, hclosed, fun ν hν σ τ hσ hτ => ⟨add_lt_of_lt (P.aleph0_le (Tail.mem hT hν))
    hτ (bound84_lt P (Tail.mem hT hν) (max_lt hσ hτ)), ?_⟩⟩
  intro μ hμ hνμ S α v v' hα ι κ U Z hZ hdis
  constructor
  · have hc : #κ < ν := (self_le_add_left _ _).trans_lt hZ
    obtain ⟨L, hz⟩ := layout ν hν μ hμ hνμ S Z hc
    obtain ⟨R, lift, detect⟩ := infra_84_joint_tests_single P Pr (hclosed hν) (hclosed hμ) hσ hνμ
      S L v v' hα U ((self_le_add_right _ _).trans_lt hZ)
    refine ⟨L, hz, R, lift, ?_⟩
    choose ZS hZS using hz
    exact detect ZS hc (funext hZS ▸ hdis)
  · intro hleg
    by_contra hn
    exact hdis (infra_84_one_small_leg hνμ hσ hτ S v v' hα (fun {i j} u z hsz => by
      by_contra hbad
      exact hn ⟨i, j, u, z, hsz, hbad⟩) U Z hZ hleg)

/-- The unrestricted designated-witness requirement (a statement, not a theorem).
On a common tail every disagreement has
a bounded test in the actual `U` and `C` with *one* leg uniformly small. There is no uniform
bound on the other leg here; `infra_84_one_small_leg` takes care of it. -/
def infra_84_thin_witness_unrestricted (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) : Prop :=
  ∃ T, ∃ hT : Tail P.eligible T, ∃ t : Cardinal.{u} → Cardinal.{u} → Cardinal.{u},
    ∀ ν, ν ∈ T → ∀ σ, σ < ν → t ν σ < ν ∧
      ∀ μ (hμ : μ ∈ T), ν < μ → ∀ (S : Layout84Setup P Pr ν μ (Tail.mem hT hμ))
        {α : Type u} (v : α → _) (v' : α → _), #α ≤ σ →
        ∀ {ι κ : Type u} (U : ι → _) (Z : κ → _), #ι + #κ < ν → ¬ S.JointAgrees v v' U Z →
        ∃ (ι' κ' : Type u) (U' : ι' → _) (Z' : κ' → _), #ι' + #κ' < ν ∧
          (#ι' ≤ t ν σ ∨ #κ' ≤ t ν σ) ∧ ¬ S.JointAgrees v v' U' Z'

/-- **Conditional single-model assembly of Lemma 8.4.** Only one leg of a designated witness
must be uniformly small. The full English conclusion and its quantifier order are unchanged.
`infra_84_joint_tests_single` gives a small host witness, not `hthin`. -/
theorem infra_84_single_of_thin_witness (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme)
    (hthin : infra_84_thin_witness_unrestricted P Pr) :
    Lemma84Conclusion P.scheme Pr := by
  obtain ⟨T, hT, t, ht⟩ := hthin
  refine ⟨T, hT, fun ν σ => t ν σ + bound84 P (max σ (t ν σ)), fun ν hν σ hσ => ?_⟩
  obtain ⟨hτ, detect⟩ := ht ν hν σ hσ
  refine ⟨add_lt_of_lt (P.aleph0_le (Tail.mem hT hν)) hτ
    (bound84_lt P (Tail.mem hT hν) (max_lt hσ hτ)), ?_⟩
  intro μ hμ hνμ M M' hM hM' iso iso_X iso_Y C Tt Tt' aC aC' cT cT' uT uT' haC haC' hcT hcT'
    huT huT' iso_fix comm comm' hb hb' htypes α v v' hα hsmall ι κ U Z hZ
  let S : Layout84Setup P Pr ν μ (Tail.mem hT hμ) :=
    ⟨M, M', hM, hM', iso, iso_X, iso_Y, C, Tt, Tt', aC, aC', cT, cT', uT, uT', haC, haC', hcT,
      hcT', huT, huT', iso_fix, comm, comm', hb, hb', htypes⟩
  by_contra hn
  obtain ⟨_, _, U', Z', hsize, hleg, hbad⟩ := detect μ hμ hνμ S v v' hα U Z hZ hn
  exact hbad (infra_84_one_small_leg hνμ hσ hτ S v v' hα (fun x y h => hsmall x y h)
    U' Z' hsize hleg)

/-- The remaining obligation is exact: the paper conclusion already supplies such a witness
on its own tail, by bounding both legs. No special layout or common choice of arrows is needed. -/
theorem lemma84Conclusion_iff_thin_witness (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) :
    Lemma84Conclusion P.scheme Pr ↔ infra_84_thin_witness_unrestricted P Pr := by
  refine ⟨?_, infra_84_single_of_thin_witness P Pr⟩
  rintro ⟨T, hT, k, hk⟩
  refine ⟨T, hT, k, fun ν hν σ hσ => ?_⟩
  obtain ⟨hlt, test⟩ := hk ν hν σ hσ
  refine ⟨hlt, ?_⟩
  intro μ hμ hνμ S α v v' hα ι κ U Z hZ hdis
  by_contra hn
  apply hdis
  apply test μ hμ hνμ S.M S.M' S.hM S.hM' S.iso S.iso_X S.iso_Y S.C S.Tt S.Tt' S.aC S.aC'
    S.cT S.cT' S.uT S.uT' S.haC S.haC' S.hcT S.hcT' S.huT S.huT' S.iso_fix S.comm S.comm'
    S.hb S.hb' S.htypes v v' hα _ U Z hZ
  intro i j u z hsz
  by_contra hbad
  exact hn ⟨i, j, u, z, hsz.trans_lt hlt, Or.inl ((self_le_add_right _ _).trans hsz), hbad⟩

/-- Agreement on the whole base and `G` forces agreement on the queried `U` entries.
This is pointwise determination in the specified target, not isolation of a type. -/
def Layout84Setup.DeterminesOverBase {P : SingleModelData K}
    {Pr : StationaryPrescription K oneVertexShape P.scheme} {ν μ : Cardinal.{u}}
    {hμ : μ ∈ P.eligible} (S : Layout84Setup P Pr ν μ hμ) {δ ι : Type u}
    (G : δ → Occurrence K oneVertexShape (P.scheme.asSystem S.M.hμ S.M.Y))
    (U : ι → Occurrence K oneVertexShape (P.scheme.asSystem S.M.hμ S.M.Y)) : Prop :=
  ∀ l r : SystemArrow K oneVertexShape (P.scheme.asSystem S.M.hμ S.M.Y)
      (P.scheme.asSystem hμ S.Tt'), S.M.incl.comp l = S.M.incl.comp r →
    (∀ j, l.mapOcc (G j) = r.mapOcc (G j)) → ∀ i, l.mapOcc (U i) = r.mapOcc (U i)

/-- Freeze `G` alongside the candidate and test over `C` at level `μ`. The entire base
`A` fits in a `μ`-bounded test, together with the queried `C`-list. Thus it suffices that
two embeddings of `U` agreeing on `A` and `G` agree on the questioned `U`-entries.
No uniqueness of the embeddings on the rest of `U` is required. -/
theorem infra_84_witness_of_relative_rigidity {P : SingleModelData K}
    {Pr : StationaryPrescription K oneVertexShape P.scheme} {ν μ σ : Cardinal.{u}}
    {hμ : μ ∈ P.eligible} (hνμ : ν < μ) (hσ : σ < ν)
    (S : Layout84Setup P Pr ν μ hμ) {α : Type u}
    (v : α → _) (v' : α → _) (hα : #α ≤ σ) {ι κ δ : Type u}
    (U : ι → _) (Z : κ → _) (G : δ → _) (hG : #δ < ν) (hsz : #ι + #κ < ν)
    (hdet : S.DeterminesOverBase G U)
    (hdis : ¬ S.JointAgrees v v' U Z) :
    ∃ (κ' : Type u) (Z' : κ' → _), #κ' ≤ bound84 P (max σ #δ) ∧ ¬ S.JointAgrees v v' G Z' := by
  by_contra hn
  apply hdis
  let θ := max (max σ #δ) ℵ₀
  have hi : ℵ₀ ≤ θ := le_max_right _ _
  have hθ : θ < μ := (max_lt (max_lt hσ hG) (P.aleph0_lt (S.hM ▸ S.M.hμ))).trans hνμ
  have hαδ : #(α ⊕ δ) ≤ θ := by
    simpa only [mk_sum, lift_id] using add_le_of_le hi
      (hα.trans ((le_max_left _ _).trans (le_max_left _ _)))
      ((le_max_right _ _).trans (le_max_left _ _))
  let A := S.M.X.model.carrier
  let base : A ⊕ κ → _ := Sum.elim (fun a => S.aC.mapOcc (S.M.X.occ a)) Z
  have hA : #A < μ := S.M.X.card.trans_lt (S.hM.trans_lt hνμ)
  have hZ : #κ < μ := ((self_le_add_left _ _).trans_lt hsz).trans hνμ
  have htest : #((α ⊕ δ) ⊕ (A ⊕ κ)) < μ := by
    simpa only [mk_sum, lift_id] using add_lt_of_lt (P.aleph0_le hμ) (hαδ.trans_lt hθ)
      (add_lt_of_lt (P.aleph0_le hμ) hA hZ)
  have d := infra_84_U_tests_single' P hμ hμ le_rfl S.C S.Tt S.Tt' S.cT S.cT' hi hθ hαδ
    (Sum.elim v (fun j => S.uT.mapOcc (G j)))
    (Sum.elim v' (fun j => S.uT'.mapOcc (S.iso.onY.mapOcc (G j)))) (fun {β} Y hy => by
      have hag : S.JointAgrees v v' G Y := by
        by_contra hbad
        exact hn ⟨β, Y, hy, hbad⟩
      have t := infra_73_scheme_comp hag (Equiv.sumAssoc α δ β)
      exact infra_73_diagramEq_of_eq t (fun k => by rcases k with (a | j) | i <;> rfl)
        (fun k => by rcases k with (a | j) | i <;> rfl)) base htest
  obtain ⟨f, hf, hmatch⟩ := (P.scheme.diagram_iso S.Tt S.Tt' _ _ htest).mp d
  have leftBase : S.M.incl.comp (S.iso.onY.comp S.uT') = S.aC.comp S.cT' := by
    rw [← SystemArrow.comp_assoc, S.iso.comm, SystemArrow.comp_assoc, S.comm',
      ← SystemArrow.comp_assoc, S.iso_fix]
  have rightBase : S.M.incl.comp (S.uT.comp f) = (S.aC.comp S.cT).comp f := by
    rw [← SystemArrow.comp_assoc, S.comm]
  have fix := hdet (S.iso.onY.comp S.uT') (S.uT.comp f) (by
    rw [leftBase, rightBase]
    apply SystemArrow.ext
    rintro ⟨⟩
    ext a
    exact congrArg S.Tt'.val (hmatch (.inr (.inl a)))) (fun j => hmatch (.inl (.inr j)))
  have horig : #(α ⊕ (ι ⊕ κ)) < μ := by
    simpa only [mk_sum, lift_id] using add_lt_of_lt (P.aleph0_le hμ)
      ((hα.trans_lt hσ).trans hνμ) (hsz.trans hνμ)
  apply (P.scheme.diagram_iso S.Tt S.Tt' _ _ horig).mpr
  refine ⟨f, hf, ?_⟩
  rintro (a | i | j)
  · exact hmatch (.inl (.inl a))
  · exact fix i
  · exact hmatch (.inr (.inr j))

/-- Necessary shape of an obstruction: if a tested `U`-leg `G` cannot separate the
candidates, two strong readings of `U` into `T'` agree on *all* of `A` and on `G` but
disagree on an actual queried entry. This implication does not construct such a setup. -/
theorem infra_84_nonrigid_of_no_witness {P : SingleModelData K}
    {Pr : StationaryPrescription K oneVertexShape P.scheme} {ν μ σ : Cardinal.{u}}
    {hμ : μ ∈ P.eligible} (hνμ : ν < μ) (hσ : σ < ν)
    (S : Layout84Setup P Pr ν μ hμ) {α : Type u}
    (v : α → _) (v' : α → _) (hα : #α ≤ σ) {ι κ δ : Type u}
    (U : ι → _) (Z : κ → _) (G : δ → _) (hG : #δ < ν) (hsz : #ι + #κ < ν)
    (hdis : ¬ S.JointAgrees v v' U Z)
    (hag : ∀ {κ' : Type u} (Z' : κ' → _), #κ' ≤ bound84 P (max σ #δ) → S.JointAgrees v v' G Z') :
    ∃ l r : SystemArrow K oneVertexShape (P.scheme.asSystem S.M.hμ S.M.Y)
        (P.scheme.asSystem hμ S.Tt'), S.M.incl.comp l = S.M.incl.comp r ∧
      (∀ j, l.mapOcc (G j) = r.mapOcc (G j)) ∧ ∃ i, l.mapOcc (U i) ≠ r.mapOcc (U i) := by
  by_contra hn
  obtain ⟨_, Z', hsize, hbad⟩ := infra_84_witness_of_relative_rigidity hνμ hσ S v v' hα U Z G hG
    hsz (fun l r ha hg i => by
      by_contra hdiff
      exact hn ⟨l, r, ha, hg, i, hdiff⟩) hdis
  exact hbad (hag Z' hsize)

/-- Strong embeddings agreeing on generators agree on their original-language closure. -/
theorem Layout84Setup.determinesOverBase_of_generators {P : SingleModelData K}
    {Pr : StationaryPrescription K oneVertexShape P.scheme} {ν μ : Cardinal.{u}}
    {hμ : μ ∈ P.eligible} (S : Layout84Setup P Pr ν μ hμ) {ι δ : Type u}
    (U : ι → _) (G : δ → _)
    (hgen : ∀ i, S.M.Y.val (U i) ∈ Language.Substructure.closure K.τ
      (Set.range (S.M.incl.onVertex PUnit.unit) ∪ Set.range (fun j => S.M.Y.val (G j)))) :
    S.DeterminesOverBase G U := by
  intro l r hbase hfix i
  have eqOn : Set.EqOn (l.onVertex PUnit.unit).toHom (r.onVertex PUnit.unit).toHom
      (Set.range (S.M.incl.onVertex PUnit.unit) ∪ Set.range (fun j => S.M.Y.val (G j))) := by
    rintro _ (⟨a, rfl⟩ | ⟨j, rfl⟩)
    · exact congrArg (fun e => e.onVertex PUnit.unit a) hbase
    · exact congrArg S.Tt'.val (hfix j)
  exact congrArg S.Tt'.occ (Language.Hom.eqOn_closure eqOn (hgen i))

/-- A separating designated test can keep just `G` on the `U` side if the queried `U`-list
is generated by `A ∪ G` in the *original language*. Neither its length nor the number of
base parameters used contributes to the bound. EM support labels alone are not language
function symbols and do not give this generation hypothesis. -/
theorem infra_84_witness_over_generators {P : SingleModelData K}
    {Pr : StationaryPrescription K oneVertexShape P.scheme} {ν μ σ : Cardinal.{u}}
    {hμ : μ ∈ P.eligible} (hνμ : ν < μ) (hσ : σ < ν)
    (S : Layout84Setup P Pr ν μ hμ) {α : Type u}
    (v : α → _) (v' : α → _) (hα : #α ≤ σ) {ι κ δ : Type u}
    (U : ι → _) (Z : κ → _) (G : δ → _) (hG : #δ < ν) (hsz : #ι + #κ < ν)
    (hgen : ∀ i, S.M.Y.val (U i) ∈ Language.Substructure.closure K.τ
      (Set.range (S.M.incl.onVertex PUnit.unit) ∪ Set.range (fun j => S.M.Y.val (G j))))
    (hdis : ¬ S.JointAgrees v v' U Z) :
    ∃ (κ' : Type u) (Z' : κ' → _), #κ' ≤ bound84 P (max σ #δ) ∧ ¬ S.JointAgrees v v' G Z' :=
  infra_84_witness_of_relative_rigidity hνμ hσ S v v' hα U Z G hG hsz
    (S.determinesOverBase_of_generators U G hgen) hdis

/-- **Thin witnesses on a tail with uniformly bounded relative rigidity.** Each bounded
`U`-list may have its own determining list `G`; its size bound must precede the setup
and query. This gives the original witness conclusion on this scope, not for arbitrary
prescriptions. Relative language generators suffice; base-realized marks need no generators. -/
theorem infra_84_thin_witness (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme)
    (T : Set Cardinal.{u}) (hT : Tail P.eligible T) (t : Cardinal.{u} → Cardinal.{u})
    (ht : ∀ ν ∈ T, t ν < ν)
    (rigid : ∀ ν ∈ T, ∀ μ (hμ : μ ∈ T), ν < μ →
      ∀ (S : Layout84Setup P Pr ν μ (Tail.mem hT hμ)) {ι : Type u} (U : ι → _), #ι < ν →
        ∃ (δ : Type u) (G : δ → _), #δ ≤ t ν ∧ S.DeterminesOverBase G U) :
    infra_84_thin_witness_unrestricted P Pr := by
  refine ⟨T, hT, fun ν _ => t ν, fun ν hν σ hσ => ⟨ht ν hν, ?_⟩⟩
  intro μ hμ hνμ S α v v' hα ι κ U Z hsz hdis
  obtain ⟨δ, G, hG, hdet⟩ := rigid ν hν μ hμ hνμ S U ((self_le_add_right _ _).trans_lt hsz)
  have hδ := hG.trans_lt (ht ν hν)
  obtain ⟨κ', Z', hZ', hbad⟩ := infra_84_witness_of_relative_rigidity hνμ hσ S v v' hα U Z G hδ
    hsz hdet hdis
  exact ⟨δ, κ', G, Z', add_lt_of_lt (P.aleph0_le (Tail.mem hT hν)) hδ
    (hZ'.trans_lt (bound84_lt P (Tail.mem hT hν) (max_lt hσ hδ))), Or.inl hG, hbad⟩

/-- Relative generators give the uniform rigidity needed by `infra_84_thin_witness`. -/
theorem infra_84_thin_witness_of_relative_generators (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme)
    (T : Set Cardinal.{u}) (hT : Tail P.eligible T) (t : Cardinal.{u} → Cardinal.{u})
    (ht : ∀ ν ∈ T, t ν < ν)
    (gen : ∀ (M : MarkedPair K oneVertexShape P.scheme Pr), M.μ ∈ T →
      ∀ {ι : Type u} (U : ι → Occurrence K oneVertexShape (P.scheme.asSystem M.hμ M.Y)),
        #ι < M.μ → ∃ (δ : Type u) (G : δ → Occurrence K oneVertexShape (P.scheme.asSystem M.hμ M.Y)),
          #δ ≤ t M.μ ∧ ∀ i, M.Y.val (U i) ∈ Language.Substructure.closure K.τ
            (Set.range (M.incl.onVertex PUnit.unit) ∪ Set.range (fun j => M.Y.val (G j)))) :
    infra_84_thin_witness_unrestricted P Pr := by
  apply infra_84_thin_witness P Pr T hT t ht
  intro ν hν μ hμ hνμ S ι U hι
  obtain ⟨δ, G, hG, hgen⟩ := gen S.M (S.hM.symm ▸ hν) U (hι.trans_eq S.hM.symm)
  rw [S.hM] at hG
  exact ⟨δ, G, hG, S.determinesOverBase_of_generators U G hgen⟩

/-- If the mark already belongs to `A`, primeness embeds `U` into `A` over `A`, so the
inclusion is onto. On a tail of such pairs no parameters at all are needed on the `U` leg. -/
theorem infra_84_thin_witness_of_base_marks (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme)
    (T : Set Cardinal.{u}) (hT : Tail P.eligible T)
    (hbase : ∀ (M : MarkedPair K oneVertexShape P.scheme Pr), M.μ ∈ T →
      ∀ i, M.b i ∈ Set.range M.incl.mapOcc) : infra_84_thin_witness_unrestricted P Pr := by
  apply infra_84_thin_witness_of_relative_generators P Pr T hT (fun _ => 0)
    (fun _ h => aleph0_pos.trans (P.aleph0_lt (Tail.mem hT h)))
  intro M hM ι U _
  choose b hb using hbase M hM
  let e := SystemArrow.refl (P.scheme.asSystem M.hμ M.X)
  have hr : SameGaloisType (asTuple M.incl M.incl_arrow M.b) (asTuple e (by trivial) b)
      (Equiv.refl _) (Equiv.refl _) :=
    ⟨M.μ, M.hμ, M.Y, SystemArrow.refl _, M.incl, trivial, trivial, fun _ => rfl,
      fun i => (hb i).symm⟩
  obtain ⟨r, _, hret, _⟩ := infra_79_primeness_same_level M.hμ M.X (asTuple M.incl M.incl_arrow M.b)
    (Finite.of_equiv _ (M.realEq.trans (Pr.arity M.hμ M.X)).symm) M.Y M.incl M.incl_arrow M.b
    M.dominated (SameGaloisType.refl _) M.X e trivial b hr
  refine ⟨PEmpty.{u + 1}, PEmpty.elim, by simp, fun i => Language.Substructure.subset_closure
    (Or.inl ⟨r.onVertex PUnit.unit (M.Y.val (U i)), (r.onVertex PUnit.unit).injective ?_⟩)⟩
  exact congrArg (fun a => a.onVertex PUnit.unit (r.onVertex PUnit.unit (M.Y.val (U i)))) hret

/-- In particular, the *unchanged* thin-witness conclusion holds for every empty
prescription, on all eligible levels. -/
theorem infra_84_thin_witness_of_empty_marks (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) (h : Pr.n = 0) :
    infra_84_thin_witness_unrestricted P Pr := by
  apply infra_84_thin_witness_of_base_marks P Pr P.eligible ⟨Set.Subset.rfl, P.exists_ge⟩
  intro M _ i
  exact Fin.elim0 (Fin.cast h ((Pr.arity M.hμ M.X) (M.realEq i)))

end AEC
