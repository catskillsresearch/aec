module

public import AEC.Section14.ResultsSupport
public import AEC.Section10.PointMatroid
public import AEC.Section11.Repiece
public import AEC.Section14.BasisPartition
public import AEC.Section2.DirectedLimit
public import AEC.Section4.ClosedLevels
public import AEC.Section1.LoewenheimSkolem

@[expose] public section
/-! ### From infra_14_2_minus -/
section
/-!
Choose the pieces on the minus side.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_14_2_plus -/
section
/-!
- result: Lemma 14.2 (Choosing subcubes with prescribed supports)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:85-91
- step: For each proper active s, the isomorphism $ h_{s} $ takes its lower span onto the corresponding lower span on the plus side, since it agrees with the prescribed maps on every lower vertex.
- excerpt: Proof. Choose the pieces on the minus side. For each proper active s, the isomorphism $ h_{s} $ takes its lower span onto the corresponding lower span on the plus side, since it agrees with the prescribed maps on every lower vertex. Thus $ h_{s} [H_{s^{−}}] $ is a relative basis at s. By Lemma 11.4, these relative bases assemble in the plus system. Complete them by a relative basis at its top. Their cardinalities have the required values because relative rank is invariant under isomorphism. This gives the claimed partitions.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Closure computed in the point set is monotone in the generating set. -/
theorem plus142_pointClosure_mono {α : Type u} {ind : Set α → Prop} {S T : Set α}
    (h : S ⊆ T) : PointClosureOf ind S ⊆ PointClosureOf ind T := by
  rintro x ⟨h1, F, hF, hfin, hc⟩
  exact ⟨h1, F, hF.trans h, hfin, hc⟩

/-- A bijection preserving and reflecting independence carries closures into closures. -/
theorem plus142_pointClosure_image {α β : Type u} {indA : Set α → Prop} {indB : Set β → Prop}
    (e : α ≃ β) (hind : ∀ S, indA S ↔ indB (e '' S)) (S : Set α) :
    e '' PointClosureOf indA S ⊆ PointClosureOf indB (e '' S) := by
  have hext : ∀ (y : α) (M : Set α),
      IndependentlyExtends indA y M ↔ IndependentlyExtends indB (e y) (e '' M) := by
    intro y M
    unfold IndependentlyExtends
    rw [hind (insert y M), Set.image_insert_eq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      rintro ⟨z, hz, hze⟩
      exact h1 (e.injective hze ▸ hz)
    · rintro ⟨h1, h2⟩
      exact ⟨fun hy => h1 ⟨y, hy, rfl⟩, h2⟩
  rintro _ ⟨x, ⟨h1, F, hF, hfin, M, ⟨hMF, hMind, hMmax⟩, hnx⟩, rfl⟩
  refine ⟨?_, e '' F, Set.image_mono hF, hfin.image _, e '' M, ⟨Set.image_mono hMF, ?_, ?_⟩, ?_⟩
  · rw [← Set.image_singleton]; exact (hind _).1 h1
  · exact (hind M).1 hMind
  · rintro _ ⟨y, hy, rfl⟩
    rw [← hext]; exact hMmax y hy
  · rw [← hext]; exact hnx

/-- A strong isomorphism carrying one copy of `M₀` to another carries the point set. -/
theorem plus142_inPointSet_iso {K : AbstractElementaryClass.{u}} (D : MinimalTypeData K)
    {M N : Model K.τ} (e : M.carrier ≃[K.τ] N.carrier)
    {incl : Language.Embedding K.τ D.M0.carrier M.carrier}
    {incl' : Language.Embedding K.τ D.M0.carrier N.carrier}
    (hcomm : ∀ a, e (incl a) = incl' a) {x : M.carrier} (hx : InPointSet D M incl x) :
    InPointSet D N incl' (e x) := by
  obtain ⟨N0, f, g, b, hN0, hf, hg, hcard, hgf, hgb, hreal⟩ := hx
  refine ⟨N0, f, e.toEmbedding.comp g, b, hN0, hf, K.transport_strong g e hg, hcard, ?_, ?_, hreal⟩
  · ext a
    simp only [Language.Embedding.comp_apply, Language.Equiv.coe_toEmbedding]
    rw [← hcomm a, ← hgf]
    rfl
  · simp only [Language.Embedding.comp_apply, Language.Equiv.coe_toEmbedding, hgb]

/-- Finite independence (Definition 10.3) is carried by a strong isomorphism over `M₀`. -/
theorem plus142_finiteIndependent_iso {K : AbstractElementaryClass.{u}} (D : MinimalTypeData K)
    {M N : Model K.τ} (e : M.carrier ≃[K.τ] N.carrier)
    {incl : Language.Embedding K.τ D.M0.carrier M.carrier}
    {incl' : Language.Embedding K.τ D.M0.carrier N.carrier}
    (hcomm : ∀ a, e (incl a) = incl' a) {xs : List M.carrier}
    (hxs : FiniteIndependent D M incl xs) : FiniteIndependent D N incl' (xs.map e) := by
  refine ⟨hxs.nodup.map e.injective, ?_, ?_⟩
  · intro a ha
    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.1 ha
    exact plus142_inPointSet_iso D e hcomm (hxs.inP a0 ha0)
  · intro N0 f g ys hN0 hf hg hcard hgf hys
    refine hxs.product N0 f (e.symm.toEmbedding.comp g) ys hN0 hf
      (K.transport_strong g e.symm hg) hcard ?_ ?_
    · ext a
      simp only [Language.Embedding.comp_apply, Language.Equiv.coe_toEmbedding]
      have : g (f a) = incl' a := by rw [← hgf]; rfl
      rw [this, ← hcomm a]
      exact e.symm_apply_apply _
    · have : ys.map (e.symm.toEmbedding.comp g) = (ys.map g).map e.symm := by
        rw [List.map_map]; rfl
      rw [this, hys, List.map_map]
      conv_rhs => rw [← List.map_id xs]
      apply List.map_congr_left
      intro a _
      exact e.symm_apply_apply a

/-- `pointIndep` is preserved and reflected by a strong isomorphism over `M₀`. -/
theorem plus142_pointIndep_iso {K : AbstractElementaryClass.{u}} (D : MinimalTypeData K)
    {M N : Model K.τ} (e : M.carrier ≃[K.τ] N.carrier)
    {incl : Language.Embedding K.τ D.M0.carrier M.carrier}
    {incl' : Language.Embedding K.τ D.M0.carrier N.carrier}
    (hcomm : ∀ a, e (incl a) = incl' a) (S : Set M.carrier) :
    pointIndep D M incl S ↔ pointIndep D N incl' (e '' S) := by
  have hcomm' : ∀ a, e.symm (incl' a) = incl a := fun a => by
    rw [← hcomm a]; exact e.symm_apply_apply _
  constructor
  · rintro ⟨ys, hys, hmem⟩
    refine ⟨ys.map e, plus142_finiteIndependent_iso D e hcomm hys, fun z => ?_⟩
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact List.mem_map.2 ⟨a, (hmem a).1 ha, rfl⟩
    · intro hz
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz
      exact ⟨a, (hmem a).2 ha, rfl⟩
  · rintro ⟨ys, hys, hmem⟩
    refine ⟨ys.map e.symm, plus142_finiteIndependent_iso D e.symm hcomm' hys, fun z => ?_⟩
    constructor
    · intro hz
      exact List.mem_map.2 ⟨e z, (hmem (e z)).1 ⟨z, hz, rfl⟩, e.symm_apply_apply z⟩
    · intro hz
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
      obtain ⟨w, hw, hwe⟩ := (hmem y).2 hy
      rw [← hwe, e.symm_apply_apply]
      exact hw

/-- Closure in a pointed system vertex lies in its point set. -/
theorem plus142_closure_sub_inP {K : AbstractElementaryClass.{u}} {D : MinimalTypeData K} {n : ℕ}
    {L : Set (Finset (Fin n))} {X : GeometricSystem K n L} (PX : X.IsPointed D)
    (t : Finset (Fin n)) (S : Set (X.vertex t).carrier) :
    PointClosureOf (X.indep t) S ⊆ X.inP t := by
  rintro x ⟨h1, -⟩
  rw [PX.inP_eq]
  obtain ⟨ys, hys, hmem⟩ := (PX.indep_eq t {x}).1 h1
  exact hys.inP x ((hmem x).1 rfl)

/-- A pointed vertex contains a copy of `M₀`, so it has at least `λ₀` elements. -/
theorem plus142_card_le {K : AbstractElementaryClass.{u}} {D : MinimalTypeData K} {n : ℕ}
    {L : Set (Finset (Fin n))} {X : GeometricSystem K n L} (PX : X.IsPointed D)
    (t : Finset (Fin n)) : D.lam0 ≤ Model.card (X.vertex t) := by
  rw [← D.card_eq]
  exact Cardinal.mk_le_of_injective (PX.copy t).injective

/-- The inclusions of a pointed system preserve and reflect finite independence (aec.tex 4012). -/
theorem plus142_indep_le (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) {n : ℕ} {L : Set (Finset (Fin n))}
    {X : GeometricSystem K n L} (PX : X.IsPointed D) (hls0 : lsNumber K ≤ D.lam0)
    {s t : Finset (Fin n)} (hst : s ⊆ t) (S : Set (X.vertex s).carrier) :
    pointIndep D (X.vertex s) (PX.copy s) S ↔
      pointIndep D (X.vertex t) (PX.copy t) (X.le hst '' S) :=
  infra_pm_indep_map K D hD (X.vertex s) (PX.copy s) (X.inK s) (PX.copy_strong s)
    (plus142_card_le PX s) hls0 (X.vertex t) (PX.copy t) (X.le hst) (X.inK t)
    (PX.copy_strong t) (X.le_strong hst) (PX.copy_comm hst) S

/-- The inclusions of a pointed system preserve and reflect points (aec.tex 4012). -/
theorem plus142_point_le (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) {n : ℕ} {L : Set (Finset (Fin n))}
    {X : GeometricSystem K n L} (PX : X.IsPointed D) (hls0 : lsNumber K ≤ D.lam0)
    {s t : Finset (Fin n)} (hst : s ⊆ t) (x : (X.vertex s).carrier) :
    InPointSet D (X.vertex s) (PX.copy s) x ↔
      InPointSet D (X.vertex t) (PX.copy t) (X.le hst x) := by
  rw [← pointIndep_singleton_iff D hD _ _ (X.inK s), ← pointIndep_singleton_iff D hD _ _ (X.inK t),
    plus142_indep_le K D hD PX hls0 hst, Set.image_singleton]

/-- In a pointed system the vertex closure is the point closure of Definition 10.3. -/
theorem plus142_pointClosureOf_eq {K : AbstractElementaryClass.{u}} {D : MinimalTypeData K}
    (hD : D.ProductAxioms) {n : ℕ} {L : Set (Finset (Fin n))} {X : GeometricSystem K n L}
    (PX : X.IsPointed D) (t : Finset (Fin n)) (S : Set (X.vertex t).carrier) :
    PointClosureOf (X.indep t) S = pointClosure D (X.vertex t) (PX.copy t) S := by
  have : X.indep t = pointIndep D (X.vertex t) (PX.copy t) :=
    funext fun S => propext (PX.indep_eq t S)
  rw [this, pointClosureOf_pointIndep D hD _ _ (X.inK t)]

/-- A set of points all of whose finite subsets are independent is independent in the point
matroid. -/
theorem plus142_matroid_indep (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : lsNumber K ≤ D.lam0) {S : Set M.carrier}
    (h : ∀ F ⊆ S, F.Finite → pointIndep D M incl F) :
    (pointMatroid K D hD M incl hM hstrong hcard hls0).Indep S :=
  ⟨fun x hx => (pointIndep_singleton_iff D hD M incl hM x).1
    (h {x} (Set.singleton_subset_iff.2 hx) (Set.finite_singleton x)), h⟩

/-- Reading a closure computed in a vertex in the top: the image of the closure lies in the
matroid closure of the image (aec.tex 4031). -/
theorem plus142_mclosure (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) {n : ℕ} {L : Set (Finset (Fin n))}
    {Y : GeometricSystem K n L} (PY : Y.IsPointed D) (hls0 : lsNumber K ≤ D.lam0)
    (t : Finset (Fin n)) {S S' : Set (Y.vertex t).carrier}
    (hS : S ⊆ {x | InPointSet D (Y.vertex t) (PY.copy t) x})
    (hS' : S' ⊆ PointClosureOf (Y.indep t) S) :
    Y.le (Finset.subset_univ t) '' S' ⊆
      (pointMatroid K D hD (Y.vertex Finset.univ) (PY.copy Finset.univ) (Y.inK _)
        (PY.copy_strong _) (plus142_card_le PY _) hls0).closure
        (Y.le (Finset.subset_univ t) '' S) := by
  have himg : Y.le (Finset.subset_univ t) '' S ⊆
      {x | InPointSet D (Y.vertex Finset.univ) (PY.copy Finset.univ) x} := by
    rintro _ ⟨y, hy, rfl⟩
    exact (plus142_point_le K D hD PY hls0 (Finset.subset_univ t) y).1 (hS hy)
  rw [infra_pm_closure K D hD _ _ _ _ _ hls0 himg]
  rintro _ ⟨x, hx, rfl⟩
  have hx' := hS' hx
  rw [plus142_pointClosureOf_eq hD PY] at hx'
  exact infra_pm_closure_map K D hD (Y.vertex t) (PY.copy t) (Y.inK t) (PY.copy_strong t)
    (plus142_card_le PY t) hls0 (Y.vertex Finset.univ) (PY.copy Finset.univ)
    (Y.le (Finset.subset_univ t)) (Y.inK _) (PY.copy_strong _) (Y.le_strong _)
    (PY.copy_comm _) hS hx'

/-- Inclusions into the top factor through any intermediate vertex. -/
theorem plus142_le_univ {K : AbstractElementaryClass.{u}} {n : ℕ} {L : Set (Finset (Fin n))}
    (X : GeometricSystem K n L) {r t : Finset (Fin n)} (hrt : r ⊆ t)
    (z : (X.vertex r).carrier) :
    X.le (Finset.subset_univ r) z = X.le (Finset.subset_univ t) (X.le hrt z) :=
  congrArg (fun g => g z) (X.le_trans hrt (Finset.subset_univ t))

/-- **Lemma 14.2, plus-side partition** (aec.tex 5300). "For each proper active s, the
isomorphism h_s takes its lower span onto the corresponding lower span on the plus side, since it
agrees with the prescribed maps on every lower vertex. Thus h_s[H_s⁻] is a relative basis at s.
By Lemma 11.4, these relative bases assemble in the plus system. Complete them by a relative
basis at its top."

On a proper face `HY s = h_s[HX s]`: `h_s` is a strong isomorphism over the copy of `M₀`, so it
carries `P`, finite independence and hence closures (`plus142_pointIndep_iso`,
`plus142_pointClosure_image`), and the minus-side span identity transports. At the top the
statement asks only for a spanning family of size `κ_top` (not an independent one), and the
union of all pieces of `Y` read in the top is such a family: it contains the top piece and has
at most `|L| · κ_top = κ_top` elements.

`hγ : ℵ₀ ≤ γ` is the standing choice of Section 14 (aec.tex, before Definition 14.1): "Fix a
common uniform level γ from Theorem 13.5 ... In particular γ > λ₀", as in `theorem_14_3`. -/
theorem infra_14_2_plus (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) {n : ℕ}
    {L : Set (Finset (Fin n))} (γ κ : Cardinal.{u})
    (A : CardinalAssignment n L γ)
    (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
    (h : PrescribedBoundaryIso K X Y) (hpt : h.IsPointed PX PY)
    (hassign : ∀ s (hs : s ∈ L),
      X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s)
    (htop : Finset.univ ∈ L) (hγ : aleph0 ≤ γ) (hls0 : lsNumber K ≤ D.lam0)
    (hmax : ∀ s, s ∈ L → A.kappa s ≤ κ) (hreach : ∃ s, s ∈ L ∧ A.kappa s = κ)
    (HX : ∀ s, s ∈ L → Set (X.vertex s).carrier)
    (hcardX : ∀ s (hs : s ∈ L), #(HX s hs) = A.kappa s)
    (hspanX : ∀ t, X.inP t = PointClosureOf (X.indep t)
      {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HX s hs ∧ X.le hst z = y})
    (hbasX : PX.IsBasisPartition HX) :
    ∃ HY : ∀ s, s ∈ L → Set (Y.vertex s).carrier,
      (∀ s (hs : s ∈ L), #(HY s hs) = A.kappa s) ∧
      (∀ t, Y.inP t = PointClosureOf (Y.indep t)
        {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HY s hs ∧ Y.le hst z = y}) ∧
      PY.IsBasisPartition HY ∧
      ∀ s (hs : s ∈ L) (ht : s ≠ Finset.univ),
        (h.onFace s ht).toEmbedding '' HX s hs = HY s hs := by
  classical
  have hκY : ∀ s (hs : s ∈ L), #(Y.piece s hs) = A.kappa s := fun s hs => by
    rw [Y.piece_card]; exact (hassign s hs).2
  -- the point matroid of the top vertex of `Y` (Theorem 10.5)
  set M := pointMatroid K D hD (Y.vertex Finset.univ) (PY.copy Finset.univ) (Y.inK _)
    (PY.copy_strong _) (plus142_card_le PY _) hls0 with hMdef
  haveI : M.Finitary := pointMatroid_finitary K D hD _ _ _ _ _ hls0
  have hMind : ∀ {S : Set (Y.vertex Finset.univ).carrier},
      (∀ F ⊆ S, F.Finite → pointIndep D _ (PY.copy Finset.univ) F) → M.Indep S :=
    fun h => plus142_matroid_indep K D hD _ _ _ _ _ hls0 h
  have hid : ∀ y, Y.le (Finset.subset_univ Finset.univ) y = y := fun y => by
    rw [Y.le_refl]; rfl
  -- the proper active faces, the pieces of `Y` and the transported minus pieces, read in the top
  let Fs : Finset (Finset (Fin n)) := Finset.univ.filter (fun s => s ∈ L ∧ s ≠ Finset.univ)
  have hFs : ∀ s, s ∈ Fs ↔ s ∈ L ∧ s ≠ Finset.univ := fun s => by simp [Fs]
  let J : Finset (Fin n) → Set (Y.vertex Finset.univ).carrier := fun r =>
    {y | ∃ hr : r ∈ L, ∃ z, z ∈ Y.piece r hr ∧ Y.le (Finset.subset_univ r) z = y}
  let B : Finset (Fin n) → Set (Y.vertex Finset.univ).carrier := fun r =>
    {y | ∃ hr : r ∈ L, ∃ hru : r ≠ Finset.univ, ∃ z, z ∈ HX r hr ∧
      Y.le (Finset.subset_univ r) (h.onFace r hru z) = y}
  have hcommY : ∀ r t (hrt : r ⊆ t) (hru : r ≠ Finset.univ) (htu : t ≠ Finset.univ) z,
      Y.le (Finset.subset_univ r) (h.onFace r hru z) =
        Y.le (Finset.subset_univ t) (h.onFace t htu (X.le hrt z)) := by
    intro r t hrt hru htu z
    rw [plus142_le_univ Y hrt]
    congr 1
    have := congrArg (fun F => F z) (h.comm r t hru htu hrt)
    simp only [Language.Embedding.comp_apply, Language.Equiv.coe_toEmbedding] at this
    exact this.symm
  -- minus-side lower pieces below a face: independent (basis partition of `X`)
  let U : ∀ t : Finset (Fin n), Set (X.vertex t).carrier := fun t =>
    {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HX s hs ∧ X.le hst z = y}
  have hUind : ∀ t (G : Set (X.vertex t).carrier), G.Finite → G ⊆ U t →
      pointIndep D (X.vertex t) (PX.copy t) G := by
    intro t G hG hGU
    rw [plus142_indep_le K D hD PX hls0 (Finset.subset_univ t)]
    refine hbasX.2 _ (hG.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨r, hr, hrt, z, hz, rfl⟩ := hGU hx
    exact ⟨r, hr, z, hz, plus142_le_univ X hrt z⟩
  have hUpt : ∀ t, U t ⊆ {x | InPointSet D (X.vertex t) (PX.copy t) x} := fun t x hx =>
    (pointIndep_singleton_iff D hD _ _ (X.inK t) x).1
      (hUind t {x} (Set.finite_singleton x) (Set.singleton_subset_iff.2 hx))
  -- plus-side lower pieces below a face
  let W : ∀ t : Finset (Fin n), Set (Y.vertex t).carrier := fun t =>
    {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ Y.piece s hs ∧ Y.le hst z = y}
  have hWpt : ∀ t, W t ⊆ {x | InPointSet D (Y.vertex t) (PY.copy t) x} := by
    rintro t _ ⟨r, hr, hrt, z, hz, rfl⟩
    show InPointSet D _ _ (Y.le hrt z)
    rw [plus142_point_le K D hD PY hls0 (Finset.subset_univ t), ← plus142_le_univ Y hrt]
    exact (pointIndep_singleton_iff D hD _ _ (Y.inK _) _).1
      (PY.piece_indep _ (Set.finite_singleton _) (by rintro _ rfl; exact ⟨r, hr, z, hz, rfl⟩))
  -- `h_t` carries the minus-side span identity at a proper face
  have hspanYt : ∀ t (htu : t ≠ Finset.univ),
      Y.inP t ⊆ PointClosureOf (Y.indep t) (h.onFace t htu '' U t) := by
    intro t htu x hx
    set e := h.onFace t htu with he
    have hcomm : ∀ a, e (PX.copy t a) = PY.copy t a := fun a => hpt t htu a
    have hcomm' : ∀ a, e.symm (PY.copy t a) = PX.copy t a := fun a => by
      rw [← hcomm a]; exact e.symm_apply_apply _
    have hx' : e.symm x ∈ X.inP t := by
      rw [PX.inP_eq]; rw [PY.inP_eq] at hx
      exact plus142_inPointSet_iso D e.symm hcomm' hx
    rw [hspanX t] at hx'
    have hind : ∀ S, X.indep t S ↔ Y.indep t (e.toEquiv '' S) := fun S => by
      rw [PX.indep_eq, PY.indep_eq]
      exact plus142_pointIndep_iso D e hcomm S
    have h1 := plus142_pointClosure_image e.toEquiv hind _ ⟨_, hx', rfl⟩
    have hex : e.toEquiv (e.symm x) = x := e.apply_symm_apply x
    rw [hex] at h1
    exact h1
  -- the lower unions at a proper face, read in the top
  have hrne : ∀ {r t : Finset (Fin n)}, r ⊆ t → t ≠ Finset.univ → r ≠ Finset.univ :=
    fun hrt htu hr => htu (Finset.univ_subset_iff.1 (hr ▸ hrt))
  have hlowJ : ∀ t, t ≠ Finset.univ →
      (⋃ r ∈ Fs.filter (· ⊆ t), J r) = Y.le (Finset.subset_univ t) '' W t := by
    intro t htu
    ext y
    rw [Set.mem_iUnion₂]
    constructor
    · rintro ⟨r, hrF, hrL, z, hz, rfl⟩
      have hrt := (Finset.mem_filter.1 hrF).2
      exact ⟨Y.le hrt z, ⟨r, hrL, hrt, z, hz, rfl⟩, (plus142_le_univ Y hrt z).symm⟩
    · rintro ⟨_, ⟨r, hr, hrt, z, hz, rfl⟩, rfl⟩
      exact ⟨r, Finset.mem_filter.2 ⟨(hFs r).2 ⟨hr, hrne hrt htu⟩, hrt⟩, hr, z, hz,
        plus142_le_univ Y hrt z⟩
  have hlowB : ∀ t (htu : t ≠ Finset.univ),
      (⋃ r ∈ Fs.filter (· ⊆ t), B r) = Y.le (Finset.subset_univ t) '' (h.onFace t htu '' U t) := by
    intro t htu
    ext y
    rw [Set.mem_iUnion₂]
    constructor
    · rintro ⟨r, hrF, hrL, hru, z, hz, rfl⟩
      have hrt := (Finset.mem_filter.1 hrF).2
      exact ⟨h.onFace t htu (X.le hrt z), ⟨X.le hrt z, ⟨r, hrL, hrt, z, hz, rfl⟩, rfl⟩,
        (hcommY r t hrt hru htu z).symm⟩
    · rintro ⟨_, ⟨_, ⟨r, hr, hrt, z, hz, rfl⟩, rfl⟩, rfl⟩
      exact ⟨r, Finset.mem_filter.2 ⟨(hFs r).2 ⟨hr, hrne hrt htu⟩, hrt⟩, hr, hrne hrt htu, z, hz,
        hcommY r t hrt _ htu z⟩
  -- all pieces of `Y` in the top: independent
  set T : Set (Y.vertex Finset.univ).carrier :=
    {y | ∃ s, ∃ hs : s ∈ L, ∃ z, z ∈ Y.piece s hs ∧ Y.le (Finset.subset_univ s) z = y} with hT
  have hTind : M.Indep T := hMind (fun F hF hFin => PY.piece_indep F hFin hF)
  have hJT : ∀ r, J r ⊆ T := fun r => by
    rintro _ ⟨hr, z, hz, rfl⟩; exact ⟨r, hr, z, hz, rfl⟩
  have hJdisjL : ∀ r t, r ≠ t → Disjoint (J r) (J t) := by
    intro r t hne
    rw [Set.disjoint_left]
    rintro _ ⟨hr', z, hz, rfl⟩ ⟨ht', w, hw, hw'⟩
    exact Set.disjoint_left.1 (PY.piece_disjoint r hr' t ht' hne) ⟨z, hz, rfl⟩ ⟨w, hw, hw'⟩
  have hJlowT : (⋃ r ∈ Fs, J r) ⊆ T := Set.iUnion₂_subset fun r _ => hJT r
  -- the hypotheses of the assembly (Lemma 11.4)
  have hJ : M.Indep (⋃ r ∈ Fs, J r) := hTind.subset hJlowT
  have hJdisj : ∀ r ∈ Fs, ∀ t ∈ Fs, r ≠ t → Disjoint (J r) (J t) :=
    fun r _ t _ hne => hJdisjL r t hne
  have hB : ∀ t ∈ Fs, M.Indep (⋃ r ∈ Fs.filter (· ⊆ t), B r) := by
    intro t ht
    obtain ⟨htL, htu⟩ := (hFs t).1 ht
    rw [hlowB t htu]
    apply hMind
    intro F hF hFfin
    obtain ⟨G, hGsub, rfl⟩ := Set.subset_image_iff.1 hF
    obtain ⟨G', hG'sub, rfl⟩ := Set.subset_image_iff.1 hGsub
    have hG'fin : G'.Finite :=
      (hFfin.of_finite_image (Y.le _).injective.injOn).of_finite_image
        (h.onFace t htu).injective.injOn
    rw [← plus142_indep_le K D hD PY hls0 (Finset.subset_univ t),
      ← plus142_pointIndep_iso D (h.onFace t htu) (fun a => hpt t htu a)]
    exact hUind t G' hG'fin hG'sub
  have hcl : ∀ t ∈ Fs, M.closure (⋃ r ∈ Fs.filter (· ⊆ t), B r) =
      M.closure (⋃ r ∈ Fs.filter (· ⊆ t), J r) := by
    intro t ht
    obtain ⟨htL, htu⟩ := (hFs t).1 ht
    rw [hlowB t htu, hlowJ t htu]
    have hEpt : h.onFace t htu '' U t ⊆ {x | InPointSet D (Y.vertex t) (PY.copy t) x} := by
      rintro _ ⟨x, hx, rfl⟩
      exact plus142_inPointSet_iso D (h.onFace t htu) (fun a => hpt t htu a) (hUpt t hx)
    have hsp : PointClosureOf (Y.indep t) (W t) = Y.inP t := (Y.span t).symm
    apply subset_antisymm
    · apply M.closure_subset_closure_of_subset_closure
      apply plus142_mclosure K D hD PY hls0 t (hWpt t)
      intro y hy
      rw [hsp, PY.inP_eq]; exact hEpt hy
    · apply M.closure_subset_closure_of_subset_closure
      apply plus142_mclosure K D hD PY hls0 t hEpt
      intro y hy
      apply hspanYt t htu
      rw [PY.inP_eq]; exact hWpt t hy
  have hBdisj : ∀ t ∈ Fs, ∀ r ∈ Fs, r ⊆ t → r ≠ t → Disjoint (B r) (B t) := by
    intro t ht r hr hrt hne
    rw [Set.disjoint_left]
    rintro _ ⟨hrL, hru, a, ha, rfl⟩ ⟨htL, htu', b, hb, hab⟩
    rw [hcommY r t hrt hru htu'] at hab
    have hab' : b = X.le hrt a := (h.onFace t htu').injective ((Y.le _).injective hab)
    apply Set.disjoint_left.1 (hbasX.1 r hrL t htL hne) ⟨a, ha, rfl⟩
    exact ⟨b, hb, by rw [hab', ← plus142_le_univ X hrt]⟩
  obtain ⟨hAind, hAcl, hAdisj⟩ := infra_pm_cube_assemble M Fs J B hJ hJdisj hB hcl hBdisj
  -- complete by a basis of the top inside the pieces
  set Ab := ⋃ r ∈ Fs, B r with hAb
  have hAE := hAind.subset_ground
  have hTE := hTind.subset_ground
  obtain ⟨I, hIb, hAI⟩ := hAind.subset_isBasis_of_subset (Set.subset_union_left : Ab ⊆ Ab ∪ T)
    (Set.union_subset hAE hTE)
  -- the top piece of `Y` is skew to the lower bases
  have hAJl : Ab ⊆ M.closure (⋃ r ∈ Fs, J r) := by
    rw [← hAcl]; exact M.subset_closure Ab hAE
  have hJW : M.Indep ((⋃ r ∈ Fs, J r) ∪ J Finset.univ) :=
    hTind.subset (Set.union_subset hJlowT (hJT _))
  have hJWd : Disjoint (⋃ r ∈ Fs, J r) (J Finset.univ) := by
    rw [Set.disjoint_left]
    intro y hy hy'
    obtain ⟨r, hrF, hry⟩ := Set.mem_iUnion₂.1 hy
    exact Set.disjoint_left.1 (hJdisjL r Finset.univ ((hFs r).1 hrF).2) hry hy'
  obtain ⟨hAJ0, hAJ0d⟩ := infra_pm_skew M hAind hAJl hJW hJWd
  obtain ⟨I', hI'b, hAJI'⟩ := hAJ0.subset_isBasis_of_subset
    (Set.union_subset Set.subset_union_left ((hJT _).trans Set.subset_union_right))
    (Set.union_subset hAE hTE)
  have hcardeq : #↥(I \ Ab) = #↥(I' \ Ab) :=
    (hIb.contract_isBasis_sdiff_sdiff_of_subset hAI).cardinalMk_eq
      (hI'b.contract_isBasis_sdiff_sdiff_of_subset (Set.subset_union_left.trans hAJI'))
  -- the plus-side partition
  let HY : ∀ s, s ∈ L → Set (Y.vertex s).carrier := fun s hs =>
    if hsu : s = Finset.univ then {y | Y.le (Finset.subset_univ s) y ∈ I \ Ab}
    else h.onFace s hsu '' HX s hs
  have hHYne : ∀ s (hs : s ∈ L) (hsu : s ≠ Finset.univ),
      HY s hs = h.onFace s hsu '' HX s hs := fun s hs hsu => by
    simp [HY, hsu]
  have hHYtop : ∀ hs : Finset.univ ∈ L, HY Finset.univ hs = I \ Ab := fun hs => by
    ext y
    simp only [HY, dite_true, Set.mem_ofPred_eq, hid]
  have hLHY : {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ Finset.univ, ∃ z, z ∈ HY s hs ∧
      Y.le hst z = y} = I := by
    ext y; constructor
    · rintro ⟨s, hs, hst, z, hz, rfl⟩
      by_cases hsu : s = Finset.univ
      · subst hsu
        rw [hHYtop hs] at hz
        rw [hid]; exact hz.1
      · rw [hHYne s hs hsu] at hz
        obtain ⟨a, ha, rfl⟩ := hz
        exact hAI (Set.mem_iUnion₂.2 ⟨s, (hFs s).2 ⟨hs, hsu⟩, hs, hsu, a, ha, rfl⟩)
    · intro hy
      by_cases hyA : y ∈ Ab
      · obtain ⟨r, hrF, hrL, hru, a, ha, rfl⟩ := Set.mem_iUnion₂.1 hyA
        exact ⟨r, hrL, Finset.subset_univ r, h.onFace r hru a,
          by rw [hHYne r hrL hru]; exact ⟨a, ha, rfl⟩, rfl⟩
      · exact ⟨Finset.univ, htop, Finset.subset_univ _, y,
          by rw [hHYtop]; exact ⟨hy, hyA⟩, hid y⟩
  have himgI : ∀ s (hs : s ∈ L) z, z ∈ HY s hs → Y.le (Finset.subset_univ s) z ∈ I :=
    fun s hs z hz => by rw [← hLHY]; exact ⟨s, hs, _, z, hz, rfl⟩
  have hdisjTop : ∀ t (ht : t ∈ L) (htu : t ≠ Finset.univ),
      Disjoint (Y.le (Finset.subset_univ Finset.univ) '' HY Finset.univ htop)
        (Y.le (Finset.subset_univ t) '' HY t ht) := by
    intro t ht htu
    rw [hHYtop htop, hHYne t ht htu, Set.disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ ⟨_, ⟨a, ha, rfl⟩, he⟩
    apply hy.2
    rw [← hid y, ← he]
    exact Set.mem_iUnion₂.2 ⟨t, (hFs t).2 ⟨ht, htu⟩, ht, htu, a, ha, rfl⟩
  refine ⟨HY, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · -- cardinalities: transported on proper faces; relative rank at the top
    intro s hs
    by_cases hsu : s = Finset.univ
    · subst hsu
      rw [hHYtop hs]
      apply le_antisymm
      · have hsubT : I \ Ab ⊆ T := fun y hy => (hIb.subset hy.1).resolve_left hy.2
        let F : (Σ r : ↥L, ↥(Y.piece r.1 r.2)) → (Y.vertex Finset.univ).carrier :=
          fun p => Y.le (Finset.subset_univ p.1.1) p.2.1
        have hsub : T ⊆ Set.range F := by
          rintro y ⟨r, hr, z, hz, rfl⟩
          exact ⟨⟨⟨r, hr⟩, ⟨z, hz⟩⟩, rfl⟩
        have hinf : aleph0 ≤ A.kappa Finset.univ := hγ.trans (A.lower _ htop)
        calc #↥(I \ Ab) ≤ #T := Cardinal.mk_le_mk_of_subset hsubT
          _ ≤ #(Set.range F) := Cardinal.mk_le_mk_of_subset hsub
          _ ≤ #(Σ r : ↥L, ↥(Y.piece r.1 r.2)) := Cardinal.mk_range_le
          _ = Cardinal.sum (fun r : ↥L => #(Y.piece r.1 r.2)) := Cardinal.mk_sigma _
          _ ≤ Cardinal.sum (fun _ : ↥L => A.kappa Finset.univ) := by
              apply Cardinal.sum_le_sum
              intro r
              rw [hκY]
              exact A.mono _ _ r.2 htop (Finset.subset_univ _)
          _ = Cardinal.lift.{u} #↥L * A.kappa Finset.univ := by
              rw [Cardinal.sum_const]; simp
          _ ≤ max (max (Cardinal.lift.{u} #↥L) (A.kappa Finset.univ)) aleph0 :=
              Cardinal.mul_le_max _ _
          _ = A.kappa Finset.univ := by
              have hL : Cardinal.lift.{u} #↥L ≤ A.kappa Finset.univ :=
                ((Cardinal.lift_lt_aleph0.2 (Set.toFinite L).lt_aleph0).le).trans hinf
              rw [max_eq_right hL, max_eq_left hinf]
      · have hJ0 : J Finset.univ = Y.le (Finset.subset_univ _) '' Y.piece Finset.univ hs := by
          ext y; constructor
          · rintro ⟨hr, z, hz, rfl⟩; exact ⟨z, hz, rfl⟩
          · rintro ⟨z, hz, rfl⟩; exact ⟨hs, z, hz, rfl⟩
        calc A.kappa Finset.univ = #(Y.piece Finset.univ hs) := (hκY _ _).symm
          _ = #(J Finset.univ) := by
              rw [hJ0]; exact (Cardinal.mk_image_eq (Y.le _).injective).symm
          _ ≤ #↥(I' \ Ab) := Cardinal.mk_le_mk_of_subset (fun y hy =>
              ⟨hAJI' (Or.inr hy), fun hyA => Set.disjoint_left.1 hAJ0d hyA hy⟩)
          _ = #↥(I \ Ab) := hcardeq.symm
    · rw [hHYne s hs hsu, Cardinal.mk_image_eq (h.onFace s hsu).injective]
      exact hcardX s hs
  · -- span identities
    intro t
    apply le_antisymm _ (plus142_closure_sub_inP PY t _)
    by_cases ht : t = Finset.univ
    · subst ht
      intro x hx
      have hsp : Y.inP Finset.univ = PointClosureOf (Y.indep Finset.univ) (W Finset.univ) :=
        Y.span Finset.univ
      have hWT : W Finset.univ = T := by
        ext y; constructor
        · rintro ⟨s, hs, hst, z, hz, rfl⟩; exact ⟨s, hs, z, hz, rfl⟩
        · rintro ⟨s, hs, z, hz, rfl⟩; exact ⟨s, hs, Finset.subset_univ s, z, hz, rfl⟩
      rw [hsp, hWT, plus142_pointClosureOf_eq hD PY,
        ← infra_pm_closure K D hD _ _ (Y.inK _) (PY.copy_strong _) (plus142_card_le PY _) hls0 hTE] at hx
      rw [hLHY, plus142_pointClosureOf_eq hD PY,
        ← infra_pm_closure K D hD _ _ (Y.inK _) (PY.copy_strong _) (plus142_card_le PY _) hls0
          hIb.indep.subset_ground]
      rw [hIb.closure_eq_closure]
      exact M.closure_subset_closure Set.subset_union_right hx
    · intro x hx
      refine plus142_pointClosure_mono ?_ (hspanYt t ht hx)
      rintro _ ⟨_, ⟨s, hs, hst, z, hz, rfl⟩, rfl⟩
      have hsu : s ≠ Finset.univ := hrne hst ht
      refine ⟨s, hs, hst, h.onFace s hsu z, ?_, ?_⟩
      · rw [hHYne s hs hsu]; exact ⟨z, hz, rfl⟩
      · have := congrArg (fun F => F z) (h.comm s t hsu ht hst)
        simp only [Language.Embedding.comp_apply, Language.Equiv.coe_toEmbedding] at this
        exact this.symm
  · -- disjointness of the pieces in the top
    intro s hs t ht hst
    by_cases hsu : s = Finset.univ
    · subst hsu
      exact hdisjTop t ht (fun h => hst h.symm)
    · by_cases htu : t = Finset.univ
      · subst htu
        exact (hdisjTop s hs hsu).symm
      · rw [hHYne s hs hsu, hHYne t ht htu]
        have := hAdisj s ((hFs s).2 ⟨hs, hsu⟩) t ((hFs t).2 ⟨ht, htu⟩) hst
        rw [Set.disjoint_left] at this ⊢
        rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩ ⟨_, ⟨b, hb, rfl⟩, hbe⟩
        exact this ⟨hs, hsu, a, ha, rfl⟩ ⟨ht, htu, b, hb, hbe⟩
  · -- independence: the union of the pieces is the basis `I`
    intro F hFfin hF
    refine (show PointIndepSet D _ _ I from hIb.indep).2 F (fun y hy => ?_) hFfin
    obtain ⟨s, hs, z, hz, rfl⟩ := hF hy
    exact himgI s hs z hz
  · intro s hs ht
    rw [hHYne s hs ht]
    rfl

end
end AEC
end

/-! ### From infra_14_2_su_system -/
section
/-!
# Hole tip `infra_14_2_su_system` (Lemma 14.2, the closed submodels form a subsystem)

aec.tex 5312–5322 (Lemma 14.2, proof): "Coherence makes all successive and vertex inclusions
strong ... Put I_{s,-} = H_{s,-} ∩ P(U_{s,-}) ... Every point of P(U_{t,-}) ... occurs in a
finite-stage model, and its supporting coordinates were subsequently placed at their own labels.
Conversely, each point set P(U_{t,-}) ... is relatively closed in the ambient model and contains
all selected coordinates below t. Therefore P(U_{t,-}) = cl(⋃_{s ∈ L, s ⊆ t} I_{s,-}) ... The
selected pieces are subsets of the single global independent basis and hence are independent
together. ... Finally, the selected subsets increase when old subsystems are included. Being
subsets of the same global basis proves the relative independence requirement for their
inclusions, using the criterion of Lemma 11.4."

One side at a time: strong submodels `U t ≤_K X_t` closed under the inclusions, containing the
point `M₀`, and carrying a finite support (from the selected coordinates `H_s ∩ U_s`) for each of
their points form a pointed subsystem with pieces `H_s ∩ U_s`, mapping into `X` re-pieced by the
fixed partition, through which every old subsystem inside the `U t` factors.
INTERPRETATION (Dec 15): the subsystem root is above the fixed-diagram threshold (`hUbig`), so the fixed diagram ∆ restricts to it (aec.tex 5188 γ "above all fixed point and single-model thresholds").
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Closure pulls back along an injective map that preserves and reflects independence. -/
theorem su_inClosure_preimage {α β : Type u} (f : α → β) (hf : Function.Injective f)
    {indepA : Set α → Prop} {indepB : Set β → Prop}
    (hpres : ∀ S : Set α, indepA S ↔ indepB (f '' S)) {A : Set α} {x : α}
    (hx : InClosure indepB (f '' A) (f x)) : InClosure indepA A x := by
  obtain ⟨F, hFA, hFin, S, ⟨hSF, hSI, hSmax⟩, hxS⟩ := hx
  have hFeq : f '' (f ⁻¹' F ∩ A) = F := by
    ext y; constructor
    · rintro ⟨a, ⟨ha, -⟩, rfl⟩; exact ha
    · intro hy
      obtain ⟨a, ha, rfl⟩ := hFA hy
      exact ⟨a, ⟨hy, ha⟩, rfl⟩
  have hSeq : f '' (f ⁻¹' S) = S :=
    Set.image_preimage_eq_of_subset (hSF.trans (hFeq ▸ Set.image_subset_range _ _))
  refine ⟨f ⁻¹' F ∩ A, Set.inter_subset_right,
    (hFin.preimage hf.injOn).subset Set.inter_subset_left, f ⁻¹' S, ?_, ?_⟩
  · refine (MaximallyIndependent.image f hf hpres).mpr ?_
    rw [hFeq, hSeq]
    exact ⟨hSF, hSI, hSmax⟩
  · rw [IndependentlyExtends.image f hf hpres, hSeq]
    exact hxS

theorem infra_14_2_su_system (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (X : GeometricSystem K n L) (PX : X.IsPointed D)
    (HX : ∀ s, s ∈ L → Set (X.vertex s).carrier) (hbasX : PX.IsBasisPartition HX)
    (U : Finset (Fin n) → Model K.τ)
    (i : ∀ t, Language.Embedding K.τ (U t).carrier (X.vertex t).carrier)
    (hU : ∀ t, K.Mem (U t)) (hi : ∀ t, K.Strong (i t))
    (hUbig : D.diagramBound ≤ Model.card (U ∅))
    (hle : ∀ {s t : Finset (Fin n)} (hst : s ⊆ t) (y : (U s).carrier),
      X.le hst (i s y) ∈ Set.range (i t))
    (hcopy : ∀ t a, PX.copy t a ∈ Set.range (i t))
    (hsupp : ∀ t (y : (U t).carrier), i t y ∈ X.inP t →
      InClosure (X.indep t)
        {w | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HX s hs ∧ z ∈ Set.range (i s) ∧
          X.le hst z = w} (i t y)) :
    ∃ (UX : GeometricSystem K n L) (PUX : UX.IsPointed D)
      (intoX : GeometricArrow K UX (X.repiece HX)),
      (∀ t, (intoX.onVertex t).comp (PUX.copy t) = PX.copy t) ∧
      (∀ t, Set.range (intoX.onVertex t) = Set.range (i t)) ∧
      (∀ s (hs : s ∈ L), intoX.onVertex s '' UX.piece s hs = HX s hs ∩ Set.range (i s)) ∧
      ∀ (OldX : GeometricSystem K n L) (POX : OldX.IsPointed D)
        (oldX : GeometricArrow K OldX (X.repiece HX)),
        (∀ t, (oldX.onVertex t).comp (POX.copy t) = PX.copy t) →
        (∀ t, Set.range (oldX.onVertex t) ⊆ Set.range (i t)) →
        ∃ keepX : GeometricArrow K OldX UX, keepX.IsPointed POX PUX ∧
          ∀ t, (intoX.onVertex t).comp (keepX.onVertex t) = oldX.onVertex t := by
  classical
  have hcomp_strong : ∀ {s t : Finset (Fin n)} (hst : s ⊆ t),
      K.Strong ((X.le hst).comp (i s)) := fun {s t} hst =>
    K.strong_trans (i s) (X.le hst) (hi s) (X.le_strong hst)
  let leU : ∀ {s t : Finset (Fin n)}, s ⊆ t →
      Language.Embedding K.τ (U s).carrier (U t).carrier :=
    fun {s t} hst => factorEmbedding ((X.le hst).comp (i s)) (i t) (fun y => hle hst y)
  have hleU : ∀ {s t : Finset (Fin n)} (hst : s ⊆ t) (y : (U s).carrier),
      i t (leU hst y) = X.le hst (i s y) := fun {s t} hst y =>
    factorEmbedding_apply _ _ _ y
  let copyU : ∀ t, Language.Embedding K.τ D.M0.carrier (U t).carrier := fun t =>
    factorEmbedding (PX.copy t) (i t) (hcopy t)
  have hcopyU : ∀ t a, i t (copyU t a) = PX.copy t a := fun t a =>
    factorEmbedding_apply _ _ _ a
  have hcopyUc : ∀ t, (i t).comp (copyU t) = PX.copy t := fun t =>
    factorEmbedding_comp _ _ _
  have hcardU : ∀ t, D.lam0 ≤ Model.card (U t) := fun t => by
    rw [← D.card_eq]; exact mk_le_of_injective (copyU t).injective
  have hcopyS : ∀ t, K.Strong (copyU t) := fun t =>
    strong_factorEmbedding _ _ (PX.copy_strong t) (hi t) _
  have hXmem : ∀ t, K.Mem (X.vertex t) := X.inK
  -- independence pulls back
  have hindep : ∀ t (S : Set (U t).carrier),
      X.indep t (i t '' S) ↔ pointIndep D (U t) (copyU t) S := fun t S => by
    rw [PX.indep_eq]
    exact (infra_pm_indep_map K D hD (U t) (copyU t) (hU t) (hcopyS t) (hcardU t) hls0
      (X.vertex t) (PX.copy t) (i t) (hXmem t) (PX.copy_strong t) (hi t) (hcopyUc t) S).symm
  have hpoint : ∀ t (y : (U t).carrier),
      InPointSet D (U t) (copyU t) y ↔ InPointSet D (X.vertex t) (PX.copy t) (i t y) := by
    intro t y
    constructor
    · exact point_image K D hD _ _ _ _ (i t) (hU t) (hXmem t) (hcopyS t) (hi t) (hcopyUc t)
    · exact point_of_image K D hD _ _ _ _ (i t) (hU t) (hXmem t) (hcopyS t) (hi t)
        (hcopyUc t) (hcardU t) hls0
  let lowerU : ∀ t, Set (U t).carrier := fun t =>
    {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ i s ⁻¹' HX s hs ∧ leU hst z = y}
  let UX : GeometricSystem K n L :=
    { admissible := X.admissible
      level := X.level
      vertex := U
      inK := hU
      le := leU
      le_strong := fun hst => strong_factorEmbedding _ _ (hcomp_strong hst) (hi _) _
      le_refl := fun s => by
        ext y; apply (i s).injective
        rw [hleU, X.le_refl]; rfl
      le_trans := fun hst htu => by
        ext y; apply (i _).injective
        simp only [Language.Embedding.comp_apply]
        rw [hleU, hleU, hleU, X.le_trans]; rfl
      indep := fun t S => X.indep t (i t '' S)
      inP := fun t => PointClosureOf (fun S => X.indep t (i t '' S)) (lowerU t)
      piece := fun s hs => i s ⁻¹' HX s hs
      pieceRank := fun s hs => #(i s ⁻¹' HX s hs)
      piece_card := fun _ _ => rfl
      span := fun _ => rfl }
  have hsingle : ∀ t (y : (U t).carrier),
      X.indep t (i t '' {y}) ↔ InPointSet D (U t) (copyU t) y := fun t y => by
    rw [hindep]; exact pointIndep_singleton_iff D hD (U t) (copyU t) (hU t) y
  let PUX : UX.IsPointed D :=
    { copy := copyU
      copy_strong := hcopyS
      copy_delta := fun t => D.Delta_reflect _ _ _ (i t) (hi t)
        (by rw [hcopyUc]; exact PX.copy_delta t)
      root_diagram := D.HasDiagram_reflect _ _ _ (i ∅) (hU ∅) (hi ∅) hUbig
        (by rw [hcopyUc]; exact PX.root_diagram)
      copy_comm := fun {s t} hst => by
        ext a; apply (i t).injective
        change i t (leU hst (copyU s a)) = i t (copyU t a)
        rw [hleU, hcopyU, hcopyU]
        exact congrArg (fun e => e a) (PX.copy_comm hst)
      inP_eq := fun t => by
        ext y
        constructor
        · intro hy
          exact (hsingle t y).1 hy.1
        · intro hy
          refine ⟨(hsingle t y).2 hy, ?_⟩
          have hXP : i t y ∈ X.inP t := by rw [PX.inP_eq]; exact (hpoint t y).1 hy
          refine su_inClosure_preimage (i t) (i t).injective (fun S => Iff.rfl) ?_
          refine InClosure.mono ?_ (hsupp t y hXP)
          rintro w ⟨s, hs, hst, z, hz, ⟨y', rfl⟩, rfl⟩
          exact ⟨leU hst y', ⟨s, hs, hst, y', hz, rfl⟩, hleU hst y'⟩
      indep_eq := fun t S => hindep t S
      piece_disjoint := fun s hs t ht hne => by
        refine Set.disjoint_left.2 ?_
        rintro y ⟨z, hz, rfl⟩ ⟨z', hz', heq⟩
        refine Set.disjoint_left.1 (hbasX.1 s hs t ht hne) ⟨i s z, hz, rfl⟩ ⟨i t z', hz', ?_⟩
        have h1 := congrArg (i Finset.univ) heq
        change i Finset.univ (leU _ z') = i Finset.univ (leU _ z) at h1
        rw [hleU, hleU] at h1
        exact h1
      piece_indep := fun F hF hsub => by
        refine (hindep Finset.univ F).1 ?_
        rw [PX.indep_eq]
        refine hbasX.2 _ (hF.image _) ?_
        rintro _ ⟨y, hy, rfl⟩
        obtain ⟨s, hs, z, hz, rfl⟩ := hsub hy
        exact ⟨s, hs, i s z, hz, (hleU _ z).symm⟩ }
  let intoX : GeometricArrow K UX (X.repiece HX) :=
    { onVertex := i
      onVertex_strong := hi
      comm := fun {s t} hst => by
        ext y
        exact hleU hst y
      extends_piece := fun s hs => Set.image_preimage_subset _ _
      indep_image := fun t S => Iff.rfl }
  refine ⟨UX, PUX, intoX, hcopyUc, fun t => rfl,
    fun s hs => Set.image_preimage_eq_inter_range, ?_⟩
  intro OldX POX oldX hpt hsub
  let keepOn : ∀ t, Language.Embedding K.τ (OldX.vertex t).carrier (U t).carrier := fun t =>
    factorEmbedding (oldX.onVertex t) (i t) (fun y => hsub t ⟨y, rfl⟩)
  have hkeep : ∀ t y, i t (keepOn t y) = oldX.onVertex t y := fun t y =>
    factorEmbedding_apply _ _ _ y
  let keepX : GeometricArrow K OldX UX :=
    { onVertex := keepOn
      onVertex_strong := fun t => strong_factorEmbedding _ _ (oldX.onVertex_strong t) (hi t) _
      comm := fun {s t} hst => by
        ext y; apply (i t).injective
        change i t (keepOn t (OldX.le hst y)) = i t (leU hst (keepOn s y))
        rw [hkeep, hleU, hkeep]
        exact congrArg (fun e => e y) (oldX.comm hst)
      extends_piece := fun s hs => by
        rintro _ ⟨z, hz, rfl⟩
        change i s (keepOn s z) ∈ HX s hs
        rw [hkeep]
        exact oldX.extends_piece s hs ⟨z, hz, rfl⟩
      indep_image := fun t S => by
        change OldX.indep t S ↔ X.indep t (i t '' (keepOn t '' S))
        rw [Set.image_image]
        simp only [hkeep]
        exact oldX.indep_image t S }
  refine ⟨keepX, fun t => ?_, fun t => factorEmbedding_comp _ _ _⟩
  ext a; apply (i t).injective
  change i t (keepOn t (POX.copy t a)) = i t (copyU t a)
  rw [hkeep, hcopyU]
  exact congrArg (fun e => e a) (hpt t)

end
end AEC
end

/-! ### From infra_14_2_su_union -/
section
/-!
# Hole tip `infra_14_2_su_union` (Lemma 14.2, the limit of the countable closure)

aec.tex 5312 (Lemma 14.2, proof): "Take the unions of the chosen models through the countable
process. Coherence makes all successive and vertex inclusions strong, and the AEC chain axioms
give strong limit models U_{t,-} ≤_K X_{t,-} and U_{t,+} ≤_K X_{t,+}."

One vertex at a time: an increasing `ω`-sequence of strong submodels of `M` (increasing as
subsets of `M`) has a strong union in `M` whose image is the union of the images.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Finitely many sets of size at most an infinite `χ` have a sigma of size at most `χ`. -/
theorem su_card_sigma {ι : Type} [Finite ι] {β : ι → Type u} (S : ∀ j, Set (β j))
    {χ : Cardinal.{u}} (hχ : aleph0 ≤ χ) (h : ∀ j, #(S j) ≤ χ) : #(Σ j, S j) ≤ χ := by
  rw [mk_sigma]
  refine (sum_le_lift_mk_mul_iSup _).trans ?_
  have h1 : Cardinal.lift.{u} #ι ≤ χ :=
    (Cardinal.lift_lt_aleph0.2 (Cardinal.lt_aleph0_of_finite ι)).le.trans hχ
  have h2 : iSup (fun j => #(S j)) ≤ χ := ciSup_le' h
  exact (mul_le_mul' h1 h2).trans (mul_eq_self hχ).le

/-- Two sets of size at most an infinite `χ` have a union of size at most `χ`. -/
theorem su_card_union {α : Type u} {a b : Set α} {χ : Cardinal.{u}} (hχ : aleph0 ≤ χ)
    (ha : #a ≤ χ) (hb : #b ≤ χ) : #(↥(a ∪ b)) ≤ χ :=
  (mk_union_le a b).trans ((add_le_add ha hb).trans (add_eq_self hχ).le)


end
end AEC
end

/-! ### From infra_14_2_partitions -/
section
/-!
One can choose witnessing global basis partitions (Hₛ⁻) and (Hₛ⁺) such that hₛ[Hₛ⁻] = Hₛ⁺ for every proper face s.

Choose the pieces on the minus side. For each proper active s, the isomorphism hₛ takes its lower span onto the corresponding lower span on the plus side, since it agrees with the prescribed maps on every lower vertex. Thus hₛ[Hₛ⁻] is a relative basis at s. By Lemma 11.4, these relative bases assemble in the plus system. Complete them by a relative basis at its top. Their cardinalities have the required values because relative rank is invariant under isomorphism. This gives the claimed partitions.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_2_partitions (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) {n : ℕ}
    {L : Set (Finset (Fin n))} (γ κ : Cardinal.{u})
    (A : CardinalAssignment n L γ)
    (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
    (h : PrescribedBoundaryIso K X Y) (hpt : h.IsPointed PX PY)
    (hassign : ∀ s (hs : s ∈ L),
      X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s)
    (htop : Finset.univ ∈ L) (hγ : aleph0 ≤ γ) (hls0 : lsNumber K ≤ D.lam0)
    (hmax : ∀ s, s ∈ L → A.kappa s ≤ κ) (hreach : ∃ s, s ∈ L ∧ A.kappa s = κ) :
    ∃ (HX : ∀ s, s ∈ L → Set (X.vertex s).carrier)
      (HY : ∀ s, s ∈ L → Set (Y.vertex s).carrier),
      (∀ s (hs : s ∈ L), #(HX s hs) = A.kappa s ∧ #(HY s hs) = A.kappa s) ∧
      (∀ t, X.inP t = PointClosureOf (X.indep t)
        {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HX s hs ∧ X.le hst z = y}) ∧
      (∀ t, Y.inP t = PointClosureOf (Y.indep t)
        {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HY s hs ∧ Y.le hst z = y}) ∧
      PX.IsBasisPartition HX ∧ PY.IsBasisPartition HY ∧
      ∀ s (hs : s ∈ L) (ht : s ≠ Finset.univ),
        (h.onFace s ht).toEmbedding '' HX s hs = HY s hs := by
  have infra_14_2_minus (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
      (D : MinimalTypeData K) (hD : D.ProductAxioms) {n : ℕ}
      {L : Set (Finset (Fin n))} (γ κ : Cardinal.{u})
      (A : CardinalAssignment n L γ)
      (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
      (h : PrescribedBoundaryIso K X Y) (hpt : h.IsPointed PX PY)
      (hassign : ∀ s (hs : s ∈ L),
        X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s)
      (htop : Finset.univ ∈ L)
      (hmax : ∀ s, s ∈ L → A.kappa s ≤ κ) (hreach : ∃ s, s ∈ L ∧ A.kappa s = κ) :
      ∃ HX : ∀ s, s ∈ L → Set (X.vertex s).carrier,
        (∀ s (hs : s ∈ L), #(HX s hs) = A.kappa s) ∧
        (∀ t, X.inP t = PointClosureOf (X.indep t)
          {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HX s hs ∧ X.le hst z = y}) ∧
        PX.IsBasisPartition HX := by
    refine ⟨X.piece, ?_, ?_, PX.piece_disjoint, PX.piece_indep⟩
    · intro s hs
      rw [X.piece_card]
      exact (hassign s hs).1
    · intro t
      exact X.span t
  obtain ⟨HX, hcardX, hspanX, hbasX⟩ :=
    infra_14_2_minus K D hD γ κ A X Y PX PY h hpt hassign htop hmax hreach
  obtain ⟨HY, hcardY, hspanY, hbasY, hface⟩ :=
    infra_14_2_plus K D hD γ κ A X Y PX PY h hpt hassign htop hγ hls0 hmax hreach
      HX hcardX hspanX hbasX
  refine ⟨HX, HY, ?_, hspanX, hspanY, hbasX, hbasY, hface⟩
  intro s hs
  exact ⟨hcardX s hs, hcardY s hs⟩

end
end AEC
end

/-! ### From infra_14_2_su_ls_closure -/
section
/-!
# Hole tip `infra_14_2_su_ls_closure` (Lemma 14.2, the countable closure process)

aec.tex 5302–5312 (Lemma 14.2, proof): "We construct the desired subsystems by a countable
closure process, on both sides and at all the finitely many vertices. ... At each finite stage
choose, by the Löwenheim–Skolem axiom, strong submodels of the ambient vertices containing all
requests so far. Their sizes are at most χ ... At the next stage make the following further
requests. ... Also retain all previous requests and chosen models. These operations make at most
χ requests at each stage. ... Take the unions of the chosen models through the countable
process."

Abstract form: finitely many ambient models `M j` (both sides, all vertices), a seed of at most
`χ` requests, and a request rule `R` making finitely many further requests from each chosen
element (inclusions, `h_t` and its inverse, finite supports). The result is a strong submodel
`U j ≤_K M j` at every index, of size at most `χ`, containing the seed and closed under `R`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Countably many sets of size at most an infinite `χ` have a sigma of size at most `χ`. -/
theorem su_card_sigma_countable {ι : Type} [Countable ι] {β : ι → Type u} (S : ∀ j, Set (β j))
    {χ : Cardinal.{u}} (hχ : aleph0 ≤ χ) (h : ∀ j, #(S j) ≤ χ) : #(Σ j, S j) ≤ χ := by
  rw [mk_sigma]
  refine (sum_le_lift_mk_mul_iSup _).trans ?_
  have h1 : Cardinal.lift.{u} #ι ≤ χ :=
    (Cardinal.lift_le_aleph0.2 (Cardinal.mk_le_aleph0 (α := ι))).trans hχ
  have h2 : iSup (fun j => #(S j)) ≤ χ := ciSup_le' h
  exact (mul_le_mul' h1 h2).trans (mul_eq_self hχ).le


end
end AEC
end

/-! ### From infra_14_2_su_small -/
section
/-!
# Hole tip `infra_14_2_su_small` (Lemma 14.2, retained vertices fit in `χ`)

aec.tex 5306 (Lemma 14.2, proof): "Their sizes are at most χ: the LS bound, point, retained
smaller vertices, and requested data all fit within that cardinal." A vertex of size below `κ`
has size at most `χ`. This is formula (16) of Section 14 (aec.tex 5274): "The span identities and
monotonicity imply rk P(X_t) = max{κ_s : s ∈ L, s ⊆ t} = κ_{a_L(t)}. All these ranks are at least
γ, so Corollary 10.10 shows that the same formula gives ‖X_t‖."

Hypothesis `hγbasis` (interpretation, not a repair) is Section 14's standing choice of `γ`
(aec.tex 5266): "Choose it strictly above the no-growth threshold λ of Corollary 10.10 ... In
every pointed model of cardinality at least γ, model cardinality equals the cardinality of a basis
of its point geometry." It is stated in the form of Corollary 10.10's rank clause.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_14_2_subcubes -/
section
/-!
- result: Lemma 14.2 (Choosing subcubes with prescribed supports)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:105-115
- step: We construct the desired subsystems by a countable closure process, on both sides and at all the finitely many vertices.
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): the conclusion also records the selected pieces I_s = H_s ∩ P(U_s) (aec.tex 5322 "Put I_{s,-} = H_{s,-} ∩ P(U_{s,-})") and the vertex bound ≤ χ (aec.tex 5306 "Their sizes are at most χ"), both already established in the proof; Theorem 14.3's stages use them.
- excerpt: We construct the desired subsystems by a countable closure process, on both sides and at all the finitely many vertices. Begin with the requested sets, the fixed point, and any specified old subsystems. At every growing active label s ∈ Q, also request χ basis coordinates. In the extension version choose these outside the old selected piece.

Hypotheses (fidelity, aec.tex 5278–5330): the partitions are the fixed *witnessing global basis
partitions* ("One can choose witnessing global basis partitions ... Fix such partitions"), and the
proof uses that they are bases: "The selected pieces are subsets of the single global independent
basis and hence are independent together", "Being subsets of the same global basis proves the
relative independence requirement for their inclusions" (`hbasX`, `hbasY`). The Löwenheim–Skolem
step needs `LS(K) ≤ λ₀ < γ ≤ χ`: "Their sizes are at most χ: the LS bound, point, retained
smaller vertices, and requested data all fit within that cardinal" and Section 14's "In
particular γ > λ₀" (`hγ`, `hls0`, `hγ0`). The retained smaller vertices fit within `χ` by (16)
and Section 14's choice of `γ` above Corollary 10.10's threshold (aec.tex 5266: "In every pointed
model of cardinality at least γ, model cardinality equals the cardinality of a basis of its point
geometry", `hγbasis`; interpretation, not a repair).

Assembled (aec.tex 5302–5326) from `infra_14_2_su_small` (retained vertices have size ≤ χ),
`infra_14_2_su_ls_closure` (the countable Löwenheim–Skolem closure of the requests under the
inclusions, finite supports, and `h_t` and its inverse) and `infra_14_2_su_system` (the closed
submodels form pointed subsystems with pieces `H_s ∩ U_s`). Fresh coordinates at `s ∈ Q` are
chosen outside all requests, so outside every old subsystem: "There are enough coordinates since
|H_s±| = κ and the old piece has size at most χ < κ."
INTERPRETATION (Dec 15): `hγΔ`, γ above the fixed-diagram threshold (aec.tex 5188 "Choose it ... above all fixed point and single-model thresholds"); the root subcubes contain at least γ seeded coordinates, so carry ∆.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_2_subcubes (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) {n : ℕ}
    {L : Set (Finset (Fin n))} (γ χ κ : Cardinal.{u})
    (A : CardinalAssignment n L γ)
    (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
    (h : PrescribedBoundaryIso K X Y) (hpt : h.IsPointed PX PY)
    (hassign : ∀ s (hs : s ∈ L),
      X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s)
    (htop : Finset.univ ∈ L) (hγ : aleph0 ≤ γ) (hls0 : lsNumber K ≤ D.lam0) (hγ0 : D.lam0 < γ)
    (hγΔ : D.diagramBound ≤ γ)
    (hγbasis : ∀ M : PointedModel K D, K.Mem M.M → γ ≤ Model.card M.M →
      ∀ Q : Set M.M.carrier,
        (∀ F : Set M.M.carrier, F.Finite → F ⊆ Q → pointIndep D M.M M.copy F) →
        {x | InPointSet D M.M M.copy x} = PointClosureOf (pointIndep D M.M M.copy) Q →
        #Q = Model.card M.M)
    (hχ : γ ≤ χ) (hχκ : χ < κ)
    (hmax : ∀ s, s ∈ L → A.kappa s ≤ κ) (hreach : ∃ s, s ∈ L ∧ A.kappa s = κ)
    (hsmall : ∀ s, s ∈ L → A.kappa s < κ → A.kappa s ≤ χ)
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
    (hreqX : #(Σ t, {x // x ∈ reqX t}) ≤ χ)
    (hreqY : #(Σ t, {x // x ∈ reqY t}) ≤ χ) :
    ∃ (UX UY : GeometricSystem K n L) (PUX : UX.IsPointed D) (PUY : UY.IsPointed D)
      (intoX : GeometricArrow K UX (X.repiece HX)) (intoY : GeometricArrow K UY (Y.repiece HY)),
      (∀ s (hs : s ∈ L),
        intoX.onVertex s '' UX.piece s hs = HX s hs ∩ Set.range (intoX.onVertex s) ∧
        intoY.onVertex s '' UY.piece s hs = HY s hs ∩ Set.range (intoY.onVertex s)) ∧
      (∀ t, Model.card (UX.vertex t) ≤ χ ∧ Model.card (UY.vertex t) ≤ χ) ∧
      (∀ t, (intoX.onVertex t).comp (PUX.copy t) = PX.copy t) ∧
      (∀ t, (intoY.onVertex t).comp (PUY.copy t) = PY.copy t) ∧
      (∀ t, Function.Injective (intoX.onVertex t)) ∧
      (∀ t, Function.Injective (intoY.onVertex t)) ∧
      (∀ t x, x ∈ reqX t → ∃ y, intoX.onVertex t y = x) ∧
      (∀ t y, y ∈ reqY t → ∃ z, intoY.onVertex t z = y) ∧
      (∀ t, Model.card (X.vertex t) < κ → Function.Surjective (intoX.onVertex t)) ∧
      (∀ t, Model.card (Y.vertex t) < κ → Function.Surjective (intoY.onVertex t)) ∧
      (∀ s (hs : s ∈ L),
        intoX.onVertex s '' UX.piece s hs ⊆ HX s hs ∧
        intoY.onVertex s '' UY.piece s hs ⊆ HY s hs ∧
        (A.kappa s < κ →
          intoX.onVertex s '' UX.piece s hs = HX s hs ∧
          intoY.onVertex s '' UY.piece s hs = HY s hs) ∧
        (A.kappa s = κ → #(UX.piece s hs) = χ ∧ #(UY.piece s hs) = χ)) ∧
      (∀ s (ht : s ≠ Finset.univ),
        (h.onFace s ht).toEmbedding '' Set.range (intoX.onVertex s) =
          Set.range (intoY.onVertex s)) ∧
      ∀ (OldX OldY : GeometricSystem K n L) (POX : OldX.IsPointed D) (POY : OldY.IsPointed D)
        (oldX : GeometricArrow K OldX (X.repiece HX)) (oldY : GeometricArrow K OldY (Y.repiece HY)),
        (∀ t, (oldX.onVertex t).comp (POX.copy t) = PX.copy t) →
        (∀ t, (oldY.onVertex t).comp (POY.copy t) = PY.copy t) →
        (∀ t, Model.card (OldX.vertex t) ≤ χ) →
        (∀ t, Model.card (OldY.vertex t) ≤ χ) →
        (∀ s (hs : s ∈ L), oldX.onVertex s '' OldX.piece s hs ⊆ HX s hs) →
        (∀ s (hs : s ∈ L), oldY.onVertex s '' OldY.piece s hs ⊆ HY s hs) →
        (∀ t x, x ∈ Set.range (oldX.onVertex t) → x ∈ reqX t) →
        (∀ t y, y ∈ Set.range (oldY.onVertex t) → y ∈ reqY t) →
        ∃ (keepX : GeometricArrow K OldX UX) (keepY : GeometricArrow K OldY UY),
          keepX.IsPointed POX PUX ∧ keepY.IsPointed POY PUY ∧
          (∀ t, (intoX.onVertex t).comp (keepX.onVertex t) = oldX.onVertex t) ∧
          (∀ t, (intoY.onVertex t).comp (keepY.onVertex t) = oldY.onVertex t) ∧
          ∀ s (hs : s ∈ L), A.kappa s = κ →
            ∃ freshX : Set (X.vertex s).carrier, ∃ freshY : Set (Y.vertex s).carrier,
              #freshX = χ ∧ #freshY = χ ∧
              freshX ⊆ intoX.onVertex s '' UX.piece s hs ∧
              freshY ⊆ intoY.onVertex s '' UY.piece s hs ∧
              (∀ a ∈ freshX, ∀ b, oldX.onVertex s b ≠ a) ∧
              (∀ a ∈ freshY, ∀ b, oldY.onVertex s b ≠ a) := by
  have infra_14_2_su_union (K : AbstractElementaryClass.{u}) (M : Model K.τ) (hM : K.Mem M)
      (N : ℕ → Model K.τ) (f : ∀ k, Language.Embedding K.τ (N k).carrier M.carrier)
      (hf : ∀ k, K.Strong (f k))
      (hmono : ∀ k, Set.range (f k) ⊆ Set.range (f (k + 1))) :
      ∃ (U : Model K.τ) (g : Language.Embedding K.τ U.carrier M.carrier),
        K.Mem U ∧ K.Strong g ∧ Set.range g = ⋃ k, Set.range (f k) := by
    classical
    have hNmem : ∀ k, K.Mem (N k) := fun k => K.strong_mem_dom (f k) (hf k)
    have hmono' : ∀ k l, k ≤ l → Set.range (f k) ⊆ Set.range (f l) := by
      intro k l hkl
      induction hkl with
      | refl => exact le_rfl
      | step _ ih => exact ih.trans (hmono _)
    have himg : ∀ k l, k ≤ l → ∀ x, ∃ y, f l y = f k x := fun k l hkl x =>
      hmono' k l hkl ⟨x, rfl⟩
    let step (k l : ℕ) (h : k ≤ l) := factorEmbedding (f k) (f l) (himg k l h)
    let C : OrdinalChain K.τ :=
      { δ := Ordinal.omega0
        nonzero := Ordinal.omega0_ne_zero
        obj := fun i hi => N (natOfOmega i hi)
        map := fun i j hi hj hij => step _ _ (Nat.le_of_lt (natLtOfOrdinalLt hi hj hij)) }
    have hcomp : OrdinalChain.map_comp_prop K.τ C := by
      intro i j k hi hj hk hij hjk
      ext x
      apply (f (natOfOmega k hk)).injective
      simp only [C, step, Language.Embedding.comp_apply]
      rw [factorEmbedding_apply, factorEmbedding_apply, factorEmbedding_apply]
    have hstr : ∀ i j (hi : i < C.δ) (hj : j < C.δ) (hij : i < j), K.Strong (C.map i j hi hj hij) :=
      fun i j hi hj hij => strong_factorEmbedding _ _ (hf _) (hf _) _
    obtain ⟨U, hUmem, hUstr⟩ := K.chain_union C hcomp (fun i hi => hNmem _) hstr
    let g (i : Ordinal.{u}) (hi : i < Ordinal.omega0) :
        Language.Embedding K.τ (C.obj i hi).carrier M.carrier := f (natOfOmega i hi)
    have hcompat : ∀ (i j : Ordinal.{u}) (hi : i < Ordinal.omega0) (hj : j < Ordinal.omega0)
        (hij : i < j), (g j hj).comp (C.map i j hi hj hij) = g i hi := by
      intro i j hi hj hij
      simp [g, C, step, factorEmbedding_comp]
    obtain ⟨F, hFS, hF⟩ := K.chain_upper C U M g hcomp (fun i hi => hNmem _) hstr hUstr hM
      (fun i hi => hf _) hcompat
    refine ⟨U.obj, F, hUmem, hFS, ?_⟩
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨i, hi, y, rfl⟩ := U.covers u
      have h1 := congrArg (fun e => e y) (hF i hi)
      simp only [Language.Embedding.comp_apply] at h1
      exact Set.mem_iUnion.2 ⟨natOfOmega i hi, y, h1.symm⟩
    · intro hx
      obtain ⟨k, y, rfl⟩ := Set.mem_iUnion.1 hx
      have hi : (k : Ordinal.{u}) < Ordinal.omega0 := Ordinal.natCast_lt_omega0 k
      have hk : natOfOmega (k : Ordinal.{u}) hi = k := natOfOmega_nat k
      obtain ⟨y', hy'⟩ := himg k (natOfOmega (k : Ordinal.{u}) hi) hk.ge y
      refine ⟨U.incl (k : Ordinal.{u}) hi y', ?_⟩
      have h1 := congrArg (fun e => e y') (hF (k : Ordinal.{u}) hi)
      simp only [Language.Embedding.comp_apply] at h1
      rw [h1]
      exact hy'
  have infra_14_2_su_ls_closure (K : AbstractElementaryClass.{u}) {ι : Type} [Finite ι]
      (M : ι → Model K.τ) (hM : ∀ j, K.Mem (M j)) (χ : Cardinal.{u}) (hχ : aleph0 ≤ χ)
      (hls : lsNumber K ≤ χ)
      (R : (Σ j, (M j).carrier) → Set (Σ j, (M j).carrier)) (hR : ∀ x, (R x).Finite)
      (seed : Set (Σ j, (M j).carrier)) (hseed : #seed ≤ χ) :
      ∃ (U : ι → Model K.τ) (i : ∀ j, Language.Embedding K.τ (U j).carrier (M j).carrier),
        (∀ j, K.Mem (U j)) ∧ (∀ j, K.Strong (i j)) ∧
        (∀ x ∈ seed, ∃ y, i x.1 y = x.2) ∧
        (∀ j y, ∀ x ∈ R ⟨j, i j y⟩, ∃ y', i x.1 y' = x.2) ∧
        ∀ j, Model.card (U j) ≤ χ := by
    classical
    let E := Σ j, (M j).carrier
    let slice : Set E → ∀ j, Set (M j).carrier := fun T j => {a | (⟨j, a⟩ : E) ∈ T}
    have hH : ∀ (T : Set E) (j : ι), ∃ N : Model K.τ,
        ∃ f : Language.Embedding K.τ N.carrier (M j).carrier,
          K.Mem N ∧ K.Strong f ∧ (∀ a ∈ slice T j, ∃ n, f n = a) ∧
            Model.card N ≤ #(slice T j) + lsNumber K :=
      fun T j => (hasLSTBound_lsNumber K).2.2 (M j) (hM j) (slice T j)
    let HN : Set E → ι → Model K.τ := fun T j => Classical.choose (hH T j)
    let Hf : ∀ (T : Set E) (j : ι), Language.Embedding K.τ (HN T j).carrier (M j).carrier :=
      fun T j => Classical.choose (Classical.choose_spec (hH T j))
    have Hspec : ∀ T j, K.Mem (HN T j) ∧ K.Strong (Hf T j) ∧
        (∀ a ∈ slice T j, ∃ n, Hf T j n = a) ∧ Model.card (HN T j) ≤ #(slice T j) + lsNumber K :=
      fun T j => Classical.choose_spec (Classical.choose_spec (hH T j))
    let rng : Set E → Set E := fun T => {x | ∃ y, Hf T x.1 y = x.2}
    let next : Set E → Set E := fun T => T ∪ rng T ∪ ⋃ z ∈ rng T, R z
    let T : ℕ → Set E := fun k => Nat.rec seed (fun _ T' => next T') k
    have hTsucc : ∀ k, T (k + 1) = next (T k) := fun k => rfl
    have hslice : ∀ (T' : Set E) j, #(slice T' j) ≤ #T' := fun T' j =>
      mk_le_of_injective (f := fun a : slice T' j => (⟨⟨j, a.1⟩, a.2⟩ : T'))
        (fun a b hab => by
          have := congrArg (fun x : T' => x.1) hab
          exact Subtype.ext (eq_of_heq (Sigma.mk.inj this).2))
    have hrng : ∀ T' : Set E, #T' ≤ χ → #(rng T') ≤ χ := by
      intro T' hT'
      have hr : ∀ j, #(Set.range (Hf T' j)) ≤ χ := fun j =>
        mk_range_le.trans <| by
          have := (Hspec T' j).2.2.2
          simp only [Model.card] at this
          exact this.trans ((add_le_add ((hslice T' j).trans hT') hls).trans (add_eq_self hχ).le)
      refine (mk_le_of_surjective (f := fun p : Σ j, Set.range (Hf T' j) =>
        (⟨⟨p.1, p.2.1⟩, p.2.2⟩ : rng T')) ?_).trans (su_card_sigma (fun j => Set.range (Hf T' j)) hχ hr)
      rintro ⟨⟨j, a⟩, ha⟩
      exact ⟨⟨j, a, ha⟩, rfl⟩
    have hTc : ∀ k, #(↥(T k)) ≤ χ := by
      intro k
      induction k with
      | zero => exact hseed
      | succ k ih =>
        rw [hTsucc]
        refine su_card_union hχ (su_card_union hχ ih (hrng _ ih)) ?_
        refine (mk_biUnion_le _ _).trans ?_
        refine (mul_le_mul' (hrng _ ih) (ciSup_le' fun x => ?_)).trans (mul_eq_self hχ).le
        exact ((lt_aleph0_iff_set_finite.2 (hR x.1)).le).trans hχ
    have hmono : ∀ k j, Set.range (Hf (T k) j) ⊆ Set.range (Hf (T (k + 1)) j) := by
      rintro k j _ ⟨y, rfl⟩
      have hmem : (⟨j, Hf (T k) j y⟩ : E) ∈ T (k + 1) := by
        rw [hTsucc]; exact Or.inl (Or.inr ⟨y, rfl⟩)
      exact (Hspec (T (k + 1)) j).2.2.1 _ hmem
    choose U i hUmem hiS hrange using fun j =>
      infra_14_2_su_union K (M j) (hM j) (fun k => HN (T k) j) (fun k => Hf (T k) j)
        (fun k => (Hspec (T k) j).2.1) (fun k => hmono k j)
    have hin : ∀ k (x : E), x ∈ T k → ∃ y, i x.1 y = x.2 := by
      intro k x hx
      have h1 : x.2 ∈ Set.range (i x.1) := by
        rw [hrange x.1]
        exact Set.mem_iUnion.2 ⟨k, (Hspec (T k) x.1).2.2.1 x.2 hx⟩
      exact h1
    refine ⟨U, i, hUmem, hiS, fun x hx => hin 0 x hx, ?_, ?_⟩
    · intro j y x hx
      have hy : i j y ∈ Set.range (i j) := ⟨y, rfl⟩
      rw [hrange j] at hy
      obtain ⟨k, n, hn⟩ := Set.mem_iUnion.1 hy
      refine hin (k + 1) x ?_
      rw [hTsucc]
      exact Or.inr (Set.mem_biUnion (x := ⟨j, i j y⟩) ⟨n, hn⟩ hx)
    · intro j
      have : Model.card (U j) = #(Set.range (i j)) := by
        simp only [Model.card]; exact (mk_range_eq _ (i j).injective).symm
      rw [this, hrange j]
      refine (mk_le_of_surjective (f := fun p : Σ k, Set.range (Hf (T k) j) =>
        (⟨p.2.1, Set.mem_iUnion.2 ⟨p.1, p.2.2⟩⟩ : ↥(⋃ k, Set.range (Hf (T k) j)))) ?_).trans
        (su_card_sigma_countable (fun k => Set.range (Hf (T k) j)) hχ fun k => ?_)
      · rintro ⟨a, ha⟩
        obtain ⟨k, hk⟩ := Set.mem_iUnion.1 ha
        exact ⟨⟨k, a, hk⟩, rfl⟩
      · refine mk_range_le.trans ?_
        have := (Hspec (T k) j).2.2.2
        simp only [Model.card] at this
        exact this.trans ((add_le_add ((hslice _ j).trans (hTc k)) hls).trans (add_eq_self hχ).le)
  have infra_14_2_su_small (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
      (D : MinimalTypeData K) (hD : D.ProductAxioms) {n : ℕ}
      {L : Set (Finset (Fin n))} (γ χ κ : Cardinal.{u})
      (A : CardinalAssignment n L γ)
      (X : GeometricSystem K n L) (PX : X.IsPointed D)
      (hγ : aleph0 ≤ γ) (hls0 : lsNumber K ≤ D.lam0) (hγ0 : D.lam0 < γ)
      (hγbasis : ∀ M : PointedModel K D, K.Mem M.M → γ ≤ Model.card M.M →
        ∀ Q : Set M.M.carrier,
          (∀ F : Set M.M.carrier, F.Finite → F ⊆ Q → pointIndep D M.M M.copy F) →
          {x | InPointSet D M.M M.copy x} = PointClosureOf (pointIndep D M.M M.copy) Q →
          #Q = Model.card M.M)
      (hχ : γ ≤ χ) (hχκ : χ < κ)
      (hsmall : ∀ s, s ∈ L → A.kappa s < κ → A.kappa s ≤ χ)
      (HX : ∀ s, s ∈ L → Set (X.vertex s).carrier)
      (hcard : ∀ s (hs : s ∈ L), #(HX s hs) = A.kappa s)
      (hspanX : ∀ t, X.inP t = PointClosureOf (X.indep t)
        {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HX s hs ∧ X.le hst z = y})
      (hbasX : PX.IsBasisPartition HX) :
      ∀ t, Model.card (X.vertex t) < κ → Model.card (X.vertex t) ≤ χ := by
    classical
    intro t hlt
    by_cases hγt : γ ≤ Model.card (X.vertex t)
    swap
    · exact (le_of_lt (not_le.1 hγt)).trans hχ
    let Q : Set (X.vertex t).carrier :=
      {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HX s hs ∧ X.le hst z = y}
    have hXmem : K.Mem (X.vertex t) := X.inK t
    have hcardt : D.lam0 ≤ Model.card (X.vertex t) := hγ0.le.trans hγt
    let PM : PointedModel K D := ⟨X.vertex t, PX.copy t, PX.copy_strong t, PX.copy_delta t⟩
    have hQind : ∀ F : Set (X.vertex t).carrier, F.Finite → F ⊆ Q →
        pointIndep D (X.vertex t) (PX.copy t) F := by
      intro F hF hFQ
      refine (infra_pm_indep_map K D hD (X.vertex t) (PX.copy t) hXmem (PX.copy_strong t) hcardt
        hls0 (X.vertex Finset.univ) (PX.copy Finset.univ) (X.le (Finset.subset_univ t))
        (X.inK _) (PX.copy_strong _) (X.le_strong _) (PX.copy_comm _) F).2 ?_
      refine hbasX.2 _ (hF.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨s, hs, hst, z, hz, rfl⟩ := hFQ hy
      exact ⟨s, hs, z, hz, congrArg (fun e => e z) (X.le_trans hst (Finset.subset_univ t))⟩
    have hind : X.indep t = pointIndep D (X.vertex t) (PX.copy t) :=
      funext fun S => propext (PX.indep_eq t S)
    have hspan : {x | InPointSet D (X.vertex t) (PX.copy t) x} =
        PointClosureOf (pointIndep D (X.vertex t) (PX.copy t)) Q := by
      rw [← PX.inP_eq t, hspanX t, hind]
    have hQ : #Q = Model.card (X.vertex t) := hγbasis PM hXmem hγt Q hQind hspan
    have hlow : ∀ s (hs : s ∈ L), s ⊆ t → A.kappa s ≤ χ := by
      intro s hs hst
      have h1 : #(HX s hs) ≤ #Q :=
        mk_le_of_injective (f := fun z : HX s hs => (⟨X.le hst z, s, hs, hst, z, z.2, rfl⟩ : Q))
          (fun a b hab => Subtype.ext ((X.le hst).injective (congrArg Subtype.val hab)))
      have hk : A.kappa s < κ := by
        rw [← hcard s hs]; exact (h1.trans hQ.le).trans_lt hlt
      exact hsmall s hs hk
    rw [← hQ]
    refine (mk_le_of_surjective (f := fun p : Σ s : {s : Finset (Fin n) // s ⊆ t ∧ s ∈ L},
        HX s.1 s.2.2 => (⟨X.le p.1.2.1 p.2.1, p.1.1, p.1.2.2, p.1.2.1, p.2.1, p.2.2, rfl⟩ : Q))
        ?_).trans (su_card_sigma (fun s : {s : Finset (Fin n) // s ⊆ t ∧ s ∈ L} => HX s.1 s.2.2)
        (hγ.trans hχ) fun s => (hcard s.1 s.2.2).le.trans (hlow s.1 s.2.2 s.2.1))
    rintro ⟨_, s, hs, hst, z, hz, rfl⟩
    exact ⟨⟨⟨s, hst, hs⟩, z, hz⟩, rfl⟩
  classical
  have hχ0 : aleph0 ≤ χ := hγ.trans hχ
  have hlsχ : lsNumber K ≤ χ := hls0.trans (hγ0.le.trans hχ)
  have hlam : D.lam0 ≤ χ := hγ0.le.trans hχ
  have hsmX := infra_14_2_su_small K D hD γ χ κ A X PX hγ hls0 hγ0 hγbasis hχ hχκ hsmall
    HX (fun s hs => (hcard s hs).1) hspanX hbasX
  have hsmY := infra_14_2_su_small K D hD γ χ κ A Y PY hγ hls0 hγ0 hγbasis hχ hχκ hsmall
    HY (fun s hs => (hcard s hs).2) hspanY hbasY
  -- requests at one vertex
  have hreqXt : ∀ t, #(reqX t) ≤ χ := fun t =>
    (mk_le_of_injective (f := fun x : reqX t => (⟨t, x⟩ : Σ t, {x // x ∈ reqX t}))
      (fun a b hab => by simpa using hab)).trans hreqX
  have hreqYt : ∀ t, #(reqY t) ≤ χ := fun t =>
    (mk_le_of_injective (f := fun x : reqY t => (⟨t, x⟩ : Σ t, {x // x ∈ reqY t}))
      (fun a b hab => by simpa using hab)).trans hreqY
  -- fresh coordinates outside all requests ("There are enough coordinates since |H_s±| = κ
  -- and the old piece has size at most χ < κ")
  have hfresh : ∀ {β : Type u} (H R : Set β), #H = κ → #R ≤ χ →
      ∃ F : Set β, F ⊆ H ∧ #F = χ ∧ Disjoint F R := by
    intro β H R hH hR
    have hdiff : χ ≤ #(↥(H \ R)) := by
      by_contra hlt
      push Not at hlt
      have h1 : #H ≤ #(↥((H \ R) ∪ R)) :=
        mk_le_mk_of_subset (fun x hx => by by_cases h : x ∈ R <;> simp [hx, h])
      have h2 := h1.trans (su_card_union hχ0 hlt.le hR)
      rw [hH] at h2
      exact absurd hχκ (not_lt.2 h2)
    obtain ⟨F, hF, hFc⟩ := Cardinal.le_mk_iff_exists_subset.mp hdiff
    exact ⟨F, hF.trans Set.sdiff_subset, hFc,
      Set.disjoint_left.2 fun a ha har => (hF ha).2 har⟩
  let FX : ∀ t, Set (X.vertex t).carrier := fun t =>
    if h : t ∈ L ∧ A.kappa t = κ then
      Classical.choose (hfresh (HX t h.1) (reqX t) ((hcard t h.1).1.trans h.2) (hreqXt t))
    else ∅
  let FY : ∀ t, Set (Y.vertex t).carrier := fun t =>
    if h : t ∈ L ∧ A.kappa t = κ then
      Classical.choose (hfresh (HY t h.1) (reqY t) ((hcard t h.1).2.trans h.2) (hreqYt t))
    else ∅
  have hFX : ∀ t (h : t ∈ L ∧ A.kappa t = κ),
      FX t ⊆ HX t h.1 ∧ #(FX t) = χ ∧ Disjoint (FX t) (reqX t) := by
    intro t h
    simp only [FX, dite_eq_left h]
    exact Classical.choose_spec (hfresh (HX t h.1) (reqX t) ((hcard t h.1).1.trans h.2) (hreqXt t))
  have hFY : ∀ t (h : t ∈ L ∧ A.kappa t = κ),
      FY t ⊆ HY t h.1 ∧ #(FY t) = χ ∧ Disjoint (FY t) (reqY t) := by
    intro t h
    simp only [FY, dite_eq_left h]
    exact Classical.choose_spec (hfresh (HY t h.1) (reqY t) ((hcard t h.1).2.trans h.2) (hreqYt t))
  have hFXc : ∀ t, #(FX t) ≤ χ := by
    intro t
    by_cases h : t ∈ L ∧ A.kappa t = κ
    · exact (hFX t h).2.1.le
    · simp only [FX, dite_eq_right h]; simp
  have hFYc : ∀ t, #(FY t) ≤ χ := by
    intro t
    by_cases h : t ∈ L ∧ A.kappa t = κ
    · exact (hFY t h).2.1.le
    · simp only [FY, dite_eq_right h]; simp
  -- the seed: requests, the point, retained smaller vertices, nongrowing pieces, fresh coordinates
  let seedX : ∀ t, Set (X.vertex t).carrier := fun t =>
    reqX t ∪ Set.range (PX.copy t) ∪ {_a | Model.card (X.vertex t) < κ} ∪ FX t ∪
      {a | ∃ hs : t ∈ L, A.kappa t < κ ∧ a ∈ HX t hs}
  let seedY : ∀ t, Set (Y.vertex t).carrier := fun t =>
    reqY t ∪ Set.range (PY.copy t) ∪ {_a | Model.card (Y.vertex t) < κ} ∪ FY t ∪
      {a | ∃ hs : t ∈ L, A.kappa t < κ ∧ a ∈ HY t hs}
  have hcopyc : ∀ {N : Model K.τ} (c : Language.Embedding K.τ D.M0.carrier N.carrier),
      #(Set.range c) ≤ χ := fun c =>
    mk_range_le.trans (by simpa [Model.card] using (D.card_eq.trans_le hlam))
  have hseedXc : ∀ t, #(seedX t) ≤ χ := by
    intro t
    refine su_card_union hχ0 (su_card_union hχ0 (su_card_union hχ0
      (su_card_union hχ0 (hreqXt t) (hcopyc _)) ?_) (hFXc t)) ?_
    · by_cases hlt : Model.card (X.vertex t) < κ
      · rw [show {_a : (X.vertex t).carrier | Model.card (X.vertex t) < κ} = Set.univ from
          Set.eq_univ_of_forall fun _ => hlt, mk_univ]
        simpa [Model.card] using hsmX t hlt
      · simp [hlt]
    · by_cases hs : t ∈ L ∧ A.kappa t < κ
      · refine (mk_le_mk_of_subset (t := HX t hs.1) ?_).trans
          (((hcard t hs.1).1).le.trans (hsmall t hs.1 hs.2))
        rintro a ⟨hs', -, ha⟩
        exact ha
      · have : {a : (X.vertex t).carrier | ∃ hs : t ∈ L, A.kappa t < κ ∧ a ∈ HX t hs} = ∅ := by
          ext a; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨hs', hk, -⟩; exact hs ⟨hs', hk⟩
        rw [this]; simp
  have hseedYc : ∀ t, #(seedY t) ≤ χ := by
    intro t
    refine su_card_union hχ0 (su_card_union hχ0 (su_card_union hχ0
      (su_card_union hχ0 (hreqYt t) (hcopyc _)) ?_) (hFYc t)) ?_
    · by_cases hlt : Model.card (Y.vertex t) < κ
      · rw [show {_a : (Y.vertex t).carrier | Model.card (Y.vertex t) < κ} = Set.univ from
          Set.eq_univ_of_forall fun _ => hlt, mk_univ]
        simpa [Model.card] using hsmY t hlt
      · simp [hlt]
    · by_cases hs : t ∈ L ∧ A.kappa t < κ
      · refine (mk_le_mk_of_subset (t := HY t hs.1) ?_).trans
          (((hcard t hs.1).2).le.trans (hsmall t hs.1 hs.2))
        rintro a ⟨hs', -, ha⟩
        exact ha
      · have : {a : (Y.vertex t).carrier | ∃ hs : t ∈ L, A.kappa t < κ ∧ a ∈ HY t hs} = ∅ := by
          ext a; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨hs', hk, -⟩; exact hs ⟨hs', hk⟩
        rw [this]; simp
  -- both sides at all vertices
  let M : Finset (Fin n) ⊕ Finset (Fin n) → Model K.τ := Sum.elim X.vertex Y.vertex
  let E := Σ j, (M j).carrier
  let inX : ∀ t, (X.vertex t).carrier → E := fun t a => ⟨Sum.inl t, a⟩
  let inY : ∀ t, (Y.vertex t).carrier → E := fun t b => ⟨Sum.inr t, b⟩
  let seed : Set E := Set.range (fun p : Σ t, seedX t => inX p.1 p.2.1) ∪
    Set.range (fun p : Σ t, seedY t => inY p.1 p.2.1)
  have hseed : #seed ≤ χ :=
    su_card_union hχ0 (mk_range_le.trans (su_card_sigma seedX hχ0 hseedXc))
      (mk_range_le.trans (su_card_sigma seedY hχ0 hseedYc))
  -- finite supports ("choose a finite support for it from the union of the global basis pieces
  -- below that vertex")
  have hsuppX : ∀ t (a : (X.vertex t).carrier), a ∈ X.inP t → ∃ F : Set (X.vertex t).carrier,
      F ⊆ {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HX s hs ∧ X.le hst z = y} ∧
        F.Finite ∧ InFiniteClosure (X.indep t) F a := by
    intro t a ha
    rw [hspanX t] at ha
    exact ha.2
  have hsuppY : ∀ t (b : (Y.vertex t).carrier), b ∈ Y.inP t → ∃ F : Set (Y.vertex t).carrier,
      F ⊆ {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HY s hs ∧ Y.le hst z = y} ∧
        F.Finite ∧ InFiniteClosure (Y.indep t) F b := by
    intro t b hb
    rw [hspanY t] at hb
    exact hb.2
  let SX : ∀ t, (X.vertex t).carrier → Set (X.vertex t).carrier := fun t a =>
    if ha : a ∈ X.inP t then Classical.choose (hsuppX t a ha) else ∅
  let SY : ∀ t, (Y.vertex t).carrier → Set (Y.vertex t).carrier := fun t b =>
    if hb : b ∈ Y.inP t then Classical.choose (hsuppY t b hb) else ∅
  have hSXfin : ∀ t a, (SX t a).Finite := by
    intro t a
    by_cases ha : a ∈ X.inP t
    · simp only [SX, dite_eq_left ha]; exact (Classical.choose_spec (hsuppX t a ha)).2.1
    · simp only [SX, dite_eq_right ha]; exact Set.finite_empty
  have hSYfin : ∀ t b, (SY t b).Finite := by
    intro t b
    by_cases hb : b ∈ Y.inP t
    · simp only [SY, dite_eq_left hb]; exact (Classical.choose_spec (hsuppY t b hb)).2.1
    · simp only [SY, dite_eq_right hb]; exact Set.finite_empty
  -- the request rule: inclusions, `h_t` and its inverse, supports
  let RX : ∀ t, (X.vertex t).carrier → Set E := fun t a =>
    Set.range (fun p : {t' : Finset (Fin n) // t ⊆ t'} => inX p.1 (X.le p.2 a)) ∪
      Set.range (fun ht : t ≠ Finset.univ => inY t (h.onFace t ht a)) ∪
      ⋃ (s : {s : Finset (Fin n) // s ⊆ t}) (hs : s.1 ∈ L),
        inX s.1 '' (HX s.1 hs ∩ X.le s.2 ⁻¹' SX t a)
  let RY : ∀ t, (Y.vertex t).carrier → Set E := fun t b =>
    Set.range (fun p : {t' : Finset (Fin n) // t ⊆ t'} => inY p.1 (Y.le p.2 b)) ∪
      Set.range (fun ht : t ≠ Finset.univ => inX t ((h.onFace t ht).symm b)) ∪
      ⋃ (s : {s : Finset (Fin n) // s ⊆ t}) (hs : s.1 ∈ L),
        inY s.1 '' (HY s.1 hs ∩ Y.le s.2 ⁻¹' SY t b)
  let R : E → Set E := fun x => match x with
    | ⟨Sum.inl t, a⟩ => RX t a
    | ⟨Sum.inr t, b⟩ => RY t b
  have hRfin : ∀ x, (R x).Finite := by
    rintro ⟨j | j, a⟩
    · refine ((Set.finite_range _).union (Set.finite_range _)).union ?_
      refine Set.finite_iUnion fun s => Set.finite_iUnion fun hs => ?_
      refine Set.Finite.image _ ((hSXfin j a).preimage ?_ |>.subset Set.inter_subset_right)
      exact (X.le s.2).injective.injOn
    · refine ((Set.finite_range _).union (Set.finite_range _)).union ?_
      refine Set.finite_iUnion fun s => Set.finite_iUnion fun hs => ?_
      refine Set.Finite.image _ ((hSYfin j a).preimage ?_ |>.subset Set.inter_subset_right)
      exact (Y.le s.2).injective.injOn
  obtain ⟨UU, iU, hUmem, hiU, hcov, hclosed, hUcard⟩ :=
    infra_14_2_su_ls_closure K M (fun j => by cases j <;> simp [M, X.inK, Y.inK]) χ hχ0 hlsχ
      R hRfin seed hseed
  let iX : ∀ t, Language.Embedding K.τ (UU (Sum.inl t)).carrier (X.vertex t).carrier :=
    fun t => iU (Sum.inl t)
  let iY : ∀ t, Language.Embedding K.τ (UU (Sum.inr t)).carrier (Y.vertex t).carrier :=
    fun t => iU (Sum.inr t)
  have hseedX : ∀ t a, a ∈ seedX t → a ∈ Set.range (iX t) := by
    intro t a ha
    obtain ⟨y, hy⟩ := hcov (inX t a) (Or.inl ⟨⟨t, a, ha⟩, rfl⟩)
    exact ⟨y, hy⟩
  have hseedY : ∀ t b, b ∈ seedY t → b ∈ Set.range (iY t) := by
    intro t b hb
    obtain ⟨y, hy⟩ := hcov (inY t b) (Or.inr ⟨⟨t, b, hb⟩, rfl⟩)
    exact ⟨y, hy⟩
  have hRX : ∀ t (y : (UU (Sum.inl t)).carrier), ∀ x ∈ RX t (iX t y),
      ∃ y', iU x.1 y' = x.2 := fun t y => hclosed (Sum.inl t) y
  have hRY : ∀ t (y : (UU (Sum.inr t)).carrier), ∀ x ∈ RY t (iY t y),
      ∃ y', iU x.1 y' = x.2 := fun t y => hclosed (Sum.inr t) y
  -- closure properties on each side
  have hleX : ∀ {s t : Finset (Fin n)} (hst : s ⊆ t) (y : (UU (Sum.inl s)).carrier),
      X.le hst (iX s y) ∈ Set.range (iX t) := by
    intro s t hst y
    obtain ⟨y', hy'⟩ := hRX s y (inX t (X.le hst (iX s y)))
      (Or.inl (Or.inl ⟨⟨t, hst⟩, rfl⟩))
    exact ⟨y', hy'⟩
  have hleY : ∀ {s t : Finset (Fin n)} (hst : s ⊆ t) (y : (UU (Sum.inr s)).carrier),
      Y.le hst (iY s y) ∈ Set.range (iY t) := by
    intro s t hst y
    obtain ⟨y', hy'⟩ := hRY s y (inY t (Y.le hst (iY s y)))
      (Or.inl (Or.inl ⟨⟨t, hst⟩, rfl⟩))
    exact ⟨y', hy'⟩
  have hsuppUX : ∀ t (y : (UU (Sum.inl t)).carrier), iX t y ∈ X.inP t →
      InClosure (X.indep t)
        {w | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HX s hs ∧ z ∈ Set.range (iX s) ∧
          X.le hst z = w} (iX t y) := by
    intro t y hy
    have hspec := Classical.choose_spec (hsuppX t (iX t y) hy)
    have hSX : SX t (iX t y) = Classical.choose (hsuppX t (iX t y) hy) := by
      simp only [SX, dite_eq_left hy]
    refine ⟨SX t (iX t y), ?_, hSXfin t _, hSX ▸ hspec.2.2⟩
    intro w hw
    obtain ⟨s, hs, hst, z, hz, rfl⟩ := hspec.1 (hSX ▸ hw)
    obtain ⟨y', hy'⟩ := hRX t y (inX s z) (Or.inr (Set.mem_iUnion.2 ⟨⟨s, hst⟩,
      Set.mem_iUnion.2 ⟨hs, ⟨z, ⟨hz, hw⟩, rfl⟩⟩⟩))
    exact ⟨s, hs, hst, z, hz, ⟨y', hy'⟩, rfl⟩
  have hsuppUY : ∀ t (y : (UU (Sum.inr t)).carrier), iY t y ∈ Y.inP t →
      InClosure (Y.indep t)
        {w | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HY s hs ∧ z ∈ Set.range (iY s) ∧
          Y.le hst z = w} (iY t y) := by
    intro t y hy
    have hspec := Classical.choose_spec (hsuppY t (iY t y) hy)
    have hSY : SY t (iY t y) = Classical.choose (hsuppY t (iY t y) hy) := by
      simp only [SY, dite_eq_left hy]
    refine ⟨SY t (iY t y), ?_, hSYfin t _, hSY ▸ hspec.2.2⟩
    intro w hw
    obtain ⟨s, hs, hst, z, hz, rfl⟩ := hspec.1 (hSY ▸ hw)
    obtain ⟨y', hy'⟩ := hRY t y (inY s z) (Or.inr (Set.mem_iUnion.2 ⟨⟨s, hst⟩,
      Set.mem_iUnion.2 ⟨hs, ⟨z, ⟨hz, hw⟩, rfl⟩⟩⟩))
    exact ⟨s, hs, hst, z, hz, ⟨y', hy'⟩, rfl⟩
  have hcopyX : ∀ t a, PX.copy t a ∈ Set.range (iX t) := fun t a =>
    hseedX t _ (Or.inl (Or.inl (Or.inl (Or.inr ⟨a, rfl⟩))))
  have hcopyY : ∀ t a, PY.copy t a ∈ Set.range (iY t) := fun t a =>
    hseedY t _ (Or.inl (Or.inl (Or.inl (Or.inr ⟨a, rfl⟩))))
  -- the root subcubes are above the fixed-diagram threshold: their seeds contain the whole root
  -- piece (if it does not grow) or χ fresh coordinates (aec.tex 5188 "Choose it ... above all
  -- fixed point and single-model thresholds")
  have hL0 : (∅ : Finset (Fin n)) ∈ L := X.admissible.empty_mem
  have hseedγX : γ ≤ #(seedX ∅) := by
    by_cases hk : A.kappa ∅ = κ
    · refine hχ.trans ((hFX ∅ ⟨hL0, hk⟩).2.1.symm.le.trans (mk_le_mk_of_subset ?_))
      intro a ha; exact Or.inl (Or.inr ha)
    · have hlt : A.kappa ∅ < κ := lt_of_le_of_ne (hmax ∅ hL0) hk
      refine (A.lower ∅ hL0).trans ((hcard ∅ hL0).1.symm.le.trans (mk_le_mk_of_subset ?_))
      intro a ha; exact Or.inr ⟨hL0, hlt, ha⟩
  have hseedγY : γ ≤ #(seedY ∅) := by
    by_cases hk : A.kappa ∅ = κ
    · refine hχ.trans ((hFY ∅ ⟨hL0, hk⟩).2.1.symm.le.trans (mk_le_mk_of_subset ?_))
      intro a ha; exact Or.inl (Or.inr ha)
    · have hlt : A.kappa ∅ < κ := lt_of_le_of_ne (hmax ∅ hL0) hk
      refine (A.lower ∅ hL0).trans ((hcard ∅ hL0).2.symm.le.trans (mk_le_mk_of_subset ?_))
      intro a ha; exact Or.inr ⟨hL0, hlt, ha⟩
  have hUbigX : D.diagramBound ≤ Model.card (UU (Sum.inl ∅)) := by
    refine hγΔ.trans (hseedγX.trans ((mk_le_mk_of_subset fun a ha => hseedX ∅ a ha).trans ?_))
    exact mk_range_le
  have hUbigY : D.diagramBound ≤ Model.card (UU (Sum.inr ∅)) := by
    refine hγΔ.trans (hseedγY.trans ((mk_le_mk_of_subset fun a ha => hseedY ∅ a ha).trans ?_))
    exact mk_range_le
  obtain ⟨UX, PUX, intoX, hptX, hrangeX, hpieceX, hkeepX⟩ :=
    infra_14_2_su_system K D hD hls0 X PX HX hbasX (fun t => UU (Sum.inl t)) iX
      (fun t => hUmem _) (fun t => hiU _) hUbigX hleX hcopyX hsuppUX
  obtain ⟨UY, PUY, intoY, hptY, hrangeY, hpieceY, hkeepY⟩ :=
    infra_14_2_su_system K D hD hls0 Y PY HY hbasY (fun t => UU (Sum.inr t)) iY
      (fun t => hUmem _) (fun t => hiU _) hUbigY hleY hcopyY hsuppUY
  have hcardX : ∀ t, #(Set.range (iX t)) ≤ χ := fun t =>
    mk_range_le.trans (by simpa [Model.card] using hUcard (Sum.inl t))
  have hcardY : ∀ t, #(Set.range (iY t)) ≤ χ := fun t =>
    mk_range_le.trans (by simpa [Model.card] using hUcard (Sum.inr t))
  refine ⟨UX, UY, PUX, PUY, intoX, intoY, ?_, ?_, hptX, hptY, fun t => (intoX.onVertex t).injective,
    fun t => (intoY.onVertex t).injective, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    refine ⟨(hpieceX s hs).trans ?_, (hpieceY s hs).trans ?_⟩
    · erw [hrangeX s]
    · erw [hrangeY s]
  · intro t
    have eX := Cardinal.mk_range_eq (intoX.onVertex t) (intoX.onVertex t).injective
    have eY := Cardinal.mk_range_eq (intoY.onVertex t) (intoY.onVertex t).injective
    have bX : #(Set.range (intoX.onVertex t)) ≤ χ := by erw [hrangeX t]; exact hcardX t
    have bY : #(Set.range (intoY.onVertex t)) ≤ χ := by erw [hrangeY t]; exact hcardY t
    exact ⟨by simpa [Model.card, eX] using bX, by simpa [Model.card, eY] using bY⟩
  · intro t x hx
    change x ∈ Set.range (intoX.onVertex t)
    erw [hrangeX t]
    exact hseedX t x (Or.inl (Or.inl (Or.inl (Or.inl hx))))
  · intro t y hy
    change y ∈ Set.range (intoY.onVertex t)
    erw [hrangeY t]
    exact hseedY t y (Or.inl (Or.inl (Or.inl (Or.inl hy))))
  · intro t hlt x
    change x ∈ Set.range (intoX.onVertex t)
    erw [hrangeX t]
    exact hseedX t x (Or.inl (Or.inl (Or.inr hlt)))
  · intro t hlt y
    change y ∈ Set.range (intoY.onVertex t)
    erw [hrangeY t]
    exact hseedY t y (Or.inl (Or.inl (Or.inr hlt)))
  · intro s hs
    refine ⟨(hpieceX s hs).trans_subset Set.inter_subset_left,
      (hpieceY s hs).trans_subset Set.inter_subset_left, ?_, ?_⟩
    · intro hk
      rw [hpieceX s hs, hpieceY s hs]
      exact ⟨Set.inter_eq_left.2 fun a ha => hseedX s a (Or.inr ⟨hs, hk, ha⟩),
        Set.inter_eq_left.2 fun b hb => hseedY s b (Or.inr ⟨hs, hk, hb⟩)⟩
    · intro hk
      have hsk : s ∈ L ∧ A.kappa s = κ := ⟨hs, hk⟩
      have eX : #(UX.piece s hs) = #(↥(HX s hs ∩ Set.range (iX s))) := by
        rw [← hpieceX s hs]; exact (mk_image_eq (intoX.onVertex s).injective).symm
      have eY : #(UY.piece s hs) = #(↥(HY s hs ∩ Set.range (iY s))) := by
        rw [← hpieceY s hs]; exact (mk_image_eq (intoY.onVertex s).injective).symm
      refine ⟨eX ▸ le_antisymm ((mk_le_mk_of_subset Set.inter_subset_right).trans (hcardX s)) ?_,
        eY ▸ le_antisymm ((mk_le_mk_of_subset Set.inter_subset_right).trans (hcardY s)) ?_⟩
      · rw [← (hFX s hsk).2.1]
        exact mk_le_mk_of_subset fun a ha =>
          ⟨(hFX s hsk).1 ha, hseedX s a (Or.inl (Or.inr ha))⟩
      · rw [← (hFY s hsk).2.1]
        exact mk_le_mk_of_subset fun b hb =>
          ⟨(hFY s hsk).1 hb, hseedY s b (Or.inl (Or.inr hb))⟩
  · intro s ht
    erw [hrangeX s, hrangeY s]
    ext b
    constructor
    · rintro ⟨a, ⟨y, rfl⟩, rfl⟩
      obtain ⟨y', hy'⟩ := hRX s y (inY s (h.onFace s ht (iX s y))) (Or.inl (Or.inr ⟨ht, rfl⟩))
      exact ⟨y', hy'⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨y', hy'⟩ := hRY s y (inX s ((h.onFace s ht).symm (iY s y)))
        (Or.inl (Or.inr ⟨ht, rfl⟩))
      refine ⟨iX s y', ⟨y', rfl⟩, ?_⟩
      change h.onFace s ht (iX s y') = iY s y
      rw [show iX s y' = (h.onFace s ht).symm (iY s y) from hy']
      exact (h.onFace s ht).apply_symm_apply _
  · intro OldX OldY POX POY oldX oldY hpX hpY _ _ _ _ hreqOX hreqOY
    have hsubX : ∀ t, Set.range (oldX.onVertex t) ⊆ Set.range (iX t) := fun t x hx =>
      hseedX t x (Or.inl (Or.inl (Or.inl (Or.inl (hreqOX t x hx)))))
    have hsubY : ∀ t, Set.range (oldY.onVertex t) ⊆ Set.range (iY t) := fun t y hy =>
      hseedY t y (Or.inl (Or.inl (Or.inl (Or.inl (hreqOY t y hy)))))
    obtain ⟨keepX, hkX, hcX⟩ := hkeepX OldX POX oldX hpX hsubX
    obtain ⟨keepY, hkY, hcY⟩ := hkeepY OldY POY oldY hpY hsubY
    refine ⟨keepX, keepY, hkX, hkY, hcX, hcY, ?_⟩
    intro s hs hk
    have hsk : s ∈ L ∧ A.kappa s = κ := ⟨hs, hk⟩
    refine ⟨FX s, FY s, (hFX s hsk).2.1, (hFY s hsk).2.1, ?_, ?_, ?_, ?_⟩
    · erw [hpieceX s hs]
      exact fun a ha => ⟨(hFX s hsk).1 ha, hseedX s a (Or.inl (Or.inr ha))⟩
    · erw [hpieceY s hs]
      exact fun b hb => ⟨(hFY s hsk).1 hb, hseedY s b (Or.inl (Or.inr hb))⟩
    · intro a ha b hb
      exact Set.disjoint_left.1 (hFX s hsk).2.2 ha (hb ▸ hreqOX s _ ⟨b, rfl⟩)
    · intro a ha b hb
      exact Set.disjoint_left.1 (hFY s hsk).2.2 ha (hb ▸ hreqOY s _ ⟨b, rfl⟩)

end
end AEC
end
