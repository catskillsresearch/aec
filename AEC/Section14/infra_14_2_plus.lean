module

public import AEC.Section14.ResultsSupport

/-!
- result: Lemma 14.2 (Choosing subcubes with prescribed supports)
- source: AEC/Section14/text.md:38
- step: For each proper active s, the isomorphism $ h_{s} $ takes its lower span onto the corresponding lower span on the plus side, since it agrees with the prescribed maps on every lower vertex.
- excerpt: Proof. Choose the pieces on the minus side. For each proper active s, the isomorphism $ h_{s} $ takes its lower span onto the corresponding lower span on the plus side, since it agrees with the prescribed maps on every lower vertex. Thus $ h_{s} [H_{s^{−}}] $ is a relative basis at s. By Lemma 11.4, these relative bases assemble in the plus system. Complete them by a relative basis at its top. Their cardinalities have the required values because relative rank is invariant under isomorphism. This gives the claimed partitions.
-/

@[expose] public section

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
theorem plus142_inPointSet_iso {K : AbstractElementaryClass.{u}} (D : MinimalData K)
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
theorem plus142_finiteIndependent_iso {K : AbstractElementaryClass.{u}} (D : MinimalData K)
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
theorem plus142_pointIndep_iso {K : AbstractElementaryClass.{u}} (D : MinimalData K)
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
theorem plus142_closure_sub_inP {K : AbstractElementaryClass.{u}} {D : MinimalData K} {n : ℕ}
    {L : Set (Finset (Fin n))} {X : GeometricSystem K n L} (PX : X.IsPointed D)
    (t : Finset (Fin n)) (S : Set (X.vertex t).carrier) :
    PointClosureOf (X.indep t) S ⊆ X.inP t := by
  rintro x ⟨h1, -⟩
  rw [PX.inP_eq]
  obtain ⟨ys, hys, hmem⟩ := (PX.indep_eq t {x}).1 h1
  exact hys.inP x ((hmem x).1 rfl)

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
theorem infra_14_2_plus (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ}
    {L : Set (Finset (Fin n))} (γ κ : Cardinal.{u})
    (A : CardinalAssignment n L γ)
    (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
    (h : PrescribedBoundaryIso K X Y) (hpt : h.IsPointed PX PY)
    (hassign : ∀ s (hs : s ∈ L),
      X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s)
    (htop : Finset.univ ∈ L) (hγ : aleph0 ≤ γ) (hls0 : ls K ≤ D.lam0)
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
  sorry

end
end AEC
