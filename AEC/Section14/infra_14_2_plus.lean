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
    (htop : Finset.univ ∈ L) (hγ : aleph0 ≤ γ)
    (hmax : ∀ s, s ∈ L → A.kappa s ≤ κ) (hreach : ∃ s, s ∈ L ∧ A.kappa s = κ)
    (HX : ∀ s, s ∈ L → Set (X.vertex s).carrier)
    (hcardX : ∀ s (hs : s ∈ L), #(HX s hs) = A.kappa s)
    (hspanX : ∀ t, X.inP t = PointClosureOf (X.indep t)
      {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HX s hs ∧ X.le hst z = y}) :
    ∃ HY : ∀ s, s ∈ L → Set (Y.vertex s).carrier,
      (∀ s (hs : s ∈ L), #(HY s hs) = A.kappa s) ∧
      (∀ t, Y.inP t = PointClosureOf (Y.indep t)
        {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HY s hs ∧ Y.le hst z = y}) ∧
      ∀ s (hs : s ∈ L) (ht : s ≠ Finset.univ),
        (h.onFace s ht).toEmbedding '' HX s hs = HY s hs := by
  classical
  -- spanning set of the top: every piece of `Y`, read in the vertex `s`
  let Tset : ∀ s : Finset (Fin n), Set (Y.vertex s).carrier := fun s =>
    {y | ∃ r, ∃ hr : r ∈ L, ∃ z, z ∈ Y.piece r hr ∧ ∃ hrs : r ⊆ s, Y.le hrs z = y}
  let HY : ∀ s, s ∈ L → Set (Y.vertex s).carrier := fun s hs =>
    if hsu : s = Finset.univ then Tset s else (h.onFace s hsu).toEmbedding '' HX s hs
  have hHYne : ∀ s (hs : s ∈ L) (hsu : s ≠ Finset.univ),
      HY s hs = (h.onFace s hsu).toEmbedding '' HX s hs := fun s hs hsu => by
    simp [HY, hsu]
  have hHYtop : HY Finset.univ htop = Tset Finset.univ := by simp [HY]
  have hκY : ∀ s (hs : s ∈ L), #(Y.piece s hs) = A.kappa s := fun s hs => by
    rw [Y.piece_card]; exact (hassign s hs).2
  refine ⟨HY, ?_, ?_, ?_⟩
  · -- cardinalities
    intro s hs
    by_cases hsu : s = Finset.univ
    · subst hsu
      rw [hHYtop]
      apply le_antisymm
      · -- `Tset univ` is covered by the finitely many pieces, each of size at most `κ_univ`
        let F : (Σ r : ↥L, ↥(Y.piece r.1 r.2)) → (Y.vertex Finset.univ).carrier :=
          fun p => Y.le (Finset.subset_univ p.1.1) p.2.1
        have hsub : Tset Finset.univ ⊆ Set.range F := by
          rintro y ⟨r, hr, z, hz, hrs, rfl⟩
          exact ⟨⟨⟨r, hr⟩, ⟨z, hz⟩⟩, rfl⟩
        have hinf : aleph0 ≤ A.kappa Finset.univ := hγ.trans (A.lower _ htop)
        calc #(Tset Finset.univ) ≤ #(Set.range F) := Cardinal.mk_le_mk_of_subset hsub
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
      · -- the top piece itself sits in `Tset univ`
        have hsub : Y.le (Finset.subset_univ Finset.univ) '' Y.piece Finset.univ htop ⊆
            Tset Finset.univ := by
          rintro _ ⟨z, hz, rfl⟩
          exact ⟨Finset.univ, htop, z, hz, Finset.subset_univ _, rfl⟩
        calc A.kappa Finset.univ = #(Y.piece Finset.univ htop) := (hκY _ _).symm
          _ = #(Y.le (Finset.subset_univ Finset.univ) '' Y.piece Finset.univ htop) :=
              (Cardinal.mk_image_eq (Y.le _).injective).symm
          _ ≤ #(Tset Finset.univ) := Cardinal.mk_le_mk_of_subset hsub
    · rw [hHYne s hs hsu, Cardinal.mk_image_eq (h.onFace s hsu).toEmbedding.injective]
      exact hcardX s hs
  · -- span identities
    intro t
    apply le_antisymm _ (plus142_closure_sub_inP PY t _)
    by_cases ht : t = Finset.univ
    · subst ht
      rw [Y.span Finset.univ]
      apply plus142_pointClosure_mono
      rintro _ ⟨s, hs, hst, z, hz, rfl⟩
      refine ⟨Finset.univ, htop, Finset.Subset.refl _, Y.le hst z, ?_, ?_⟩
      · rw [hHYtop]; exact ⟨s, hs, z, hz, hst, rfl⟩
      · rw [Y.le_refl]; rfl
    · -- transport the minus-side span identity by `h_t`
      intro x hx
      set e := h.onFace t ht with he
      have hcomm : ∀ a, e (PX.copy t a) = PY.copy t a := fun a => hpt t ht a
      have hcomm' : ∀ a, e.symm (PY.copy t a) = PX.copy t a := fun a => by
        rw [← hcomm a]; exact e.symm_apply_apply _
      have hx' : e.symm x ∈ X.inP t := by
        rw [PX.inP_eq]
        rw [PY.inP_eq] at hx
        exact plus142_inPointSet_iso D e.symm hcomm' hx
      rw [hspanX t] at hx'
      have hind : ∀ S, X.indep t S ↔ Y.indep t (e.toEquiv '' S) := fun S => by
        rw [PX.indep_eq, PY.indep_eq]
        exact plus142_pointIndep_iso D e hcomm S
      have h1 := plus142_pointClosure_image e.toEquiv hind _ ⟨_, hx', rfl⟩
      have hex : e.toEquiv (e.symm x) = x := e.apply_symm_apply x
      rw [hex] at h1
      refine plus142_pointClosure_mono ?_ h1
      rintro _ ⟨_, ⟨s, hs, hst, z, hz, rfl⟩, rfl⟩
      have hsu : s ≠ Finset.univ := by
        rintro rfl; exact ht (Finset.univ_subset_iff.1 hst)
      refine ⟨s, hs, hst, h.onFace s hsu z, ?_, ?_⟩
      · rw [hHYne s hs hsu]; exact ⟨z, hz, rfl⟩
      · have := congrArg (fun F => F z) (h.comm s t hsu ht hst)
        simp only [Language.Embedding.comp_apply, Language.Equiv.coe_toEmbedding] at this
        rw [he]
        exact this.symm
  · intro s hs ht
    rw [hHYne s hs ht]

end
end AEC
