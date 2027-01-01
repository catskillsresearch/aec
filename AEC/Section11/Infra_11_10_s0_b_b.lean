module

public import AEC.Section11.Infra_11_10_s0_b_a
public import AEC.Section11.Infra_11_4_a
public import AEC.Section11.Infra_11_11_a_b_a
public import AEC.Section11.Infra_11_5_b
public import AEC.Section11.TiledRich

@[expose] public section
/-! ### From infra_11_10_tb_exchange -/
section
/-!
- result: Claim 11.10, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:627
- step: exchange of chosen basis pieces: the image of any witnessing partition of X, with the complementary pieces of Y over X, is a witnessing partition of Y.
- excerpt: aec.tex 4494 "Extend chosen basis pieces at every step."; aec.tex 4356 (Lemma 11.4) "Replacing H_s by any basis of the same flat over its lower span" (4360).
- note: stub (Dec 14), REPAIR OF STUB DECOMPOSITION: split of `infra_11_10_tb_build` into its smallest steps; no hypothesis beyond `infra_11_10_tb_build`'s own. This is what lets the marked tuples of a transported witness stay fresh over the node: the return isomorphism need not carry the named pieces of V onto those of X, only onto another witnessing partition of X.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Exchange of chosen basis pieces (aec.tex 4494, Lemma 11.4): for a pointed arrow `g : X → Y`
with complementary pieces `extra` and any witnessing partition `R` of `X`, the pieces
`g(R_s) ∪ extra_s` form a witnessing partition of `Y`, and `g(R_s)` misses `extra_s`. -/
theorem infra_11_10_tb_exchange (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    {D : MinimalTypeData K} (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L} (PX : X.IsPointed D)
    (PY : Y.IsPointed D) (g : GeometricArrow K X Y) (hg : g.IsPointed PX PY)
    (extra : ∀ s, s ∈ L → Set (Y.vertex s).carrier) (hpe : IsPieceExtension g extra)
    (R : ∀ s, s ∈ L → Set (X.vertex s).carrier) (hR : X.IsWitnessingPartition R) :
    Y.IsWitnessingPartition (fun s hs => g.onVertex s '' R s hs ∪ extra s hs) ∧
      ∀ s (hs : s ∈ L), Disjoint (g.onVertex s '' R s hs) (extra s hs) := by
  -- Closure algebra in the point matroids (aec.tex 4360 "Replacing H_s by any basis of the
  -- same flat over its lower span"): the images of two witnessing partitions of X span the same
  -- flat at every vertex of Y, so contracting either one leaves the complementary pieces
  -- independent.
  classical
  have hcX : X.LargeVertices D := fun t => by
    rw [← D.card_eq]; exact Cardinal.mk_le_of_injective (PX.copy t).injective
  have hcY : Y.LargeVertices D := fun t => by
    rw [← D.card_eq]; exact Cardinal.mk_le_of_injective (PY.copy t).injective
  let gEmb : PointedSystemEmb PX PY :=
    { onVertex := g.onVertex, onVertex_strong := g.onVertex_strong, comm := g.comm,
      pointed := hg }
  have hcomap : ∀ t, PX.mat hD hls0 hcX t = (PY.mat hD hls0 hcY t).comap (g.onVertex t) :=
    fun t => gEmb.mat_comap hD hls0 hcX hcY t
  have hca : ∀ {s t : Finset (Fin n)} (h : s ⊆ t) (x : (X.vertex s).carrier),
      g.onVertex t (X.le h x) = Y.le h (g.onVertex s x) := fun h x =>
    DFunLike.congr_fun (g.comm h) x
  have hpY : (fun s hs => g.onVertex s '' X.piece s hs ∪ extra s hs) = Y.piece := by
    funext s hs; exact (hpe s hs).2
  have hYw : Y.IsWitnessingPartition (fun s hs => g.onVertex s '' X.piece s hs ∪ extra s hs) := by
    rw [hpY]; exact PY.piece_witnessing
  have hpbImg : ∀ (R' : ∀ s, s ∈ L → Set (X.vertex s).carrier) t,
      Y.piecesBelow (fun s hs => g.onVertex s '' R' s hs) t =
        g.onVertex t '' X.piecesBelow R' t := by
    intro R' t
    ext y
    constructor
    · rintro ⟨s, hs, hst, _, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨X.le hst z, ⟨s, hs, hst, z, hz, rfl⟩, hca hst z⟩
    · rintro ⟨_, ⟨s, hs, hst, z, hz, rfl⟩, rfl⟩
      exact ⟨s, hs, hst, g.onVertex s z, ⟨z, hz, rfl⟩, (hca hst z).symm⟩
  have hpbUnion : ∀ (A B : ∀ s, s ∈ L → Set (Y.vertex s).carrier) t,
      Y.piecesBelow (fun s hs => A s hs ∪ B s hs) t =
        Y.piecesBelow A t ∪ Y.piecesBelow B t := by
    intro A B t
    ext y
    constructor
    · rintro ⟨s, hs, hst, z, hz | hz, rfl⟩
      · exact Or.inl ⟨s, hs, hst, z, hz, rfl⟩
      · exact Or.inr ⟨s, hs, hst, z, hz, rfl⟩
    · rintro (⟨s, hs, hst, z, hz, rfl⟩ | ⟨s, hs, hst, z, hz, rfl⟩)
      · exact ⟨s, hs, hst, z, Or.inl hz, rfl⟩
      · exact ⟨s, hs, hst, z, Or.inr hz, rfl⟩
  have hclX : ∀ {R1 R2 : ∀ s, s ∈ L → Set (X.vertex s).carrier}, X.IsWitnessingPartition R1 →
      X.IsWitnessingPartition R2 → ∀ t,
      (PY.mat hD hls0 hcY t).closure (g.onVertex t '' X.piecesBelow R1 t) ⊆
        (PY.mat hD hls0 hcY t).closure (g.onVertex t '' X.piecesBelow R2 t) := by
    intro R1 R2 h1 h2 t
    apply Matroid.closure_subset_closure_of_subset_closure
    rintro _ ⟨a, ha, rfl⟩
    have h1' : a ∈ (PX.mat hD hls0 hcX t).closure (X.piecesBelow R2 t) := by
      rw [← PX.inP_eq_closure hD hls0 hcX h2 t, PX.inP_eq_closure hD hls0 hcX h1 t]
      exact Matroid.subset_closure _ _ (PX.piecesBelow_subset_E hD hls0 hcX h1 t) ha
    rw [hcomap t, Matroid.comap_closure_eq] at h1'
    exact h1'
  have hcl : ∀ t, (PY.mat hD hls0 hcY t).closure (g.onVertex t '' X.piecesBelow R t) =
      (PY.mat hD hls0 hcY t).closure (g.onVertex t '' X.piecesBelow X.piece t) := fun t =>
    (hclX hR PX.piece_witnessing t).antisymm (hclX PX.piece_witnessing hR t)
  have hgE : ∀ {R1 : ∀ s, s ∈ L → Set (X.vertex s).carrier}, X.IsWitnessingPartition R1 → ∀ t,
      g.onVertex t '' X.piecesBelow R1 t ⊆ (PY.mat hD hls0 hcY t).E := by
    intro R1 h1 t
    rintro _ ⟨a, ha, rfl⟩
    have := PX.piecesBelow_subset_E hD hls0 hcX h1 t ha
    rw [hcomap t, Matroid.comap_ground_eq] at this
    exact this
  have hEE : ∀ t, Y.piecesBelow extra t ⊆ (PY.mat hD hls0 hcY t).E := fun t =>
    (Set.subset_union_right.trans
      (hpbUnion (fun s hs => g.onVertex s '' X.piece s hs) extra t).symm.subset).trans
      (PY.piecesBelow_subset_E hD hls0 hcY hYw t)
  have hspanN : ∀ t, Y.inP t = (PY.mat hD hls0 hcY t).closure
      (Y.piecesBelow (fun s hs => g.onVertex s '' R s hs ∪ extra s hs) t) := by
    intro t
    rw [PY.inP_eq_closure hD hls0 hcY hYw t,
      hpbUnion (fun s hs => g.onVertex s '' X.piece s hs) extra t,
      hpbUnion (fun s hs => g.onVertex s '' R s hs) extra t, hpbImg X.piece t, hpbImg R t]
    conv_lhs => rw [← Matroid.closure_union_closure_left_eq, ← hcl t]
    exact Matroid.closure_union_closure_left_eq _ _ _
  have hIX : ∀ {R1 : ∀ s, s ∈ L → Set (X.vertex s).carrier}, X.IsWitnessingPartition R1 →
      (PY.mat hD hls0 hcY Finset.univ).Indep
        (g.onVertex Finset.univ '' X.piecesBelow R1 Finset.univ) := by
    intro R1 h1
    have hI : (PX.mat hD hls0 hcX Finset.univ).Indep (X.piecesBelow R1 Finset.univ) :=
      Matroid.indep_of_forall_finite_subset_indep _ fun S hS hSf =>
        ((PX.indep_iff hD hls0 hcX _ S).1 (h1.2.1 S hSf (fun y hy => by
          obtain ⟨s, hs, hst, z, hz, rfl⟩ := hS hy
          exact ⟨s, hs, z, hz, rfl⟩))).2
    rw [hcomap, Matroid.comap_indep_iff] at hI
    exact hI.1
  have hIY : (PY.mat hD hls0 hcY Finset.univ).Indep (Y.piecesBelow Y.piece Finset.univ) :=
    Matroid.indep_of_forall_finite_subset_indep _ fun S hS hSf =>
      ((PY.indep_iff hD hls0 hcY _ S).1 (PY.piece_witnessing.2.1 S hSf (fun y hy => by
        obtain ⟨s, hs, hst, z, hz, rfl⟩ := hS hy
        exact ⟨s, hs, z, hz, rfl⟩))).2
  have hdisj1 : Disjoint (Y.piecesBelow extra Finset.univ)
      (g.onVertex Finset.univ '' X.piecesBelow X.piece Finset.univ) := by
    rw [Set.disjoint_left]
    rintro _ ⟨s, hs, hsu, e, he, rfl⟩ ⟨_, ⟨w, hw, hwu, p, hp, rfl⟩, hEq⟩
    rw [hca] at hEq
    have hgp : g.onVertex w p ∈ Y.piece w hw := by
      rw [← (hpe w hw).2]; exact Or.inl ⟨p, hp, rfl⟩
    have hePc : e ∈ Y.piece s hs := by
      rw [← (hpe s hs).2]; exact Or.inr he
    obtain rfl := PY.piece_witnessing.label_eq hw hs hwu hsu hgp hePc hEq
    have hge : g.onVertex w p = e := (Y.le hwu).injective hEq
    exact Set.disjoint_left.1 (hpe w hw).1 ⟨p, hp, rfl⟩ (by rw [hge]; exact he)
  have hEI1 : (PY.mat hD hls0 hcY Finset.univ).Indep (Y.piecesBelow extra Finset.univ ∪
      g.onVertex Finset.univ '' X.piecesBelow X.piece Finset.univ) := by
    refine hIY.subset ?_
    rw [← hpY, hpbUnion (fun s hs => g.onVertex s '' X.piece s hs) extra Finset.univ,
      hpbImg X.piece Finset.univ]
    exact (Set.union_comm _ _).subset
  have hE2 : Disjoint (Y.piecesBelow extra Finset.univ)
      (g.onVertex Finset.univ '' X.piecesBelow R Finset.univ) ∧
      (PY.mat hD hls0 hcY Finset.univ).Indep (Y.piecesBelow extra Finset.univ ∪
        g.onVertex Finset.univ '' X.piecesBelow R Finset.univ) := by
    have h1 := ((hIX PX.piece_witnessing).contract_indep_iff).2 ⟨hdisj1, hEI1⟩
    have hdl := h1.disjoint_loops
    rw [Matroid.contract_loops_eq] at hdl
    have h2 : ((PY.mat hD hls0 hcY Finset.univ).contract ((PY.mat hD hls0 hcY Finset.univ).closure
        (g.onVertex Finset.univ '' X.piecesBelow X.piece Finset.univ))).Indep
        (Y.piecesBelow extra Finset.univ) := by
      rw [Matroid.contract_closure_eq_contract_delete, Matroid.delete_indep_iff]
      exact ⟨h1, hdl⟩
    rw [← hcl Finset.univ, Matroid.contract_closure_eq_contract_delete,
      Matroid.delete_indep_iff] at h2
    exact ((hIX hR).contract_indep_iff).1 h2.1
  refine ⟨⟨?_, ?_, fun t => ?_⟩, ?_⟩
  · intro s hs t ht hst
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    rcases ha with ⟨r, hr, rfl⟩ | ha <;> rcases hb with ⟨r', hr', rfl⟩ | hb
    · rw [← hca, ← hca] at hab
      exact Set.disjoint_left.1 (hR.1 s hs t ht hst) ⟨r, hr, rfl⟩
        ⟨r', hr', (g.onVertex _).injective hab⟩
    · exact Set.disjoint_left.1 hE2.1 ⟨t, ht, Finset.subset_univ t, b, hb, rfl⟩
        ⟨X.le (Finset.subset_univ s) r, ⟨s, hs, Finset.subset_univ s, r, hr, rfl⟩,
          by rw [hca, hab]⟩
    · exact Set.disjoint_left.1 hE2.1 ⟨s, hs, Finset.subset_univ s, a, ha, rfl⟩
        ⟨X.le (Finset.subset_univ t) r', ⟨t, ht, Finset.subset_univ t, r', hr', rfl⟩,
          by rw [hca, hab]⟩
    · have ha' : a ∈ Y.piece s hs := by rw [← (hpe s hs).2]; exact Or.inr ha
      have hb' : b ∈ Y.piece t ht := by rw [← (hpe t ht).2]; exact Or.inr hb
      exact Set.disjoint_left.1 (PY.piece_disjoint s hs t ht hst) ⟨a, ha', rfl⟩ ⟨b, hb', hab⟩
  · intro F hF hsub
    refine (PY.indep_iff hD hls0 hcY _ F).2 ⟨hF, hE2.2.subset ?_⟩
    intro y hy
    obtain ⟨s, hs, z, hz, rfl⟩ := hsub hy
    rcases hz with ⟨r, hr, rfl⟩ | hz
    · exact Or.inr ⟨X.le (Finset.subset_univ s) r, ⟨s, hs, Finset.subset_univ s, r, hr, rfl⟩,
        hca _ _⟩
    · exact Or.inl ⟨s, hs, Finset.subset_univ s, z, hz, rfl⟩
  · have hsubE : Y.piecesBelow (fun s hs => g.onVertex s '' R s hs ∪ extra s hs) t ⊆
        (PY.mat hD hls0 hcY t).E := by
      rw [hpbUnion (fun s hs => g.onVertex s '' R s hs) extra t, hpbImg R t]
      exact Set.union_subset (hgE hR t) (hEE t)
    have hsubP : Y.piecesBelow (fun s hs => g.onVertex s '' R s hs ∪ extra s hs) t ⊆
        Y.inP t := by
      rw [hspanN t]; exact Matroid.subset_closure _ _ hsubE
    exact (hspanN t).trans (PY.pcl_eq hD hls0 hcY t hsubP).symm
  · intro s hs
    rw [Set.disjoint_left]
    rintro _ ⟨r, hr, rfl⟩ he
    exact Set.disjoint_left.1 hE2.1 ⟨s, hs, Finset.subset_univ s, _, he, rfl⟩
      ⟨X.le (Finset.subset_univ s) r, ⟨s, hs, Finset.subset_univ s, r, hr, rfl⟩, hca _ _⟩

end
end AEC
end

/-! ### From infra_11_10_tb_le_trans -/
section
/-!
- result: Claim 11.10, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:626-627
- step: composition of arrows of stages.
- excerpt: aec.tex 4494 "At limit nodes take unions along the branch."
- note: stub (Dec 14), REPAIR OF STUB DECOMPOSITION: split of `infra_11_10_tb_build` into its smallest steps; no hypothesis beyond `infra_11_10_tb_build`'s own.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Arrows of stages compose. -/
theorem infra_11_10_tb_le_trans {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}
    {D : MinimalTypeData K} {n : ℕ} {L : Set (Finset (Fin n))} {Gb : GLSchemeBase W D n L}
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X : W.Object μ hμ} {k : ℕ}
    {labs : Fin k → Finset (Fin n)} {hlabs : ∀ i, labs i ∈ L} {w : TbWitness Gb hμ X labs hlabs} {β : Type u} {f : β → Occurrence K S (W.asSystem hμ X)}
    {J : Type u} {b : J → Bool} {a a' a'' : TbStage w f b}
    {k1 : GeometricArrow K (Gb.G a.V) (Gb.G a'.V)} {k2 : GeometricArrow K (Gb.G a'.V) (Gb.G a''.V)}
    (h1 : TbLe a a' k1) (h2 : TbLe a' a'' k2) : TbLe a a'' (k1.compArrow k2) := by
  obtain ⟨sk1, p1, pt1, fa1, c1, s1, d1, m1, e1⟩ := h1
  obtain ⟨sk2, p2, pt2, fa2, c2, s2, d2, m2, e2⟩ := h2
  refine ⟨SystemArrow.comp sk1 sk2, W.comp _ _ p1 p2, fun t => ?_, fun v => ?_, fun t => ?_,
    ?_, d1.trans d2, fun p hp => ?_, ?_⟩
  · rw [GeometricArrow.compArrow_onVertex, Language.Embedding.comp_assoc, pt1 t, pt2 t]
  · obtain ⟨h1', e1'⟩ := fa1 v
    obtain ⟨h2', e2'⟩ := fa2 v
    refine ⟨h1'.trans h2', fun x => ?_⟩
    show (Gb.F a''.V).carrier v (sk2.onVertex v (sk1.onVertex v x)) = _
    rw [e2', e1', GeometricArrow.onVertex_castCarrier, castCarrier_trans,
      GeometricArrow.compArrow_onVertex]
    rfl
  · rw [GeometricArrow.compArrow_onVertex, Language.Embedding.comp_assoc, c1 t, c2 t]
  · calc SystemArrow.comp a.sf (SystemArrow.comp sk1 sk2)
        = SystemArrow.comp (SystemArrow.comp a.sf sk1) sk2 := SystemArrow.ext (fun v => rfl)
      _ = a''.sf := by rw [s1, s2]
  · rw [GeometricArrow.compArrow_onVertex, Language.Embedding.comp_apply, m1 p hp, m2 p (d1 hp)]
  · rintro s hs _ ⟨x, hx, rfl⟩
    rw [GeometricArrow.compArrow_onVertex, Language.Embedding.comp_apply]
    exact e2 s hs ⟨_, e1 s hs ⟨x, hx, rfl⟩, rfl⟩

end
end AEC
end

/-! ### From infra_11_10_tb_leaf_rich -/
section
/-!
- result: Claim 11.10, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:634-636
- step: the rich leaf: a further rich extension of the end of the branch.
- excerpt: aec.tex 4496 "At every leaf make a further rich extension by Proposition 11.6, so that the root has complementary rank µ over the original X_∅."
- note: stub (Dec 14), REPAIR OF STUB DECOMPOSITION: split of `infra_11_10_tb_build` into its smallest steps; no hypothesis beyond `infra_11_10_tb_build`'s own.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The rich leaf (aec.tex 4496): from a stage that has passed every level, a root-rich extension
of `X` with all marked tuples jointly fresh and the diagrams of every level. -/
theorem infra_11_10_tb_leaf_rich {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}
    {D : MinimalTypeData K} {n : ℕ} {L : Set (Finset (Fin n))} {Gb : GLSchemeBase W D n L}
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X : W.Object μ hμ} {k : ℕ}
    {labs : Fin k → Finset (Fin n)} {hlabs : ∀ i, labs i ∈ L} {w : TbWitness Gb hμ X labs hlabs} {β : Type u} {f : β → Occurrence K S (W.asSystem hμ X)}
    {J : Type u} {b : J → Bool} [CategoricalInUnboundedlyMany K]
    (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) (hrich : RichExtensionsAt D n L μ)
    (hβ : #β < μ) (a : TbStage w f b) (hdone : a.done = Set.univ) :
    ∃ (V : W.Object μ hμ) (sfV : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ V))
      (gV : GeometricArrow K (Gb.G X) (Gb.G V))
      (mV : ∀ p : J × ULift.{u} (Fin k), ((Gb.G V).vertex (labs p.2.down)).carrier),
      W.permitted (X := X) (Y := V) sfV ∧ gV.IsPointed (Gb.P X) (Gb.P V) ∧ gV.RootRich μ ∧
      JointlyFreshIndexed gV (fun p : J × ULift.{u} (Fin k) => labs p.2.down)
        (fun p => hlabs p.2.down) mV ∧
      ∀ η c, b η = c → TbDiag w f c V sfV (fun i => mV (η, i)) := by
  classical
  have hμinf : ℵ₀ ≤ μ := W.eligible_infinite μ hμ
  have hlen : #(ULift.{u} (Fin k) ⊕ β) < μ := by
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt hμinf ((by simp : #(ULift.{u} (Fin k)) < ℵ₀).trans_le hμinf) hβ
  -- "At every leaf make a further rich extension by Proposition 11.6" (aec.tex 4496)
  obtain ⟨Y, PY, g0, hY, hgp0, hgr0⟩ := hrich (Gb.G a.V) (Gb.P a.V) (Gb.uniform μ hμ a.V)
  obtain ⟨V, φ, hφp, -, honto⟩ := Gb.realize μ hμ Y PY hY
  obtain ⟨kg, hkg⟩ := GeometricArrow.exists_comp K (Gb.G a.V) Y (Gb.G V) g0 φ
  have hkp : kg.IsPointed (Gb.P a.V) (Gb.P V) := by
    intro t
    rw [hkg, Language.Embedding.comp_assoc, hgp0 t, hφp t]
  have hkr : kg.IsRichExtension μ := GeometricArrow.isRichExtension_comp_iso g0 φ kg hkg honto hgr0
  obtain ⟨sk, hag⟩ := Gb.arrow_exists μ μ hμ hμ a.V V (kg.toPointedSystemMap hkp)
  have hsk : W.permitted (X := a.V) (Y := V) sk :=
    (Gb.permitted_iff μ μ hμ hμ a.V V sk).2 ⟨_, hag⟩
  obtain ⟨gV, hgV⟩ := GeometricArrow.exists_comp K (Gb.G X) (Gb.G a.V) (Gb.G V) a.g kg
  have hgVp : gV.IsPointed (Gb.P X) (Gb.P V) := by
    intro t
    rw [hgV, Language.Embedding.comp_assoc, a.hg t, hkp t]
  -- complementary pieces over X: the old ones carried forward and the new rich ones
  have hpe : IsPieceExtension kg (fun s hs => kg.complementaryPiece s hs) := by
    intro s hs
    refine ⟨Set.disjoint_sdiff_right, ?_⟩
    exact Set.union_sdiff_cancel (kg.extends_piece s hs)
  obtain ⟨hst, -⟩ := infra_11_10_tb_fresh_stack a.g kg gV (fun t => (hgV t).symm) a.extra
    (fun s hs => kg.complementaryPiece s hs) a.hextra hpe
  have sig : ∀ {s t : Finset (Fin n)} (x : ((Gb.G a.V).vertex s).carrier)
      (y : ((Gb.G a.V).vertex t).carrier),
      (⟨s, kg.onVertex s x⟩ : Σ r, ((Gb.G V).vertex r).carrier) = ⟨t, kg.onVertex t y⟩ →
      (⟨s, x⟩ : Σ r, ((Gb.G a.V).vertex r).carrier) = ⟨t, y⟩ := by
    intro s t x y h
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp h
    rw [(kg.onVertex s).injective (eq_of_heq h2)]
  have hpiece : ∀ (Z : W.Object μ hμ) s (hs : s ∈ L), #((Gb.G Z).piece s hs) = μ :=
    fun Z s hs => ((Gb.G Z).piece_card s hs).trans ((Gb.uniform μ hμ Z).2 s hs)
  refine ⟨V, SystemArrow.comp a.sf sk, gV, fun p => kg.onVertex _ (a.m p),
    W.comp _ _ a.hsf hsk, hgVp, ?_, ⟨⟨_, fun s hs => (hst s hs).1, fun s hs => (hst s hs).2,
      fun p => Or.inl ⟨_, a.hm_extra p (hdone ▸ Set.mem_univ _), rfl⟩⟩, fun p q hpq =>
      a.hm_inj p q (hdone ▸ Set.mem_univ _) (hdone ▸ Set.mem_univ _) (sig _ _ hpq)⟩, ?_⟩
  · -- root rich over X_∅ (aec.tex 4496)
    have he := (Gb.G X).admissible.empty_mem
    apply le_antisymm
    · exact (Cardinal.mk_le_mk_of_subset Set.sdiff_subset).trans (hpiece V ∅ he).le
    · calc μ = #(kg.complementaryPiece ∅ he) := (hkr ∅ he).symm
        _ ≤ #(gV.complementaryPiece ∅ he) := Cardinal.mk_le_mk_of_subset (by
          rintro y ⟨hy, hyn⟩
          refine ⟨hy, fun ⟨x, hx, hxy⟩ => hyn ⟨a.g.onVertex ∅ x, a.g.extends_piece ∅ he ⟨x, hx, rfl⟩, ?_⟩⟩
          rw [← hxy, hgV]
          rfl)
  · intro η c hc
    have hd := a.hdiag η (hdone ▸ Set.mem_univ _) c hc
    have hpres := W.diagram_preserved a.V V sk hsk
      (Sum.elim (fun i : ULift.{u} (Fin k) => (Gb.F a.V).toOccurrence
        (⟨labs i.down, hlabs i.down, a.m (η, i)⟩ : Coordinate (Gb.G a.V)))
        (fun j => a.sf.mapOcc (f j))) hlen hlen
    have heq : (fun t => (⟨(Sum.elim (fun i : ULift.{u} (Fin k) => (Gb.F a.V).toOccurrence
        (⟨labs i.down, hlabs i.down, a.m (η, i)⟩ : Coordinate (Gb.G a.V)))
        (fun j => a.sf.mapOcc (f j)) t).1, sk.onVertex _ (Sum.elim
        (fun i : ULift.{u} (Fin k) => (Gb.F a.V).toOccurrence
        (⟨labs i.down, hlabs i.down, a.m (η, i)⟩ : Coordinate (Gb.G a.V)))
        (fun j => a.sf.mapOcc (f j)) t).2⟩ : Occurrence K S (W.asSystem hμ V))) =
        Sum.elim (fun i : ULift.{u} (Fin k) => (Gb.F V).toOccurrence
          (⟨labs i.down, hlabs i.down, kg.onVertex _ (a.m (η, i))⟩ : Coordinate (Gb.G V)))
          (fun j => (SystemArrow.comp a.sf sk).mapOcc (f j)) := by
      funext t
      rcases t with i | j
      · exact infra_11_11_occ_map (Gb.F a.V) (Gb.F V) sk (fun t => kg.onVertex t) hag
          ⟨labs i.down, hlabs i.down, a.m (η, i)⟩
      · rfl
    rw [heq] at hpres
    exact W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ hpres) hd

end
end AEC
end

/-! ### From infra_11_10_tb_limit -/
section
/-!
- result: Claim 11.10, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:164-165
- step: the limit step: the union of a chain of stages along the branch.
- excerpt: aec.tex 4494 "At limit nodes take unions along the branch. ... The total size along a branch is µ, so all unions are allowed."; Lemma 11.5 (4362) "Same-level chains of total size the level have unions in G_L".
- note: stub (Dec 14), REPAIR OF STUB DECOMPOSITION: split of `infra_11_10_tb_build` into its smallest steps; no hypothesis beyond `infra_11_10_tb_build`'s own.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Limit step (aec.tex 4494): a coherent chain of stages, of length below `μ`, has a stage
above it, with coherent arrows. -/
theorem infra_11_10_tb_limit {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}
    {D : MinimalTypeData K} {n : ℕ} {L : Set (Finset (Fin n))} {Gb : GLSchemeBase W D n L}
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X : W.Object μ hμ} {k : ℕ}
    {labs : Fin k → Finset (Fin n)} {hlabs : ∀ i, labs i ∈ L} {w : TbWitness Gb hμ X labs hlabs} {β : Type u} {f : β → Occurrence K S (W.asSystem hμ X)}
    {J : Type u} {b : J → Bool} [CategoricalInUnboundedlyMany K]
    (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) (hβ : #β < μ)
    {I : Type u} [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I < μ)
    (cf : I → TbStage w f b)
    (kg : ∀ i j, i ≤ j → GeometricArrow K (Gb.G (cf i).V) (Gb.G (cf j).V))
    (hle : ∀ i j (h : i ≤ j), TbLe (cf i) (cf j) (kg i j h))
    (hcoh : ∀ i j l (hij : i ≤ j) (hjl : j ≤ l) t, (kg i l (hij.trans hjl)).onVertex t =
      ((kg j l hjl).onVertex t).comp ((kg i j hij).onVertex t)) :
    ∃ (a : TbStage w f b) (G : ∀ i, GeometricArrow K (Gb.G (cf i).V) (Gb.G a.V)),
      (∀ i, TbLe (cf i) a (G i)) ∧
        ∀ i j (h : i ≤ j) t, ((G j).onVertex t).comp ((kg i j h).onVertex t) = (G i).onVertex t := by
  -- aec.tex 4494: "At limit nodes take unions along the branch. ... all unions are allowed";
  -- the union of the chain (Lemma 11.5), realized as an object of G_L, as in infra_11_12_bd_limit.
  classical
  have hμinf : ℵ₀ ≤ μ := W.eligible_infinite μ hμ
  have hlen : #(ULift.{u} (Fin k) ⊕ β) < μ := by
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt hμinf ((by simp : #(ULift.{u} (Fin k)) < ℵ₀).trans_le hμinf) hβ
  have hL : Admissible n L := (Gb.G X).admissible
  have hcard : ∀ (Z : W.Object μ hμ), (Gb.G Z).LargeVertices D := fun Z t => by
    rw [← D.card_eq]; exact Cardinal.mk_le_of_injective ((Gb.P Z).copy t).injective
  have hkp : ∀ i j (h : i ≤ j), (kg i j h).IsPointed (Gb.P (cf i).V) (Gb.P (cf j).V) := by
    intro i j h
    obtain ⟨_, _, hp, _⟩ := hle i j h
    exact hp
  let F : ∀ {i j : I}, i ≤ j → PointedSystemMap (Gb.P (cf i).V) (Gb.P (cf j).V) :=
    fun {i j} h => (kg i j h).toPointedSystemMap (hkp i j h)
  have hF : ∀ {i j l : I} (hij : i ≤ j) (hjl : j ≤ l) t,
      (F (hij.trans hjl)).onVertex t = ((F hjl).onVertex t).comp ((F hij).onVertex t) :=
    fun hij hjl t => hcoh _ _ _ hij hjl t
  have hunif : ∀ i, (Gb.G (cf i).V).UniformAt μ := fun i => Gb.uniform μ hμ (cf i).V
  obtain ⟨U, PU, g0, hU, hg0, hcov0, hpiece0⟩ := infra_11_5_union_system_inf K D hD hls0 hL μ
    hμinf I (fun i => Gb.G (cf i).V) (fun i => Gb.P (cf i).V) hunif F hF (Or.inl hI.le)
    (fun i => (Gb.G (cf i).V).piece) (fun i => (Gb.P (cf i).V).piece_witnessing)
    (fun {i j} hij s hs => (kg i j hij).extends_piece s hs)
  obtain ⟨Ub, φ, hφp, hφb, hφo⟩ := Gb.realize μ hμ U PU hU
  let GE : ∀ i, PointedSystemEmb (Gb.P (cf i).V) (Gb.P Ub) := fun i =>
    { onVertex := fun t => (φ.onVertex t).comp ((g0 i).onVertex t)
      onVertex_strong := fun t => K.strong_trans _ _ ((g0 i).onVertex_strong t)
        (φ.onVertex_strong t)
      comm := by
        intro s t h
        ext x
        have hf : (g0 i).onVertex t ((Gb.G (cf i).V).le h x) = U.le h ((g0 i).onVertex s x) :=
          DFunLike.congr_fun ((g0 i).comm h) x
        have hg : φ.onVertex t (U.le h ((g0 i).onVertex s x)) =
            (Gb.G Ub).le h (φ.onVertex s ((g0 i).onVertex s x)) :=
          DFunLike.congr_fun (φ.comm h) _
        show φ.onVertex t ((g0 i).onVertex t ((Gb.G (cf i).V).le h x)) = _
        rw [hf]
        exact hg
      pointed := fun t => by
        ext x
        show φ.onVertex t ((g0 i).onVertex t ((Gb.P (cf i).V).copy t x)) = (Gb.P Ub).copy t x
        rw [show (g0 i).onVertex t ((Gb.P (cf i).V).copy t x) = PU.copy t x from
          DFunLike.congr_fun ((g0 i).pointed t) x]
        exact DFunLike.congr_fun (hφp t) x }
  let G : ∀ i, GeometricArrow K (Gb.G (cf i).V) (Gb.G Ub) := fun i =>
    (GE i).toGeometricArrow hD hls0 (hcard _) (fun s hs => by
      rintro _ ⟨x, hx, rfl⟩
      rw [← hφo s hs, hpiece0 s hs]
      exact ⟨(g0 i).onVertex s x, Set.mem_iUnion.2 ⟨i, x, hx, rfl⟩, rfl⟩)
  have hGp : ∀ i, (G i).IsPointed (Gb.P (cf i).V) (Gb.P Ub) := fun i => (GE i).pointed
  have hGcoh : ∀ i j (h : i ≤ j) t,
      ((G j).onVertex t).comp ((kg i j h).onVertex t) = (G i).onVertex t := by
    intro i j h t
    ext x
    show φ.onVertex t ((g0 j).onVertex t ((kg i j h).onVertex t x)) =
      φ.onVertex t ((g0 i).onVertex t x)
    congr 1
    exact DFunLike.congr_fun (hg0 h t) x
  have hGapp : ∀ i j (h : i ≤ j) t x,
      (G j).onVertex t ((kg i j h).onVertex t x) = (G i).onVertex t x := fun i j h t x =>
    DFunLike.congr_fun (hGcoh i j h t) x
  have hpieceUb : ∀ s (hs : s ∈ L),
      (Gb.G Ub).piece s hs = ⋃ i, (G i).onVertex s '' (Gb.G (cf i).V).piece s hs := by
    intro s hs
    rw [← hφo s hs, hpiece0 s hs, Set.image_iUnion]
    refine Set.iUnion_congr fun i => ?_
    rw [Set.image_image]
    rfl
  obtain ⟨i0⟩ := (inferInstance : Nonempty I)
  let gX : GeometricArrow K (Gb.G X) (Gb.G Ub) := (cf i0).g.compArrow (G i0)
  have hGg : ∀ i j (h : i ≤ j) t x, (G i).onVertex t ((cf i).g.onVertex t x) =
      (G j).onVertex t ((cf j).g.onVertex t x) := by
    intro i j h t x
    obtain ⟨_, _, _, _, h4, _⟩ := hle i j h
    rw [← hGapp i j h t ((cf i).g.onVertex t x)]
    rw [show (kg i j h).onVertex t ((cf i).g.onVertex t x) = (cf j).g.onVertex t x from
      DFunLike.congr_fun (h4 t) x]
  have hgX : ∀ i t x, (G i).onVertex t ((cf i).g.onVertex t x) = gX.onVertex t x := by
    intro i t x
    rw [hGg i (max i i0) (le_max_left _ _) t x, ← hGg i0 (max i i0) (le_max_right _ _) t x,
      GeometricArrow.compArrow_onVertex]
    rfl
  have hgXp : gX.IsPointed (Gb.P X) (Gb.P Ub) := by
    intro t
    rw [GeometricArrow.compArrow_onVertex, Language.Embedding.comp_assoc, (cf i0).hg t, hGp i0 t]
  -- scheme arrows of the stage maps (aec.tex 4338)
  choose sk hskA using fun i => Gb.arrow_exists μ μ hμ hμ (cf i).V Ub
    ((G i).toPointedSystemMap (hGp i))
  have hsk : ∀ i, W.permitted (X := (cf i).V) (Y := Ub) (sk i) := fun i =>
    (Gb.permitted_iff μ μ hμ hμ (cf i).V Ub (sk i)).2 ⟨_, hskA i⟩
  have hagr : ∀ i, ∀ v, ∃ h : (Gb.F X).vertex v = (Gb.F Ub).vertex v, ∀ x,
      (Gb.F Ub).carrier v ((sk i).onVertex v ((cf i).sf.onVertex v x)) =
        castCarrier h (gX.onVertex ((Gb.F X).vertex v) ((Gb.F X).carrier v x)) := by
    intro i v
    obtain ⟨h1, e1⟩ := (cf i).hface v
    obtain ⟨h2, e2⟩ := hskA i v
    refine ⟨h1.trans h2, fun x => ?_⟩
    rw [e2]
    show castCarrier h2 ((G i).onVertex _ ((Gb.F (cf i).V).carrier v ((cf i).sf.onVertex v x))) = _
    rw [e1, GeometricArrow.onVertex_castCarrier, castCarrier_trans, hgX]
  have hsfeq : ∀ i, SystemArrow.comp (cf i).sf (sk i) = SystemArrow.comp (cf i0).sf (sk i0) := by
    intro i
    apply SystemArrow.ext
    intro v
    ext x
    apply ((Gb.F Ub).carrier v).injective
    obtain ⟨h1, e1⟩ := hagr i v
    obtain ⟨h2, e2⟩ := hagr i0 v
    show (Gb.F Ub).carrier v ((sk i).onVertex v ((cf i).sf.onVertex v x)) =
      (Gb.F Ub).carrier v ((sk i0).onVertex v ((cf i0).sf.onVertex v x))
    rw [e1, e2]
  -- complementary pieces over X: the union of the stages' pieces
  let extra : ∀ s, s ∈ L → Set ((Gb.G Ub).vertex s).carrier := fun s hs =>
    ⋃ i, (G i).onVertex s '' (cf i).extra s hs
  have hpe : IsPieceExtension gX extra := by
    intro s hs
    have himg : ∀ j, (G j).onVertex s '' ((cf j).g.onVertex s '' (Gb.G X).piece s hs) =
        gX.onVertex s '' (Gb.G X).piece s hs := by
      intro j
      rw [Set.image_image]
      exact Set.image_congr (fun x _ => hgX j s x)
    refine ⟨Set.disjoint_iUnion_right.2 fun j => ?_, ?_⟩
    · rw [← himg j]
      exact (Set.disjoint_image_iff ((G j).onVertex s).injective).mpr ((cf j).hextra s hs).1
    · show gX.onVertex s '' (Gb.G X).piece s hs ∪ ⋃ j, (G j).onVertex s '' (cf j).extra s hs =
        (Gb.G Ub).piece s hs
      rw [hpieceUb s hs]
      ext y
      simp only [Set.mem_union, Set.mem_iUnion]
      constructor
      · rintro (hy | ⟨j, hy⟩)
        · refine ⟨i0, ?_⟩
          rw [← himg i0] at hy
          obtain ⟨z, hz, rfl⟩ := hy
          refine ⟨z, ?_, rfl⟩
          rw [← ((cf i0).hextra s hs).2]
          exact Or.inl hz
        · obtain ⟨z, hz, rfl⟩ := hy
          refine ⟨j, z, ?_, rfl⟩
          rw [← ((cf j).hextra s hs).2]
          exact Or.inr hz
      · rintro ⟨j, z, hz, rfl⟩
        rw [← ((cf j).hextra s hs).2] at hz
        rcases hz with hz | hz
        · left
          rw [← himg j]
          exact Set.mem_image_of_mem _ hz
        · right
          exact ⟨j, z, hz, rfl⟩
  -- marks: read at any stage where the level was passed
  have hmove : ∀ i j (h : i ≤ j) p, p.1 ∈ (cf i).done →
      (G i).onVertex _ ((cf i).m p) = (G j).onVertex _ ((cf j).m p) := by
    intro i j h p hp
    obtain ⟨_, _, _, _, _, _, _, h7, _⟩ := hle i j h
    rw [← hGapp i j h _ ((cf i).m p), h7 p hp]
  have hdmono : ∀ i j (h : i ≤ j), (cf i).done ⊆ (cf j).done := by
    intro i j h
    obtain ⟨_, _, _, _, _, _, h6, _⟩ := hle i j h
    exact h6
  let mm : ∀ p : J × ULift.{u} (Fin k), ((Gb.G Ub).vertex (labs p.2.down)).carrier :=
    fun p => if h : ∃ i, p.1 ∈ (cf i).done then (G h.choose).onVertex _ ((cf h.choose).m p)
      else (G i0).onVertex _ ((cf i0).m p)
  have hmG : ∀ i p, p.1 ∈ (cf i).done → mm p = (G i).onVertex _ ((cf i).m p) := by
    intro i p hp
    have h : ∃ i, p.1 ∈ (cf i).done := ⟨i, hp⟩
    show (if h : ∃ i, p.1 ∈ (cf i).done then (G h.choose).onVertex _ ((cf h.choose).m p)
      else (G i0).onVertex _ ((cf i0).m p)) = _
    rw [dite_eq_left h, hmove h.choose (max h.choose i) (le_max_left _ _) p h.choose_spec,
      ← hmove i (max h.choose i) (le_max_right _ _) p hp]
  have sig : ∀ l {s t : Finset (Fin n)} (x : ((Gb.G (cf l).V).vertex s).carrier)
      (y : ((Gb.G (cf l).V).vertex t).carrier),
      (⟨s, (G l).onVertex s x⟩ : Σ r, ((Gb.G Ub).vertex r).carrier) = ⟨t, (G l).onVertex t y⟩ →
      (⟨s, x⟩ : Σ r, ((Gb.G (cf l).V).vertex r).carrier) = ⟨t, y⟩ := by
    intro l s t x y h
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp h
    rw [((G l).onVertex s).injective (eq_of_heq h2)]
  refine ⟨{
      V := Ub
      sf := SystemArrow.comp (cf i0).sf (sk i0)
      hsf := W.comp _ _ (cf i0).hsf (hsk i0)
      g := gX
      hg := hgXp
      hface := hagr i0
      extra := extra
      hextra := hpe
      done := ⋃ i, (cf i).done
      m := mm
      hm_extra := ?_
      hm_inj := ?_
      hdiag := ?_ }, G, fun i => ⟨sk i, hsk i, hGp i, hskA i, fun t => by ext x; exact hgX i t x,
      hsfeq i, fun η h => Set.mem_iUnion.2 ⟨i, h⟩, fun p hp => (hmG i p hp).symm,
      fun s hs => Set.subset_iUnion (fun j => (G j).onVertex s '' (cf j).extra s hs) i⟩, hGcoh⟩
  · intro p hp
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hp
    rw [hmG i p hi]
    exact Set.mem_iUnion.2 ⟨i, _, (cf i).hm_extra p hi, rfl⟩
  · intro p q hp hq hpq
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hp
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hq
    have hpq' : (⟨labs p.2.down, mm p⟩ : Σ t : Finset (Fin n), ((Gb.G Ub).vertex t).carrier) =
        ⟨labs q.2.down, mm q⟩ := hpq
    rw [hmG i p hi, hmG j q hj, hmove i (max i j) (le_max_left _ _) p hi,
      hmove j (max i j) (le_max_right _ _) q hj] at hpq'
    exact (cf (max i j)).hm_inj p q (hdmono i _ (le_max_left _ _) hi) (hdmono j _ (le_max_right _ _) hj)
      (sig _ _ _ hpq')
  · intro η hη c hc
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hη
    have hm : (fun i' => mm (η, i')) = fun i' => (G i).onVertex _ ((cf i).m (η, i')) :=
      funext fun i' => hmG i (η, i') hi
    show TbDiag w f c Ub (SystemArrow.comp (cf i0).sf (sk i0)) (fun i' => mm (η, i'))
    rw [hm, ← hsfeq i]
    have hd := (cf i).hdiag η hi c hc
    have hpres := W.diagram_preserved (cf i).V Ub (sk i) (hsk i)
      (Sum.elim (fun i' : ULift.{u} (Fin k) => (Gb.F (cf i).V).toOccurrence
        (⟨labs i'.down, hlabs i'.down, (cf i).m (η, i')⟩ : Coordinate (Gb.G (cf i).V)))
        (fun j => (cf i).sf.mapOcc (f j))) hlen hlen
    have heq : (fun t => (⟨(Sum.elim (fun i' : ULift.{u} (Fin k) => (Gb.F (cf i).V).toOccurrence
        (⟨labs i'.down, hlabs i'.down, (cf i).m (η, i')⟩ : Coordinate (Gb.G (cf i).V)))
        (fun j => (cf i).sf.mapOcc (f j)) t).1, (sk i).onVertex _ (Sum.elim
        (fun i' : ULift.{u} (Fin k) => (Gb.F (cf i).V).toOccurrence
        (⟨labs i'.down, hlabs i'.down, (cf i).m (η, i')⟩ : Coordinate (Gb.G (cf i).V)))
        (fun j => (cf i).sf.mapOcc (f j)) t).2⟩ : Occurrence K S (W.asSystem hμ Ub))) =
        Sum.elim (fun i' : ULift.{u} (Fin k) => (Gb.F Ub).toOccurrence
          (⟨labs i'.down, hlabs i'.down, (G i).onVertex _ ((cf i).m (η, i'))⟩ :
            Coordinate (Gb.G Ub)))
          (fun j => (SystemArrow.comp (cf i).sf (sk i)).mapOcc (f j)) := by
      funext t
      rcases t with i' | j
      · exact infra_11_11_occ_map (Gb.F (cf i).V) (Gb.F Ub) (sk i) (fun t => (G i).onVertex t)
          (hskA i) ⟨labs i'.down, hlabs i'.down, (cf i).m (η, i')⟩
      · rfl
    rw [heq] at hpres
    exact W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ hpres) hd

end
end AEC
end

/-! ### From infra_11_10_tb_return_iso -/
section
/-!
- result: Claim 11.10, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:620-624
- step: the return isomorphism: an isomorphism V ≃ X fixing f.
- excerpt: aec.tex 4494 "At a node V, the arrow from X preserves the diagram of f. Bounded-tuple homogeneity therefore supplies an isomorphism X ≃ V fixing f. ... Notice that the return isomorphism fixing f uses diagram homogeneity, not categoricity alone."
- note: stub (Dec 14), REPAIR OF STUB DECOMPOSITION: split of `infra_11_10_tb_build` into its smallest steps; no hypothesis beyond `infra_11_10_tb_build`'s own. The isomorphism is returned in the direction V → X (the inverse is not a field of the scheme, and bounded homogeneity gives either direction).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Return isomorphism (aec.tex 4494): a permitted arrow `X → V` at the level `μ` preserves the
diagram of the bounded list `f`, so bounded homogeneity gives a structural isomorphism `V ≃ X`
taking the image of `f` back to `f`. -/
theorem infra_11_10_tb_return_iso {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X V : W.Object μ hμ}
    (sf : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ V))
    (hsf : W.permitted (X := X) (Y := V) sf) {β : Type u}
    (f : β → Occurrence K S (W.asSystem hμ X)) (hβ : #β < μ) :
    ∃ d : SystemArrow K S (W.asSystem hμ V) (W.asSystem hμ X),
      W.IsStructIso V X d ∧ ∀ j, d.mapOcc (sf.mapOcc (f j)) = f j := by
  have hd := W.diagram_preserved X V sf hsf f hβ hβ
  obtain ⟨d, hd1, hd2⟩ := (W.diagram_iso V X _ f hβ).mp (W.diagram_symm _ _ _ _ hd)
  exact ⟨d, hd1, fun j => (hd2 j).symm⟩

end
end AEC
end
