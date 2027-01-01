module

public import AEC.Section11.Lemma114Support

@[expose] public section
/-! ### From infra_11_4_extend_relbasis -/
section
/-!
- result: Lemma 11.4 (Replacement and extension of relative bases), extending to a relative basis
- excerpt: aec.tex 4364 "Extend it to a relative basis B_s ∪ C_s of P(Y_s) over D_s(Y)."
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_4_extend_relbasis (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (X : GeometricSystem K n L) (PX : X.IsPointed D)
    (hX : X.LargeVertices D) (t : Finset (Fin n)) (F : Set (X.vertex t).carrier)
    (hF : X.IndepOver t F) :
    ∃ B, F ⊆ B ∧ X.IsRelBasis t B := by
  -- aec.tex 4364 "Extend it to a relative basis": relative independence is independence in the
  -- contraction by `D_t(X)` (`indepOver_iff`); extend to a base of the contraction.
  set M := PX.mat hD hls0 hX t
  set Dt := RelativeSpan K X t
  have hDE : Dt ⊆ M.E := PX.relativeSpan_subset_E hD hls0 hX t
  obtain ⟨B, hBase, hFB⟩ := ((PX.indepOver_iff hD hls0 hX t F).1 hF).exists_isBase_superset
  have hBind : X.IndepOver t B := (PX.indepOver_iff hD hls0 hX t B).2 hBase.indep
  refine ⟨B, hFB, hBind, ?_⟩
  have hBE : B ⊆ M.E := hBase.subset_ground.trans Set.sdiff_subset
  rw [PX.pcl_eq hD hls0 hX t (by rw [← PX.mat_E hD hls0 hX t]; exact Set.union_subset hBE hDE),
    ← PX.mat_E hD hls0 hX t]
  refine (M.closure_subset_ground _).antisymm' fun x hx => ?_
  by_cases hxD : x ∈ Dt
  · exact M.subset_closure _ (Set.union_subset hBE hDE) (Or.inr hxD)
  · have h1 : x ∈ (M.contract Dt).closure B := by
      rw [hBase.closure_eq]; exact ⟨hx, hxD⟩
    rw [Matroid.contract_closure_eq] at h1
    exact h1.1

end
end AEC
end

/-! ### From infra_11_4_lower_span -/
section
/-!
- result: Lemma 11.4 (Replacement and extension of relative bases), the lower span of a vertex
- excerpt: aec.tex 4358 "Fix a witnessing partition (H_s: s ∈ L) ... For active s, D_s(X) = cl(⋃_{u∈L, u⊊s} H_u)."
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The pieces of `R` below `t`, read at the vertex `t`. -/
def GeometricSystem.piecesBelow {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} (X : GeometricSystem K n L)
    (R : ∀ s, s ∈ L → Set (X.vertex s).carrier) (t : Finset (Fin n)) : Set (X.vertex t).carrier :=
  {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ R s hs ∧ X.le hst z = y}

theorem GeometricSystem.le_le_apply {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} (X : GeometricSystem K n L) {s t w : Finset (Fin n)}
    (h1 : s ⊆ t) (h2 : t ⊆ w) (h3 : s ⊆ w) (x : (X.vertex s).carrier) :
    X.le h2 (X.le h1 x) = X.le h3 x :=
  (DFunLike.congr_fun (X.le_trans h1 h2) x).symm

/-- A piece element of a witnessing partition is independent in the top. -/
theorem GeometricSystem.IsPointed.piece_top_indep {K : AbstractElementaryClass.{u}}
    [CategoricalInUnboundedlyMany K] {D : MinimalTypeData K} (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} {X : GeometricSystem K n L} (PX : X.IsPointed D)
    (hX : X.LargeVertices D) {R : ∀ s, s ∈ L → Set (X.vertex s).carrier}
    (hR : X.IsWitnessingPartition R) {s : Finset (Fin n)} (hs : s ∈ L)
    {z : (X.vertex s).carrier} (hz : z ∈ R s hs) :
    (PX.mat hD hls0 hX Finset.univ).Indep {X.le (Finset.subset_univ s) z} :=
  ((PX.indep_iff hD hls0 hX _ _).1 (hR.2.1 _ (Set.finite_singleton _)
    (by rintro _ rfl; exact ⟨s, hs, z, hz, rfl⟩))).2

theorem GeometricSystem.IsPointed.piece_le_mem_E {K : AbstractElementaryClass.{u}}
    [CategoricalInUnboundedlyMany K] {D : MinimalTypeData K} (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} {X : GeometricSystem K n L} (PX : X.IsPointed D)
    (hX : X.LargeVertices D) {R : ∀ s, s ∈ L → Set (X.vertex s).carrier}
    (hR : X.IsWitnessingPartition R) {s t : Finset (Fin n)} (hs : s ∈ L) (hst : s ⊆ t)
    {z : (X.vertex s).carrier} (hz : z ∈ R s hs) :
    X.le hst z ∈ (PX.mat hD hls0 hX t).E := by
  rw [PX.mat_le hD hls0 hX (Finset.subset_univ t)]
  show X.le _ (X.le hst z) ∈ (PX.mat hD hls0 hX Finset.univ).E
  rw [X.le_le_apply hst (Finset.subset_univ t) (Finset.subset_univ s)]
  exact (PX.piece_top_indep hD hls0 hX hR hs hz).subset_ground rfl

theorem GeometricSystem.IsPointed.piecesBelow_subset_E {K : AbstractElementaryClass.{u}}
    [CategoricalInUnboundedlyMany K] {D : MinimalTypeData K} (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} {X : GeometricSystem K n L} (PX : X.IsPointed D)
    (hX : X.LargeVertices D) {R : ∀ s, s ∈ L → Set (X.vertex s).carrier}
    (hR : X.IsWitnessingPartition R) (t : Finset (Fin n)) :
    X.piecesBelow R t ⊆ (PX.mat hD hls0 hX t).E := by
  rintro _ ⟨s, hs, hst, z, hz, rfl⟩
  exact PX.piece_le_mem_E hD hls0 hX hR hs hst hz

/-- Equation (12) in matroid form. -/
theorem GeometricSystem.IsPointed.inP_eq_closure {K : AbstractElementaryClass.{u}}
    [CategoricalInUnboundedlyMany K] {D : MinimalTypeData K} (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} {X : GeometricSystem K n L} (PX : X.IsPointed D)
    (hX : X.LargeVertices D) {R : ∀ s, s ∈ L → Set (X.vertex s).carrier}
    (hR : X.IsWitnessingPartition R) (t : Finset (Fin n)) :
    X.inP t = (PX.mat hD hls0 hX t).closure (X.piecesBelow R t) := by
  rw [hR.2.2 t]
  exact PX.pcl_eq hD hls0 hX t (by rw [← PX.mat_E hD hls0 hX t]; exact PX.piecesBelow_subset_E hD hls0 hX hR t)

theorem infra_11_4_lower_span (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (X : GeometricSystem K n L) (PX : X.IsPointed D)
    (hX : X.LargeVertices D) (R : ∀ s, s ∈ L → Set (X.vertex s).carrier)
    (hR : X.IsWitnessingPartition R) (t : Finset (Fin n)) :
    RelativeSpan K X t = PointClosureOf (X.indep t)
      {y | ∃ u, ∃ hu : u ∈ L, ∃ hut : u ⊂ t, ∃ z, z ∈ R u hu ∧ X.le (le_of_lt hut) z = y} := by
  set M := PX.mat hD hls0 hX t
  have hE := PX.mat_E hD hls0 hX t
  set Gen : Set (X.vertex t).carrier :=
    {y | ∃ r, ∃ hrt : r ⊂ t, ∃ z, z ∈ X.inP r ∧ X.le (le_of_lt hrt) z = y} with hGen
  set Low : Set (X.vertex t).carrier :=
    {y | ∃ u, ∃ hu : u ∈ L, ∃ hut : u ⊂ t, ∃ z, z ∈ R u hu ∧ X.le (le_of_lt hut) z = y}
  have hGenE : Gen ⊆ M.E := by
    rintro _ ⟨r, hrt, z, hz, rfl⟩
    rw [← PX.mat_E hD hls0 hX r, PX.mat_le hD hls0 hX (le_of_lt hrt)] at hz
    exact hz
  have hLowGen : Low ⊆ Gen := by
    rintro _ ⟨w, hw, hwt, z, hz, rfl⟩
    refine ⟨w, hwt, z, ?_, rfl⟩
    rw [PX.inP_eq_closure hD hls0 hX hR w]
    refine (PX.mat hD hls0 hX w).subset_closure _ (PX.piecesBelow_subset_E hD hls0 hX hR w)
      ⟨w, hw, subset_rfl, z, hz, ?_⟩
    rw [X.le_refl]; rfl
  have hGenLow : Gen ⊆ M.closure Low := by
    rintro _ ⟨r, hrt, z, hz, rfl⟩
    rw [PX.inP_eq_closure hD hls0 hX hR r, PX.mat_le hD hls0 hX (le_of_lt hrt)] at hz
    refine M.closure_subset_closure ?_
      (Matroid.image_closure_comap M (X.le (le_of_lt hrt)) _ ⟨z, hz, rfl⟩)
    rintro _ ⟨y, ⟨w, hw, hwr, z', hz', rfl⟩, rfl⟩
    exact ⟨w, hw, Finset.ssubset_of_subset_of_ssubset hwr hrt, z', hz',
      (X.le_le_apply hwr (le_of_lt hrt) _ z').symm⟩
  have h1 : RelativeSpan K X t = M.closure Gen :=
    PX.pcl_eq hD hls0 hX t (by rw [← hE]; exact hGenE)
  rw [h1, PX.pcl_eq hD hls0 hX t (by rw [← hE]; exact hLowGen.trans hGenE)]
  exact subset_antisymm (M.closure_subset_closure_of_subset_closure hGenLow)
    (M.closure_subset_closure hLowGen)

end
end AEC
end

/-! ### From infra_11_4_criterion_fwd -/
section
/-!
- result: Lemma 11.4 (Replacement and extension of relative bases), arrows preserve relative independence
- excerpt: aec.tex 4362 "If pieces extend along an embedding, any finite independence calculation in a vertex over its lower span is the same calculation using the corresponding pieces in the larger independent set. Relative independence is therefore preserved."
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Contracting a flat spanned by an independent set is contracting the set, on independent sets. -/
theorem Matroid.contract_closure_indep_iff {α : Type*} (M : Matroid α) {C F : Set α}
    (hC : M.Indep C) : (M.contract (M.closure C)).Indep F ↔ (M.contract C).Indep F := by
  rw [Matroid.contract_closure_eq_contract_delete, Matroid.delete_indep_iff]
  refine ⟨fun h => h.1, fun h => ⟨h, Set.disjoint_left.2 fun r hr hrc => ?_⟩⟩
  obtain ⟨hdisj, hFC⟩ := hC.contract_indep_iff.1 h
  have hsub : C ⊆ (F ∪ C) \ {r} := fun c hc =>
    ⟨Or.inr hc, fun h' => hrc.2 ((Set.mem_singleton_iff.1 h') ▸ hc)⟩
  exact hFC.notMem_closure_sdiff_of_mem (Or.inl hr) (M.closure_subset_closure hsub hrc.1)

/-- The pieces of a witnessing partition strictly below `t`, at the vertex `t`. -/
def GeometricSystem.piecesStrictBelow {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} (X : GeometricSystem K n L)
    (R : ∀ s, s ∈ L → Set (X.vertex s).carrier) (t : Finset (Fin n)) : Set (X.vertex t).carrier :=
  {y | ∃ u, ∃ hu : u ∈ L, ∃ hut : u ⊂ t, ∃ z, z ∈ R u hu ∧ X.le (le_of_lt hut) z = y}

/-- Two pieces meeting at a vertex have the same label. -/
theorem GeometricSystem.IsWitnessingPartition.label_eq {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} {X : GeometricSystem K n L}
    {R : ∀ s, s ∈ L → Set (X.vertex s).carrier} (hR : X.IsWitnessingPartition R)
    {s w t : Finset (Fin n)} (hs : s ∈ L) (hw : w ∈ L) (hst : s ⊆ t) (hwt : w ⊆ t)
    {a : (X.vertex s).carrier} {b : (X.vertex w).carrier} (ha : a ∈ R s hs) (hb : b ∈ R w hw)
    (he : X.le hst a = X.le hwt b) : s = w := by
  by_contra hne
  refine Set.disjoint_left.1 (hR.1 s hs w hw hne) ⟨a, ha, rfl⟩ ⟨b, hb, ?_⟩
  rw [← X.le_le_apply hwt (Finset.subset_univ t), ← he, X.le_le_apply hst]

/-- In a pointed system, the pieces strictly below `t` are independent at `t` and span `D_t`. -/
theorem GeometricSystem.IsPointed.strictBelow_indep {K : AbstractElementaryClass.{u}}
    [CategoricalInUnboundedlyMany K] {D : MinimalTypeData K} (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} {X : GeometricSystem K n L} (PX : X.IsPointed D)
    (hX : X.LargeVertices D) {R : ∀ s, s ∈ L → Set (X.vertex s).carrier}
    (hR : X.IsWitnessingPartition R) (t : Finset (Fin n)) :
    (PX.mat hD hls0 hX t).Indep (X.piecesBelow R t) := by
  rw [PX.mat_le hD hls0 hX (Finset.subset_univ t), Matroid.indep_comap_image (X.le _).injective]
  refine Matroid.indep_of_forall_finite_subset_indep _ fun S hS hSf =>
    ((PX.indep_iff hD hls0 hX _ S).1 (hR.2.1 S hSf ?_)).2
  rintro _ hy
  obtain ⟨_, ⟨s, hs, hst, z, hz, rfl⟩, rfl⟩ := hS hy
  exact ⟨s, hs, z, hz, (X.le_le_apply _ _ _ z).symm⟩

theorem GeometricSystem.strictBelow_subset {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} (X : GeometricSystem K n L)
    (R : ∀ s, s ∈ L → Set (X.vertex s).carrier) (t : Finset (Fin n)) :
    X.piecesStrictBelow R t ⊆ X.piecesBelow R t := by
  rintro _ ⟨u, hu, hut, z, hz, rfl⟩
  exact ⟨u, hu, le_of_lt hut, z, hz, rfl⟩

theorem GeometricSystem.IsPointed.relativeSpan_eq_closure {K : AbstractElementaryClass.{u}}
    [CategoricalInUnboundedlyMany K] {D : MinimalTypeData K} (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} {X : GeometricSystem K n L} (PX : X.IsPointed D)
    (hX : X.LargeVertices D) {R : ∀ s, s ∈ L → Set (X.vertex s).carrier}
    (hR : X.IsWitnessingPartition R) (t : Finset (Fin n)) :
    RelativeSpan K X t = (PX.mat hD hls0 hX t).closure (X.piecesStrictBelow R t) := by
  rw [infra_11_4_lower_span K D hD hls0 X PX hX R hR t]
  exact PX.pcl_eq hD hls0 hX t (by
    rw [← PX.mat_E hD hls0 hX t]
    exact (X.strictBelow_subset R t).trans (PX.piecesBelow_subset_E hD hls0 hX hR t))

/-- Relative independence at `t` is independence after contracting the pieces strictly below. -/
theorem GeometricSystem.IsPointed.indepOver_iff_strict {K : AbstractElementaryClass.{u}}
    [CategoricalInUnboundedlyMany K] {D : MinimalTypeData K} (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} {X : GeometricSystem K n L} (PX : X.IsPointed D)
    (hX : X.LargeVertices D) {R : ∀ s, s ∈ L → Set (X.vertex s).carrier}
    (hR : X.IsWitnessingPartition R) (t : Finset (Fin n)) (F : Set (X.vertex t).carrier) :
    X.IndepOver t F ↔ ((PX.mat hD hls0 hX t).contract (X.piecesStrictBelow R t)).Indep F := by
  rw [PX.indepOver_iff hD hls0 hX t, PX.relativeSpan_eq_closure hD hls0 hX hR t,
    Matroid.contract_closure_indep_iff _
      ((PX.strictBelow_indep hD hls0 hX hR t).subset (X.strictBelow_subset R t))]

theorem infra_11_4_criterion_fwd (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (X Y : GeometricSystem K n L) (PX : X.IsPointed D)
    (PY : Y.IsPointed D) (hX : X.LargeVertices D) (hY : Y.LargeVertices D)
    (f : PointedSystemEmb PX PY) (hf : f.IsArrow) : f.PreservesRelIndep := by
  -- aec.tex 4362: "If pieces extend along an embedding, any finite independence calculation in a
  -- vertex over its lower span is the same calculation using the corresponding pieces in the
  -- larger independent set."
  classical
  obtain ⟨R, Q, hR, hQ, hRQ⟩ := hf
  intro t F _ hF
  set Mx := PX.mat hD hls0 hX t
  set My := PY.mat hD hls0 hY t
  set g := f.onVertex t
  have hMx : Mx = My.comap g := f.mat_comap hD hls0 hX hY t
  have hcomm : ∀ {s : Finset (Fin n)} (hst : s ⊆ t) (z : (X.vertex s).carrier),
      g (X.le hst z) = Y.le hst (f.onVertex s z) := fun hst z => DFunLike.congr_fun (f.comm hst) z
  set CX := X.piecesStrictBelow R t
  set CY := Y.piecesStrictBelow Q t
  set A := g '' CX
  set Ix := g '' X.piecesBelow R t
  have hCXI : Mx.Indep CX := (PX.strictBelow_indep hD hls0 hX hR t).subset (X.strictBelow_subset R t)
  have hPBY : My.Indep (Y.piecesBelow Q t) := PY.strictBelow_indep hD hls0 hY hQ t
  have hAY : A ⊆ CY := by
    rintro _ ⟨_, ⟨u, hu, hut, z, hz, rfl⟩, rfl⟩
    exact ⟨u, hu, hut, f.onVertex u z, hRQ u hu ⟨z, hz, rfl⟩, (hcomm _ z).symm⟩
  have hIxY : Ix ⊆ Y.piecesBelow Q t := by
    rintro _ ⟨_, ⟨u, hu, hut, z, hz, rfl⟩, rfl⟩
    exact ⟨u, hu, hut, f.onVertex u z, hRQ u hu ⟨z, hz, rfl⟩, (hcomm _ z).symm⟩
  have hAIx : A ⊆ Ix := Set.image_mono (X.strictBelow_subset R t)
  have hIxCY : Ix ∩ CY ⊆ A := by
    rintro _ ⟨⟨_, ⟨u, hu, hut, z, hz, rfl⟩, rfl⟩, ⟨w, hw, hwt, z', hz', he⟩⟩
    rw [hcomm] at he
    have huw := hQ.label_eq hw hu (le_of_lt hwt) hut hz' (hRQ u hu ⟨z, hz, rfl⟩) he
    subst huw
    exact ⟨_, ⟨_, hu, hwt, z, hz, rfl⟩, rfl⟩
  have hCYsub : CY ⊆ Y.piecesBelow Q t := Y.strictBelow_subset Q t
  have hAI : My.Indep A := hPBY.subset (hAY.trans hCYsub)
  -- transport the relative independence of `F` to `Y` over the image pieces `A`
  have hFX := (PX.indepOver_iff_strict hD hls0 hX hR t F).1 hF
  obtain ⟨hFCX, hFCXI⟩ := hCXI.contract_indep_iff.1 hFX
  have hFA : (My.contract A).Indep (g '' F) := by
    refine hAI.contract_indep_iff.2 ⟨(Set.disjoint_image_iff g.injective).2 hFCX, ?_⟩
    rw [← Set.image_union]
    rw [hMx] at hFCXI
    exact (Matroid.indep_comap_image g.injective).1 hFCXI
  set Js := Ix \ A
  set W := CY \ A
  set N := My.contract A
  have hJsW : Disjoint Js W := Set.disjoint_left.2 fun y hy hyW =>
    hy.2 (hIxCY ⟨hy.1, hyW.1⟩)
  have hN1 : N.Indep (Js ∪ W) := by
    refine hAI.contract_indep_iff.2 ⟨?_, hPBY.subset ?_⟩
    · exact Set.disjoint_union_left.2 ⟨Set.disjoint_sdiff_left, Set.disjoint_sdiff_left⟩
    · exact Set.union_subset (Set.union_subset (Set.sdiff_subset.trans hIxY)
        (Set.sdiff_subset.trans hCYsub)) (hAY.trans hCYsub)
  have hN3 : g '' F ⊆ N.closure Js := by
    have hFP : F ⊆ Mx.closure (X.piecesBelow R t) := by
      rw [← PX.inP_eq_closure hD hls0 hX hR t]; exact hF.1
    have h1 : g '' F ⊆ My.closure Ix := by
      refine (Set.image_mono hFP).trans ?_
      rw [hMx]; exact Matroid.image_closure_comap _ _ _
    have hJA : Js ∪ A = Ix := Set.sdiff_union_of_subset hAIx
    rw [Matroid.contract_closure_eq, hJA]
    exact Set.subset_sdiff.2 ⟨h1, (Set.disjoint_image_iff g.injective).2 hFCX⟩
  obtain ⟨hN4, hFW⟩ := infra_pm_skew N hFA hN3 hN1 hJsW
  have hCYI : My.Indep CY := hPBY.subset hCYsub
  rw [PY.indepOver_iff_strict hD hls0 hY hQ t]
  obtain ⟨hdA, hFWA⟩ := hAI.contract_indep_iff.1 hN4
  have hAW : W ∪ A = CY := Set.sdiff_union_of_subset hAY
  refine hCYI.contract_indep_iff.2 ⟨?_, ?_⟩
  · rw [← hAW]
    exact Set.disjoint_union_right.2 ⟨hFW, Set.disjoint_of_subset_left Set.subset_union_left hdA⟩
  · rw [← hAW, ← Set.union_assoc]; exact hFWA

end
end AEC
end

/-! ### From infra_11_4_piece_relbasis -/
section
/-!
- result: Lemma 11.4 (Replacement and extension of relative bases), pieces of a witnessing partition are relative bases
- excerpt: aec.tex 4358 "D_s(X) = cl(⋃_{u∈L, u⊊s} H_u)"; with Equation (12) at s and independence of the whole partition, H_s is a basis of P(X_s) over D_s(X) (used at 4364 "Preservation implies that B_s is independent over D_s(Y)").
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_4_piece_relbasis (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (X : GeometricSystem K n L) (PX : X.IsPointed D)
    (hX : X.LargeVertices D) (R : ∀ s, s ∈ L → Set (X.vertex s).carrier)
    (hR : X.IsWitnessingPartition R) (s : Finset (Fin n)) (hs : s ∈ L) :
    X.IsRelBasis s (R s hs) := by
  -- aec.tex 4358: `D_s(X) = cl(⋃_{u⊊s} H_u)`; the whole partition is independent, so `H_s` is
  -- independent over the pieces strictly below `s`, and Equation (12) at `s` gives the span.
  classical
  set T := PX.mat hD hls0 hX Finset.univ
  set Ms := PX.mat hD hls0 hX s
  set ι := X.le (Finset.subset_univ s)
  have hlab : ∀ {w v : Finset (Fin n)} (hw : w ∈ L) (hv : v ∈ L) {a b}, a ∈ R w hw → b ∈ R v hv →
      X.le (Finset.subset_univ w) a = X.le (Finset.subset_univ v) b → w = v := by
    intro w v hw hv a b ha hb he
    by_contra hne
    exact Set.disjoint_left.1 (hR.1 w hw v hv hne) ⟨a, ha, rfl⟩ ⟨b, hb, he.symm⟩
  set All : Set (X.vertex Finset.univ).carrier :=
    {y | ∃ w, ∃ hw : w ∈ L, ∃ z, z ∈ R w hw ∧ X.le (Finset.subset_univ w) z = y}
  have hAll : T.Indep All := Matroid.indep_of_forall_finite_subset_indep _ fun S hS hSf =>
    ((PX.indep_iff hD hls0 hX _ S).1 (hR.2.1 S hSf hS)).2
  set Cs : Set (X.vertex s).carrier :=
    {y | ∃ w, ∃ hw : w ∈ L, ∃ hws : w ⊂ s, ∃ z, z ∈ R w hw ∧ X.le (le_of_lt hws) z = y}
  have hCsE : Cs ⊆ Ms.E := by
    rintro _ ⟨w, hw, hws, z, hz, rfl⟩
    exact PX.piece_le_mem_E hD hls0 hX hR hw _ hz
  have himg : ∀ {w : Finset (Fin n)} (hws : w ⊆ s) (z : (X.vertex w).carrier),
      ι (X.le hws z) = X.le (Finset.subset_univ w) z := fun hws z => X.le_le_apply hws _ _ z
  have hMs : Ms = T.comap ι := PX.mat_le hD hls0 hX (Finset.subset_univ s)
  have hindS : ∀ S, Ms.Indep S ↔ T.Indep (ι '' S) := fun S => by
    rw [hMs]; exact Matroid.indep_comap_image ι.injective
  have hDs : RelativeSpan K X s = Ms.closure Cs := by
    rw [infra_11_4_lower_span K D hD hls0 X PX hX R hR s]
    exact PX.pcl_eq hD hls0 hX s (by rw [← PX.mat_E hD hls0 hX s]; exact hCsE)
  set Rs := R s hs
  have hunion : ι '' (Rs ∪ Cs) ⊆ All := by
    rintro _ ⟨y, hy | ⟨w, hw, hws, z, hz, rfl⟩, rfl⟩
    · exact ⟨s, hs, y, hy, rfl⟩
    · exact ⟨w, hw, z, hz, (himg _ z).symm⟩
  have hRC : Ms.Indep (Rs ∪ Cs) := (hindS _).2 (hAll.subset hunion)
  have hCsI : Ms.Indep Cs := hRC.subset Set.subset_union_right
  have hdisj : Disjoint Rs Cs := by
    refine Set.disjoint_left.2 fun r hr hrC => ?_
    obtain ⟨w, hw, hws, z, hz, he⟩ := hrC
    exact (ne_of_lt hws) (hlab hw hs hz hr (by rw [← he]; exact (himg _ z).symm))
  have hRsE : Rs ⊆ Ms.E := hRC.subset_ground.trans' Set.subset_union_left
  refine ⟨?_, ?_⟩
  · rw [PX.indepOver_iff hD hls0 hX s, hDs, Matroid.contract_closure_eq_contract_delete,
      Matroid.delete_indep_iff]
    refine ⟨(hCsI.contract_indep_iff).2 ⟨hdisj, hRC⟩, Set.disjoint_left.2 fun r hr hrc => ?_⟩
    have hsub : Cs ⊆ (Rs ∪ Cs) \ {r} := fun c hc =>
      ⟨Or.inr hc, fun h => hrc.2 ((Set.mem_singleton_iff.1 h) ▸ hc)⟩
    exact hRC.notMem_closure_sdiff_of_mem (Or.inl hr) (Ms.closure_subset_closure hsub hrc.1)
  · rw [hDs, PX.pcl_eq hD hls0 hX s (by
        rw [← PX.mat_E hD hls0 hX s]; exact Set.union_subset hRsE (Ms.closure_subset_ground _)),
      Ms.closure_union_closure_right_eq, PX.inP_eq_closure hD hls0 hX hR s]
    congr 1
    ext y
    constructor
    · rintro ⟨w, hw, hws, z, hz, rfl⟩
      rcases eq_or_ne w s with rfl | hne
      · left
        rw [X.le_refl]; exact hz
      · exact Or.inr ⟨w, hw, Finset.ssubset_iff_subset_ne.2 ⟨hws, hne⟩, z, hz, rfl⟩
    · rintro (hy | ⟨w, hw, hws, z, hz, rfl⟩)
      · exact ⟨s, hs, subset_rfl, y, hy, by rw [X.le_refl]; rfl⟩
      · exact ⟨w, hw, le_of_lt hws, z, hz, rfl⟩

end
end AEC
end
