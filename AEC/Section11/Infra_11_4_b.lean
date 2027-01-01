module

public import AEC.Section11.Infra_11_4_a
public import AEC.Section11.Lemma115
public import AEC.Section11.Infra_11_5_a

@[expose] public section
/-! ### From infra_11_4_replace_one -/
section
/-!
- result: Lemma 11.4 (Replacement and extension of relative bases), replacing one piece
- excerpt: aec.tex 4360 "Replacing H_s by any basis of the same flat over its lower span preserves both independence and the span of the union. Explicitly, let C be the current pieces below s. Then cl(C ∪ B_s) = cl(C ∪ H_s) = P(X_s), and C ∪ B_s is independent. The remaining current pieces were independent over cl(C ∪ H_s), since the full current partition was independent. They remain independent over the equal flat cl(C ∪ B_s). Thus the new full partition is independent and has the same span."
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem GeometricSystem.replacePiece_self {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} (X : GeometricSystem K n L)
    (R : ∀ s, s ∈ L → Set (X.vertex s).carrier) (s : Finset (Fin n)) (hs : s ∈ L)
    (B : Set (X.vertex s).carrier) : X.replacePiece R s B s hs = B := by
  simp [GeometricSystem.replacePiece]

theorem GeometricSystem.replacePiece_ne {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} (X : GeometricSystem K n L)
    (R : ∀ s, s ∈ L → Set (X.vertex s).carrier) (s : Finset (Fin n))
    (B : Set (X.vertex s).carrier) {w : Finset (Fin n)} (hw : w ∈ L) (h : w ≠ s) :
    X.replacePiece R s B w hw = R w hw := by
  simp [GeometricSystem.replacePiece, h]

theorem infra_11_4_replace_one (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (X : GeometricSystem K n L) (PX : X.IsPointed D)
    (hX : X.LargeVertices D) (R : ∀ s, s ∈ L → Set (X.vertex s).carrier)
    (hR : X.IsWitnessingPartition R) (s : Finset (Fin n)) (hs : s ∈ L)
    (B : Set (X.vertex s).carrier) (hB : X.IsRelBasis s B) :
    X.IsWitnessingPartition (X.replacePiece R s B) := by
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
  set C := ι '' Cs
  have hC : C = {y | ∃ w, ∃ hw : w ∈ L, ∃ hws : w ⊂ s, ∃ z, z ∈ R w hw ∧
      X.le (Finset.subset_univ w) z = y} := by
    ext y
    constructor
    · rintro ⟨_, ⟨w, hw, hws, z, hz, rfl⟩, rfl⟩
      exact ⟨w, hw, hws, z, hz, (himg _ z).symm⟩
    · rintro ⟨w, hw, hws, z, hz, rfl⟩
      exact ⟨_, ⟨w, hw, hws, z, hz, rfl⟩, himg _ z⟩
  have hCAll : C ⊆ All := by
    rw [hC]; rintro _ ⟨w, hw, -, z, hz, rfl⟩; exact ⟨w, hw, z, hz, rfl⟩
  have hMs : Ms = T.comap ι := PX.mat_le hD hls0 hX (Finset.subset_univ s)
  have hindS : ∀ S, Ms.Indep S ↔ T.Indep (ι '' S) := fun S => by
    rw [hMs]; exact Matroid.indep_comap_image ι.injective
  have hclS : ∀ S, ι '' Ms.closure S ⊆ T.closure (ι '' S) := fun S => by
    rw [hMs]; exact Matroid.image_closure_comap _ _ _
  have hCI : T.Indep C := hAll.subset hCAll
  have hCsI : Ms.Indep Cs := (hindS Cs).2 hCI
  have hDs : RelativeSpan K X s = Ms.closure Cs := by
    rw [infra_11_4_lower_span K D hD hls0 X PX hX R hR s]
    exact PX.pcl_eq hD hls0 hX s (by rw [← PX.mat_E hD hls0 hX s]; exact hCsE)
  obtain ⟨hBov, hBspan⟩ := hB
  have hBc := (PX.indepOver_iff hD hls0 hX s B).1 hBov
  rw [hDs, Matroid.contract_closure_eq_contract_delete, Matroid.delete_indep_iff] at hBc
  obtain ⟨hBdisj, hBCs⟩ := (hCsI.contract_indep_iff).1 hBc.1
  have hBP : B ⊆ X.inP s := hBov.1
  have hPs1 : X.inP s = Ms.closure (B ∪ Cs) := by
    rw [hBspan, hDs, PX.pcl_eq hD hls0 hX s]
    · exact Ms.closure_union_closure_right_eq B Cs
    · exact Set.union_subset hBP (by rw [← PX.mat_E hD hls0 hX s]; exact Ms.closure_subset_ground _)
  have hPs2 : X.inP s = Ms.closure (X.piecesBelow R s) := PX.inP_eq_closure hD hls0 hX hR s
  set Js := ι '' R s hs
  set B' := ι '' B
  set W := All \ (C ∪ Js)
  have hB'C : Disjoint B' C := (Set.disjoint_image_iff ι.injective).2 hBdisj
  have hB'CI : T.Indep (B' ∪ C) := by rw [← Set.image_union]; exact (hindS _).1 hBCs
  have hRsP : R s hs ⊆ X.inP s := by
    intro r hr
    rw [hPs2]
    refine Ms.subset_closure _ (PX.piecesBelow_subset_E hD hls0 hX hR s)
      ⟨s, hs, subset_rfl, r, hr, ?_⟩
    rw [X.le_refl]; rfl
  have hBelow : ι '' X.piecesBelow R s ⊆ Js ∪ C := by
    rintro _ ⟨_, ⟨w, hw, hws, z, hz, rfl⟩, rfl⟩
    rcases eq_or_ne w s with rfl | hne
    · refine Or.inl ⟨z, hz, ?_⟩
      show X.le _ z = X.le _ (X.le hws z)
      rw [X.le_le_apply hws _ (Finset.subset_univ w)]
    · refine Or.inr ⟨_, ⟨w, hw, Finset.ssubset_iff_subset_ne.2 ⟨hws, hne⟩, z, hz, rfl⟩, rfl⟩
  have hB'cl : B' ⊆ T.closure (Js ∪ C) := by
    have h1 : B' ⊆ ι '' Ms.closure (X.piecesBelow R s) := Set.image_mono (hPs2 ▸ hBP)
    exact h1.trans ((hclS _).trans (T.closure_subset_closure hBelow))
  have hJsAll : Js ⊆ All := by rintro _ ⟨z, hz, rfl⟩; exact ⟨s, hs, z, hz, rfl⟩
  have hJsC : Disjoint Js C := by
    rw [Set.disjoint_left, hC]
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hws, z', hz', he⟩
    exact (ne_of_lt hws) (hlab hw hs hz' hz he)
  have hWC : Disjoint W C := Set.disjoint_left.2 fun y hy hyC => hy.2 (Or.inl hyC)
  have hJsW : Disjoint Js W := Set.disjoint_left.2 fun y hy hyW => hyW.2 (Or.inr hy)
  set N := T.contract C
  have hN1 : N.Indep (Js ∪ W) := (hCI.contract_indep_iff).2
    ⟨Set.disjoint_union_left.2 ⟨hJsC, hWC⟩,
      hAll.subset (Set.union_subset (Set.union_subset hJsAll Set.sdiff_subset) hCAll)⟩
  have hN2 : N.Indep B' := (hCI.contract_indep_iff).2 ⟨hB'C, hB'CI⟩
  have hN3 : B' ⊆ N.closure Js := by
    rw [Matroid.contract_closure_eq]
    exact fun y hy => ⟨hB'cl hy, Set.disjoint_left.1 hB'C hy⟩
  obtain ⟨hN4, hB'W⟩ := infra_pm_skew N hN2 hN3 hN1 hJsW
  have hFull : T.Indep ((B' ∪ W) ∪ C) := ((hCI.contract_indep_iff).1 hN4).2
  have hnotB' : ∀ {v} (hv : v ∈ L), v ≠ s → ∀ b ∈ R v hv, X.le (Finset.subset_univ v) b ∉ B' := by
    intro v hv hvs b hb hyB
    by_cases hyC : X.le (Finset.subset_univ v) b ∈ C
    · exact Set.disjoint_left.1 hB'C hyB hyC
    by_cases hyJ : X.le (Finset.subset_univ v) b ∈ Js
    · obtain ⟨r, hr, hre⟩ := hyJ
      exact hvs (hlab hv hs hb hr hre.symm)
    · exact Set.disjoint_left.1 hB'W hyB ⟨⟨v, hv, b, hb, rfl⟩, fun h => h.elim hyC hyJ⟩
  refine ⟨?_, ?_, ?_⟩
  · intro w hw v hv hwv
    rw [Set.disjoint_left]
    rintro y ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    rcases eq_or_ne w s with rfl | hws
    · rw [X.replacePiece_ne R w B hv (Ne.symm hwv)] at hb
      rw [X.replacePiece_self] at ha
      exact hnotB' hv (Ne.symm hwv) b hb (hab ▸ ⟨a, ha, rfl⟩)
    rcases eq_or_ne v s with rfl | hvs
    · rw [X.replacePiece_ne R v B hw hwv] at ha
      rw [X.replacePiece_self] at hb
      exact hnotB' hw hwv a ha (hab ▸ ⟨b, hb, rfl⟩)
    · rw [X.replacePiece_ne R s B hw hws] at ha
      rw [X.replacePiece_ne R s B hv hvs] at hb
      exact hwv (hlab hw hv ha hb hab.symm)
  · intro F hF hsub
    refine (PX.indep_iff hD hls0 hX _ F).2 ⟨hF, hFull.subset ?_⟩
    rintro _ hy
    obtain ⟨w, hw, z, hz, rfl⟩ := hsub hy
    rcases eq_or_ne w s with rfl | hws
    · rw [X.replacePiece_self] at hz
      exact Or.inl (Or.inl ⟨z, hz, rfl⟩)
    · rw [X.replacePiece_ne R s B hw hws] at hz
      by_cases hyC : X.le (Finset.subset_univ w) z ∈ C
      · exact Or.inr hyC
      by_cases hyJ : X.le (Finset.subset_univ w) z ∈ Js
      · obtain ⟨r, hr, hre⟩ := hyJ
        exact absurd (hlab hw hs hz hr hre.symm) hws
      · exact Or.inl (Or.inr ⟨⟨w, hw, z, hz, rfl⟩, fun h => h.elim hyC hyJ⟩)
  · intro t
    have hPt := PX.inP_eq_closure hD hls0 hX hR t
    by_cases hst : s ⊆ t
    · set Mt := PX.mat hD hls0 hX t
      have hMst : Ms = Mt.comap (X.le hst) := PX.mat_le hD hls0 hX hst
      have hclst : ∀ S, X.le hst '' Ms.closure S ⊆ Mt.closure (X.le hst '' S) := fun S => by
        rw [hMst]; exact Matroid.image_closure_comap _ _ _
      set P' := {y | ∃ w, ∃ hw : w ∈ L, ∃ hwt : w ⊆ t, ∃ z,
        z ∈ X.replacePiece R s B w hw ∧ X.le hwt z = y}
      have hP'E : P' ⊆ Mt.E := by
        rintro _ ⟨w, hw, hwt, z, hz, rfl⟩
        rcases eq_or_ne w s with rfl | hws
        · rw [X.replacePiece_self] at hz
          have h1 := hBP hz
          rw [← PX.mat_E hD hls0 hX w, PX.mat_le hD hls0 hX hst] at h1
          exact h1
        · rw [X.replacePiece_ne R s B hw hws] at hz
          exact PX.piece_le_mem_E hD hls0 hX hR hw hwt hz
      rw [PX.pcl_eq hD hls0 hX t (by rw [← PX.mat_E hD hls0 hX t]; exact hP'E), hPt]
      apply subset_antisymm
      · apply Mt.closure_subset_closure_of_subset_closure
        rintro _ ⟨w, hw, hwt, z, hz, rfl⟩
        rcases eq_or_ne w s with rfl | hws
        · have h1 : X.le hwt z ∈ X.le hwt '' Ms.closure (B ∪ Cs) := ⟨z, hPs1 ▸ hRsP hz, rfl⟩
          refine Mt.closure_subset_closure ?_ (hclst _ h1)
          rintro _ ⟨y, hy | ⟨w', hw', hw's, z', hz', rfl⟩, rfl⟩
          · exact ⟨w, hw, hwt, y, by rw [X.replacePiece_self]; exact hy, rfl⟩
          · refine ⟨w', hw', (le_of_lt hw's).trans hwt, z', ?_, (X.le_le_apply _ _ _ z').symm⟩
            rw [X.replacePiece_ne R w B hw' (ne_of_lt hw's)]; exact hz'
        · exact Mt.subset_closure _ hP'E ⟨w, hw, hwt, z, by rw [X.replacePiece_ne R s B hw hws]; exact hz, rfl⟩
      · apply Mt.closure_subset_closure_of_subset_closure
        rintro _ ⟨w, hw, hwt, z, hz, rfl⟩
        rcases eq_or_ne w s with rfl | hws
        · rw [X.replacePiece_self] at hz
          have h1 : X.le hwt z ∈ X.le hwt '' Ms.closure (X.piecesBelow R w) := ⟨z, hPs2 ▸ hBP hz, rfl⟩
          refine Mt.closure_subset_closure ?_ (hclst _ h1)
          rintro _ ⟨y, ⟨w', hw', hw's, z', hz', rfl⟩, rfl⟩
          exact ⟨w', hw', hw's.trans hwt, z', hz', (X.le_le_apply _ _ _ z').symm⟩
        · rw [X.replacePiece_ne R s B hw hws] at hz
          exact Mt.subset_closure _ (PX.piecesBelow_subset_E hD hls0 hX hR t) ⟨w, hw, hwt, z, hz, rfl⟩
    · have hset : {y | ∃ w, ∃ hw : w ∈ L, ∃ hwt : w ⊆ t, ∃ z,
          z ∈ X.replacePiece R s B w hw ∧ X.le hwt z = y} = X.piecesBelow R t := by
        ext y
        constructor
        · rintro ⟨w, hw, hwt, z, hz, rfl⟩
          have hws : w ≠ s := fun h => hst (h ▸ hwt)
          rw [X.replacePiece_ne R s B hw hws] at hz
          exact ⟨w, hw, hwt, z, hz, rfl⟩
        · rintro ⟨w, hw, hwt, z, hz, rfl⟩
          have hws : w ≠ s := fun h => hst (h ▸ hwt)
          exact ⟨w, hw, hwt, z, by rw [X.replacePiece_ne R s B hw hws]; exact hz, rfl⟩
      show X.inP t = PointClosureOf (X.indep t) _
      rw [hset]
      exact hR.2.2 t

end
end AEC
end

/-! ### From infra_11_4_assemble -/
section
/-!
- result: Lemma 11.4 (Replacement and extension of relative bases), first assertion
- excerpt: aec.tex 4356 "For each active s, choose any basis B_s of P(X_s) over D_s(X). Then the B_s form a witnessing partition for X."; 4360 "Applying this replacement at the finitely many active labels gives the first assertion and Equation (12) for the new partition."
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_4_assemble (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} :
    Lemma114Replace D n L := by
  classical
  intro X PX hX B hB
  let RS : Finset (Finset (Fin n)) → ∀ s, s ∈ L → Set (X.vertex s).carrier :=
    fun S s hs => if s ∈ S then B s hs else X.piece s hs
  have key : ∀ S, X.IsWitnessingPartition (RS S) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have : RS ∅ = X.piece := by funext s hs; simp [RS]
      rw [this]; exact PX.piece_witnessing
    | insert a S haS ih =>
      by_cases ha : a ∈ L
      · have : RS (insert a S) = X.replacePiece (RS S) a (B a ha) := by
          funext s hs
          by_cases h : s = a
          · subst h; simp [RS, GeometricSystem.replacePiece]
          · simp [RS, GeometricSystem.replacePiece, h]
        rw [this]
        exact infra_11_4_replace_one K D hD hls0 X PX hX _ ih a ha _ (hB a ha)
      · have : RS (insert a S) = RS S := by
          funext s hs
          have h : s ≠ a := fun h => ha (h ▸ hs)
          simp [RS, h]
        rw [this]; exact ih
  have : RS Finset.univ = B := by funext s hs; simp [RS]
  rw [← this]; exact key _

end
end AEC
end

/-! ### From infra_11_4_replace_root -/
section
/-!
- result: Lemma 11.4 (Replacement and extension of relative bases), first assertion at the root
  label, for the image of a root basis under a root isomorphism of pointed systems
- excerpt: aec.tex 4354 "Suppose X is a geometric system. For each active s, choose any basis B_s of
  P(X_s) over D_s(X). Then the B_s form a witnessing partition for X." At the root, D_∅(X) is the
  closure of the empty set (4338 "For t = ∅ this is the closure of the empty set in the
  pregeometry"). Proof 4360 "Replacing H_s by any basis of the same flat over its lower span
  preserves both independence and the span of the union."
- use: Theorem 11.9, aec.tex 4480 "If an auxiliary root basis has been chosen, replace the target
  root basis by its image under the prescribed root isomorphism; Lemma 11.4 permits that
  replacement without changing any prescribed nonroot piece."
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The pieces of `Z` with the root piece replaced by `B`. -/
def GeometricSystem.rootReplaced {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} (Z : GeometricSystem K n L) (B : Set (Z.vertex ∅).carrier) :
    ∀ s, s ∈ L → Set (Z.vertex s).carrier :=
  fun s hs => if h : s = ∅ then (by subst h; exact B) else Z.piece s hs

theorem infra_11_4_replace_root (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ θ : Cardinal.{u}, ∀ μ, θ ≤ μ →
      ∀ (Z Z' : GeometricSystem K n L) (PZ : Z.IsPointed D) (PZ' : Z'.IsPointed D),
        Z.UniformAt μ → Z'.UniformAt μ →
      ∀ e0 : (Z.vertex ∅).carrier ≃[K.τ] (Z'.vertex ∅).carrier,
        (∀ a, e0 (PZ.copy ∅ a) = PZ'.copy ∅ a) →
        Z'.IsWitnessingPartition (Z'.rootReplaced (e0 '' Z.piece ∅ hL.empty_mem)) := by
  refine ⟨D.lam0, fun μ hμ Z Z' PZ PZ' hZ hZ' e0 he0 => ?_⟩
  have hXZ : Z.LargeVertices D := fun t => infra_11_5_card_vertex hL hZ hμ t
  have hXZ' : Z'.LargeVertices D := fun t => infra_11_5_card_vertex hL hZ' hμ t
  have h0 : (∅ : Finset (Fin n)) ∈ L := hL.empty_mem
  set A := Z.piece ∅ h0
  set B := e0 '' A
  set M := PZ.mat hD hls0 hXZ ∅
  set M' := PZ'.mat hD hls0 hXZ' ∅
  have hcomp : e0.toEmbedding.comp (PZ.copy ∅) = PZ'.copy ∅ := by
    ext a; exact he0 a
  have hMM : M = M'.comap e0.toEmbedding :=
    pointMatroid_comap K D hD hls0 _ _ _ _ _ (Z.inK ∅) (Z'.inK ∅) (PZ.copy_strong ∅)
      (PZ'.copy_strong ∅) (strong_of_equiv K e0 (Z.inK ∅)) hcomp (hXZ ∅) (hXZ' ∅)
  -- the root piece is a basis of P(Z_∅)
  have hbelow : Z.piecesBelow Z.piece ∅ = A := by
    ext y
    constructor
    · rintro ⟨w, hw, hw0, z, hz, rfl⟩
      obtain rfl := Finset.subset_empty.1 hw0
      rw [Z.le_refl]; exact hz
    · intro hy
      exact ⟨∅, h0, subset_rfl, y, hy, by rw [Z.le_refl]; rfl⟩
  have hAI : M.Indep A := by
    have hMt := PZ.mat_le hD hls0 hXZ (Finset.subset_univ (∅ : Finset (Fin n)))
    show (PZ.mat hD hls0 hXZ ∅).Indep A
    rw [hMt, Matroid.indep_comap_image (Z.le _).injective]
    refine Matroid.indep_of_forall_finite_subset_indep _ fun S hS hSf => ?_
    refine ((PZ.indep_iff hD hls0 hXZ _ S).1 (PZ.piece_witnessing.2.1 S hSf ?_)).2
    intro y hy
    obtain ⟨a, ha, rfl⟩ := hS hy
    exact ⟨∅, h0, a, ha, rfl⟩
  have hAspan : M.closure A = M.E := by
    rw [PZ.mat_E hD hls0 hXZ ∅, PZ.inP_eq_closure hD hls0 hXZ PZ.piece_witnessing ∅, hbelow]
  have hBI : M'.Indep B := by
    have := hAI
    rw [hMM, Matroid.indep_comap_image e0.toEmbedding.injective] at this; exact this
  have hBspan : M'.closure B = M'.E := by
    have h1 := hAspan
    rw [hMM, Matroid.comap_closure_eq, Matroid.comap_ground_eq] at h1
    exact Set.preimage_injective.2 e0.surjective h1
  -- the relative span at the root is the closure of the empty set
  have hrs : RelativeSpan K Z' ∅ = M'.closure ∅ := by
    have hg : {y : (Z'.vertex ∅).carrier | ∃ r, ∃ hrt : r ⊂ ∅, ∃ z, z ∈ Z'.inP r ∧
        Z'.le (le_of_lt hrt) z = y} = ∅ := by
      ext y; simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨r, hrt, -⟩; exact Finset.not_ssubset_empty r hrt
    unfold RelativeSpan
    rw [hg]
    exact PZ'.pcl_eq hD hls0 hXZ' ∅ (Set.empty_subset _)
  have hrel : Z'.IsRelBasis ∅ B := by
    refine ⟨(PZ'.indepOver_iff hD hls0 hXZ' ∅ B).2 ?_, ?_⟩
    · rw [hrs, (M'.empty_indep.isBasis_closure).contract_indep_iff, Set.union_empty]
      exact ⟨hBI, hBI.disjoint_loops.symm⟩
    · rw [hrs, PZ'.pcl_eq hD hls0 hXZ' ∅, M'.closure_union_closure_right_eq, Set.union_empty,
        hBspan, PZ'.mat_E]
      exact Set.union_subset (by rw [← PZ'.mat_E hD hls0 hXZ' ∅]; exact hBI.subset_ground)
        (by rw [← PZ'.mat_E hD hls0 hXZ' ∅]; exact M'.closure_subset_ground _)
  have heq : Z'.rootReplaced B = Z'.replacePiece Z'.piece ∅ B := by
    funext w hw
    by_cases h : w = ∅
    · subst h; simp [GeometricSystem.rootReplaced, GeometricSystem.replacePiece]
    · simp [GeometricSystem.rootReplaced, GeometricSystem.replacePiece, h]
  rw [heq]
  exact infra_11_4_replace_one K D hD hls0 Z' PZ' hXZ' Z'.piece PZ'.piece_witnessing ∅ h0 B hrel

end
end AEC
end

/-! ### From infra_11_4_extend_of_preserves -/
section
/-!
- result: Lemma 11.4 (Replacement and extension of relative bases), partitions extend along relative-independence preserving embeddings
- excerpt: aec.tex 4364 "Conversely, let (B_s) be an arbitrary witnessing partition of the domain, viewed as a subsystem of Y. Preservation implies that B_s is independent over D_s(Y). Extend it to a relative basis B_s ∪ C_s of P(Y_s) over D_s(Y). The first assertion, applied to Y, says that these choices assemble into a witnessing partition of Y. This proves both the equivalence and the final assertion."
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem GeometricSystem.IndepOver.mono {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} {X : GeometricSystem K n L} {t : Finset (Fin n)}
    {F G : Set (X.vertex t).carrier} (hF : X.IndepOver t F) (hG : G ⊆ F) : X.IndepOver t G :=
  ⟨hG.trans hF.1, Set.disjoint_of_subset_left hG hF.2.1,
    fun G' hG' => hF.2.2 G' (hG'.trans hG)⟩

/-- Preservation of finite relative independence gives preservation for arbitrary sets: the
definition of relative independence is finitary. -/
theorem PointedSystemEmb.PreservesRelIndep.image {K : AbstractElementaryClass.{u}} {D : MinimalTypeData K}
    {n : ℕ} {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L}
    {PX : X.IsPointed D} {PY : Y.IsPointed D} {f : PointedSystemEmb PX PY}
    (hf : f.PreservesRelIndep) {t : Finset (Fin n)} {F : Set (X.vertex t).carrier}
    (hF : X.IndepOver t F) : Y.IndepOver t (f.onVertex t '' F) := by
  have hpt : ∀ x ∈ F, Y.IndepOver t {f.onVertex t x} := fun x hx => by
    have := hf t {x} (Set.finite_singleton x) (hF.mono (Set.singleton_subset_iff.2 hx))
    rwa [Set.image_singleton] at this
  refine ⟨?_, ?_, fun G hG hGfin J hJ hJfin hJi => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact (hpt x hx).1 rfl
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    exact Set.disjoint_left.1 (hpt x hx).2.1 rfl
  · obtain ⟨G', hG'F, hG'fin, rfl⟩ : ∃ G', G' ⊆ F ∧ G'.Finite ∧ f.onVertex t '' G' = G := by
      refine ⟨f.onVertex t ⁻¹' G ∩ F, Set.inter_subset_right,
        (hGfin.preimage (f.onVertex t).injective.injOn).subset Set.inter_subset_left, ?_⟩
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; exact hx.1
      · intro hy; obtain ⟨x, hx, rfl⟩ := hG hy; exact ⟨x, ⟨hy, hx⟩, rfl⟩
    exact (hf t G' hG'fin (hF.mono hG'F)).2.2 _ subset_rfl (hGfin) J hJ hJfin hJi

theorem infra_11_4_extend_of_preserves (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (X Y : GeometricSystem K n L) (PX : X.IsPointed D)
    (PY : Y.IsPointed D) (hX : X.LargeVertices D) (hY : Y.LargeVertices D)
    (f : PointedSystemEmb PX PY) (hf : f.PreservesRelIndep)
    (R : ∀ s, s ∈ L → Set (X.vertex s).carrier) (hR : X.IsWitnessingPartition R) :
    ∃ Q : ∀ s, s ∈ L → Set (Y.vertex s).carrier, Y.IsWitnessingPartition Q ∧
      ∀ s (hs : s ∈ L), f.onVertex s '' R s hs ⊆ Q s hs := by
  -- aec.tex 4364: "Preservation implies that B_s is independent over D_s(Y). Extend it to a
  -- relative basis B_s ∪ C_s of P(Y_s) over D_s(Y). The first assertion, applied to Y, says that
  -- these choices assemble into a witnessing partition of Y."
  have hind : ∀ s (hs : s ∈ L), Y.IndepOver s (f.onVertex s '' R s hs) := fun s hs =>
    hf.image (infra_11_4_piece_relbasis K D hD hls0 X PX hX R hR s hs).1
  choose Q hRQ hQ using fun s (hs : s ∈ L) =>
    infra_11_4_extend_relbasis K D hD hls0 Y PY hY s _ (hind s hs)
  exact ⟨Q, infra_11_4_assemble K D hD hls0 Y PY hY Q hQ, hRQ⟩

end
end AEC
end
