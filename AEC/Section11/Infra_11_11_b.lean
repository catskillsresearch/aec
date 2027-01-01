module

public import AEC.Section11.Infra_11_11_a_a
public import AEC.Section11.Infra_11_11_a_b_a
public import AEC.Section7.GeneralTheorem713Scheme
public import AEC.Section7.GeneralPackage
public import AEC.Section7.infra_74_alldom_reindex
public import AEC.Section11.Infra_11_11_a_b_b
public import AEC.Section11.Claim1111
public import AEC.Section11.Lemma114
public import AEC.Section11.Lemma114Support
public import AEC.Section11.Infra_11_4_a
public import AEC.Section11.JointFreshSome
public import AEC.Section11.Infra_11_4_b
public import AEC.Section11.Infra_11_10_s0_b_b
public import AEC.Section11.TiledRich
public import AEC.Section11.Claim1112Bounded
public import AEC.Section11.Infra_11_5_a
public import AEC.Section6.infra_69s_exists_seq

@[expose] public section
/-! ### From infra_11_11_dominated -/
section
/-!
- result: Claim 11.11 (Free lifts preserve freshness)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:730-740
- step: A bounded jointly fresh list is consequently product-independent in the sense of Theorem 7.13.
- excerpt: A bounded jointly fresh list is consequently product-independent in the sense of Theorem 7.13. That theorem gives its unique whole type and its witnessing free chains; its all-dominated-hull conclusion gives existence over the list.

Theorem 7.13 holds "at a sufficiently closed eligible level" (aec.tex 3270), so the bounded clause
is asserted on an eligible subclass `T'` of the tail `T` (the levels of Theorem 7.13). Proof: the list is product-independent
(`infra_11_11_fresh_pi`); its singletons have the types fixed by their labels
(`infra_11_11_fresh_one`); Theorem 7.13 (1) gives the unique whole type and 7.13 (3) the
all-dominated hull.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_11_11_fl_choose -/
section
/-!
- result: Claim 11.11, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:709-712
- step: from a family of more than ℵ₀ tuples of which, over every finite set of points, all but ℵ₀ are points outside its relative closure, choose m of them, avoiding a countable set of indices, that are distinct and independent over D_s.
- excerpt: aec.tex 4454 "Choose the family longer than the union of these finitely many exceptional sets. One approximating tuple (a_1, ..., a_m) is independent modulo D_s(X)"
- note: proved (Dec 15). Stub (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_11_fl_approx` (see HOLES-NOTES "infra_11_11_fl_approx split").
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Choice of a common good index set (aec.tex 4454). REPAIR OF ENGLISH PROOF: the `m` entries are
chosen one at a time, each a point outside the relative closure of the earlier ones, rather than
as one approximating tuple of a jointly fresh `m`-tuple (see HOLES-NOTES "infra_11_11_fl_approx
split"). -/
theorem infra_11_11_fl_choose (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} {X : GeometricSystem K n L} (PX : X.IsPointed D)
    (s : Finset (Fin n)) {I : Type u} (r : I → (X.vertex s).carrier) (hI : ℵ₀ < #I)
    (B : Set I) (hB : #B ≤ ℵ₀)
    (hgood : ∀ A : Set (X.vertex s).carrier, A.Finite → A ⊆ X.inP s →
      #{i : I // ¬ (r i ∈ X.inP s ∧
        ¬ InClosure (X.indep s) (A ∪ RelativeSpan K X s) (r i))} ≤ ℵ₀)
    (m : ℕ) :
    ∃ g : Fin m → I, (∀ k, g k ∉ B) ∧ Function.Injective (fun k => r (g k)) ∧
      X.IndepOver s (Set.range (fun k => r (g k))) := by
  classical
  induction m with
  | zero =>
    refine ⟨Fin.elim0, fun k => k.elim0, fun a => a.elim0, ?_⟩
    have h0 : Set.range (fun k : Fin 0 => r (Fin.elim0 k)) = ∅ := Set.range_eq_empty _
    rw [h0]
    refine ⟨Set.empty_subset _, Set.empty_disjoint _, fun G hG _ J _ _ hJ => ?_⟩
    rw [Set.subset_empty_iff.1 hG, Set.empty_union]
    exact hJ
  | succ m ih =>
    obtain ⟨g, hgB, hginj, hgind⟩ := ih
    have hAfin : (Set.range (fun k => r (g k))).Finite := Set.finite_range _
    have hbad := hgood _ hAfin hgind.1
    have hex : ∃ i, i ∉ B ∧ (r i ∈ X.inP s ∧ ¬ InClosure (X.indep s)
        (Set.range (fun k => r (g k)) ∪ RelativeSpan K X s) (r i)) := by
      by_contra hne
      push Not at hne
      have hsub : (Set.univ : Set I) ⊆ B ∪ {i | ¬ (r i ∈ X.inP s ∧ ¬ InClosure (X.indep s)
          (Set.range (fun k => r (g k)) ∪ RelativeSpan K X s) (r i))} := by
        intro i _
        by_cases hi : i ∈ B
        · exact Or.inl hi
        · right
          intro h
          exact h.2 (hne i hi h.1)
      have h1 := Cardinal.mk_le_mk_of_subset hsub
      rw [Cardinal.mk_univ] at h1
      have h2 := (h1.trans (Cardinal.mk_union_le _ _)).trans (add_le_add hB hbad)
      rw [Cardinal.aleph0_add_aleph0] at h2
      exact absurd hI (not_lt.2 h2)
    obtain ⟨i, hiB, hiP, hincl⟩ := hex
    obtain ⟨hnA, hind'⟩ :=
      infra_11_11_fl_indep_insert K hD hls0 PX s _ hAfin hgind (r i) hiP hincl
    have hfun : (fun k => r ((Fin.cons i g : Fin (m + 1) → I) k)) =
        Fin.cons (r i) (fun k => r (g k)) := by
      funext k
      exact Fin.cases rfl (fun k => rfl) k
    refine ⟨Fin.cons i g, fun k => ?_, ?_, ?_⟩
    · exact Fin.cases (by simpa using hiB) (fun k => by simpa using hgB k) k
    · rw [hfun, Fin.cons_injective_iff]
      exact ⟨hnA, hginj⟩
    · rw [hfun, Fin.range_cons]
      exact hind'

end
end AEC
end

/-! ### From infra_11_11_fl_fresh_free -/
section
/-!
- result: Claim 11.11, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:705-706
- step: a fresh coordinate is a point, independent over the image of any set of points of the base together with the lower span.
- excerpt: aec.tex 4454 "choose an m-tuple b jointly fresh over X ... and is consequently independent modulo D_s(X)"; 4608 "At a single label s, the corresponding condition is independence over cl(P(X_s) ∪ D_s(Y))."
- note: proved (Dec 15). Stub (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_11_fl_approx` (see HOLES-NOTES "infra_11_11_fl_approx split").
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- A coordinate fresh over `X` at the active label `s` (in a complementary piece) is a point of
`Y_s` outside `cl(g[A] ∪ D_s(Y))` for every set `A` of points of `X_s` (aec.tex 4454, 4608). -/
theorem infra_11_11_fl_fresh_free (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L} (PX : X.IsPointed D)
    (PY : Y.IsPointed D) (g : GeometricArrow K X Y) (hg : g.IsPointed PX PY)
    (s : Finset (Fin n)) (hs : s ∈ L) (x : (Y.vertex s).carrier)
    (hx : JointlyFreshIndexed g (fun _ : PUnit.{u+1} => s) (fun _ => hs) (fun _ => x))
    (A : Set (X.vertex s).carrier) (hA : A ⊆ X.inP s) :
    x ∈ Y.inP s ∧ ¬ InClosure (Y.indep s) (g.onVertex s '' A ∪ RelativeSpan K Y s) x := by
  classical
  have hX : X.LargeVertices D := fun t => by
    rw [← D.card_eq]; exact Cardinal.mk_le_of_injective (PX.copy t).injective
  have hY : Y.LargeVertices D := fun t => by
    rw [← D.card_eq]; exact Cardinal.mk_le_of_injective (PY.copy t).injective
  obtain ⟨⟨extra, hdisj, hun, hmem⟩, -⟩ := hx
  have hxe : x ∈ extra s hs := hmem PUnit.unit
  have hRY := infra_11_4_piece_relbasis K D hD hls0 Y PY hY Y.piece PY.piece_witnessing s hs
  have hRX := infra_11_4_piece_relbasis K D hD hls0 X PX hX X.piece PX.piece_witnessing s hs
  have hxP : x ∈ Y.piece s hs := by rw [← hun s hs]; exact Or.inr hxe
  have hxinP : x ∈ Y.inP s := hRY.1.1 hxP
  refine ⟨hxinP, fun hcl => ?_⟩
  have hpres : ∀ t (S : Set (X.vertex t).carrier), X.indep t S ↔ Y.indep t (g.onVertex t '' S) :=
    g.indep_image
  have hinPY : ∀ r (z : (Y.vertex r).carrier), Y.indep r {z} → z ∈ Y.inP r := fun r z h => by
    rw [← PY.mat_E hD hls0 hY r]
    exact ((PY.indep_iff hD hls0 hY r {z}).1 h).2.subset_ground (Set.mem_singleton z)
  have hinP : ∀ r (z : (X.vertex r).carrier), z ∈ X.inP r → g.onVertex r z ∈ Y.inP r :=
    fun r z hz => by
      apply hinPY
      have h1 : X.indep r {z} := by rw [X.span r] at hz; exact hz.1
      simpa [Set.image_singleton] using (hpres r {z}).1 h1
  have hRS : g.onVertex s '' RelativeSpan K X s ⊆ RelativeSpan K Y s := by
    rintro _ ⟨y, hy, rfl⟩
    have h := PointClosureOf.image (g.onVertex s) (g.onVertex s).injective (hpres s) hy
    refine ⟨h.1, InClosure.mono ?_ h.2⟩
    rintro _ ⟨w, ⟨r, hrt, v, hv, rfl⟩, rfl⟩
    exact ⟨r, hrt, g.onVertex r v, hinP r v hv,
      (DFunLike.congr_fun (g.comm (le_of_lt hrt)) v).symm⟩
  have hRSP : RelativeSpan K Y s ⊆ Y.inP s := by
    rw [← PY.mat_E hD hls0 hY s]; exact PY.relativeSpan_subset_E hD hls0 hY s
  have hgP : g.onVertex s '' X.piece s hs ⊆ Y.piece s hs := by
    rw [← hun s hs]; exact Set.subset_union_left
  have hU1 : g.onVertex s '' X.piece s hs ∪ RelativeSpan K Y s ⊆ Y.inP s :=
    Set.union_subset (hgP.trans hRY.1.1) hRSP
  have hU2 : g.onVertex s '' A ∪ RelativeSpan K Y s ⊆ Y.inP s := by
    refine Set.union_subset ?_ hRSP
    rintro _ ⟨a, ha, rfl⟩
    exact hinP s a (hA ha)
  have hU1E : g.onVertex s '' X.piece s hs ∪ RelativeSpan K Y s ⊆ (PY.mat hD hls0 hY s).E := by
    rw [PY.mat_E hD hls0 hY s]; exact hU1
  have hAimg : g.onVertex s '' A ∪ RelativeSpan K Y s ⊆
      (PY.mat hD hls0 hY s).closure (g.onVertex s '' X.piece s hs ∪ RelativeSpan K Y s) := by
    refine Set.union_subset ?_ (fun y hy => (PY.mat hD hls0 hY s).subset_closure _ hU1E (Or.inr hy))
    rintro _ ⟨a, ha, rfl⟩
    have ha' : a ∈ PointClosureOf (X.indep s) (X.piece s hs ∪ RelativeSpan K X s) := by
      rw [← hRX.2]; exact hA ha
    have h := PointClosureOf.image (g.onVertex s) (g.onVertex s).injective (hpres s) ha'
    have hsub : g.onVertex s '' (X.piece s hs ∪ RelativeSpan K X s) ⊆
        g.onVertex s '' X.piece s hs ∪ RelativeSpan K Y s := by
      rw [Set.image_union]; exact Set.union_subset_union_right _ hRS
    have h' : g.onVertex s a ∈ PointClosureOf (Y.indep s)
        (g.onVertex s '' X.piece s hs ∪ RelativeSpan K Y s) := ⟨h.1, InClosure.mono hsub h.2⟩
    rwa [PY.pcl_eq hD hls0 hY s hU1] at h'
  have hxpt : Y.indep s {x} := by
    have h := hxinP
    rw [Y.span s] at h
    exact h.1
  have hxcl : x ∈ (PY.mat hD hls0 hY s).closure (g.onVertex s '' A ∪ RelativeSpan K Y s) := by
    rw [← PY.pcl_eq hD hls0 hY s hU2]; exact ⟨hxpt, hcl⟩
  have hx2 := (PY.mat hD hls0 hY s).closure_subset_closure_of_subset_closure hAimg hxcl
  have hMI := (PY.indepOver_iff hD hls0 hY s _).1 hRY.1
  have hxR : x ∉ RelativeSpan K Y s := fun h => Set.disjoint_left.1 hRY.1.2.1 hxP h
  have hx3 : x ∈ ((PY.mat hD hls0 hY s).contract (RelativeSpan K Y s)).closure
      (Y.piece s hs \ {x}) := by
    rw [Matroid.contract_closure_eq]
    refine ⟨(PY.mat hD hls0 hY s).closure_subset_closure
      (Set.union_subset_union_left _ ?_) hx2, hxR⟩
    intro y hy
    refine ⟨hgP hy, fun h => ?_⟩
    rw [Set.mem_singleton_iff] at h
    subst h
    exact Set.disjoint_left.1 (hdisj s hs) hy hxe
  exact hMI.notMem_closure_sdiff_of_mem hxP hx3

end
end AEC
end

/-! ### From infra_11_11_fl_point_map -/
section
/-!
- result: Claim 11.11, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:723-724
- step: a pointed system map carries points to points.
- excerpt: aec.tex 4456 "It carries every lower vertex onto its counterpart and preserves the pointed closure"
- note: proved (Dec 15). Stub (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_11_fl_approx` (see HOLES-NOTES "infra_11_11_fl_approx split").
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- A pointed system map carries points of a vertex to points (aec.tex 4456). -/
theorem infra_11_11_fl_point_map (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} {Y V : GeometricSystem K n L} (PY : Y.IsPointed D)
    (PV : V.IsPointed D) (E : PointedSystemMap PY PV) (t : Finset (Fin n))
    (x : (Y.vertex t).carrier) (hx : x ∈ Y.inP t) : E.onVertex t x ∈ V.inP t := by
  classical
  have hY : Y.LargeVertices D := fun t => by
    rw [← D.card_eq]; exact Cardinal.mk_le_of_injective (PY.copy t).injective
  have hV : V.LargeVertices D := fun t => by
    rw [← D.card_eq]; exact Cardinal.mk_le_of_injective (PV.copy t).injective
  have hpres : ∀ (S : Set (Y.vertex t).carrier), Y.indep t S ↔ V.indep t (E.onVertex t '' S) :=
    fun S => by
      rw [PY.indep_eq, PV.indep_eq]
      exact pointIndep_map_iff K D hD _ _ (PY.copy t) (PV.copy t) (E.onVertex t) (Y.inK t)
        (V.inK t) (PY.copy_strong t) (E.onVertex_strong t) (E.pointed t) (hY t) hls0 S
  have h1 : Y.indep t {x} := by rw [Y.span t] at hx; exact hx.1
  have h2 : V.indep t {E.onVertex t x} := by simpa [Set.image_singleton] using (hpres {x}).1 h1
  rw [← PV.mat_E hD hls0 hV t]
  exact ((PV.indep_iff hD hls0 hV t {E.onVertex t x}).1 h2).2.subset_ground (Set.mem_singleton _)

end
end AEC
end

/-! ### From infra_11_11_fl_push_indep -/
section
/-!
- result: Claim 11.11, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:715-716
- step: a pointed geometric arrow carries a finite set independent over D_s to one independent over D_s.
- excerpt: aec.tex 4454 "Since X → V is an arrow, this tuple remains independent modulo D_s(V)."; 4338 "each finite tuple from P(X_t) independent over D_t(X) remains independent over D_t(Y)"
- note: proved (Dec 15). Stub (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_11_fl_approx` (see HOLES-NOTES "infra_11_11_fl_approx split").
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Independence modulo the lower span moves along an arrow (aec.tex 4454, Definition 11.1). -/
theorem infra_11_11_fl_push_indep (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} {X V : GeometricSystem K n L} (PX : X.IsPointed D)
    (PV : V.IsPointed D) (g : GeometricArrow K X V) (hg : g.IsPointed PX PV)
    (s : Finset (Fin n)) (F : Set (X.vertex s).carrier) (hF : F.Finite) (h : X.IndepOver s F) :
    V.IndepOver s (g.onVertex s '' F) := by
  have hX : X.LargeVertices D := fun t => by
    rw [← D.card_eq]; exact Cardinal.mk_le_of_injective (PX.copy t).injective
  have hV : V.LargeVertices D := fun t => by
    rw [← D.card_eq]; exact Cardinal.mk_le_of_injective (PV.copy t).injective
  let e : PointedSystemEmb PX PV :=
    { onVertex := g.onVertex
      onVertex_strong := g.onVertex_strong
      comm := g.comm
      pointed := hg }
  have harr : e.IsArrow :=
    ⟨X.piece, V.piece, PX.piece_witnessing, PV.piece_witnessing, g.extends_piece⟩
  exact infra_11_4_criterion_fwd K D hD hls0 X V PX PV hX hV e harr s F hF h

end
end AEC
end

/-! ### From infra_11_11_fl_some_of_indep -/
section
/-!
- result: Claim 11.11, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:521-527
- step: a coordinate independent over cl(P(X_s) ∪ D_s(Y)) is fresh for some extension of the pieces (Lemma 11.4).
- excerpt: aec.tex 4608 "At a single label s, the corresponding condition is independence over cl(P(X_s) ∪ D_s(Y)). For several labels these relative conditions assemble into joint freshness by Lemma 11.4."
- note: proved (Dec 15). Split (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_11_free_lift` by the paragraphs of the proof of Claim 11.11 (aec.tex 4648-4658). Route: at every label extend the image of the pieces of X to a relative basis over D_t(Y) (infra_11_4_extend_relbasis; arrows preserve relative independence, aec.tex 4280), at s also containing x; relative bases form a witnessing partition (Lemma114Replace / infra_11_4_assemble).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Single-label freshness gives Definition 11.8 freshness (aec.tex 4608, Lemma 11.4). -/
theorem infra_11_11_fl_some_of_indep (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L} (PX : X.IsPointed D)
    (PY : Y.IsPointed D) (g : GeometricArrow K X Y) (hg : g.IsPointed PX PY)
    (s : Finset (Fin n)) (hs : s ∈ L) (x : (Y.vertex s).carrier) (hx : x ∈ Y.inP s)
    (hncl : ¬ InClosure (Y.indep s) (g.onVertex s '' X.inP s ∪ RelativeSpan K Y s) x) :
    JointlyFreshSome g (fun _ : PUnit.{u+1} => s) (fun _ => hs) (fun _ => x) := by
  classical
  have hX : X.LargeVertices D := fun t => by
    rw [← D.card_eq]; exact Cardinal.mk_le_of_injective (PX.copy t).injective
  have hY : Y.LargeVertices D := fun t => by
    rw [← D.card_eq]; exact Cardinal.mk_le_of_injective (PY.copy t).injective
  let fE : PointedSystemEmb PX PY :=
    { onVertex := g.onVertex, onVertex_strong := g.onVertex_strong, comm := g.comm, pointed := hg }
  have harrow : fE.IsArrow :=
    ⟨X.piece, Y.piece, PX.piece_witnessing, PY.piece_witnessing, g.extends_piece⟩
  have hf := infra_11_4_criterion_fwd K D hD hls0 X Y PX PY hX hY fE harrow
  have hrb := fun t (ht : t ∈ L) =>
    infra_11_4_piece_relbasis K D hD hls0 X PX hX X.piece PX.piece_witnessing t ht
  have hind : ∀ t (ht : t ∈ L), Y.IndepOver t (g.onVertex t '' X.piece t ht) := fun t ht =>
    hf.image (hrb t ht).1
  -- point sets are carried along the arrow
  have hinP : ∀ (z : (X.vertex s).carrier), z ∈ X.inP s → g.onVertex s z ∈ Y.inP s := by
    intro z hz
    have h1 : X.indep s {z} := by rw [X.span s] at hz; exact hz.1
    have h2 : Y.indep s {g.onVertex s z} := by
      simpa [Set.image_singleton] using (g.indep_image s {z}).1 h1
    rw [← PY.mat_E hD hls0 hY s]
    exact ((PY.indep_iff hD hls0 hY s _).1 h2).2.subset_ground (Set.mem_singleton _)
  set M := PY.mat hD hls0 hY s
  set A := g.onVertex s '' X.inP s ∪ RelativeSpan K Y s
  have hAP : A ⊆ Y.inP s := Set.union_subset (by rintro _ ⟨z, hz, rfl⟩; exact hinP z hz)
    ((PY.relativeSpan_subset_E hD hls0 hY s).trans (PY.mat_E hD hls0 hY s).le)
  have hAE : A ⊆ M.E := by rw [PY.mat_E hD hls0 hY s]; exact hAP
  have hxE : x ∈ M.E := by rw [PY.mat_E hD hls0 hY s]; exact hx
  have hnot : x ∉ M.closure A := by
    intro hc
    rw [← PY.pcl_eq hD hls0 hY s hAP] at hc
    exact hncl hc.2
  have hxA : x ∉ A := fun h => hnot (M.mem_closure_of_mem' h hxE)
  have hIA : g.onVertex s '' X.piece s hs ⊆ g.onVertex s '' X.inP s :=
    Set.image_mono (hrb s hs).1.1
  have hFind : Y.IndepOver s (insert x (g.onVertex s '' X.piece s hs)) := by
    have hI := (PY.indepOver_iff hD hls0 hY s _).1 (hind s hs)
    rw [PY.indepOver_iff hD hls0 hY s]
    refine hI.insert_indep_iff.2 (Or.inl ⟨?_, ?_⟩)
    · rw [Matroid.contract_ground]
      exact ⟨hxE, fun h => hxA (Or.inr h)⟩
    · rw [Matroid.contract_closure_eq]
      rintro ⟨h, -⟩
      exact hnot (M.closure_subset_closure (Set.union_subset_union_left _ hIA) h)
  have hall : ∀ t (ht : t ∈ L), ∃ B, g.onVertex t '' X.piece t ht ⊆ B ∧ Y.IsRelBasis t B ∧
      ∀ h : s = t, (h ▸ x) ∈ B := by
    intro t ht
    by_cases h : s = t
    · subst h
      obtain ⟨B, hFB, hB⟩ := infra_11_4_extend_relbasis K D hD hls0 Y PY hY s _ hFind
      exact ⟨B, (Set.subset_insert _ _).trans hFB, hB, fun _ => hFB (Set.mem_insert _ _)⟩
    · obtain ⟨B, hFB, hB⟩ := infra_11_4_extend_relbasis K D hD hls0 Y PY hY t _ (hind t ht)
      exact ⟨B, hFB, hB, fun h' => absurd h' h⟩
  choose Q hPQ hQ hxQ using hall
  refine ⟨⟨Q, infra_11_4_assemble K D hD hls0 Y PY hY Q hQ,
    fun t ht => Q t ht \ g.onVertex t '' X.piece t ht, fun t ht => Set.disjoint_sdiff_right,
    fun t ht => Set.union_sdiff_cancel (hPQ t ht), fun _ => ⟨hxQ s hs rfl, ?_⟩⟩,
    fun a b _ => Subsingleton.elim a b⟩
  exact fun h => hxA (Or.inl (hIA h))

end
end AEC
end

/-! ### From infra_11_11_pp_present -/
section
/-!
- result: Claim 11.11, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:731-734
- step: re-present the host of an arrow V → H with pieces chosen to extend the image of the pieces of V (Lemma 11.4), so that V → H followed by the re-presentation is a piece-carrying arrow.
- excerpt: aec.tex 4462 "The assertion just proved puts each new coordinate in a complementary piece over the preceding system. Extending pieces along the chain makes the whole tuple jointly fresh over X."; aec.tex 4280 (Definition 11.1) "An arrow X → Y is a commuting family of pointed strong embeddings for which a witnessing partition for X extends to a witnessing partition for Y."; aec.tex 4332 "The basis partition witnesses the definition; it is not named in the system structure."
- note: proved (Dec 15). Split (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_11_pp_lift`. A permitted arrow of `G_L` is a `PointedSystemMap` (some witnessing partition R of V extends to some Q of H), while freshness over V (`JointlyFreshIndexed`) is read against the named pieces of V. Route: re-piece V by R and H by Q, so the map is a piece-carrying arrow with complementary pieces Q \ f(R); `infra_11_10_tb_exchange` (Lemma 11.4, "Replacing H_s by any basis of the same flat over its lower span") makes f(named pieces of V) ∪ (Q \ f(R)) a witnessing partition of H, of size μ at each label; `Gd.realize` gives an object H' presenting H with these pieces and `Gd.arrow_exists` the scheme arrow H → H'. Needs `hD`, `hls0` (the point matroids of Lemma 11.4); Claim 11.11's assembly `infra_11_11_remaining` already has them.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Re-presentation of the host of a permitted arrow so that the arrow carries the named pieces
of its source into the named pieces of the new host (aec.tex 4462, Lemma 11.4). -/
theorem infra_11_11_pp_present (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) [CategoricalUnbounded K] {n : ℕ} {L : Set (Finset (Fin n))}
    {D : MinimalData K} (Gd : GLSchemeData W D n L) (hD : D.ProductAxioms)
    (hls0 : ls K ≤ D.lam0) (μ : Cardinal.{u}) (hμ : μ ∈ W.eligible) (V H : W.Object μ hμ)
    (s : SystemArrow K S (W.asSystem hμ V) (W.asSystem hμ H))
    (hs : W.permitted (X := V) (Y := H) s) :
    ∃ (H' : W.Object μ hμ) (k : SystemArrow K S (W.asSystem hμ H) (W.asSystem hμ H'))
      (hk : W.permitted (X := H) (Y := H') k) (geo : GeometricArrow K (Gd.G V) (Gd.G H')),
      geo.IsPointed (Gd.P V) (Gd.P H') ∧
        SchemeFacesAgree geo (SystemArrow.comp s k) (Gd.F V) (Gd.F H') := by
  classical
  -- the arrow of Definition 11.1 carried by s, with witnessing partitions R of V and Q of H
  obtain ⟨f, hag⟩ := (Gd.permitted_iff μ μ hμ hμ V H s).1 hs
  obtain ⟨R, Q, hR, hQ, hRQ⟩ := f.extends_witness
  have hcV : (Gd.G V).LargeVertices D := fun t => by
    rw [← D.card_eq]; exact Cardinal.mk_le_of_injective ((Gd.P V).copy t).injective
  have hind : ∀ t (S' : Set ((Gd.G V).vertex t).carrier),
      (Gd.G V).indep t S' ↔ (Gd.G H).indep t (f.onVertex t '' S') := fun t S' => by
    rw [(Gd.P V).indep_eq, (Gd.P H).indep_eq]
    exact pointIndep_map_iff K D hD _ _ ((Gd.P V).copy t) ((Gd.P H).copy t) (f.onVertex t)
      ((Gd.G V).inK t) ((Gd.G H).inK t) ((Gd.P V).copy_strong t) (f.onVertex_strong t)
      (f.pointed t) (hcV t) hls0 S'
  -- the same map between the systems re-pieced by R and Q (aec.tex 4332: pieces not named)
  let PXR := (Gd.P V).repiece R hR
  let PYQ := (Gd.P H).repiece Q hQ
  let gR : GeometricArrow K ((Gd.G V).repiece R) ((Gd.G H).repiece Q) :=
    { onVertex := f.onVertex
      onVertex_strong := f.onVertex_strong
      comm := f.comm
      extends_piece := hRQ
      indep_image := hind }
  have hgp : gR.IsPointed PXR PYQ := fun t => f.pointed t
  let extra : ∀ s, s ∈ L → Set (((Gd.G H).repiece Q).vertex s).carrier :=
    fun s hs => Q s hs \ f.onVertex s '' R s hs
  have hpe : IsPieceExtension gR extra := fun s hs =>
    ⟨Set.disjoint_sdiff_right, Set.union_sdiff_cancel (hRQ s hs)⟩
  -- the named pieces of V are a witnessing partition of the re-pieced V
  have hN := (Gd.P V).piece_witnessing
  have hR' : ((Gd.G V).repiece R).IsWitnessingPartition (Gd.G V).piece :=
    ⟨hN.1, hN.2.1, fun t => (hR.2.2 t).symm.trans (hN.2.2 t)⟩
  -- Lemma 11.4 exchange: f(named pieces of V) ∪ (Q \ f(R)) is a witnessing partition of H
  obtain ⟨hQw, -⟩ := infra_11_10_tb_exchange K hD hls0 PXR PYQ gR hgp extra hpe
    (Gd.G V).piece hR'
  let Q' : ∀ s, s ∈ L → Set ((Gd.G H).vertex s).carrier :=
    fun s hs => f.onVertex s '' (Gd.G V).piece s hs ∪ extra s hs
  have hQ' : (Gd.G H).IsWitnessingPartition Q' :=
    ⟨hQw.1, hQw.2.1, fun t => (hQ.2.2 t).trans (hQw.2.2 t)⟩
  -- H re-pieced by Q' is a pointed system uniform at μ
  let G' := (Gd.G H).repiece Q'
  let PG' : G'.IsPointed D := (Gd.P H).repiece Q' hQ'
  have hvert : ∀ t, #((Gd.G H).vertex t).carrier = μ := fun t => by
    have h1 := Cardinal.mk_congr ((Gd.F H).carrier ((Gd.F H).vertex.symm t))
    rw [(Gd.F H).vertex.apply_symm_apply t] at h1
    rw [← h1]
    exact W.vertex_card hμ H _
  have hpiece : ∀ s (hs : s ∈ L), #((Gd.G V).piece s hs) = μ :=
    fun s hs => ((Gd.G V).piece_card s hs).trans ((Gd.uniform μ hμ V).2 s hs)
  have hG' : G'.UniformAt μ := by
    refine ⟨(Gd.uniform μ hμ H).1, fun s hs => ?_⟩
    show #(Q' s hs) = μ
    refine le_antisymm ((Cardinal.mk_set_le _).trans (hvert s).le) ?_
    calc μ = #((Gd.G V).piece s hs) := (hpiece s hs).symm
      _ = #(f.onVertex s '' (Gd.G V).piece s hs) :=
          (Cardinal.mk_image_eq (f.onVertex s).injective).symm
      _ ≤ #(Q' s hs) := Cardinal.mk_le_mk_of_subset Set.subset_union_left
  -- an object H' presenting it, and the scheme arrow H → H'
  obtain ⟨H', φ, hφp, -, hφo⟩ := Gd.realize μ hμ G' PG' hG'
  let ψ : PointedSystemMap (Gd.P H) (Gd.P H') :=
    { onVertex := φ.onVertex
      onVertex_strong := φ.onVertex_strong
      comm := φ.comm
      pointed := hφp
      extends_witness := ⟨Q', (Gd.G H').piece, hQ', (Gd.P H').piece_witnessing,
        fun s hs => (hφo s hs).le⟩ }
  obtain ⟨k, hagk⟩ := Gd.arrow_exists μ μ hμ hμ H H' ψ
  have hk : W.permitted (X := H) (Y := H') k := (Gd.permitted_iff μ μ hμ hμ H H' k).2 ⟨ψ, hagk⟩
  -- V → H' carries the named pieces of V into those of H'
  let fN : GeometricArrow K (Gd.G V) G' :=
    { onVertex := f.onVertex
      onVertex_strong := f.onVertex_strong
      comm := f.comm
      extends_piece := fun s hs => Set.subset_union_left
      indep_image := hind }
  obtain ⟨geo, hgeo⟩ := GeometricArrow.exists_comp K (Gd.G V) G' (Gd.G H') fN φ
  refine ⟨H', k, hk, geo, fun t => ?_, fun v => ?_⟩
  · rw [hgeo, Language.Embedding.comp_assoc]
    exact (congrArg (fun e => (φ.onVertex t).comp e) (f.pointed t)).trans (hφp t)
  · obtain ⟨h1', e1'⟩ := hag v
    obtain ⟨h2', e2'⟩ := hagk v
    refine ⟨h1'.trans h2', fun x => ?_⟩
    have key : ∀ {a b c : Finset (Fin n)} (h1 : a = b) (h2 : b = c)
        (y : ((Gd.G V).vertex a).carrier),
        castCarrier h2 (φ.onVertex b (castCarrier h1 (f.onVertex a y))) =
          castCarrier (h1.trans h2) ((φ.onVertex a).comp (f.onVertex a) y) := by
      intro a b c h1 h2 y
      subst h1
      subst h2
      rfl
    show (Gd.F H').carrier v (k.onVertex v (s.onVertex v x)) = _
    rw [e2', e1', hgeo]
    exact key h1' h2' _

end
end AEC
end

/-! ### From infra_11_11_pp_refresh -/
section
/-!
- result: Claim 11.11, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:518-520
- step: a list fresh for some extension of the pieces (Definition 11.8) becomes fresh against the named pieces after re-presenting its host with that extension.
- excerpt: aec.tex 4608 "A list of coordinates in an extension Y of X, with individual active labels, is jointly fresh over X if it is a sublist of the complementary pieces for some such extension of the pieces of X."; aec.tex 4332 "The basis partition witnesses the definition; it is not named in the system structure."; aec.tex 4462 "The assertion just proved puts each new coordinate in a complementary piece over the preceding system."
- note: proved (Dec 15). Split (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_11_pp_lift` after the INTERPRETATION of `FreeLiftFresh` (its conclusion is now `JointlyFreshSome`, Definition 11.8 as stated). Route: re-piece the host by the witnessing partition Q (`GeometricSystem.repiece`, `IsPointed.repiece`), realize it (`Gd.realize`), the scheme arrow by `Gd.arrow_exists`; the complementary pieces are carried by the realizing vertex bijections.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Re-present the host of a list fresh for some extension of the pieces, so that the list is
fresh against the named pieces of the new host (aec.tex 4608, 4332). -/
theorem infra_11_11_pp_refresh (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) [CategoricalUnbounded K] {n : ℕ} {L : Set (Finset (Fin n))}
    {D : MinimalData K} (Gd : GLSchemeData W D n L) (μ : Cardinal.{u}) (hμ : μ ∈ W.eligible)
    (V Y0 : W.Object μ hμ) (sk : SystemArrow K S (W.asSystem hμ V) (W.asSystem hμ Y0))
    (geo : GeometricArrow K (Gd.G V) (Gd.G Y0)) (hpt : geo.IsPointed (Gd.P V) (Gd.P Y0))
    (hface : SchemeFacesAgree geo sk (Gd.F V) (Gd.F Y0)) {ι : Type u}
    (label : ι → Finset (Fin n)) (active : ∀ i, label i ∈ L)
    (val : ∀ i, ((Gd.G Y0).vertex (label i)).carrier)
    (hfr : JointlyFreshSome geo label active val) :
    ∃ (Y1 : W.Object μ hμ) (k : SystemArrow K S (W.asSystem hμ Y0) (W.asSystem hμ Y1))
      (hk : W.permitted (X := Y0) (Y := Y1) k) (geo1 : GeometricArrow K (Gd.G V) (Gd.G Y1))
      (φ : ∀ t, ((Gd.G Y0).vertex t).carrier → ((Gd.G Y1).vertex t).carrier),
      geo1.IsPointed (Gd.P V) (Gd.P Y1) ∧
      SchemeFacesAgree geo1 (SystemArrow.comp sk k) (Gd.F V) (Gd.F Y1) ∧
      (∀ v, ∃ h : (Gd.F Y0).vertex v = (Gd.F Y1).vertex v, ∀ x,
        (Gd.F Y1).carrier v (k.onVertex v x) =
          castCarrier h (φ ((Gd.F Y0).vertex v) ((Gd.F Y0).carrier v x))) ∧
      JointlyFreshIndexed geo1 label active (fun i => φ (label i) (val i)) := by
  classical
  obtain ⟨⟨Q, hQ, extra, hdisj, hunion, hmem⟩, hinj⟩ := hfr
  have hsubQ : ∀ s (hs : s ∈ L), geo.onVertex s '' (Gd.G V).piece s hs ⊆ Q s hs := by
    intro s hs
    rw [← hunion s hs]
    exact Set.subset_union_left
  -- the host re-pieced by Q: a pointed system uniform at μ
  let G' := (Gd.G Y0).repiece Q
  let PG' : G'.IsPointed D := (Gd.P Y0).repiece Q hQ
  have hvert : ∀ t, #((Gd.G Y0).vertex t).carrier = μ := fun t => by
    have h1 := Cardinal.mk_congr ((Gd.F Y0).carrier ((Gd.F Y0).vertex.symm t))
    rw [(Gd.F Y0).vertex.apply_symm_apply t] at h1
    rw [← h1]
    exact W.vertex_card hμ Y0 _
  have hpiece : ∀ s (hs : s ∈ L), #((Gd.G V).piece s hs) = μ :=
    fun s hs => ((Gd.G V).piece_card s hs).trans ((Gd.uniform μ hμ V).2 s hs)
  have hG' : G'.UniformAt μ := by
    refine ⟨(Gd.uniform μ hμ Y0).1, fun s hs => ?_⟩
    show #(Q s hs) = μ
    refine le_antisymm ((Cardinal.mk_set_le _).trans (hvert s).le) ?_
    calc μ = #((Gd.G V).piece s hs) := (hpiece s hs).symm
      _ = #(geo.onVertex s '' (Gd.G V).piece s hs) :=
          (Cardinal.mk_image_eq (geo.onVertex s).injective).symm
      _ ≤ #(Q s hs) := Cardinal.mk_le_mk_of_subset (hsubQ s hs)
  -- an object presenting it, and the scheme arrow Y0 → Y1
  obtain ⟨Y1, φ, hφp, -, hφo⟩ := Gd.realize μ hμ G' PG' hG'
  let ψ : PointedSystemMap (Gd.P Y0) (Gd.P Y1) :=
    { onVertex := φ.onVertex
      onVertex_strong := φ.onVertex_strong
      comm := φ.comm
      pointed := hφp
      extends_witness := ⟨Q, (Gd.G Y1).piece, hQ, (Gd.P Y1).piece_witnessing,
        fun s hs => (hφo s hs).le⟩ }
  obtain ⟨k, hagk⟩ := Gd.arrow_exists μ μ hμ hμ Y0 Y1 ψ
  have hk : W.permitted (X := Y0) (Y := Y1) k :=
    (Gd.permitted_iff μ μ hμ hμ Y0 Y1 k).2 ⟨ψ, hagk⟩
  let gN : GeometricArrow K (Gd.G V) G' :=
    { onVertex := geo.onVertex
      onVertex_strong := geo.onVertex_strong
      comm := geo.comm
      extends_piece := hsubQ
      indep_image := geo.indep_image }
  obtain ⟨geo1, hgeo1⟩ := GeometricArrow.exists_comp K (Gd.G V) G' (Gd.G Y1) gN φ
  have himg : ∀ s (hs : s ∈ L), geo1.onVertex s '' (Gd.G V).piece s hs =
      φ.onVertex s '' (geo.onVertex s '' (Gd.G V).piece s hs) := by
    intro s hs
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨geo.onVertex s x, ⟨x, hx, rfl⟩, by rw [hgeo1]; rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, by rw [hgeo1]; rfl⟩
  have sig : ∀ {s t : Finset (Fin n)} (x : ((Gd.G Y0).vertex s).carrier)
      (y : ((Gd.G Y0).vertex t).carrier),
      (⟨s, φ.onVertex s x⟩ : Σ r, ((Gd.G Y1).vertex r).carrier) = ⟨t, φ.onVertex t y⟩ →
      (⟨s, x⟩ : Σ r, ((Gd.G Y0).vertex r).carrier) = ⟨t, y⟩ := by
    intro s t x y h
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp h
    rw [(φ.onVertex s).injective (eq_of_heq h2)]
  refine ⟨Y1, k, hk, geo1, fun t => φ.onVertex t, fun t => ?_, fun v => ?_, hagk,
    ⟨⟨fun s hs => φ.onVertex s '' extra s hs, fun s hs => ?_, fun s hs => ?_,
      fun i => ⟨val i, hmem i, rfl⟩⟩, fun i j hij => hinj (sig _ _ hij)⟩⟩
  · rw [hgeo1, Language.Embedding.comp_assoc]
    exact (congrArg (fun e => (φ.onVertex t).comp e) (hpt t)).trans (hφp t)
  · obtain ⟨h1', e1'⟩ := hface v
    obtain ⟨h2', e2'⟩ := hagk v
    refine ⟨h1'.trans h2', fun x => ?_⟩
    have key : ∀ {a b c : Finset (Fin n)} (h1 : a = b) (h2 : b = c)
        (y : ((Gd.G V).vertex a).carrier),
        castCarrier h2 (φ.onVertex b (castCarrier h1 (geo.onVertex a y))) =
          castCarrier (h1.trans h2) ((φ.onVertex a).comp (geo.onVertex a) y) := by
      intro a b c h1 h2 y
      subst h1
      subst h2
      rfl
    show (Gd.F Y1).carrier v (k.onVertex v (sk.onVertex v x)) = _
    rw [e2', e1', hgeo1]
    exact key h1' h2' _
  · rw [himg s hs]
    exact (Set.disjoint_image_iff (φ.onVertex s).injective).2 (hdisj s hs)
  · have h3 := (Set.image_union (φ.onVertex s) (geo.onVertex s '' (Gd.G V).piece s hs)
      (extra s hs)).symm.trans ((congrArg (fun A => φ.onVertex s '' A) (hunion s hs)).trans
        (hφo s hs))
    rw [himg s hs]
    exact h3

end
end AEC
end

/-! ### From infra_11_11_fl_closure_reflect -/
section
/-!
- result: Claim 11.11, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:723-724
- step: a pointed system map bijective at every vertex reflects relative closure.
- excerpt: aec.tex 4456 "It carries every lower vertex onto its counterpart and preserves the pointed closure, so F_i[D_s(Y)] = D_s(V)."
- note: proved (Dec 15). Stub (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_11_fl_approx` (see HOLES-NOTES "infra_11_11_fl_approx split").
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- A vertexwise bijective pointed system map reflects membership in `cl(A ∪ D_s)`
(aec.tex 4456: it carries lower vertices onto their counterparts, so `F[D_s(Y)] = D_s(V)`). -/
theorem infra_11_11_fl_closure_reflect (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} {Y V : GeometricSystem K n L} (PY : Y.IsPointed D)
    (PV : V.IsPointed D) (E : PointedSystemMap PY PV) (hbij : ∀ t, Function.Bijective (E.onVertex t))
    (s : Finset (Fin n)) (A : Set (Y.vertex s).carrier) (x : (Y.vertex s).carrier)
    (hx : InClosure (V.indep s) (E.onVertex s '' A ∪ RelativeSpan K V s) (E.onVertex s x)) :
    InClosure (Y.indep s) (A ∪ RelativeSpan K Y s) x := by
  classical
  have hY : Y.LargeVertices D := fun t => by
    rw [← D.card_eq]; exact Cardinal.mk_le_of_injective (PY.copy t).injective
  let e : ∀ t, (Y.vertex t).carrier ≃ (V.vertex t).carrier :=
    fun t => Equiv.ofBijective _ (hbij t)
  have hpres : ∀ t (S : Set (Y.vertex t).carrier), Y.indep t S ↔ V.indep t (e t '' S) :=
    fun t S => by
      rw [PY.indep_eq, PV.indep_eq]
      exact pointIndep_map_iff K D hD _ _ (PY.copy t) (PV.copy t) (E.onVertex t) (Y.inK t)
        (V.inK t) (PY.copy_strong t) (E.onVertex_strong t) (E.pointed t) (hY t) hls0 S
  have hinP : ∀ r (z : (Y.vertex r).carrier), z ∈ Y.inP r ↔ e r z ∈ V.inP r := by
    intro r z
    refine ⟨fun h => infra_11_11_fl_point_map K hD hls0 PY PV E r z h, fun h => ?_⟩
    have h1 : V.indep r {e r z} := by rw [V.span r] at h; exact h.1
    have h2 : Y.indep r {z} := (hpres r {z}).2 (by simpa [Set.image_singleton] using h1)
    rw [← PY.mat_E hD hls0 hY r]
    exact ((PY.indep_iff hD hls0 hY r {z}).1 h2).2.subset_ground (Set.mem_singleton z)
  have hlow : {y | ∃ r, ∃ hrt : r ⊂ s, ∃ z, z ∈ V.inP r ∧ V.le (le_of_lt hrt) z = y} =
      e s '' {y | ∃ r, ∃ hrt : r ⊂ s, ∃ z, z ∈ Y.inP r ∧ Y.le (le_of_lt hrt) z = y} := by
    ext y
    constructor
    · rintro ⟨r, hrt, z, hz, rfl⟩
      obtain ⟨z', rfl⟩ := (hbij r).2 z
      refine ⟨Y.le (le_of_lt hrt) z', ⟨r, hrt, z', (hinP r z').2 hz, rfl⟩, ?_⟩
      exact DFunLike.congr_fun (E.comm (le_of_lt hrt)) z'
    · intro hy
      obtain ⟨w, ⟨r, hrt, z, hz, hw⟩, rfl⟩ := hy
      subst hw
      exact ⟨r, hrt, E.onVertex r z, (hinP r z).1 hz,
        (DFunLike.congr_fun (E.comm (le_of_lt hrt)) z).symm⟩
  have hRS : RelativeSpan K V s = e s '' RelativeSpan K Y s := by
    unfold RelativeSpan
    rw [hlow]
    exact Glue115.PointClosureOf.image_equiv (e s) (hpres s) _
  have hx' : InClosure (V.indep s) (e s '' (A ∪ RelativeSpan K Y s)) (e s x) := by
    rw [Set.image_union, ← hRS]
    exact hx
  have hpres' : ∀ S : Set (V.vertex s).carrier, V.indep s S ↔ Y.indep s ((e s).symm '' S) := by
    intro S
    have h := hpres s ((e s).symm '' S)
    rw [Equiv.image_symm_image] at h
    exact h.symm
  have h := InClosure.image (e s).symm (e s).symm.injective hpres' hx'
  rwa [Equiv.symm_image_image, Equiv.symm_apply_apply] at h

end
end AEC
end

/-! ### From infra_11_11_pp_lift -/
section
/-!
- result: Claim 11.11, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:730-733
- step: The assertion just proved puts each new coordinate in a complementary piece over the preceding system.
- excerpt: aec.tex 4462 "Realize a finite product successively by free lifts along a chain of extensions. The assertion just proved puts each new coordinate in a complementary piece over the preceding system."
- note: proved (Dec 15). REPAIR OF STUB DECOMPOSITION (Dec 15): split into `infra_11_11_pp_present` and `infra_11_11_pp_push`, and takes `hD`, `hls0` (passed down from `infra_11_11_remaining` through `product`, `product_pos`, `pp_chain`, `pp_step`; not a new paper hypothesis). Reason: `hlift` gives a tied free lift `qB` whose inclusion `Y' → qB.host` is permitted, i.e. an arrow of Definition 11.1 (aec.tex 4280 "a witnessing partition for X extends to a witnessing partition for Y"), but `FreeLiftFresh` reads freshness against the named pieces and needs a piece-carrying `GeometricArrow`. Route: `cases qB`, `subst` its level; `pp_present` re-presents the host (pieces re-chosen by Lemma 11.4); `pp_push` moves the tied free lift there; `hfree` (the first assertion of Claim 11.11) gives freshness of its value for some extension of the pieces (Definition 11.8, `JointlyFreshSome`; INTERPRETATION Dec 15, see `FreeLiftFresh`); `pp_refresh` re-presents the host by that extension and `pp_push` moves the lift again, giving the named-piece freshness of `d`; the reindexing `PUnit ≃ qB.idx` is handled pointwise on the anchored lists.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_11_pp_lift (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (T : Set Cardinal.{u}) (hT : Tail W.eligible T)
    (hfree : FreeLiftFresh K S W Gd T hT) (hlift : TiedLiftLevels W T)
    (μ : Cardinal.{u}) (hμ : μ ∈ T) (X Y : W.Object μ (Tail.mem hT hμ))
    (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (hsf : W.permitted (X := X) (Y := Y) sf)
    (geo : GeometricArrow K (Gd.G X) (Gd.G Y))
    (hpt : geo.IsPointed (Gd.P X) (Gd.P Y))
    (hface : SchemeFacesAgree geo sf (Gd.F X) (Gd.F Y))
    (Y' : W.Object μ (Tail.mem hT hμ)) (sf' : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y'))
    (hsf' : W.permitted (X := X) (Y := Y') sf') (geo' : GeometricArrow K (Gd.G X) (Gd.G Y'))
    (hpt' : geo'.IsPointed (Gd.P X) (Gd.P Y'))
    (hface' : SchemeFacesAgree geo' sf' (Gd.F X) (Gd.F Y'))
    (s : Finset (Fin n)) (hs : s ∈ L) (a : ((Gd.G Y).vertex s).carrier)
    (hfa : JointlyFreshIndexed geo (fun _ : PUnit.{u+1} => s) (fun _ => hs) (fun _ => a)) :
    ∃ (Y'' : W.Object μ (Tail.mem hT hμ)) (g : SystemArrow K S (W.asSystem _ Y') (W.asSystem _ Y''))
      (hg : W.permitted (X := Y') (Y := Y'') g) (geo'' : GeometricArrow K (Gd.G Y') (Gd.G Y'')),
      geo''.IsPointed (Gd.P Y') (Gd.P Y'') ∧ SchemeFacesAgree geo'' g (Gd.F Y') (Gd.F Y'') ∧
      ∃ d : ((Gd.G Y'').vertex s).carrier,
        JointlyFreshIndexed geo'' (fun _ : PUnit.{u+1} => s) (fun _ => hs) (fun _ => d) ∧
        General.IsTiedFree sf' (asTuple sf hsf (fun _ : PUnit.{u+1} => (Gd.F Y).toOccurrence (⟨s, hs, a⟩ : Coordinate (Gd.G Y))))
          (asTuple g hg (fun _ : PUnit.{u+1} => (Gd.F Y'').toOccurrence (⟨s, hs, d⟩ : Coordinate (Gd.G Y'')))) (Equiv.refl _) := by
  classical
  have hμe : μ ∈ W.eligible := Tail.mem hT hμ
  have hinf : ℵ₀ ≤ μ := W.eligible_infinite μ hμe
  have hone : #PUnit.{u+1} < μ := (by simp : #(PUnit.{u + 1}) < ℵ₀).trans_le hinf
  -- the fresh singleton of a, as a tuple over X
  -- Theorem 6.10: its tied free lift along sf' (same level)
  obtain ⟨qB, eB, hqν, htf⟩ := hlift μ hμ hμe sf' hsf'
    (asTuple sf hsf (fun _ : PUnit.{u+1} => (Gd.F Y).toOccurrence (⟨s, hs, a⟩ : Coordinate (Gd.G Y)))) rfl hone
  obtain ⟨ν, hν, host, incl, hincl, idx, val⟩ := qB
  change ν = μ at hqν
  subst ν
  have hidx : #idx < μ := by rw [← Cardinal.mk_congr eB]; exact hone
  -- re-present the host so that Y' → host carries the named pieces (Lemma 11.4)
  obtain ⟨H', k, hk, geo'', hpt'', hface''⟩ :=
    infra_11_11_pp_present K S W Gd hD hls0 μ hμe Y' host incl hincl
  -- the tied free lift moved to the re-presented host
  have htf' := infra_11_11_pp_push (q := ⟨μ, hν, host, incl, hincl, idx, val⟩) H' k hk le_rfl
    hidx htf
  -- the fresh singleton is fresh in its own presentation
  have hcc : ∀ {r t : Finset (Fin n)} (h : r = t) (h' : t = r) (x : ((Gd.G Y).vertex r).carrier),
      castCarrier h' (castCarrier h x) = x := by
    intro r t h h' x
    subst h
    rfl
  -- the first assertion of Claim 11.11: the free lift is fresh over Y'
  obtain ⟨hvt, hsome⟩ := hfree μ hμ X Y' sf' hsf' _
    ⟨μ, hν, H', SystemArrow.comp incl k, W.comp _ _ hincl hk, idx,
      fun i => ⟨(val i).1, k.onVertex (val i).1 (val i).2⟩⟩ eB (Equiv.refl _) s hs geo' geo geo'' rfl rfl
    hpt' hpt hpt'' htf' hface' hface hface'' ⟨(Gd.F Y).vertex.apply_symm_apply s, by
      refine cast (congrArg (JointlyFreshIndexed geo (fun _ : PUnit.{u+1} => s) (fun _ => hs))
        (funext fun _ => ?_)) hfa
      show a = castCarrier _ ((Gd.F Y).carrier ((Gd.F Y).vertex.symm s)
        (((Gd.F Y).carrier ((Gd.F Y).vertex.symm s)).symm (castCarrier _ a)))
      rw [Equiv.apply_symm_apply ((Gd.F Y).carrier ((Gd.F Y).vertex.symm s))]
      exact (hcc _ _ a).symm⟩
  -- its value as a coordinate d of the new host
  have hocc : ∀ (o : Occurrence K S (W.asSystem hμe H')) (h : (Gd.F H').vertex o.1 = s),
      (Gd.F H').toOccurrence (⟨s, hs, castCarrier h ((Gd.F H').carrier o.1 o.2)⟩ :
        Coordinate (Gd.G H')) = o := by
    rintro ⟨v, x⟩ h
    subst h
    have key : ∀ (w : S.Vertex) (q : (Gd.F H').vertex v = (Gd.F H').vertex w), w = v →
        HEq (((Gd.F H').carrier w).symm (castCarrier q ((Gd.F H').carrier v x))) x := by
      intro w q hw
      subst hw
      exact heq_of_eq (((Gd.F H').carrier w).symm_apply_apply x)
    exact Sigma.ext ((Gd.F H').vertex.symm_apply_apply v)
      (key _ _ ((Gd.F H').vertex.symm_apply_apply v))
  -- re-present H' by the extension of the pieces in which the value is fresh (Definition 11.8)
  obtain ⟨Y1, k1, hk1, geo1, φ1, hpt1, hface1, hag1, hfr1⟩ :=
    infra_11_11_pp_refresh K S W Gd μ hμe Y' H' (SystemArrow.comp incl k) geo'' hpt'' hface''
      _ _ _ hsome
  have htf'' := infra_11_11_pp_push (q := ⟨μ, hν, H', SystemArrow.comp incl k,
    W.comp _ _ hincl hk, idx, fun i => ⟨(val i).1, k.onVertex (val i).1 (val i).2⟩⟩) Y1 k1 hk1
    le_rfl hidx htf'
  refine ⟨Y1, SystemArrow.comp (SystemArrow.comp incl k) k1,
    W.comp _ _ (W.comp _ _ hincl hk) hk1, geo1, hpt1, hface1, _, hfr1, ?_⟩
  -- the tied free lift, reindexed along PUnit ≃ idx pointwise on the anchored lists
  intro seq ι Z Z0 h1 h2 h3 hmove
  have hd := htf'' seq Z Z0 h1 h2 h3 hmove
  have key : W.DiagramEq (X := Y) (Y := Y1) (typeJoint (p := asTuple sf hsf (fun _ : PUnit.{u+1} =>
        (Gd.F Y).toOccurrence (⟨s, hs, a⟩ : Coordinate (Gd.G Y)))) Z0)
      (General.infra_612_anchored eB (SystemArrow.comp (SystemArrow.comp incl k) k1)
        (fun i => ⟨(val i).1, k1.onVertex (val i).1 (k.onVertex (val i).1 (val i).2)⟩) Z) := hd
  have heq : General.infra_612_anchored (Equiv.refl PUnit.{u+1})
      (SystemArrow.comp (SystemArrow.comp incl k) k1)
      (fun _ : PUnit.{u+1} => (Gd.F Y1).toOccurrence (⟨s, hs, φ1 s (castCarrier hvt
        ((Gd.F H').carrier (⟨(val (eB PUnit.unit)).1,
          k.onVertex (val (eB PUnit.unit)).1 (val (eB PUnit.unit)).2⟩ :
            Occurrence K S (W.asSystem hμe H')).1 (⟨(val (eB PUnit.unit)).1,
          k.onVertex (val (eB PUnit.unit)).1 (val (eB PUnit.unit)).2⟩ :
            Occurrence K S (W.asSystem hμe H')).2))⟩ : Coordinate (Gd.G Y1))) Z =
      General.infra_612_anchored eB (SystemArrow.comp (SystemArrow.comp incl k) k1)
        (fun i => ⟨(val i).1, k1.onVertex (val i).1 (k.onVertex (val i).1 (val i).2)⟩) Z := by
    funext t
    rcases t with i | j
    · cases i
      have hm := infra_11_11_occ_map (Gd.F H') (Gd.F Y1) k1 φ1 hag1 ⟨s, hs, castCarrier hvt
        ((Gd.F H').carrier (⟨(val (eB PUnit.unit)).1,
          k.onVertex (val (eB PUnit.unit)).1 (val (eB PUnit.unit)).2⟩ :
            Occurrence K S (W.asSystem hμe H')).1 (⟨(val (eB PUnit.unit)).1,
          k.onVertex (val (eB PUnit.unit)).1 (val (eB PUnit.unit)).2⟩ :
            Occurrence K S (W.asSystem hμe H')).2)⟩
      have ho := hocc (⟨(val (eB PUnit.unit)).1,
          k.onVertex (val (eB PUnit.unit)).1 (val (eB PUnit.unit)).2⟩ :
            Occurrence K S (W.asSystem hμe H')) hvt
      exact hm.symm.trans (congrArg (fun o' : Occurrence K S (W.asSystem hμe H') =>
        (⟨o'.1, k1.onVertex o'.1 o'.2⟩ : Occurrence K S (W.asSystem hμe Y1))) ho)
    · rfl
  rw [← heq] at key
  exact key

end
end AEC
end

/-! ### From infra_11_11_fl_approx -/
section
/-!
- result: Claim 11.11, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:721-722
- step: approximations: for a finite c ⊆ P(V_s) with a ∈ cl(c ∪ D_s(Y)), an m-tuple (m = |c|+1) in V independent over D_s(V), each entry the image of a under a system isomorphism Y ≃ V fixing c.
- excerpt: aec.tex 4654 "Put m = |c| + 1, and choose an m-tuple b jointly fresh over X, all at label s. Every singleton marginal is p_{s^X} by Claim 11.10. Take a sufficiently long bounded family of approximations, inside X, for tp(b/X), as in Lemma 6.9. ... One approximating tuple (a_1, ..., a_m) is independent modulo D_s(X) and has, coordinate by coordinate, the required diagram with c in V. Since X → V is an arrow, this tuple remains independent modulo D_s(V)."; 4656 "The established working package therefore gives a system isomorphism F_i: Y ≃ V taking a to a_i and fixing the displayed tuple c."; 4652 "This condition is invariant under system isomorphisms and is therefore determined by the bounded diagram of (a, c) in Y."
- note: proved (Dec 15): the tail T is the Lemma 6.9 tail of infra_69s_exists_seq at query size ℵ₀; rows are the approximations of p whose value sits at label s (all but countably many, by the empty query); fl_choose picks j+1 of them avoiding the countable fl_majority exceptions for the comparison tuple c, and fl_iso_of_diag turns each diagram equality into the required pointed isomorphism. No new hypotheses; the closure hypothesis on the value is not needed for this direction.
- note: assembly (Dec 15), REPAIR OF STUB DECOMPOSITION: split into infra_11_11_fl_iso_of_diag, fl_majority, fl_value_diag, fl_point_map, fl_closure_reflect, fl_fresh_free, fl_indep_insert, fl_choose, fl_push_indep; Lemma 6.9 for an arbitrary working scheme is the existing infra_69s_exists_seq (Section 6), so no copy of lemma_6_9 is needed. REPAIR OF ENGLISH PROOF (fl_choose): the m comparison entries are chosen one at a time from approximations of tp(a/X) itself, each a point outside the relative closure of the earlier ones, instead of as one approximating tuple of a jointly fresh m-tuple b (whose existence needs Proposition 11.6 rich extensions, not among the hypotheses of Claim 11.11 here). INTERPRETATION: the tail is taken inside an eligible subclass (hT5, aec.tex 2773 "We retain the eligible-subclass hypothesis of Convention 5.3"), and the type and its lift are hosted at the level of X and V (p.ν = μ, q.ν = μ, aec.tex 2773 "All objects and extensions in a displayed type are at one eligible level, unless a change of level is stated").
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_11_free_lift` by the paragraphs of the proof of Claim 11.11 (aec.tex 4648-4658). This is the Lemma 6.9 support-copy / majority / working-package core of the proof; it also shows the lift's value is a point (in P(Y_s)), a diagram property. To be split further (fresh m-tuple from Proposition 11.6 rich extensions; Lemma 6.9 approximation family; majority with a common index; diagram equality to structural iso by W.diagram_iso; independence transfer along X → V).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The scheme occurrence of a geometric element at a label (the definition of
`SchemeFace.occOf`, Claim1112, which is downstream of this node). -/
def SchemeFace.flaOcc {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X : W.Object μ hμ}
    {n : ℕ} {L : Set (Finset (Fin n))} {G : GeometricSystem K n L}
    (F : SchemeFace W hμ X G) (t : Finset (Fin n)) (x : (G.vertex t).carrier) :
    Occurrence K S (W.asSystem hμ X) :=
  ⟨F.vertex.symm t,
    (F.carrier (F.vertex.symm t)).symm (castCarrier (F.vertex.apply_symm_apply t).symm x)⟩

theorem fla_mk_sub {α β : Type u} (Q : β → Prop) (g : α → β) (hg : Function.Injective g)
    (h : ∀ a, Q (g a)) : #α ≤ #{b // Q b} :=
  Cardinal.mk_le_of_injective (f := fun a => (⟨g a, h a⟩ : {b // Q b}))
    (fun a b hab => hg (by injection hab))

theorem fla_cast_trans {K : AbstractElementaryClass.{u}} {n : ℕ} {L : Set (Finset (Fin n))}
    {Y : GeometricSystem K n L} {r s t : Finset (Fin n)} (e1 : r = s) (e2 : s = t)
    (w : (Y.vertex r).carrier) :
    castCarrier e2 (castCarrier e1 w) = castCarrier (e1.trans e2) w := by
  subst e1; subst e2; rfl

theorem fla_cast_self {K : AbstractElementaryClass.{u}} {n : ℕ} {L : Set (Finset (Fin n))}
    {Y : GeometricSystem K n L} {r : Finset (Fin n)} (e : r = r) (w : (Y.vertex r).carrier) :
    castCarrier e w = w := rfl

theorem fla_cast_inj {K : AbstractElementaryClass.{u}} {n : ℕ} {L : Set (Finset (Fin n))}
    {Y : GeometricSystem K n L} {a b : Finset (Fin n)} (e : a = b)
    {x y : (Y.vertex a).carrier} (h : castCarrier e x = castCarrier e y) : x = y := by
  subst e; exact h

/-- Copied from `SchemeFace.flaOcc_castCarrier` (infra_11_12_fh_occ), to keep this file
independent of that node. -/
theorem fla_occOf_cast {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {U : W.Object μ hμ}
    {n : ℕ} {L : Set (Finset (Fin n))} {G : GeometricSystem K n L} (F : SchemeFace W hμ U G)
    (w : S.Vertex) (t : Finset (Fin n)) (e : F.vertex w = t)
    (z : ((W.asSystem hμ U).obj w).carrier) :
    F.flaOcc t (castCarrier e (F.carrier w z)) = ⟨w, z⟩ := by
  subst e
  have key : ∀ w' (hw : w' = w) (h : F.vertex w = F.vertex w'),
      (⟨w', (F.carrier w').symm (castCarrier h (F.carrier w z))⟩ :
        Occurrence K S (W.asSystem hμ U)) = ⟨w, z⟩ := by
    rintro w' rfl h
    simp [castCarrier]
  exact key _ (F.vertex.symm_apply_apply w) _

/-- The face occurrence of a coordinate determines the coordinate. -/
theorem fla_occOf_inj {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {U : W.Object μ hμ}
    {n : ℕ} {L : Set (Finset (Fin n))} {G : GeometricSystem K n L} (F : SchemeFace W hμ U G)
    (t : Finset (Fin n)) {x y : (G.vertex t).carrier} (h : F.flaOcc t x = F.flaOcc t y) :
    x = y := by
  simp only [SchemeFace.flaOcc, Sigma.mk.inj_iff, heq_eq_eq, true_and,
    Equiv.apply_eq_iff_eq] at h
  exact fla_cast_inj _ h

/-- A coordinate is the transported carrier image of its face occurrence. -/
theorem fla_occ_coord {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {U : W.Object μ hμ}
    {n : ℕ} {L : Set (Finset (Fin n))} {G : GeometricSystem K n L} (F : SchemeFace W hμ U G)
    {t : Finset (Fin n)} {x : (G.vertex t).carrier} {o : Occurrence K S (W.asSystem hμ U)}
    (h : F.flaOcc t x = o) :
    ∃ e : F.vertex o.1 = t, castCarrier e (F.carrier o.1 o.2) = x := by
  subst h
  refine ⟨by simp [SchemeFace.flaOcc], fla_occOf_inj F t ?_⟩
  rw [fla_occOf_cast]

/-- A vertex map agreeing with a scheme arrow through the faces maps face occurrences to the
scheme images. -/
theorem fla_face_occ {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {X : W.Object μ hμ} {Y : W.Object ν hν} {n : ℕ} {L : Set (Finset (Fin n))}
    {Gx Gy : GeometricSystem K n L} (Fx : SchemeFace W hμ X Gx) (Fy : SchemeFace W hν Y Gy)
    (sf : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν Y))
    (φ : ∀ t, (Gx.vertex t).carrier → (Gy.vertex t).carrier)
    (hag : ∀ v, ∃ h : Fx.vertex v = Fy.vertex v, ∀ x,
      Fy.carrier v (sf.onVertex v x) = castCarrier h (φ _ (Fx.carrier v x)))
    (t : Finset (Fin n)) (x : (Gx.vertex t).carrier) :
    Fy.flaOcc t (φ t x) = sf.mapOcc (Fx.flaOcc t x) := by
  obtain ⟨e, hx⟩ := fla_occ_coord Fx (rfl : Fx.flaOcc t x = _)
  generalize Fx.flaOcc t x = o at e hx ⊢
  subst x
  obtain ⟨w, z⟩ := o
  dsimp only at e
  subst e
  obtain ⟨hv, hz⟩ := hag w
  have h1 : φ (Fx.vertex w) (Fx.carrier w z) =
      castCarrier hv.symm (Fy.carrier w (sf.onVertex w z)) := by
    rw [hz, fla_cast_trans, fla_cast_self]
  rw [fla_cast_self, h1, fla_occOf_cast]
  rfl

theorem fla_geo_occ {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {X : W.Object μ hμ} {Y : W.Object ν hν} {n : ℕ} {L : Set (Finset (Fin n))}
    {Gx Gy : GeometricSystem K n L} (Fx : SchemeFace W hμ X Gx) (Fy : SchemeFace W hν Y Gy)
    (sf : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν Y)) (g : GeometricArrow K Gx Gy)
    (h : SchemeFacesAgree g sf Fx Fy) (t : Finset (Fin n)) (x : (Gx.vertex t).carrier) :
    Fy.flaOcc t (g.onVertex t x) = sf.mapOcc (Fx.flaOcc t x) :=
  fla_face_occ Fx Fy sf (fun t => g.onVertex t) h t x

/-- `infra_11_11_fl_iso_of_diag` read on face occurrences, for a host whose level is equal to
that of the target. -/
theorem fla_iso {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    {S : SystemShape.{u}} {W : WorkingScheme K S} {D : MinimalData K} {n : ℕ}
    {L : Set (Finset (Fin n))} (Gd : GLSchemeData W D n L) {μ ν : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible} (Y : W.Object ν hν) (V : W.Object μ hμ)
    (hνμ : ν = μ) {α : Type u}
    (xs : α → Occurrence K S (W.asSystem hν Y)) (ys : α → Occurrence K S (W.asSystem hμ V))
    (hα : #α < μ) (h : W.DiagramEq (X := Y) (Y := V) xs ys) :
    ∃ E : PointedSystemMap (Gd.P Y) (Gd.P V), (∀ t, Function.Bijective (E.onVertex t)) ∧
      ∀ k t y, (Gd.F Y).flaOcc t y = xs k → (Gd.F V).flaOcc t (E.onVertex t y) = ys k := by
  subst hνμ
  obtain ⟨sf, E, hb, hag, hys⟩ := infra_11_11_fl_iso_of_diag Gd Y V xs ys hα h
  refine ⟨E, hb, fun k t y hy => ?_⟩
  rw [hys k, ← hy]
  exact fla_face_occ (Gd.F Y) (Gd.F V) sf (fun t => E.onVertex t) hag t y

variable (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] (S : SystemShape.{u})
  (W : WorkingScheme K S) {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))}
  (Gd : GLSchemeData W D n L)

/-- The comparison tuples of the proof of Claim 11.11 (aec.tex 4652-4656). -/
abbrev FreeLiftApprox (T : Set Cardinal.{u}) (hT : Tail W.eligible T) : Prop :=
  ∀ μ (hμ : μ ∈ T) (X V : W.Object μ (Tail.mem hT hμ))
    (f : SystemArrow K S (W.asSystem _ X) (W.asSystem _ V))
    (hf : W.permitted (X := X) (Y := V) f)
    (p : TupleOver K S W (Tail.mem hT hμ) X)
    (q : TupleOver K S W (Tail.mem hT hμ) V)
    (e : p.idx ≃ q.idx) (ep : p.idx ≃ PUnit.{u+1})
    (s : Finset (Fin n)) (hs : s ∈ L)
    (geoXV : GeometricArrow K (Gd.G X) (Gd.G V)) (geoXP : GeometricArrow K (Gd.G X) (Gd.G p.host))
    (geoVQ : GeometricArrow K (Gd.G V) (Gd.G q.host)),
    p.ν = μ → q.ν = μ →
    geoXV.IsPointed (Gd.P X) (Gd.P V) → geoXP.IsPointed (Gd.P X) (Gd.P p.host) →
    geoVQ.IsPointed (Gd.P V) (Gd.P q.host) →
    General.IsTiedFree f p q e →
    SchemeFacesAgree geoXV f (Gd.F X) (Gd.F V) →
    SchemeFacesAgree geoXP p.incl (Gd.F X) (Gd.F p.host) →
    SchemeFacesAgree geoVQ q.incl (Gd.F V) (Gd.F q.host) →
    (∃ hvt : (Gd.F p.host).vertex ((p.val (ep.symm PUnit.unit)).1) = s,
      JointlyFreshIndexed geoXP (fun _ : PUnit.{u+1} => s) (fun _ => hs)
        (fun _ => castCarrier hvt
          ((Gd.F p.host).carrier ((p.val (ep.symm PUnit.unit)).1)
            ((p.val (ep.symm PUnit.unit)).2)))) →
    ∃ hvt : (Gd.F q.host).vertex ((q.val (e (ep.symm PUnit.unit))).1) = s,
      (castCarrier hvt ((Gd.F q.host).carrier ((q.val (e (ep.symm PUnit.unit))).1)
          ((q.val (e (ep.symm PUnit.unit))).2))) ∈ (Gd.G q.host).inP s ∧
      ∀ (j : ℕ) (c : Fin j → ((Gd.G V).vertex s).carrier), (∀ l, c l ∈ (Gd.G V).inP s) →
        InClosure ((Gd.G q.host).indep s)
          (Set.range (fun l => geoVQ.onVertex s (c l)) ∪ RelativeSpan K (Gd.G q.host) s) (castCarrier hvt ((Gd.F q.host).carrier ((q.val (e (ep.symm PUnit.unit))).1)
          ((q.val (e (ep.symm PUnit.unit))).2))) →
        ∃ a : Fin (j + 1) → ((Gd.G V).vertex s).carrier, Function.Injective a ∧
          (Gd.G V).IndepOver s (Set.range a) ∧
          ∀ i, ∃ E : PointedSystemMap (Gd.P q.host) (Gd.P V),
            (∀ t, Function.Bijective (E.onVertex t)) ∧ E.onVertex s (castCarrier hvt ((Gd.F q.host).carrier ((q.val (e (ep.symm PUnit.unit))).1)
          ((q.val (e (ep.symm PUnit.unit))).2))) = a i ∧
            ∀ l, E.onVertex s (geoVQ.onVertex s (c l)) = c l

theorem infra_11_11_fl_approx (hpack : IsWorkingPackage W) (hD : D.ProductAxioms)
    (hls0 : ls K ≤ D.lam0)
    (hT5 : ∃ T5 : Set Cardinal.{u}, EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass W.eligible T ∧ ∃ hT : Tail W.eligible T, FreeLiftApprox K S W Gd T hT := by
  obtain ⟨T5, hT5⟩ := hT5
  obtain ⟨T, hTT5, hseq⟩ := infra_69s_exists_seq W hpack T5 hT5
  have hTe : EligibleSubclass W.eligible T :=
    ⟨fun x hx => hT5.1 (hTT5.1 hx), hTT5.2.1, hTT5.2.2⟩
  refine ⟨T, hTe, ⟨hTe.1, hTe.2.1⟩, ?_⟩
  intro μ hμ X V f hf p q e ep s hs geoXV geoXP geoVQ hpν hqν hXV hXP hVQ htf h5 h6 h7 hfresh
  have hμe : μ ∈ W.eligible := hTe.1 hμ
  have hinf : ℵ₀ ≤ μ := W.eligible_infinite μ hμe
  haveI hpfin : Finite p.idx := Finite.of_equiv PUnit.{u+1} ep.symm
  haveI hqfin : Finite q.idx := Finite.of_equiv p.idx e
  have hidx : #p.idx < μ := lt_of_lt_of_le (Cardinal.lt_aleph0_of_finite _) hinf
  obtain ⟨seq, -, hlen, -, hτ⟩ :=
    hseq μ hμ hμe p hpν hidx 0 (lt_of_lt_of_le Cardinal.aleph0_pos hinf)
  have hτ' : seq.τ = ℵ₀ := by rw [hτ]; simp
  have hκ : ℵ₀ < #seq.κIndex := by
    have h := hlen
    rw [hτ', Cardinal.aleph0_add_aleph0] at h
    exact h
  have hval := infra_11_11_fl_value_diag f hf p q e htf seq hlen hidx
  -- the value of p and its face coordinate
  obtain ⟨hvt, hfr⟩ := hfresh
  have hxp_occ : (Gd.F p.host).flaOcc s (castCarrier hvt ((Gd.F p.host).carrier
      ((p.val (ep.symm PUnit.unit)).1) ((p.val (ep.symm PUnit.unit)).2))) =
      p.val (ep.symm PUnit.unit) :=
    fla_occOf_cast _ _ _ hvt _
  generalize hxpdef : castCarrier hvt ((Gd.F p.host).carrier
      ((p.val (ep.symm PUnit.unit)).1) ((p.val (ep.symm PUnit.unit)).2)) = xp at hxp_occ hfr
  have hff := fun A hA =>
    infra_11_11_fl_fresh_free K hD hls0 (Gd.P X) (Gd.P p.host) geoXP hXP s hs xp hfr A hA
  -- the value of q is the image of the value of p
  obtain ⟨E0, hE0b, hE0⟩ := fla_iso Gd p.host q.host (hpν.trans hqν.symm) p.val
    (fun k => q.val (e k)) (by rw [hqν]; exact hidx) hval
  have hq_occ : (Gd.F q.host).flaOcc s (E0.onVertex s xp) = q.val (e (ep.symm PUnit.unit)) :=
    hE0 _ s xp hxp_occ
  obtain ⟨hvq, hxq⟩ := fla_occ_coord (Gd.F q.host) hq_occ
  refine ⟨hvq, ?_, ?_⟩
  · rw [hxq]
    exact infra_11_11_fl_point_map K hD hls0 _ _ E0 s xp (hff ∅ (by simp)).1
  intro j c hc hcl
  rw [hxq]
  -- rows: approximations whose value sits at label s
  have hrow : ∀ {ι : Type u} [Finite ι] (Z : ι → Occurrence K S (W.asSystem _ X))
      (i : seq.κIndex),
      W.DiagramEq (X := p.host) (Y := X) (typeJoint (p := p) Z) (seqJoint (seq.family i) Z) →
      ∃ E : PointedSystemMap (Gd.P p.host) (Gd.P X), (∀ t, Function.Bijective (E.onVertex t)) ∧
        (Gd.F X).flaOcc s (E.onVertex s xp) = seq.family i (ep.symm PUnit.unit) ∧
        ∀ (k : ι) (y : ((Gd.G X).vertex s).carrier), (Gd.F X).flaOcc s y = Z k →
          (Gd.F X).flaOcc s (E.onVertex s (geoXP.onVertex s y)) = Z k := by
    intro ι _ Z i hd
    obtain ⟨E, hEb, hE⟩ := fla_iso Gd p.host X hpν _ _
      (lt_of_lt_of_le (Cardinal.lt_aleph0_of_finite _) hinf) hd
    refine ⟨E, hEb, hE (Sum.inl _) s xp hxp_occ, fun k y hy => hE (Sum.inr k) s _ ?_⟩
    rw [fla_geo_occ (Gd.F X) (Gd.F p.host) p.incl geoXP h6 s y, hy]
    rfl
  let Iset : Set seq.κIndex := {i | (Gd.F X).vertex (seq.family i (ep.symm PUnit.unit)).1 = s}
  let r : Iset → ((Gd.G X).vertex s).carrier := fun i =>
    castCarrier i.2 ((Gd.F X).carrier _ (seq.family i.1 (ep.symm PUnit.unit)).2)
  have hr_occ : ∀ i : Iset, (Gd.F X).flaOcc s (r i) = seq.family i.1 (ep.symm PUnit.unit) :=
    fun i => fla_occOf_cast _ _ _ i.2 _
  -- uncountably many rows
  have hI : ℵ₀ < #Iset := by
    have hbad0 := seq.few_exceptions
      (PEmpty.elim : PEmpty.{u+1} → Occurrence K S (W.asSystem _ X)) (by simp [hτ'])
    have hnotI : ∀ i : (Isetᶜ : Set seq.κIndex), ¬ W.DiagramEq (X := p.host) (Y := X)
        (typeJoint (p := p) (PEmpty.elim : PEmpty.{u+1} → Occurrence K S (W.asSystem _ X)))
        (seqJoint (seq.family i.1) PEmpty.elim) := by
      intro i hd
      obtain ⟨E, -, h1, -⟩ := hrow _ i.1 hd
      obtain ⟨hv, -⟩ := fla_occ_coord _ h1
      exact i.2 hv
    have hc : #(Isetᶜ : Set seq.κIndex) ≤ ℵ₀ := by
      refine le_trans (fla_mk_sub (fun x => ¬ W.DiagramEq (X := p.host) (Y := X)
        (typeJoint (p := p) (PEmpty.elim : PEmpty.{u+1} → Occurrence K S (W.asSystem _ X)))
        (seqJoint (seq.family x) PEmpty.elim)) (fun i : (Isetᶜ : Set seq.κIndex) => i.1)
        Subtype.val_injective hnotI) (hbad0.trans ?_)
      simp
    by_contra hle0
    have hle := not_lt.1 hle0
    have : #seq.κIndex ≤ ℵ₀ := by
      rw [← Cardinal.mk_sum_compl Iset]
      exact (Cardinal.add_le_aleph0.2 ⟨hle, hc⟩)
    exact absurd hκ (not_lt.2 this)
  -- for a finite A, all but countably many rows are points outside cl(A ∪ D_s(X))
  have hgood : ∀ A : Set ((Gd.G X).vertex s).carrier, A.Finite → A ⊆ (Gd.G X).inP s →
      #{i : Iset // ¬ (r i ∈ (Gd.G X).inP s ∧
        ¬ InClosure ((Gd.G X).indep s) (A ∪ RelativeSpan K (Gd.G X) s) (r i))} ≤ ℵ₀ := by
    intro A hA hAP
    haveI := hA.to_subtype
    let ZA : A → Occurrence K S (W.asSystem _ X) := fun a => (Gd.F X).flaOcc s a.1
    have hb := seq.few_exceptions ZA (by rw [hτ']; exact Cardinal.mk_le_aleph0)
    have himp : ∀ i : Iset, ¬ (r i ∈ (Gd.G X).inP s ∧
        ¬ InClosure ((Gd.G X).indep s) (A ∪ RelativeSpan K (Gd.G X) s) (r i)) →
        ¬ W.DiagramEq (X := p.host) (Y := X) (typeJoint (p := p) ZA)
          (seqJoint (seq.family i.1) ZA) := by
      intro i hbad hd
      apply hbad
      obtain ⟨E, hEb, h1, h2⟩ := hrow ZA i.1 hd
      have hEr : E.onVertex s xp = r i := fla_occOf_inj _ _ (h1.trans (hr_occ i).symm)
      have hEA : ∀ a ∈ A, E.onVertex s (geoXP.onVertex s a) = a :=
        fun a ha => fla_occOf_inj _ _ (h2 ⟨a, ha⟩ a rfl)
      obtain ⟨hP, hncl⟩ := hff A hAP
      refine ⟨hEr ▸ infra_11_11_fl_point_map K hD hls0 _ _ E s xp hP, fun hcl => hncl ?_⟩
      apply infra_11_11_fl_closure_reflect K hD hls0 _ _ E hEb s _ xp
      have himg : E.onVertex s '' (geoXP.onVertex s '' A) = A := by
        rw [Set.image_image]
        conv_rhs => rw [← Set.image_id A]
        exact Set.image_congr (fun a ha => hEA a ha)
      rw [himg, hEr]
      exact hcl
    refine le_trans (fla_mk_sub (fun x => ¬ W.DiagramEq (X := p.host) (Y := X)
      (typeJoint (p := p) ZA) (seqJoint (seq.family x) ZA)) (fun i => i.1.1)
      (fun a b h => Subtype.ext (Subtype.ext h)) (fun i => himp i.1 i.2)) (hb.trans ?_)
    exact Cardinal.add_le_aleph0.2 ⟨Cardinal.mk_le_aleph0, le_rfl⟩
  -- the comparison tuple c in V and the majority bound
  let Zc : ULift.{u} (Fin j) → Occurrence K S (W.asSystem _ V) :=
    fun l => (Gd.F V).flaOcc s (c l.down)
  have hmaj := infra_11_11_fl_majority hpack f hf p q e htf seq hlen Zc
    (by rw [hτ']; exact Cardinal.mk_le_aleph0)
    (lt_of_lt_of_le (Cardinal.lt_aleph0_of_finite _) hinf)
  let Bset : Set Iset := {i | ¬ W.DiagramEq (X := q.host) (Y := V)
    (General.infra_612_anchored e q.incl q.val Zc)
    (seqJoint (fun j => (⟨(seq.family i.1 j).1, f.onVertex (seq.family i.1 j).1
      (seq.family i.1 j).2⟩ : Occurrence K S (W.asSystem _ V))) Zc)}
  have hB : #Bset ≤ ℵ₀ := by
    refine le_trans (fla_mk_sub (fun x => ¬ W.DiagramEq (X := q.host) (Y := V)
      (General.infra_612_anchored e q.incl q.val Zc)
      (seqJoint (fun j => (⟨(seq.family x j).1, f.onVertex (seq.family x j).1
        (seq.family x j).2⟩ : Occurrence K S (W.asSystem _ V))) Zc)) (fun b : Bset => b.1.1)
      (fun a b h => Subtype.ext (Subtype.ext h)) (fun b => b.2)) (hmaj.trans ?_)
    exact Cardinal.add_le_aleph0.2 ⟨Cardinal.mk_le_aleph0, le_rfl⟩
  obtain ⟨g, hgB, hginj, hgind⟩ :=
    infra_11_11_fl_choose K hD hls0 (Gd.P X) s r hI Bset hB hgood (j + 1)
  refine ⟨fun k => geoXV.onVertex s (r (g k)), ?_, ?_, ?_⟩
  · exact fun k1 k2 h => hginj ((geoXV.onVertex s).injective h)
  · have h := infra_11_11_fl_push_indep K hD hls0 (Gd.P X) (Gd.P V) geoXV hXV s _
      (Set.finite_range _) hgind
    rw [← Set.range_comp] at h
    exact h
  · intro k
    have hd := not_not.mp (hgB k)
    obtain ⟨E, hEb, hE⟩ := fla_iso Gd q.host V hqν _ _
      (lt_of_lt_of_le (Cardinal.lt_aleph0_of_finite _) hinf) hd
    refine ⟨E, hEb, ?_, fun l => ?_⟩
    · apply fla_occOf_inj (Gd.F V) s
      rw [hE (Sum.inl (ep.symm PUnit.unit)) s (E0.onVertex s xp) hq_occ,
        fla_geo_occ (Gd.F X) (Gd.F V) f geoXV h5 s (r (g k)), hr_occ]
      rfl
    · apply fla_occOf_inj (Gd.F V) s
      rw [hE (Sum.inr ⟨l⟩) s (geoVQ.onVertex s (c l))
        (by rw [fla_geo_occ (Gd.F V) (Gd.F q.host) q.incl geoVQ h7 s (c l)]; rfl)]
      rfl

end
end AEC
end

/-! ### From infra_11_11_pp_step -/
section
/-!
- result: Claim 11.11, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:730-734
- step: one link of the chain: a tied free lift of the next singleton type to the preceding extension, fresh over it, extends the jointly fresh tuple and the tied product.
- excerpt: aec.tex 4462 "Realize a finite product successively by free lifts along a chain of extensions. The assertion just proved puts each new coordinate in a complementary piece over the preceding system. Extending pieces along the chain makes the whole tuple jointly fresh over X."
- note: assembly (REPAIR OF STUB DECOMPOSITION, Dec 14: split into infra_11_11_pp_lift, infra_11_11_pp_fresh_extend, infra_11_11_pp_prod_extend); composite geometric arrow geo'.compArrow geo''. Original route: `hlift` (Theorem 6.10 at the level) gives the tied free lift `y` of the singleton type of `b (last k)` along `sf' : X → Y'`; `hfree` (the first assertion of Claim 11.11) makes it fresh over `Y'`; `infra_11_10_tb_fresh_stack` stacks the pieces; `IsProductTied` holds with `x` the old tuple and `y` the lift.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_11_11_fl_indep -/
section
/-!
- result: Claim 11.11, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:722-728
- step: the free lift's coordinate is independent over cl(P(V_s) ∪ D_s(Y)): finite character, comparison tuples, transport, rank.
- excerpt: aec.tex 4650-4656 (the contradiction argument of Claim 11.11's first assertion).
- note: proved (Dec 15) as an assembly; rests on fl_approx. Split (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_11_free_lift` by the paragraphs of the proof of Claim 11.11 (aec.tex 4648-4658). Assembly of fl_finite_char, fl_approx, fl_iso_closure, fl_rank.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] (S : SystemShape.{u})
  (W : WorkingScheme K S) {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))}
  (Gd : GLSchemeData W D n L)

/-- Single-label freshness of the free lift (aec.tex 4608, 4650-4656). -/
abbrev FreeLiftIndep (T : Set Cardinal.{u}) (hT : Tail W.eligible T) : Prop :=
  ∀ μ (hμ : μ ∈ T) (X V : W.Object μ (Tail.mem hT hμ))
    (f : SystemArrow K S (W.asSystem _ X) (W.asSystem _ V))
    (hf : W.permitted (X := X) (Y := V) f)
    (p : TupleOver K S W (Tail.mem hT hμ) X)
    (q : TupleOver K S W (Tail.mem hT hμ) V)
    (e : p.idx ≃ q.idx) (ep : p.idx ≃ PUnit.{u+1})
    (s : Finset (Fin n)) (hs : s ∈ L)
    (geoXV : GeometricArrow K (Gd.G X) (Gd.G V)) (geoXP : GeometricArrow K (Gd.G X) (Gd.G p.host))
    (geoVQ : GeometricArrow K (Gd.G V) (Gd.G q.host)),
    p.ν = μ → q.ν = μ →
    geoXV.IsPointed (Gd.P X) (Gd.P V) → geoXP.IsPointed (Gd.P X) (Gd.P p.host) →
    geoVQ.IsPointed (Gd.P V) (Gd.P q.host) →
    General.IsTiedFree f p q e →
    SchemeFacesAgree geoXV f (Gd.F X) (Gd.F V) →
    SchemeFacesAgree geoXP p.incl (Gd.F X) (Gd.F p.host) →
    SchemeFacesAgree geoVQ q.incl (Gd.F V) (Gd.F q.host) →
    (∃ hvt : (Gd.F p.host).vertex ((p.val (ep.symm PUnit.unit)).1) = s,
      JointlyFreshIndexed geoXP (fun _ : PUnit.{u+1} => s) (fun _ => hs)
        (fun _ => castCarrier hvt
          ((Gd.F p.host).carrier ((p.val (ep.symm PUnit.unit)).1)
            ((p.val (ep.symm PUnit.unit)).2)))) →
    ∃ hvt : (Gd.F q.host).vertex ((q.val (e (ep.symm PUnit.unit))).1) = s,
      (castCarrier hvt ((Gd.F q.host).carrier ((q.val (e (ep.symm PUnit.unit))).1)
          ((q.val (e (ep.symm PUnit.unit))).2))) ∈ (Gd.G q.host).inP s ∧
      ¬ InClosure ((Gd.G q.host).indep s)
        (geoVQ.onVertex s '' (Gd.G V).inP s ∪ RelativeSpan K (Gd.G q.host) s) (castCarrier hvt ((Gd.F q.host).carrier ((q.val (e (ep.symm PUnit.unit))).1)
          ((q.val (e (ep.symm PUnit.unit))).2)))

theorem infra_11_11_fl_indep (hpack : IsWorkingPackage W) (hD : D.ProductAxioms)
    (hls0 : ls K ≤ D.lam0)
    (hT5 : ∃ T5 : Set Cardinal.{u}, EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass W.eligible T ∧ ∃ hT : Tail W.eligible T, FreeLiftIndep K S W Gd T hT := by
  obtain ⟨T, hTe, hT, hA⟩ := infra_11_11_fl_approx K S W Gd hpack hD hls0 hT5
  refine ⟨T, hTe, hT, ?_⟩
  intro μ hμ X V f hf p q e ep s hs geoXV geoXP geoVQ hpν hqν h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨hvt, hP, hrest⟩ := hA μ hμ X V f hf p q e ep s hs geoXV geoXP geoVQ hpν hqν h1 h2 h3 h4 h5 h6 h7 h8
  refine ⟨hvt, hP, fun hcl => ?_⟩
  obtain ⟨j, c, hc, hcl'⟩ := infra_11_11_fl_finite_char geoVQ s _ hcl
  obtain ⟨a, hinj, hind, hE⟩ := hrest j c hc hcl'
  refine infra_11_11_fl_rank K hD hls0 (Gd.P V) s j c a hinj hind hc (fun i => ?_)
  obtain ⟨E, hbij, hEa, hEc⟩ := hE i
  have h := infra_11_11_fl_iso_closure K hD hls0 (Gd.P q.host) (Gd.P V) E hbij s _ _ hcl'
  have heq : E.onVertex s '' Set.range (fun l => geoVQ.onVertex s (c l)) = Set.range c := by
    rw [← Set.range_comp]; exact congrArg Set.range (funext hEc)
  rw [heq, hEa] at h
  exact h

end
end AEC
end

/-! ### From infra_11_11_pp_chain -/
section
/-!
- result: Claim 11.11, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:730-731
- step: the whole chain, by induction on the length of the tuple.
- excerpt: aec.tex 4462 "Realize a finite product successively by free lifts along a chain of extensions."
- note: induction on k: the empty tuple is its own empty product in Y; each further coordinate is one `infra_11_11_pp_step`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_11_pp_chain (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (T : Set Cardinal.{u}) (hT : Tail W.eligible T)
    (hfree : FreeLiftFresh K S W Gd T hT) (hlift : TiedLiftLevels W T)
    (μ : Cardinal.{u}) (hμ : μ ∈ T) (X Y : W.Object μ (Tail.mem hT hμ))
    (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (hsf : W.permitted (X := X) (Y := Y) sf)
    (geo : GeometricArrow K (Gd.G X) (Gd.G Y))
    (hpt : geo.IsPointed (Gd.P X) (Gd.P Y))
    (hface : SchemeFacesAgree geo sf (Gd.F X) (Gd.F Y)) :
    ∀ (k : ℕ) (labs : Fin k → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
      (b : ∀ i, ((Gd.G Y).vertex (labs i)).carrier),
      JointlyFreshIndexed geo labs hlabs b →
      infra_11_11_ppChain K S W Gd X Y sf hsf k labs hlabs b := by
  have infra_11_11_pp_step (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
      (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
      {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
      (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
      (T : Set Cardinal.{u}) (hT : Tail W.eligible T)
      (hfree : FreeLiftFresh K S W Gd T hT) (hlift : TiedLiftLevels W T)
      (μ : Cardinal.{u}) (hμ : μ ∈ T) (X Y : W.Object μ (Tail.mem hT hμ))
      (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
      (hsf : W.permitted (X := X) (Y := Y) sf)
      (geo : GeometricArrow K (Gd.G X) (Gd.G Y))
      (k : ℕ) (labs : Fin (k + 1) → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
      (b : ∀ i, ((Gd.G Y).vertex (labs i)).carrier)
      (hpt : geo.IsPointed (Gd.P X) (Gd.P Y))
      (hface : SchemeFacesAgree geo sf (Gd.F X) (Gd.F Y))
      (hfr : JointlyFreshIndexed geo labs hlabs b)
      (hprev : infra_11_11_ppChain K S W Gd X Y sf hsf k (fun i => labs i.castSucc)
        (fun i => hlabs i.castSucc) (fun i => b i.castSucc)) :
      infra_11_11_ppChain K S W Gd X Y sf hsf (k + 1) labs hlabs b := by
    obtain ⟨Y', sf', hsf', geo', hpt', hface', c, hc, hprodc⟩ := hprev
    have hinj1 : Function.Injective (fun _ : PUnit.{u+1} => Fin.last k) :=
      fun _ _ _ => Subsingleton.elim _ _
    obtain ⟨Y'', g, hg, geo'', hpt'', hface'', d, hd, hl⟩ :=
      infra_11_11_pp_lift K S W hpack Gd hD hls0 T hT hfree hlift μ hμ X Y sf hsf geo hpt hface Y' sf' hsf'
        geo' hpt' hface' (labs (Fin.last k)) (hlabs _) (b (Fin.last k))
        (hfr.comp (fun _ : PUnit.{u+1} => Fin.last k) hinj1)
    refine ⟨Y'', SystemArrow.comp sf' g, W.comp sf' g hsf' hg, geo'.compArrow geo'', fun t => ?_,
      fun v => ?_, Fin.lastCases (motive := fun i => ((Gd.G Y'').vertex (labs i)).carrier) d
        (fun i => geo''.onVertex (labs (Fin.castSucc i)) (c i)), ?_, ?_⟩
    · rw [GeometricArrow.compArrow_onVertex, Language.Embedding.comp_assoc, hpt' t, hpt'' t]
    · obtain ⟨h1', e1'⟩ := hface' v
      obtain ⟨h2', e2'⟩ := hface'' v
      refine ⟨h1'.trans h2', fun x => ?_⟩
      show (Gd.F Y'').carrier v (g.onVertex v (sf'.onVertex v x)) = _
      rw [e2', e1', GeometricArrow.onVertex_castCarrier, castCarrier_trans,
        GeometricArrow.compArrow_onVertex]
      rfl
    · exact infra_11_11_pp_fresh_extend geo' geo'' (geo'.compArrow geo'')
        (fun t => (GeometricArrow.compArrow_onVertex geo' geo'' t).symm) k labs hlabs c d hc hd
    · exact infra_11_11_pp_prod_extend K S W Gd X Y Y' Y'' sf hsf sf' hsf' g hg geo'' hface'' k labs
        hlabs b c d hprodc hl
  intro k
  induction k with
  | zero =>
    intro labs hlabs b hfr
    exact ⟨Y, sf, hsf, geo, hpt, hface, b, hfr, ⟨fun p => Fin.elim0 p.1⟩⟩
  | succ k ih =>
    intro labs hlabs b hfr
    exact infra_11_11_pp_step K S W hpack Gd hD hls0 T hT hfree hlift μ hμ X Y sf hsf geo k labs hlabs b
      hpt hface hfr (ih _ _ _ (hfr.comp Fin.castSucc (Fin.castSucc_injective k)))

end
end AEC
end

/-! ### From infra_11_11_free_lift -/
section
/-!
- result: Claim 11.11 (Free lifts preserve freshness)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:685-690
- step: Let a realize the free lift in an extension Y of V.
- excerpt: Proof. Let a realize the free lift in an extension Y of V. If a is not fresh, finite character gives a finite tuple $ c ⊆ P (V_{s}) $ with a ∈ cl $ c ∪ D_{s} $ (Y).
- note: assembly (Dec 15), REPAIR OF STUB DECOMPOSITION: split into infra_11_11_fl_indep (finite character, comparison tuples, transport, rank: fl_finite_char, fl_approx, fl_iso_closure, fl_rank) and infra_11_11_fl_some_of_indep (Lemma 11.4). Conclusion is Definition 11.8 as stated (INTERPRETATION Dec 15, see FreeLiftFresh).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_11_11_product_pos -/
section
/-!
- result: Claim 11.11 (Free lifts preserve freshness)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:730-740
- step: Claim 11.10 then says that every jointly fresh finite tuple has this product type.
- note: REPAIR OF STUB DECOMPOSITION (Dec 14): takes `hlift : TiedLiftLevels W T` (Theorem 6.10 free lifts exist at the levels; aec.tex 2773 "We use the refinements of the eligible levels required in Section 6."), and is assembled from `infra_11_11_pp_chain` (the product realized by a chain of free lifts, jointly fresh) and `infra_11_11_pp_transfer` (Claim 11.10: same type as b).
- excerpt: Realize a finite product successively by free lifts along a chain of extensions. The assertion just proved puts each new coordinate in a complementary piece over the preceding system. Extending pieces along the chain makes the whole tuple jointly fresh over X. Claim 11.10 then says that every jointly fresh finite tuple has this product type.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_11_product_pos (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (T : Set Cardinal.{u}) (hT : Tail W.eligible T)
    (hfree : FreeLiftFresh K S W Gd T hT) (hlift : TiedLiftLevels W T)
    (μ : Cardinal.{u}) (hμ : μ ∈ T) (X Y : W.Object μ (Tail.mem hT hμ))
    (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (hsf : W.permitted (X := X) (Y := Y) sf)
    (geo : GeometricArrow K (Gd.G X) (Gd.G Y))
    (k : ℕ) (hk : k ≠ 0) (labs : Fin k → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
    (b : ∀ i, ((Gd.G Y).vertex (labs i)).carrier)
    (hpt : geo.IsPointed (Gd.P X) (Gd.P Y))
    (hface : SchemeFacesAgree geo sf (Gd.F X) (Gd.F Y))
    (hfr : JointlyFreshIndexed geo labs hlabs b) :
    ∃ (joint : TupleOver K S W (Tail.mem hT hμ) X)
      (E : (Σ i : Fin k, ((freshList sf hsf (Gd.F Y) (fun j : ULift.{u} (Fin k) => labs j.down)
          (fun j => hlabs j.down) (fun j => b j.down)).one (ULift.up i)).idx) ≃ joint.idx),
      General.IsFiniteProductTied k (fun i => (freshList sf hsf (Gd.F Y)
          (fun j : ULift.{u} (Fin k) => labs j.down) (fun j => hlabs j.down)
          (fun j => b j.down)).one (ULift.up i)) joint E ∧
      SameGaloisType ((freshList sf hsf (Gd.F Y) (fun j : ULift.{u} (Fin k) => labs j.down)
          (fun j => hlabs j.down) (fun j => b j.down)).subConcat k ULift.up) joint E
        (Equiv.refl joint.idx) := by
  obtain ⟨Y', sf', hsf', geo', hpt', hface', c, hc, hprod⟩ :=
    infra_11_11_pp_chain K S W hpack Gd hD hls0 T hT hfree hlift μ hμ X Y sf hsf geo hpt hface k labs
      hlabs b hfr
  exact ⟨(freshList sf' hsf' (Gd.F Y') (fun j : ULift.{u} (Fin k) => labs j.down)
      (fun j => hlabs j.down) (fun j => c j.down)).subConcat k ULift.up, Equiv.refl _, hprod,
    infra_11_11_pp_transfer K S W Gd μ (Tail.mem hT hμ) X Y Y' sf
    hsf sf' hsf' geo geo' hpt hpt' hface hface' k labs hlabs b c hfr hc⟩

end
end AEC
end

/-! ### From infra_11_11_product -/
section
/-!
Realize a finite product successively by free lifts along a chain of extensions. The empty
tuple is the empty product. A nonempty tuple is a separate tip.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_11_11_remaining -/
section
/-!
# Hole tip `infra_11_11_remaining`

Claim 11.11. One tail carries the free-lift clause; it is refined (REPAIR OF STUB DECOMPOSITION, Dec 14) to levels where Theorem 6.10 free lifts exist (`infra_11_11_pp_levels`, aec.tex 2773 "We use the refinements of the eligible levels required in Section 6."); the product clause uses that freshness;
the bounded clause uses the product,
on the sufficiently closed levels of Theorem 7.13 (aec.tex 3270), a subclass of the tail.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Remaining hole extracted from `infra_11_11_assemble`. -/
theorem infra_11_11_remaining (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (hT5 : ∃ T5 : Set Cardinal.{u}, EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass W.eligible T ∧ ∃ hT : Tail W.eligible T,
      FreeLiftFresh K S W Gd T hT ∧
      FiniteFreshProduct K S W Gd T hT ∧
      BoundedFreshHull K S W Gd T hT := by
  have infra_11_11_dominated (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
      (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
      {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L) (T : Set Cardinal.{u}) (hTe : EligibleSubclass W.eligible T)
      (hT : Tail W.eligible T)
      (hprod : FiniteFreshProduct K S W Gd T hT) :
      ∃ T', EligibleSubclass T T' ∧ ∃ hT' : Tail W.eligible T',
        BoundedFreshHull K S W Gd T' hT' := by
    obtain ⟨Cl⟩ := general_levelClosure W hpack T hTe
    obtain ⟨T13, h13, H13⟩ := general_theorem_7_13_scheme W hpack T hTe Cl
    refine ⟨T13, h13, ⟨fun μ h => hTe.1 (h13.1 h), h13.2.1⟩, ?_⟩
    intro μ hμ X Y0 Y1 ι sf0 hf0 sf1 hf1 g0 g1 labs hlabs b0 b1
      hcard hp0 hp1 hface0 hface1 hfr0 hfr1
    have hμT : μ ∈ T := h13.1 hμ
    have hPI0 := infra_11_11_fresh_pi K S W Gd T hT hprod μ hμT X Y0 sf0 hf0 g0
      labs hlabs b0 hp0 hface0 hfr0
    have hPI1 := infra_11_11_fresh_pi K S W Gd T hT hprod μ hμT X Y1 sf1 hf1 g1
      labs hlabs b1 hp1 hface1 hfr1
    obtain ⟨lo, hwf⟩ := exists_wellFoundedLT (α := ι)
    letI : LinearOrder (freshList sf0 hf0 (Gd.F Y0) labs hlabs b0).δ := lo
    haveI : WellFoundedLT (freshList sf0 hf0 (Gd.F Y0) labs hlabs b0).δ := hwf
    have hcard' : #(Σ i, (freshList sf0 hf0 (Gd.F Y0) labs hlabs b0).indexAt i) < μ := by
      show #(Σ _ : ι, PUnit.{u+1}) < μ
      rw [Cardinal.mk_congr (Equiv.sigmaPUnit ι)]
      exact hcard
    obtain ⟨h1a, -, -, h3⟩ := H13 μ hμ (Tail.mem hT hμT) X
      (freshList sf0 hf0 (Gd.F Y0) labs hlabs b0) hPI0 hcard'
    refine ⟨?_, ?_⟩
    · have hone : ∀ i : ι, SameGaloisType ((freshList sf0 hf0 (Gd.F Y0) labs hlabs b0).one i)
          ((freshList sf1 hf1 (Gd.F Y1) labs hlabs b1).one ((Equiv.refl ι) i))
          (Equiv.refl _) (Equiv.refl _) := fun i =>
        infra_11_11_fresh_one K S W Gd μ (Tail.mem hT hμT) X Y0 Y1 sf0 hf0 sf1 hf1 g0 g1
          (labs i) (hlabs i) (b0 i) (b1 i) hp0 hp1 hface0 hface1
          (hfr0.comp (fun _ : PUnit.{u+1} => i) (fun _ _ _ => rfl))
          (hfr1.comp (fun _ : PUnit.{u+1} => i) (fun _ _ _ => rfl))
      obtain ⟨ρ, hρ, top, f1, f2, p1, p2, hc, hv⟩ :=
        h1a (freshList sf1 hf1 (Gd.F Y1) labs hlabs b1) (Equiv.refl ι) (fun _ => Equiv.refl _) hPI1 hone
      exact ⟨ρ, hρ, top, f1, f2, p1, p2, hc, fun i => hv ⟨i, PUnit.unit⟩⟩
    · obtain ⟨Z, f, hf, c, hAll, hgal, -⟩ := h3
      refine ⟨Z, f, hf, fun i => c ⟨i, PUnit.unit⟩,
        infra_74_alldom_reindex f hf c (Equiv.sigmaPUnit ι).symm hAll, ?_⟩
      obtain ⟨ρ, hρ, top, f1, f2, p1, p2, hc, hv⟩ := hgal
      exact ⟨ρ, hρ, top, f1, f2, p1, p2, hc, fun i => hv ⟨i, PUnit.unit⟩⟩
  have infra_11_11_free_lift (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
      (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
      {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
      (hT5 : ∃ T5 : Set Cardinal.{u}, EligibleSubclass W.eligible T5) :
      ∃ T, EligibleSubclass W.eligible T ∧ ∃ hT : Tail W.eligible T, FreeLiftFresh K S W Gd T hT := by
    -- assembly (REPAIR OF STUB DECOMPOSITION, Dec 15): the coordinate of the free lift is
    -- independent over cl(P(V_s) ∪ D_s(Y)) (infra_11_11_fl_indep, aec.tex 4650-4656), hence fresh
    -- for some extension of the pieces (infra_11_11_fl_some_of_indep, aec.tex 4608, Lemma 11.4).
    obtain ⟨T, hTe, hT, hind⟩ := infra_11_11_fl_indep K S W Gd hpack hD hls0 hT5
    refine ⟨T, hTe, hT, ?_⟩
    intro μ hμ X V f hf p q e ep s hs geoXV geoXP geoVQ hpν hqν h1 h2 h3 h4 h5 h6 h7 h8
    obtain ⟨hvt, hx, hncl⟩ :=
      hind μ hμ X V f hf p q e ep s hs geoXV geoXP geoVQ hpν hqν h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨hvt, infra_11_11_fl_some_of_indep K hD hls0 (Gd.P V) (Gd.P q.host) geoVQ h3 s hs _ hx hncl⟩
  have infra_11_11_product (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
      (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
      {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
      (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
      (T : Set Cardinal.{u}) (hT : Tail W.eligible T)
      (hfree : FreeLiftFresh K S W Gd T hT) (hlift : TiedLiftLevels W T) :
      FiniteFreshProduct K S W Gd T hT := by
    intro μ hμ X Y sf hsf geo k labs hlabs b hpt hface hfr
    by_cases hk : k = 0
    · exact infra_11_11_product_zero K S W Gd T hT μ hμ X Y sf hsf geo k hk labs hlabs b
        hpt hface hfr
    · exact infra_11_11_product_pos K S W hpack Gd hD hls0 T hT hfree hlift μ hμ X Y sf hsf geo k hk
        labs hlabs b hpt hface hfr
  obtain ⟨T0, hTe0, hT0, hfree0⟩ := infra_11_11_free_lift K S W hpack Gd hD hls0 hT5
  obtain ⟨T, hsub0, hlift⟩ := infra_11_11_pp_levels W hpack T0 hTe0
  have hTe : EligibleSubclass W.eligible T := EligibleSubclass.trans hsub0 hTe0
  have hT : Tail W.eligible T := ⟨hTe.1, hTe.2.1⟩
  have hfree : FreeLiftFresh K S W Gd T hT := hfree0.mono hsub0.1
  have hprod := infra_11_11_product K S W hpack Gd hD hls0 T hT hfree hlift
  obtain ⟨T', hsub, hT', hdom⟩ :=
    infra_11_11_dominated K S W hpack Gd T hTe hT hprod
  exact ⟨T', EligibleSubclass.trans hsub hTe, hT', hfree.mono hsub.1, hprod.mono hsub.1,
    hdom⟩

end
end AEC
end
