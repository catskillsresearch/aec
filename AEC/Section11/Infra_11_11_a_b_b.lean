module

public import AEC.Section11.Lemma114
public import AEC.Section11.Lemma114Support
public import AEC.Section11.Infra_11_10_s0_b_a

@[expose] public section
/-! ### From infra_11_11_fl_finite_char -/
section
/-!
- result: Claim 11.11, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:686-690
- step: finite character: a dependence of a on P(V_s) ∪ D_s(Y) is witnessed by a finite tuple c ⊆ P(V_s).
- excerpt: aec.tex 4650 "Let a realize the free lift in an extension Y of V. If a is not fresh, finite character gives a finite tuple c ⊆ P(V_s) with a ∈ cl(c ∪ D_s(Y))."
- note: proved (Dec 15). Split (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_11_free_lift` by the paragraphs of the proof of Claim 11.11 (aec.tex 4648-4658). Route: InClosure is witnessed by a finite set; its part in the image of P(V_s) is listed by preimages.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Finite character of the closure (aec.tex 4650). -/
theorem infra_11_11_fl_finite_char {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} {Z Y : GeometricSystem K n L} (g : GeometricArrow K Z Y)
    (s : Finset (Fin n)) (x : (Y.vertex s).carrier)
    (hx : InClosure (Y.indep s) (g.onVertex s '' Z.inP s ∪ RelativeSpan K Y s) x) :
    ∃ (j : ℕ) (c : Fin j → (Z.vertex s).carrier), (∀ l, c l ∈ Z.inP s) ∧
      InClosure (Y.indep s) (Set.range (fun l => g.onVertex s (c l)) ∪ RelativeSpan K Y s) x := by
  classical
  obtain ⟨F, hFA, hFfin, hF⟩ := hx
  have hfin : (F ∩ g.onVertex s '' Z.inP s).Finite := hFfin.inter_of_left _
  have hpre : ∀ y ∈ F ∩ g.onVertex s '' Z.inP s, ∃ z, z ∈ Z.inP s ∧ g.onVertex s z = y :=
    fun y hy => hy.2
  let E := hfin.toFinset
  let enum : Fin E.card ≃ E := E.equivFin.symm
  refine ⟨E.card, fun l => Classical.choose (hpre _ (hfin.mem_toFinset.1 (enum l).2)),
    fun l => (Classical.choose_spec (hpre _ (hfin.mem_toFinset.1 (enum l).2))).1, F, ?_, hFfin, hF⟩
  intro y hy
  rcases hFA hy with hyP | hyD
  · refine Or.inl ⟨enum.symm ⟨y, hfin.mem_toFinset.2 (show y ∈ F ∩ g.onVertex s '' Z.inP s from ⟨hy, hyP⟩)⟩, ?_⟩
    have h := (Classical.choose_spec (hpre _ (hfin.mem_toFinset.1
      (enum (enum.symm ⟨y, hfin.mem_toFinset.2 (show y ∈ F ∩ g.onVertex s '' Z.inP s from ⟨hy, hyP⟩)⟩)).2))).2
    exact h.trans (congrArg Subtype.val (Equiv.apply_symm_apply enum _))
  · exact Or.inr hyD

end
end AEC
end

/-! ### From infra_11_11_fl_indep_insert -/
section
/-!
- result: Claim 11.11, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:725-727
- step: adding a point outside cl(A ∪ D_s) to a finite set independent over D_s keeps it independent over D_s.
- excerpt: aec.tex 4456 "The latter flat has relative rank at most |c|, whereas the tuple has relative rank m > |c|."; 4338 "each finite tuple from P(X_t) independent over D_t(X)"
- note: proved (Dec 15). Stub (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_11_fl_approx` (see HOLES-NOTES "infra_11_11_fl_approx split").
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Exchange step for relative independence (aec.tex 4338, 4456). -/
theorem infra_11_11_fl_indep_insert (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    {D : MinimalTypeData K} (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} {X : GeometricSystem K n L} (PX : X.IsPointed D)
    (s : Finset (Fin n)) (A : Set (X.vertex s).carrier) (hA : A.Finite) (hind : X.IndepOver s A)
    (x : (X.vertex s).carrier) (hx : x ∈ X.inP s)
    (hncl : ¬ InClosure (X.indep s) (A ∪ RelativeSpan K X s) x) :
    x ∉ A ∧ X.IndepOver s (insert x A) := by
  classical
  have hX : X.LargeVertices D := fun t => by
    rw [← D.card_eq]; exact Cardinal.mk_le_of_injective (PX.copy t).injective
  have hRS := PX.relativeSpan_subset_E hD hls0 hX s
  have hAE : A ⊆ (PX.mat hD hls0 hX s).E := by rw [PX.mat_E hD hls0 hX s]; exact hind.1
  have hU : A ∪ RelativeSpan K X s ⊆ (PX.mat hD hls0 hX s).E := Set.union_subset hAE hRS
  have hcD : A ∪ RelativeSpan K X s ⊆ X.inP s := by
    rw [← PX.mat_E hD hls0 hX s]; exact hU
  have hnot : x ∉ (PX.mat hD hls0 hX s).closure (A ∪ RelativeSpan K X s) := by
    intro h
    rw [← PX.pcl_eq hD hls0 hX s hcD] at h
    exact hncl h.2
  have hxA : x ∉ A := fun h => hnot ((PX.mat hD hls0 hX s).subset_closure _ hU (Or.inl h))
  have hxR : x ∉ RelativeSpan K X s :=
    fun h => hnot ((PX.mat hD hls0 hX s).subset_closure _ hU (Or.inr h))
  refine ⟨hxA, ?_⟩
  have hMA := (PX.indepOver_iff hD hls0 hX s A).1 hind
  rw [PX.indepOver_iff hD hls0 hX s, hMA.insert_indep_iff_of_notMem hxA]
  refine ⟨?_, ?_⟩
  · rw [Matroid.contract_ground, PX.mat_E hD hls0 hX s]; exact ⟨hx, hxR⟩
  · rw [Matroid.contract_closure_eq]; exact fun h => hnot h.1

end
end AEC
end

/-! ### From infra_11_11_fl_iso_closure -/
section
/-!
- result: Claim 11.11, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:723-725
- step: a vertex-bijective arrow of G_L carries D_s(Y) onto D_s(V) and closure membership over it.
- excerpt: aec.tex 4656 "It carries every lower vertex onto its counterpart and preserves the pointed closure, so F_i[D_s(Y)] = D_s(V). Transporting the dependence witness gives a_i ∈ cl(c ∪ D_s(V)) for every i."
- note: proved (Dec 15); bijectivity is not needed for this direction (any arrow of G_L preserves independence and point sets). Split (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_11_free_lift` by the paragraphs of the proof of Claim 11.11 (aec.tex 4648-4658). Route: independence is point independence (IsPointed.indep_eq), preserved by strong pointed maps (pointIndep_map_iff); RelativeSpan is carried by GeometricArrow.image_relativeSpan-style arguments with bijectivity at the lower vertices.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Transport of a dependence witness along a vertex-bijective arrow (aec.tex 4656). -/
theorem infra_11_11_fl_iso_closure (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    {D : MinimalTypeData K} (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} {Y V : GeometricSystem K n L} (PY : Y.IsPointed D)
    (PV : V.IsPointed D) (E : PointedSystemMap PY PV) (hbij : ∀ t, Function.Bijective (E.onVertex t))
    (s : Finset (Fin n)) (A : Set (Y.vertex s).carrier) (x : (Y.vertex s).carrier)
    (hx : InClosure (Y.indep s) (A ∪ RelativeSpan K Y s) x) :
    InClosure (V.indep s) (E.onVertex s '' A ∪ RelativeSpan K V s) (E.onVertex s x) := by
  classical
  have hY : Y.LargeVertices D := fun t => by
    rw [← D.card_eq]; exact Cardinal.mk_le_of_injective (PY.copy t).injective
  have hV : V.LargeVertices D := fun t => by
    rw [← D.card_eq]; exact Cardinal.mk_le_of_injective (PV.copy t).injective
  have hpres : ∀ t (S : Set (Y.vertex t).carrier),
      Y.indep t S ↔ V.indep t (E.onVertex t '' S) := fun t S => by
    rw [PY.indep_eq, PV.indep_eq]
    exact pointIndep_map_iff K D hD _ _ (PY.copy t) (PV.copy t) (E.onVertex t) (Y.inK t)
      (V.inK t) (PY.copy_strong t) (E.onVertex_strong t) (E.pointed t) (hY t) hls0 S
  have hinPV : ∀ r (z : (V.vertex r).carrier), V.indep r {z} → z ∈ V.inP r := fun r z h => by
    rw [← PV.mat_E hD hls0 hV r]
    exact ((PV.indep_iff hD hls0 hV r {z}).1 h).2.subset_ground (Set.mem_singleton z)
  have hinP : ∀ r (z : (Y.vertex r).carrier), z ∈ Y.inP r → E.onVertex r z ∈ V.inP r :=
    fun r z hz => by
      apply hinPV
      have h1 : Y.indep r {z} := by rw [Y.span r] at hz; exact hz.1
      simpa [Set.image_singleton] using (hpres r {z}).1 h1
  have hRS : E.onVertex s '' RelativeSpan K Y s ⊆ RelativeSpan K V s := by
    rintro _ ⟨y, hy, rfl⟩
    have h := PointClosureOf.image (E.onVertex s) (E.onVertex s).injective (hpres s) hy
    refine ⟨h.1, InClosure.mono ?_ h.2⟩
    rintro _ ⟨w, ⟨r, hrt, v, hv, rfl⟩, rfl⟩
    exact ⟨r, hrt, E.onVertex r v, hinP r v hv,
      (DFunLike.congr_fun (E.comm (le_of_lt hrt)) v).symm⟩
  have h := InClosure.image (E.onVertex s) (E.onVertex s).injective (hpres s) hx
  rw [Set.image_union] at h
  exact InClosure.mono (Set.union_subset_union_right _ hRS) h

end
end AEC
end

/-! ### From infra_11_11_fl_rank -/
section
/-!
- result: Claim 11.11, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:725-728
- step: rank: |c|+1 distinct coordinates independent over D_s(V) cannot all lie in cl(c ∪ D_s(V)).
- excerpt: aec.tex 4656 "The latter flat has relative rank at most |c|, whereas the tuple has relative rank m > |c|. This contradiction proves that the free lift is fresh."
- note: proved (Dec 15); takes `hc` (c ⊆ P(V_s), as in aec.tex 4650 "c ⊆ P(V_s)"). Split (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_11_free_lift` by the paragraphs of the proof of Claim 11.11 (aec.tex 4648-4658). Route: the point matroid of the vertex contracted by D_s(V) (IsPointed.mat, indepOver_iff); an independent set inside the closure of c has at most |c| elements.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The relative-rank contradiction (aec.tex 4656). -/
theorem infra_11_11_fl_rank (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    {D : MinimalTypeData K} (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} {V : GeometricSystem K n L} (PV : V.IsPointed D)
    (s : Finset (Fin n)) (j : ℕ) (c : Fin j → (V.vertex s).carrier)
    (a : Fin (j + 1) → (V.vertex s).carrier) (hinj : Function.Injective a)
    (hind : V.IndepOver s (Set.range a))
    (hc : ∀ l, c l ∈ V.inP s)
    (hcl : ∀ i, InClosure (V.indep s) (Set.range c ∪ RelativeSpan K V s) (a i)) : False := by
  classical
  have hV : V.LargeVertices D := fun t => by
    rw [← D.card_eq]; exact Cardinal.mk_le_of_injective (PV.copy t).injective
  have hMC := (PV.indepOver_iff hD hls0 hV s (Set.range a)).1 hind
  have hsub : Set.range a ⊆
      ((PV.mat hD hls0 hV s).contract (RelativeSpan K V s)).closure (Set.range c) := by
    rintro _ ⟨i, rfl⟩
    rw [Matroid.contract_closure_eq]
    refine ⟨?_, fun hD' => Set.disjoint_left.1 hind.2.1 ⟨i, rfl⟩ hD'⟩
    have hpt : a i ∈ V.inP s := hind.1 ⟨i, rfl⟩
    have hsing : V.indep s {a i} := by
      rw [V.span s] at hpt
      exact hpt.1
    have hcD : Set.range c ∪ RelativeSpan K V s ⊆ V.inP s :=
      Set.union_subset (by rintro _ ⟨l, rfl⟩; exact hc l) ((PV.relativeSpan_subset_E hD hls0 hV s).trans (PV.mat_E hD hls0 hV s).le)
    rw [← PV.pcl_eq hD hls0 hV s hcD]
    exact ⟨hsing, hcl i⟩
  have h1 := hMC.encard_le_eRk_of_subset hsub
  rw [Matroid.eRk_closure_eq] at h1
  have h2 := h1.trans (Matroid.eRk_le_encard _ _)
  have h3 : (Set.range a).encard = ((j + 1 : ℕ) : ℕ∞) := by
    rw [hinj.encard_range]
    simp
  have h4 : (Set.range c).encard ≤ (j : ℕ∞) := by
    rw [← Set.image_univ]
    refine (Set.encard_image_le c _).trans ?_
    simp
  rw [h3] at h2
  have h5 := h2.trans h4
  norm_cast at h5
  omega

end
end AEC
end

/-! ### From infra_11_11_pp_fresh_extend -/
section
/-!
- result: Claim 11.11, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:731-734
- step: Extending pieces along the chain makes the whole tuple jointly fresh over X.
- excerpt: aec.tex 4462 "The assertion just proved puts each new coordinate in a complementary piece over the preceding system. Extending pieces along the chain makes the whole tuple jointly fresh over X."
- note: route: `infra_11_10_tb_fresh_stack` stacks the two piece extensions (pieces of `X` in `V` with extra `C`, pieces of `V` in `V'` with extra `C'`) into one over `X` with extra `kg '' C ∪ C'`; the old coordinates go to `kg '' C`, the new one lies in `C'`; distinctness: `kg` is injective at each vertex (an embedding) and `kg '' C` is disjoint from `C'`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_11_pp_fresh_extend {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} {X V V' : GeometricSystem K n L} (g : GeometricArrow K X V)
    (kg : GeometricArrow K V V') (gc : GeometricArrow K X V')
    (hgc : ∀ t, (kg.onVertex t).comp (g.onVertex t) = gc.onVertex t)
    (k : ℕ) (labs : Fin (k + 1) → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
    (c : ∀ i : Fin k, (V.vertex (labs i.castSucc)).carrier)
    (d : (V'.vertex (labs (Fin.last k))).carrier)
    (hc : JointlyFreshIndexed g (fun i : Fin k => labs i.castSucc) (fun i => hlabs i.castSucc) c)
    (hd : JointlyFreshIndexed kg (fun _ : PUnit.{u+1} => labs (Fin.last k))
      (fun _ => hlabs (Fin.last k)) (fun _ => d)) :
    JointlyFreshIndexed gc labs hlabs
      (Fin.lastCases (motive := fun i => (V'.vertex (labs i)).carrier) d
        (fun i => kg.onVertex (labs i.castSucc) (c i))) := by
  obtain ⟨⟨C, hC1, hC2, hC3⟩, hcinj⟩ := hc
  obtain ⟨⟨C', hD1, hD2, hD3⟩, -⟩ := hd
  have h1 : IsPieceExtension g C := fun s hs => ⟨hC1 s hs, hC2 s hs⟩
  have h2 : IsPieceExtension kg C' := fun s hs => ⟨hD1 s hs, hD2 s hs⟩
  obtain ⟨hst, hdisj⟩ := infra_11_10_tb_fresh_stack g kg gc hgc C C' h1 h2
  -- membership travels along an equality of sigma pairs
  have key : ∀ {p q : Σ t : Finset (Fin n), (V'.vertex t).carrier} (_h : p = q)
      (P : ∀ t, Set ((V'.vertex t).carrier)), p.2 ∈ P p.1 → q.2 ∈ P q.1 := by
    intro p q h P hp; subst h; exact hp
  have key2 : ∀ (p q : Σ t : Finset (Fin n), (V.vertex t).carrier),
      (⟨p.1, kg.onVertex p.1 p.2⟩ : Σ t : Finset (Fin n), (V'.vertex t).carrier) =
        ⟨q.1, kg.onVertex q.1 q.2⟩ → p = q := by
    rintro ⟨a, x⟩ ⟨b, y⟩ h
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp h
    rw [heq_iff_eq] at h2
    exact Sigma.ext rfl (heq_of_eq ((kg.onVertex _).injective h2))
  have hlast : ∀ j : Fin k,
      (⟨labs (Fin.last k), d⟩ : Σ t : Finset (Fin n), (V'.vertex t).carrier) ≠
        ⟨labs j.castSucc, kg.onVertex (labs j.castSucc) (c j)⟩ := by
    intro j h
    have hm := key h (fun t => {x | ∃ ht : t ∈ L, x ∈ C' t ht}) ⟨hlabs _, hD3 PUnit.unit⟩
    obtain ⟨ht, hx⟩ := hm
    exact Set.disjoint_left.mp (hdisj _ ht) ⟨c j, hC3 j, rfl⟩ hx
  refine ⟨⟨fun s hs => kg.onVertex s '' C s hs ∪ C' s hs, fun s hs => (hst s hs).1,
    fun s hs => (hst s hs).2, ?_⟩, ?_⟩
  · intro i
    induction i using Fin.lastCases with
    | last => simp only [Fin.lastCases_last]; exact Or.inr (hD3 PUnit.unit)
    | cast j => simp only [Fin.lastCases_castSucc]; exact Or.inl ⟨c j, hC3 j, rfl⟩
  · intro i j h
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rfl
      | cast j =>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
        exact absurd h (hlast j)
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
        exact absurd h.symm (hlast i)
      | cast j =>
        simp only [Fin.lastCases_castSucc] at h
        exact congrArg Fin.castSucc (hcinj (key2 ⟨_, c i⟩ ⟨_, c j⟩ h))

end
end AEC
end
