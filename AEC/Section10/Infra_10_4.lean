module

public import AEC.Section10.ResultsSupport
public import AEC.Section2.FiniteHull
public import AEC.Section4.StableDiagramConstruction

@[expose] public section
/-! ### From infra_10_4_omit_to_indep -/
section
/-!
# Hole tip `infra_10_4_omit_to_indep`

Lemma 10.4, left to right: a coupling that omits `x` yields an independent extension.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

private noncomputable def preimageList {α β : Type u} (g : α → β) :
    (l : List β) → (∀ a ∈ l, ∃ c, g c = a) → List α
  | [], _ => []
  | a :: as, h =>
    Classical.choose (h a (List.mem_cons.mpr (Or.inl rfl))) ::
      preimageList g as (fun b hb => h b (List.mem_cons_of_mem a hb))

private theorem preimageList_map {α β : Type u} (g : α → β) (l : List β)
    (h : ∀ a ∈ l, ∃ c, g c = a) : (preimageList g l h).map g = l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp [preimageList, ih, Classical.choose_spec (h a (List.mem_cons.mpr (Or.inl rfl)))]

/-- If `S` does not force `x`, the type of `x` over a model containing `S` is the free lift of
`p₀` (Proposition 10.2), hence `x` has product type with `S` over `M₀` (Proposition 6.12). -/
theorem infra_10_4_omit_to_indep (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hincl : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (xs : List M.carrier) (x : M.carrier) (hI : FiniteIndependent D M incl xs)
    (hx : InPointSet D M incl x)
    (hnot : ¬ Forces D M incl {y | y ∈ xs} x) :
    IndependentlyExtends (pointIndep D M incl) x {y | y ∈ xs} := by
  classical
  unfold Forces at hnot
  push Not at hnot
  obtain ⟨N, g, f0, b, hN, hg, hf0, hcardN, hcomp, hb, hcov, rest⟩ := hnot
  obtain ⟨W, f, Dmod, d0, dW, hW, hDm, hf, hdW, hcardW, hcardD, hface, hF, homit⟩ := rest
  have hxS : x ∉ {y | y ∈ xs} := by
    intro hxmem
    obtain ⟨d, hd⟩ := hF x hxmem b hb
    exact homit d hd
  have hrealM : D.realizes M incl x := by
    obtain ⟨N1, f1, g1, b1, hN1, hf1, hg1, _, hcomp1, hb1, hr1⟩ := hx
    have hiff := hD.map_strong N1 M f1 g1 [b1] hN1 hM hf1 hg1
    have hleft : D.productCopies N1 f1 [b1] := (D.singleton N1 f1 b1).mpr hr1
    have hright : D.productCopies M (g1.comp f1) [g1 b1] := hiff.mp hleft
    simpa [hcomp1, hb1, D.singleton] using hright
  have hrealb : D.realizes N f0 b := by
    have hiff := hD.map_strong N M f0 g [b] hN hM hf0 hg
    have hright : D.productCopies M (g.comp f0) [g b] := by
      simpa [hcomp, hb, D.singleton] using hrealM
    exact (D.singleton N f0 b).mp (hiff.mpr hright)
  -- Preimages of `xs` under `g`, then of their images under `dW`.
  have hcovxs : ∀ a ∈ xs, ∃ c, g c = a := fun a ha => hcov a ha
  let cs : List N.carrier := preimageList (⇑g) xs hcovxs
  have hcs : cs.map g = xs := preimageList_map (⇑g) xs hcovxs
  have hprodcs : D.productCopies N f0 cs :=
    hI.product N f0 g cs hN hf0 hg hcardN hcomp hcs
  have hd0 : K.Strong d0 := by
    have hcompS : K.Strong (f.comp f0) := K.strong_trans f0 f hf0 hf
    exact K.coherence d0 (f.comp f0) dW hcompS hdW hface.symm
  have hpreW : ∀ c ∈ cs, ∃ d, dW d = f c := by
    intro c hc
    have hga : g c ∈ xs := by
      have hcmap : g c ∈ cs.map g := List.mem_map.mpr ⟨c, hc, rfl⟩
      simpa [hcs] using hcmap
    exact hF (g c) hga c rfl
  have himg : ∀ b ∈ cs.map f, ∃ d, dW d = b := by
    intro b hb
    simp only [List.mem_map] at hb
    obtain ⟨c, hc, rfl⟩ := hb
    exact hpreW c hc
  let ds : List Dmod.carrier := preimageList (⇑dW) (cs.map f) himg
  have hds : ds.map dW = cs.map f := preimageList_map (⇑dW) (cs.map f) himg
  have hprodds : D.productCopies Dmod d0 ds := by
    have hImg : D.productCopies W (f.comp f0) (cs.map f) :=
      (hD.map_strong N W f0 f cs hN hW hf0 hf).mp hprodcs
    have hiff := hD.map_strong Dmod W d0 dW ds hDm hW hd0 hdW
    have hright : D.productCopies W (dW.comp d0) (ds.map dW) := by
      simpa [hface, hds] using hImg
    exact hiff.mpr hright
  have hrealfb : D.realizes W (dW.comp d0) (f b) := by
    have hiff := hD.map_strong N W f0 f [b] hN hW hf0 hf
    have hleft : D.productCopies N f0 [b] := (D.singleton N f0 b).mpr hrealb
    simpa [hface, D.singleton] using hiff.mp hleft
  have hstep := hD.step Dmod W d0 dW ds (f b) hDm hW hd0 hdW hcardD hprodds hrealfb homit
  have hprodN : D.productCopies N f0 (cs ++ [b]) := by
    have hlist : ds.map dW ++ [f b] = (cs ++ [b]).map f := by
      simp [hds, List.map_append]
    have hWprod : D.productCopies W (f.comp f0) ((cs ++ [b]).map f) := by
      simpa [hface, hlist] using hstep
    exact (hD.map_strong N W f0 f (cs ++ [b]) hN hW hf0 hf).mpr hWprod
  have hprodM : D.productCopies M incl (xs ++ [x]) := by
    have hlist : (cs ++ [b]).map g = xs ++ [x] := by
      simp [List.map_append, hcs, hb]
    have hiff := hD.map_strong N M f0 g (cs ++ [b]) hN hM hf0 hg
    have h := hiff.mp hprodN
    rw [hcomp, hlist] at h
    exact h
  refine ⟨hxS, xs ++ [x], ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · exact List.Nodup.append hI.nodup (List.nodup_singleton x) (by
        intro a ha hmem
        simp only [List.mem_singleton] at hmem
        exact hxS (hmem ▸ ha))
    · intro a ha
      simp only [List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | rfl
      · exact hI.inP a ha
      · exact hx
    · intro N2 f2 g2 ys hN2 hf2 hg2 hcard2 hcomp2 hys
      have hiff := hD.map_strong N2 M f2 g2 ys hN2 hM hf2 hg2
      exact hiff.mpr (by simpa [hcomp2, hys] using hprodM)
  · intro z
    simp only [Set.mem_insert_iff, List.mem_append, List.mem_singleton]
    tauto

end
end AEC
end

/-! ### From infra_10_4_pair_product -/
section
/-!
# Hole tip `infra_10_4_pair_product`

Definition 10.3 (aec.tex 4008): "A finite ordered list of distinct points in P(M) is independent
if its type over M₀, computed in such a section, is the product of the corresponding copies of
p₀", and (4012) "Products are permutation invariant, so independence is a property of the
underlying finite set." If `S ∪ {x}` is independent with `x ∉ S`, then in any section `N`
containing `M₀`, `S` and `x`, the list `S, x` is a product of copies of `p₀`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

private noncomputable def pullBack {α β : Type u} (g : α → β) :
    (l : List β) → (∀ a ∈ l, ∃ c, g c = a) → List α
  | [], _ => []
  | a :: as, h =>
    Classical.choose (h a (List.mem_cons.mpr (Or.inl rfl))) ::
      pullBack g as (fun b hb => h b (List.mem_cons_of_mem a hb))

private theorem pullBack_map {α β : Type u} (g : α → β) (l : List β)
    (h : ∀ a ∈ l, ∃ c, g c = a) : (pullBack g l h).map g = l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp [pullBack, ih, Classical.choose_spec (h a (List.mem_cons.mpr (Or.inl rfl)))]

private theorem mem_of_map_inj {α β : Type u} {g : α → β} (hg : Function.Injective g)
    {l : List α} {a : α} : a ∈ l ↔ g a ∈ l.map g := by
  constructor
  · exact List.mem_map_of_mem
  · intro h
    obtain ⟨a', ha', he⟩ := List.mem_map.mp h
    exact hg he ▸ ha'

theorem infra_10_4_pair_product (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (xs : List M.carrier) (x : M.carrier) (hI : FiniteIndependent D M incl xs)
    (hindep : IndependentlyExtends (pointIndep D M incl) x {y | y ∈ xs})
    (N : Model K.τ) (g : Language.Embedding K.τ N.carrier M.carrier)
    (f0 : Language.Embedding K.τ D.M0.carrier N.carrier) (b : N.carrier)
    (hN : K.Mem N) (hg : K.Strong g) (hf0 : K.Strong f0) (hcardN : Model.card N = D.lam0)
    (hcomp : g.comp f0 = incl) (hb : g b = x) (hcov : ∀ a ∈ xs, ∃ c, g c = a) :
    ∃ ys : List N.carrier, ys.map g = xs ∧ D.productCopies N f0 (ys ++ [b]) := by
  classical
  obtain ⟨hxS, zs, hzs, hmemz⟩ := hindep
  have hzcov : ∀ a ∈ zs, ∃ c, g c = a := by
    intro a ha
    rcases (hmemz a).mpr ha with rfl | ha'
    · exact ⟨b, hb⟩
    · exact hcov a ha'
  let ws := pullBack (⇑g) zs hzcov
  have hws : ws.map g = zs := pullBack_map (⇑g) zs hzcov
  have hprodW : D.productCopies N f0 ws := hzs.product N f0 g ws hN hf0 hg hcardN hcomp hws
  let ys := pullBack (⇑g) xs hcov
  have hys : ys.map g = xs := pullBack_map (⇑g) xs hcov
  refine ⟨ys, hys, hD.perm N f0 ws (ys ++ [b]) ?_ hprodW⟩
  have hLmap : (ys ++ [b]).map g = xs ++ [x] := by simp [hys, hb]
  have hndW : ws.Nodup := List.Nodup.of_map g (hws ▸ hzs.nodup)
  have hndL : (ys ++ [b]).Nodup := by
    apply List.Nodup.of_map g
    rw [hLmap, List.nodup_append]
    refine ⟨hI.nodup, List.nodup_singleton x, ?_⟩
    intro a ha c hc hac
    rw [List.mem_singleton] at hc
    exact hxS (by rw [← hc, ← hac]; exact ha)
  refine (List.perm_ext_iff_of_nodup hndW hndL).mpr ?_
  intro a
  rw [mem_of_map_inj g.injective, hws, mem_of_map_inj (l := ys ++ [b]) g.injective, hLmap,
    ← hmemz]
  simp [or_comm]

end
end AEC
end

/-! ### From infra_10_4_section -/
section
/-!
# Hole tip `infra_10_4_section`

Definition 10.3 (aec.tex 4012): "Two sections lie in a third section of size λ₀, by the
Löwenheim–Skolem axiom and coherence." A finite configuration `F ∪ {x}` of `M` lies in one
strong section `N` of size `λ₀` containing `M₀` (`λ₀` is a sufficiently closed level,
Proposition 10.2, so `LS(K) ≤ λ₀`).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_4_section (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : lsNumber K ≤ D.lam0) (F : Set M.carrier) (hF : F.Finite) (x : M.carrier) :
    ∃ (N : Model K.τ) (g : Language.Embedding K.τ N.carrier M.carrier)
      (f0 : Language.Embedding K.τ D.M0.carrier N.carrier) (b : N.carrier),
      K.Mem N ∧ K.Strong g ∧ K.Strong f0 ∧ Model.card N = D.lam0 ∧
      g.comp f0 = incl ∧ g b = x ∧ ∀ a ∈ F, ∃ c, g c = a := by
  classical
  have hinf : ℵ₀ ≤ D.lam0 := (hasLSTBound_lsNumber K).1.trans hls0
  let covered : Set M.carrier := Set.range incl ∪ (F ∪ {x})
  have hrange : #(Set.range (⇑incl)) ≤ D.lam0 := by
    calc
      #(Set.range (⇑incl)) ≤ #(D.M0.carrier) := Cardinal.mk_range_le
      _ = Model.card D.M0 := by simp [Model.card]
      _ = D.lam0 := D.card_eq
  have hfin : #(F ∪ {x} : Set M.carrier) ≤ ℵ₀ :=
    le_of_lt (Set.Finite.lt_aleph0 (hF.union (Set.finite_singleton x)))
  have hcovle : #covered ≤ D.lam0 := by
    refine (Cardinal.mk_union_le _ _).trans ?_
    exact Cardinal.add_le_of_le hinf hrange (hfin.trans hinf)
  obtain ⟨N, e, hN, he, hcardN, hcover⟩ :=
    exists_strong_hull_exact_card K D.lam0 hls0 hinf M hM hcard covered hcovle
  have himg : ∀ a, ∃ b, e b = incl a := fun a => hcover (incl a) (Or.inl ⟨a, rfl⟩)
  let f0 := factorEmbedding (L := K.τ) incl e himg
  have hfac : e.comp f0 = incl := factorEmbedding_comp (L := K.τ) incl e himg
  have hf0 : K.Strong f0 := K.coherence f0 incl e hstrong he hfac
  obtain ⟨b, hb⟩ := hcover x (Or.inr (Or.inr rfl))
  exact ⟨N, e, f0, b, hN, he, hf0, hcardN, hfac, hb,
    fun a ha => hcover a (Or.inr (Or.inl ha))⟩

end
end AEC
end
