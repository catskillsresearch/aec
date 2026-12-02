module

public import AEC.Section8.OrderColimit83
public import AEC.Section8.XSortSample83

@[expose] public section

/-!
# Lemma 8.3: `X_H` as the `X`-sort part of the `Y`-hull (template level)

English (Lemma 8.3 proof): the paper takes `X_H` to be the `X`-sort part of the term hull `Y_H`
of the whole evaluated data (the chart sorts of the term data), `X_H = F(J_H)` with `J_H` the
`X`-chart of `Y_H`.  In the pair template the `Y`-pieces `Y_k` are the `Y`-language term hulls
of the coordinates; their `X`-sort part `X'_k` is the `X`-language closure of their chart-`X`
points.  It is *not* the `X`-hull of the `J`-coordinates alone (too small), and its chart `J'_k`
is not a subset of the `Z`-chart of `Y_k` (the `X`-copy and the `Y`-copy of a sample are
unrelated through `e₀`), so `X'` is built from `Y` directly rather than from the `Y` chart
functor.

Stubs (`sorry`), to be filled left to right:

* `infra_83_XH_sort_sample_iso` — in each witness sample the intrinsic sort set of `Y_k` is
  exactly the part mapped into the sample's `X`-copy (both directions of generation);
* `infra_83_XH_pieces` — the pieces `X'_k` with strong natural inclusions `η : X' → Y`;
* `infra_83_XH_coord` — charts `ε'_k : X'_k ≅ F(H'_k)` with coordinates and the chart-`X`
  characterization of the skeleton points;
* `infra_83_XH_chart_natural` — the piece maps are `F(h_e)`;
* `infra_83_XH_chart_functor` — `h` is a functor, coordinates are carried to coordinates;
* `infra_83_XH_F_pieces` — `X' ≅ F ∘ H'` as piece functors (strong bijective limit maps);
* `infra_83_XH_colimit_data`, `infra_83_pairMS3_joint`, `infra_83_XH_sort` — the colimit data and
  the joint theorem for `X'`.
-/

universe u

open Cardinal FirstOrder FirstOrder.Language

namespace AEC

variable {K : AbstractElementaryClass.{u}}

section XSort

variable (P : SingleModelData K) (Pr : StationaryPrescription K oneVertexShape P.scheme)
  {c : (m : ℕ) → 0 < m → Hull83.TpColorB (LS83.pairLangM3 P.E Pr.n) 3 m}
  (hc : ∀ (n : ℕ) (κ : Cardinal.{u}),
    Hull83.Joint (Hull83.TpSampleB (fun N _ => pairMAdmittedS2 P.E Pr.n N) 3) n c κ)
  (hcoh : ∀ {m m' : ℕ} (hm' : 0 < m') (hm : 0 < m) (f : Fin m' ↪o Fin m),
    c m' hm' = Hull83.tpResB 3 f (c m hm))
  (hY : Hull83.SubHullStrong (psiM P.E Pr.n)
    ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K)))
    (fun N _ => pairMAdmittedS2 P.E Pr.n N))

/-- The `Y`-pieces of the pair template for the coherent colors `c`. -/
noncomputable abbrev yPieces83 : EM83.FinPieces K :=
  Hull83.subLangPieces (psiM P.E Pr.n)
    ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))) hc hcoh
    (fun i : Fin 2 => i.castSucc) hY

/-- The image of a `Y`-piece element in the witness sample. -/
noncomputable abbrev yPieceVal83 (k : ℕ) : ((yPieces83 P Pr hc hcoh hY).obj k).carrier →
    (Hull83.witB hc k).M := fun y =>
  (Hull83.subHullEmb (psiM P.E Pr.n)
    ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K)))
    ((Hull83.witB hc k).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc)) y : (Hull83.witB hc k).M)

/-- **The `X`-sort part of the `Y`-piece `Y_k`** (paper: `X_H`, the `X`-sort part of the term
hull): the elements of `Y_k` that are values of `X`-language terms in chart-`X` points of `Y_k`
(`X`-language closure of the chart-`X` points, computed in the sample). -/
def xSortSet83 (k : ℕ) : Set ((yPieces83 P Pr hc hcoh hY).obj k).carrier :=
  {y | ∃ t : (LS83.pairLangR P.E).Term
      {z : ((yPieces83 P Pr hc hcoh hY).obj k).carrier //
        chartXM (M := (Hull83.witB hc k).M) P.E Pr.n (yPieceVal83 P Pr hc hcoh hY k z)},
    @Term.realize _ (Hull83.witB hc k).M
      (((psiM P.E Pr.n).comp (chiM P.E Pr.n)).reduct (Hull83.witB hc k).M) _
      (fun z => yPieceVal83 P Pr hc hcoh hY k z.1) t = yPieceVal83 P Pr hc hcoh hY k y}

/-- Embeddings of `L₀`-structures commute with the realization of terms of a reduct
language `L₁ →ᴸ L₀`. -/
theorem LHom_realize_emb {L₀ L₁ : FirstOrder.Language.{u,u}} (ϕ : L₁ →ᴸ L₀) {A B : Type u}
    [L₀.Structure A] [L₀.Structure B] (f : A ↪[L₀] B) {α : Type*} (t : L₁.Term α) (z : α → A) :
    f (@Term.realize L₁ A (ϕ.reduct A) α z t) =
      @Term.realize L₁ B (ϕ.reduct B) α (f ∘ z) t := by
  induction t with
  | var => rfl
  | func g ts ih =>
    show f (Structure.funMap (ϕ.onFunction g)
        (fun i => @Term.realize L₁ A (ϕ.reduct A) α z (ts i))) =
      Structure.funMap (ϕ.onFunction g)
        (fun i => @Term.realize L₁ B (ϕ.reduct B) α (f ∘ z) (ts i))
    rw [f.map_fun]; congr 1; funext i; exact ih i

/-- The `Y`-piece map as an embedding of the `pairLangM2`-hull structures. -/
theorem yPieces83_map_emb {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) :
    ∃ f : @Hull83.Hull (LS83.pairLangM2 P.E Pr.n) (Hull83.witB hc k).M
        ((psiM P.E Pr.n).reduct _) _
        ((Hull83.witB hc k).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc)) ↪[LS83.pairLangM2 P.E Pr.n]
      @Hull83.Hull (LS83.pairLangM2 P.E Pr.n) (Hull83.witB hc l).M
        ((psiM P.E Pr.n).reduct _) _
        ((Hull83.witB hc l).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc)),
      ∀ y, (yPieces83 P Pr hc hcoh hY).map e y = f y :=
  ⟨@Hull83.hullMapEmb (LS83.pairLangM2 P.E Pr.n) _ _ ((psiM P.E Pr.n).reduct _)
    ((psiM P.E Pr.n).reduct _) _ _ _ _ (Prod.map e id)
    (Hull83.tpCode_reduct' (psiM P.E Pr.n) (Hull83.subBundle_tp hc hcoh (fun i : Fin 2 => i.castSucc) e)),
    fun _ => rfl⟩
/-- Chart-`X` points are preserved by the `Y`-piece maps. -/
theorem yPieces83_map_chartX {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1))
    {z : ((yPieces83 P Pr hc hcoh hY).obj k).carrier}
    (hz : chartXM (M := (Hull83.witB hc k).M) P.E Pr.n (yPieceVal83 P Pr hc hcoh hY k z)) :
    chartXM (M := (Hull83.witB hc l).M) P.E Pr.n
      (yPieceVal83 P Pr hc hcoh hY l ((yPieces83 P Pr hc hcoh hY).map e z)) := by
  have h := (Hull83.subLangPieces_rel (psiM P.E Pr.n)
    ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))) hc hcoh
    (fun i : Fin 2 => i.castSucc) hY e (n := 1) (Sum.inr (Sum.inl ⟨⟨0⟩, rfl⟩)) ![z]).1
  have key : ∀ (m : ℕ) (w : ((yPieces83 P Pr hc hcoh hY).obj m).carrier),
      (fun i : Fin 1 => (Hull83.subHullEmb (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K)))
        ((Hull83.witB hc m).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc)) (![w] i) :
          (Hull83.witB hc m).M)) = ![yPieceVal83 P Pr hc hcoh hY m w] := fun m w => by
    funext i; fin_cases i; rfl
  have key2 : ∀ (w : ((yPieces83 P Pr hc hcoh hY).obj k).carrier),
      (fun i : Fin 1 => (Hull83.subHullEmb (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K)))
        ((Hull83.witB hc l).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc))
        ((yPieces83 P Pr hc hcoh hY).map e (![w] i)) : (Hull83.witB hc l).M)) =
        ![yPieceVal83 P Pr hc hcoh hY l ((yPieces83 P Pr hc hcoh hY).map e w)] := fun w => by
    funext i; fin_cases i; rfl
  rw [key, key2] at h
  exact h hz

/-- **`Y`-piece maps preserve the `X`-sort set.** -/
theorem xSortSet83_map {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1))
    {y : ((yPieces83 P Pr hc hcoh hY).obj k).carrier}
    (hy : y ∈ xSortSet83 P Pr hc hcoh hY k) :
    (yPieces83 P Pr hc hcoh hY).map e y ∈ xSortSet83 P Pr hc hcoh hY l := by
  obtain ⟨t, ht⟩ := hy
  obtain ⟨f, hf⟩ := yPieces83_map_emb P Pr hc hcoh hY e
  let i1 := (psiM P.E Pr.n).reduct (Hull83.witB hc k).M
  let i2 := (psiM P.E Pr.n).reduct (Hull83.witB hc l).M
  have h1 := LHom_realize_emb (chiM P.E Pr.n)
    (@Hull83.hullEmb _ _ i1 _ ((Hull83.witB hc k).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc)))
    t (fun z => z.1)
  have h2 := LHom_realize_emb (chiM P.E Pr.n) f t (fun z => z.1)
  have h3 := LHom_realize_emb (chiM P.E Pr.n)
    (@Hull83.hullEmb _ _ i2 _ ((Hull83.witB hc l).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc)))
    t (f ∘ fun z => z.1)
  let vk := (Hull83.witB hc k).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc)
  let vl := (Hull83.witB hc l).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc)
  let y' : Hull83.Hull (L := LS83.pairLangM2 P.E Pr.n) vk := y
  have hy : y' = @Term.realize _ (Hull83.Hull (L := LS83.pairLangM2 P.E Pr.n) vk)
      ((chiM P.E Pr.n).reduct _) _ (fun z => (z.1 : Hull83.Hull (L := LS83.pairLangM2 P.E Pr.n) vk)) t := by
    apply (@Hull83.hullEmb _ _ i1 _ vk).injective
    rw [h1]
    exact ht.symm
  refine ⟨t.relabel (fun z => ⟨(yPieces83 P Pr hc hcoh hY).map e z.1,
    yPieces83_map_chartX P Pr hc hcoh hY e z.2⟩), ?_⟩
  have e1 : yPieceVal83 P Pr hc hcoh hY l ((yPieces83 P Pr hc hcoh hY).map e y) =
      @Hull83.hullEmb _ _ i2 _ vl (f y') := by
    rw [hf y]; rfl
  rw [e1, hy, h2, h3, @Term.realize_relabel _ (Hull83.witB hc l).M
    (((psiM P.E Pr.n).comp (chiM P.E Pr.n)).reduct _)]
  congr 1
  funext z
  show yPieceVal83 P Pr hc hcoh hY l ((yPieces83 P Pr hc hcoh hY).map e z.1) = _
  rw [hf z.1]; rfl

/-- Chart-`X` order is preserved by the `Y`-piece maps. -/
theorem yPieces83_map_chartLt {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1))
    {z z' : ((yPieces83 P Pr hc hcoh hY).obj k).carrier}
    (hz : chartLtXM (M := (Hull83.witB hc k).M) P.E Pr.n (yPieceVal83 P Pr hc hcoh hY k z)
      (yPieceVal83 P Pr hc hcoh hY k z')) :
    chartLtXM (M := (Hull83.witB hc l).M) P.E Pr.n
      (yPieceVal83 P Pr hc hcoh hY l ((yPieces83 P Pr hc hcoh hY).map e z))
      (yPieceVal83 P Pr hc hcoh hY l ((yPieces83 P Pr hc hcoh hY).map e z')) := by
  have h := (Hull83.subLangPieces_rel (psiM P.E Pr.n)
    ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))) hc hcoh
    (fun i : Fin 2 => i.castSucc) hY e (n := 2) (Sum.inr (Sum.inr ⟨⟨0⟩, rfl⟩)) ![z, z']).1
  have key : ∀ (m : ℕ) (w w' : ((yPieces83 P Pr hc hcoh hY).obj m).carrier),
      (fun i : Fin 2 => (Hull83.subHullEmb (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K)))
        ((Hull83.witB hc m).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc)) (![w, w'] i) :
          (Hull83.witB hc m).M)) =
        ![yPieceVal83 P Pr hc hcoh hY m w, yPieceVal83 P Pr hc hcoh hY m w'] := fun m w w' => by
    funext i; fin_cases i <;> rfl
  have key2 : ∀ (w w' : ((yPieces83 P Pr hc hcoh hY).obj k).carrier),
      (fun i : Fin 2 => (Hull83.subHullEmb (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K)))
        ((Hull83.witB hc l).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc))
        ((yPieces83 P Pr hc hcoh hY).map e (![w, w'] i)) : (Hull83.witB hc l).M)) =
        ![yPieceVal83 P Pr hc hcoh hY l ((yPieces83 P Pr hc hcoh hY).map e w),
          yPieceVal83 P Pr hc hcoh hY l ((yPieces83 P Pr hc hcoh hY).map e w')] := fun w w' => by
    funext i; fin_cases i <;> rfl
  rw [key, key2] at h
  exact h hz

/-- `Y`-piece maps commute with the label functions of the `X`-language. -/
theorem yPieces83_map_xFun {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) {m : ℕ}
    (a : (Lab83.labLang P.E).Functions m)
    (ys : Fin m → ((yPieces83 P Pr hc hcoh hY).obj k).carrier)
    (y : ((yPieces83 P Pr hc hcoh hY).obj k).carrier)
    (hy : yPieceVal83 P Pr hc hcoh hY k y =
      xFun (N := (Hull83.witB hc k).M) P.E Pr.n (Sum.inl (Sum.inr a))
        (fun i => yPieceVal83 P Pr hc hcoh hY k (ys i))) :
    yPieceVal83 P Pr hc hcoh hY l ((yPieces83 P Pr hc hcoh hY).map e y) =
      xFun (N := (Hull83.witB hc l).M) P.E Pr.n (Sum.inl (Sum.inr a))
        (fun i => yPieceVal83 P Pr hc hcoh hY l ((yPieces83 P Pr hc hcoh hY).map e (ys i))) := by
  obtain ⟨f, hf⟩ := yPieces83_map_emb P Pr hc hcoh hY e
  let i1 := (psiM P.E Pr.n).reduct (Hull83.witB hc k).M
  let i2 := (psiM P.E Pr.n).reduct (Hull83.witB hc l).M
  let vk := (Hull83.witB hc k).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc)
  let vl := (Hull83.witB hc l).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc)
  let y' : Hull83.Hull (L := LS83.pairLangM2 P.E Pr.n) vk := y
  let ys' : Fin m → Hull83.Hull (L := LS83.pairLangM2 P.E Pr.n) vk := ys
  have h1 : y' = Structure.funMap ((chiM P.E Pr.n).onFunction (Sum.inl (Sum.inr a))) ys' := by
    apply (@Hull83.hullEmb _ _ i1 _ vk).injective
    rw [(@Hull83.hullEmb _ _ i1 _ vk).map_fun]
    exact hy
  have h2 := f.map_fun ((chiM P.E Pr.n).onFunction (Sum.inl (Sum.inr a))) ys'
  have h3 := (@Hull83.hullEmb _ _ i2 _ vl).map_fun ((chiM P.E Pr.n).onFunction (Sum.inl (Sum.inr a)))
    (f ∘ ys')
  have h4 : yPieceVal83 P Pr hc hcoh hY l ((yPieces83 P Pr hc hcoh hY).map e y) =
      @Hull83.hullEmb _ _ i2 _ vl (f y') := by rw [hf y]; rfl
  have h5 : ∀ i, yPieceVal83 P Pr hc hcoh hY l ((yPieces83 P Pr hc hcoh hY).map e (ys i)) =
      @Hull83.hullEmb _ _ i2 _ vl (f (ys' i)) := fun i => by rw [hf]; rfl
  rw [h4, h1, h2, h3]
  congr 1
  funext i
  exact (h5 i).symm

/-- The `X`-sort set is closed under the label functions of the `X`-language (within `Y_k`). -/
theorem yPieces83_xFun_mem (k : ℕ) {m : ℕ} (a : (Lab83.labLang P.E).Functions m)
    (ys : Fin m → ((yPieces83 P Pr hc hcoh hY).obj k).carrier)
    (hys : ∀ i, ys i ∈ xSortSet83 P Pr hc hcoh hY k) :
    ∃ y, yPieceVal83 P Pr hc hcoh hY k y =
        xFun (N := (Hull83.witB hc k).M) P.E Pr.n (Sum.inl (Sum.inr a))
          (fun i => yPieceVal83 P Pr hc hcoh hY k (ys i)) ∧
      y ∈ xSortSet83 P Pr hc hcoh hY k := by
  let i1 := (psiM P.E Pr.n).reduct (Hull83.witB hc k).M
  let vk := (Hull83.witB hc k).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc)
  let ys' : Fin m → Hull83.Hull (L := LS83.pairLangM2 P.E Pr.n) vk := ys
  let y : ((yPieces83 P Pr hc hcoh hY).obj k).carrier :=
    (Structure.funMap ((chiM P.E Pr.n).onFunction (Sum.inl (Sum.inr a))) ys' :
      Hull83.Hull (L := LS83.pairLangM2 P.E Pr.n) vk)
  have hval : yPieceVal83 P Pr hc hcoh hY k y =
      xFun (N := (Hull83.witB hc k).M) P.E Pr.n (Sum.inl (Sum.inr a))
        (fun i => yPieceVal83 P Pr hc hcoh hY k (ys i)) :=
    (@Hull83.hullEmb _ _ i1 _ vk).map_fun ((chiM P.E Pr.n).onFunction (Sum.inl (Sum.inr a))) ys'
  refine ⟨y, hval, ?_⟩
  choose t ht using hys
  refine ⟨Term.func (Sum.inl (Sum.inr a)) t, ?_⟩
  rw [hval]
  show xFun (N := (Hull83.witB hc k).M) P.E Pr.n (Sum.inl (Sum.inr a)) _ = _
  congr 1
  funext i
  exact ht i

/-- **Sample package of the `X`-sort of `Y_k`.** In the witness sample of `Y_k` (through the
identification `g` with `F(Jp)`): the image `T` of `Y_k` meets the `X`-copy in `F` of its own
`X`-chart, and an element lies in the `X`-sort set exactly when its image lies in the `X`-copy. -/
theorem xSort_package (hθ : ∀ (m : ℕ) (hm : 0 < m) (a : Fin m) (i : Fin 3),
      (thetaM P.E Pr.n i).relabel (fun _ => (a, i)) ∈ c m hm) (k : ℕ) :
    ∃ (J Jp : Type u) (_ : LinearOrder J) (_ : Nonempty J) (_ : LinearOrder Jp) (_ : Nonempty Jp)
      (emb : J ↪o Jp) (g : (Hull83.witB hc k).M ≃ (P.E.obj Jp).carrier)
      (_ : ∀ {m} (f : K.τ.Functions m) (x : Fin m → (Hull83.witB hc k).M),
        g (@Structure.funMap _ _ ((tauRed P.E Pr.n).reduct (Hull83.witB hc k).M) m f x) =
          Structure.funMap f (g ∘ x))
      (_ : ∀ {m} (r : K.τ.Relations m) (x : Fin m → (Hull83.witB hc k).M),
        (@Structure.RelMap _ _ ((tauRed P.E Pr.n).reduct (Hull83.witB hc k).M) m r x ↔
          Structure.RelMap r (g ∘ x)))
      (T : Set (P.E.obj Jp).carrier) (_ : Nonempty (Lab83.chart emb T)),
      (∀ y, g (yPieceVal83 P Pr hc hcoh hY k y) ∈ T) ∧
      (∀ z ∈ T, ∃ y, g (yPieceVal83 P Pr hc hcoh hY k y) = z) ∧
      T ∩ Set.range (P.E.map emb) = Set.range (P.E.map (Lab83.chartEmb emb T)) ∧
      (∀ y, y ∈ xSortSet83 P Pr hc hcoh hY k ↔
        g (yPieceVal83 P Pr hc hcoh hY k y) ∈ Set.range (P.E.map emb)) ∧
      (∀ x, chartXM (M := (Hull83.witB hc k).M) P.E Pr.n x ↔
        ∃ j, P.E.skeleton (emb j) = g x) ∧
      (∀ x y, chartLtXM (M := (Hull83.witB hc k).M) P.E Pr.n x y ↔
        ∃ j j', j < j' ∧ P.E.skeleton (emb j) = g x ∧ P.E.skeleton (emb j') = g y) ∧
      ∀ {m} (a : (Lab83.labLang P.E).Functions m) (y : Fin m → (Hull83.witB hc k).M),
        (∀ i, g (y i) ∈ Set.range (P.E.map emb)) →
          g (xFun (N := (Hull83.witB hc k).M) P.E Pr.n (Sum.inl (Sum.inr a)) y) =
            Lab83.labFun a (g ∘ y) := by
  obtain ⟨J, Jp, i1, i2, i3, i4, emb, g, hX, hch, hcx, hτf, hτr, hlt, hlab⟩ :=
    (Hull83.witB hc k).mem.1.2
  obtain ⟨j0, hj0⟩ : ∃ j, P.E.skeleton (emb j) = g ((Hull83.witB hc k).v (0, 0)) :=
    (hcx _).1 ((thetaM_zero _ _ _).1 (Hull83.witB_realize hc hθ k 0 0))
  have hne : Nonempty (Lab83.chart emb (g '' Set.range (@Hull83.hullVal _ _
      ((psiM P.E Pr.n).reduct _) _ ((Hull83.witB hc k).v ∘
        Prod.map id (fun i : Fin 2 => i.castSucc))))) := by
    refine ⟨⟨j0, ?_⟩⟩
    simp only [Lab83.chart, Set.mem_ofPred_eq]
    rw [hj0]
    refine ⟨_, ⟨Quotient.mk _ (FirstOrder.Language.Term.var ((0 : Fin (k + 1)), (0 : Fin 2))),
      rfl⟩, ?_⟩
    rfl
  have hsort := @infra_83_XH_sort_sample _ P.E Pr.n _ _ J Jp i1 i2 i3 i4 emb g
    (fun T _ hT => hch T hT) _ _ hne
  refine ⟨J, Jp, i1, i2, i3, i4, emb, g, hτf, hτr, _, hne, fun y => ⟨_, ⟨y, rfl⟩, rfl⟩,
    fun z ⟨_, ⟨y, rfl⟩, hz⟩ => ⟨y, hz⟩, hsort, ⟨fun y => ⟨?_, ?_⟩, hcx, hlt, hlab⟩⟩
  · rintro ⟨t, ht⟩
    have key : ∀ t : (LS83.pairLangR P.E).Term
        {z : ((yPieces83 P Pr hc hcoh hY).obj k).carrier //
          chartXM (M := (Hull83.witB hc k).M) P.E Pr.n (yPieceVal83 P Pr hc hcoh hY k z)},
        g (@Term.realize _ (Hull83.witB hc k).M
          (((psiM P.E Pr.n).comp (chiM P.E Pr.n)).reduct (Hull83.witB hc k).M) _
          (fun z => yPieceVal83 P Pr hc hcoh hY k z.1) t) ∈ Set.range (P.E.map emb) := by
      intro t
      induction t with
      | var z =>
        obtain ⟨j, hj⟩ := (hcx _).1 z.2
        exact ⟨P.E.skeleton j, by
          show _ = g (yPieceVal83 P Pr hc hcoh hY k z.1)
          rw [← hj]; exact (P.E.skeleton_natural emb j)⟩
      | func f ts ih => exact hX f _ ih
    rw [← ht]; exact key t
  · intro hy
    have hmem : g (yPieceVal83 P Pr hc hcoh hY k y) ∈
        g '' Set.range (@Hull83.hullVal _ _ ((psiM P.E Pr.n).reduct _) _ ((Hull83.witB hc k).v ∘
          Prod.map id (fun i : Fin 2 => i.castSucc))) ∩ Set.range (P.E.map emb) :=
      ⟨⟨_, ⟨y, rfl⟩, rfl⟩, hy⟩
    rw [hsort] at hmem
    obtain ⟨w, hw⟩ := hmem
    obtain ⟨n, a, p, -, hp⟩ := Lab83.exists_label_value (E := P.E) w
    have hz : ∀ i, ∃ z : ((yPieces83 P Pr hc hcoh hY).obj k).carrier,
        g (yPieceVal83 P Pr hc hcoh hY k z) = P.E.skeleton (emb (p i).1) := by
      intro i
      obtain ⟨_, ⟨z, rfl⟩, hz⟩ := (p i).2
      exact ⟨z, hz⟩
    choose z hz using hz
    have hzX : ∀ i, chartXM (M := (Hull83.witB hc k).M) P.E Pr.n
        (yPieceVal83 P Pr hc hcoh hY k (z i)) := fun i =>
      (hcx _).2 ⟨(p i).1, (hz i).symm⟩
    refine ⟨Term.func (Sum.inl (Sum.inr a)) (fun i => Term.var ⟨z i, hzX i⟩), ?_⟩
    apply g.injective
    have h1 : g (xFun (N := (Hull83.witB hc k).M) P.E Pr.n (Sum.inl (Sum.inr a))
        (fun i => yPieceVal83 P Pr hc hcoh hY k (z i))) =
        Lab83.labFun a (fun i => P.E.skeleton (emb (p i).1)) := by
      refine (hlab a (fun i => yPieceVal83 P Pr hc hcoh hY k (z i)) (fun i => ?_)).trans ?_
      · rw [hz i]; exact ⟨P.E.skeleton (p i).1, P.E.skeleton_natural emb _⟩
      · congr 1; funext i; exact hz i
    have h2 : (P.E.map (Lab83.chartEmb emb _)) w = Lab83.labFun a
        (fun i => P.E.skeleton (emb (p i).1)) := by
      rw [← hp, ← Lab83.labFun_map]
      congr 1; funext i
      exact P.E.skeleton_natural _ _
    exact h1.trans (h2.symm.trans hw)

/-- **Stub 1 (`X`-sort = sample `X`-part).** In each witness sample of the piece `k`, an element
of the `Y`-hull lies in the intrinsic `X`-sort set exactly when the sample sends it into the
`X`-copy `F(emb)(J)`: the `X`-sort part of the hull is `F` of its own `X`-chart, generated by the
chart-`X` points (`infra_83_XH_sort_sample` gives the intersection; the closure of the chart-`X`
points gives the other direction). -/
theorem infra_83_XH_sort_sample_iso (hθ : ∀ (m : ℕ) (hm : 0 < m) (a : Fin m) (i : Fin 3),
      (thetaM P.E Pr.n i).relabel (fun _ => (a, i)) ∈ c m hm) (k : ℕ) :
    ∃ (J Jp : Type u) (_ : LinearOrder J) (_ : Nonempty J) (_ : LinearOrder Jp) (_ : Nonempty Jp)
      (emb : J ↪o Jp) (g : (Hull83.witB hc k).M ≃ (P.E.obj Jp).carrier),
      ∀ y, y ∈ xSortSet83 P Pr hc hcoh hY k ↔
        g (yPieceVal83 P Pr hc hcoh hY k y) ∈ Set.range (P.E.map emb) := by
  obtain ⟨J, Jp, i1, i2, i3, i4, emb, g, -, -, T, hne, -, -, -, hiff, -⟩ :=
    xSort_package P Pr hc hcoh hY hθ k
  exact ⟨J, Jp, i1, i2, i3, i4, emb, g, hiff⟩

/-- **The lift `λ_k : F(H'_k) → Y_k`.** The `X`-sort set of `Y_k` is the range of a strong
`τ`-embedding of `F(H'_k)` (`H'_k` the `X`-chart of `Y_k`). -/
theorem xSort_lift (hθ : ∀ (m : ℕ) (hm : 0 < m) (a : Fin m) (i : Fin 3),
      (thetaM P.E Pr.n i).relabel (fun _ => (a, i)) ∈ c m hm) (k : ℕ) :
    ∃ (H : Type u) (_ : LinearOrder H) (_ : Nonempty H)
      (lam : (P.E.obj H).carrier ↪[K.τ] ((yPieces83 P Pr hc hcoh hY).obj k).carrier),
      K.Strong lam ∧ ∀ y, y ∈ Set.range lam ↔ y ∈ xSortSet83 P Pr hc hcoh hY k := by
  obtain ⟨J, Jp, i1, i2, i3, i4, emb, g, hf, hr, T, hne, hT1, hT2, hsort, hiff, -⟩ :=
    xSort_package P Pr hc hcoh hY hθ k
  let G : ((yPieces83 P Pr hc hcoh hY).obj k).carrier ↪[K.τ] (P.E.obj Jp).carrier :=
    (sampleEmb P.E Pr.n g hf hr).comp (Hull83.subHullEmb (psiM P.E Pr.n)
      ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K)))
      ((Hull83.witB hc k).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc)))
  have hGapp : ∀ y, G y = g (yPieceVal83 P Pr hc hcoh hY k y) := fun y => rfl
  have hGstrong : K.Strong G := by
    let e : (Hull83.red (tauRed P.E Pr.n) (Hull83.witB hc k).M).carrier ≃[K.τ]
        (P.E.obj Jp).carrier :=
      { toEquiv := g
        map_fun' := fun {m} f x => hf f x
        map_rel' := fun {m} r x => (hr r x).symm }
    exact K.transport_strong _ e (hY _ (Hull83.witB hc k).mem _)
  have := hne
  let f0 : (P.E.obj (Lab83.chart emb T)).carrier ↪[K.τ] (P.E.obj Jp).carrier :=
    P.E.map (Lab83.chartEmb emb T)
  have hsub : ∀ x, ∃ y, G y = f0 x := fun x => by
    have : f0 x ∈ T ∩ Set.range (P.E.map emb) := hsort ▸ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hT2 _ this.1
    exact ⟨y, (hGapp y).trans hy⟩
  choose F hF using hsub
  refine ⟨Lab83.chart emb T, inferInstance, hne, Hull83.embOfComp G f0 F hF,
    Hull83.embOfComp_strong G f0 F hF hGstrong (P.E.map_strong _), fun y => ?_⟩
  rw [hiff y]
  constructor
  · rintro ⟨x, rfl⟩
    show G (F x) ∈ _
    rw [hF x]
    have : f0 x ∈ T ∩ Set.range (P.E.map emb) := hsort ▸ ⟨x, rfl⟩
    exact this.2
  · intro hy
    have h2 : g (yPieceVal83 P Pr hc hcoh hY k y) ∈ T ∩ Set.range (P.E.map emb) :=
      ⟨hT1 y, hy⟩
    rw [hsort] at h2
    obtain ⟨x, hx⟩ := h2
    refine ⟨x, ?_⟩
    apply G.injective
    show G (F x) = G y
    rw [hF x, hGapp]
    exact hx

/-- **Stub 2 (the `X`-pieces `X'_k` and their inclusion into `Y`).** The `X`-sort parts of the
`Y`-pieces form piece functor `X'` (strong `τ`-substructures of `Y_k`, restricted piece maps) with
a strong natural inclusion `η : X' → Y` whose image is exactly the sort set. -/
theorem infra_83_XH_pieces (hθ : ∀ (m : ℕ) (hm : 0 < m) (a : Fin m) (i : Fin 3),
      (thetaM P.E Pr.n i).relabel (fun _ => (a, i)) ∈ c m hm) :
    ∃ (FX : EM83.FinPieces K) (η : EM83.PiecesHom FX (yPieces83 P Pr hc hcoh hY)),
      ∀ k y, y ∈ Set.range (η.app k) ↔ y ∈ xSortSet83 P Pr hc hcoh hY k := by
  have hex := fun k => xSort_lift P Pr hc hcoh hY hθ k
  choose H iH nH lam hlam hrange using hex
  have hmapex : ∀ (k l : ℕ) (e : Fin (k + 1) ↪o Fin (l + 1)) (x : (P.E.obj (H k)).carrier),
      ∃ x', lam l x' = (yPieces83 P Pr hc hcoh hY).map e (lam k x) := by
    intro k l e x
    have : (yPieces83 P Pr hc hcoh hY).map e (lam k x) ∈ Set.range (lam l) :=
      (hrange l _).2 (xSortSet83_map P Pr hc hcoh hY e ((hrange k _).1 ⟨x, rfl⟩))
    exact this
  choose mp hmp using hmapex
  let emap : ∀ {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)),
      (P.E.obj (H k)).carrier ↪[K.τ] (P.E.obj (H l)).carrier := fun {k l} e =>
    Hull83.embOfComp (lam l) (((yPieces83 P Pr hc hcoh hY).map e).comp (lam k)) (mp k l e)
      (hmp k l e)
  have hemap : ∀ {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)),
      (lam l).comp (emap e) = ((yPieces83 P Pr hc hcoh hY).map e).comp (lam k) :=
    fun {k l} e => Hull83.embOfComp_comp (lam l) (((yPieces83 P Pr hc hcoh hY).map e).comp (lam k))
      (mp k l e) (hmp k l e)
  have hemap' : ∀ {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) x,
      lam l (emap e x) = (yPieces83 P Pr hc hcoh hY).map e (lam k x) :=
    fun {k l} e x => hmp k l e x
  let FX : EM83.FinPieces K :=
    { obj := fun k => P.E.obj (H k)
      mem := fun k => K.strong_mem_dom (lam k) (hlam k)
      map := fun {k l} e => emap e
      map_refl := fun k => by
        ext x
        apply (lam k).injective
        show lam k (emap _ x) = _
        rw [hemap', (yPieces83 P Pr hc hcoh hY).map_refl k]
        rfl
      map_trans := fun {k l m} e f => by
        ext x
        apply (lam m).injective
        show lam m (emap _ x) = lam m (emap f (emap e x))
        rw [hemap', hemap', hemap', (yPieces83 P Pr hc hcoh hY).map_trans e f]
        rfl
      strong := fun {k l} e =>
        Hull83.embOfComp_strong (lam l) (((yPieces83 P Pr hc hcoh hY).map e).comp (lam k)) _ _
          (hlam l) (K.strong_trans _ _ (hlam k) ((yPieces83 P Pr hc hcoh hY).strong e)) }
  exact ⟨FX, { app := lam, strong := hlam, natural := fun {k l} e => hemap e }, hrange⟩

/-- The chart facts of the `X`-piece `FX k` (included in `Y_k` by `η`): `ε'_k` sends the
coordinates `(a, 0)` to the skeleton points `j a`; its skeleton points are exactly the chart-`X`
points; the skeleton order is the chart-`X` order; and the label functions of `X` are `F`'s. -/
def XChartFactsAt83 (FX : EM83.FinPieces K)
    (η : EM83.PiecesHom FX (yPieces83 P Pr hc hcoh hY)) (k : ℕ)
    (ch : PieceChart P.E (FX.obj k) k) : Prop :=
    (∀ x a, yPieceVal83 P Pr hc hcoh hY k (η.app k x) = (Hull83.witB hc k).v (a, 0) →
      ch.ε x = P.E.skeleton (ch.j a)) ∧
    (∀ x, (∃ p, ch.ε x = P.E.skeleton p) ↔
      chartXM (M := (Hull83.witB hc k).M) P.E Pr.n (yPieceVal83 P Pr hc hcoh hY k (η.app k x))) ∧
    (∀ x x' p p', ch.ε x = P.E.skeleton p → ch.ε x' = P.E.skeleton p' →
      (p < p' ↔ chartLtXM (M := (Hull83.witB hc k).M) P.E Pr.n
        (yPieceVal83 P Pr hc hcoh hY k (η.app k x)) (yPieceVal83 P Pr hc hcoh hY k (η.app k x')))) ∧
    ∀ {m} (a : (Lab83.labLang P.E).Functions m) (xs : Fin m → (FX.obj k).carrier)
      (x : (FX.obj k).carrier),
      yPieceVal83 P Pr hc hcoh hY k (η.app k x) =
        xFun (N := (Hull83.witB hc k).M) P.E Pr.n (Sum.inl (Sum.inr a))
          (fun i => yPieceVal83 P Pr hc hcoh hY k (η.app k (xs i))) →
      ch.ε x = Lab83.labFun a (fun i => ch.ε (xs i))

/-- The chart facts of all the `X`-pieces. -/
def XChartFacts83 (FX : EM83.FinPieces K)
    (η : EM83.PiecesHom FX (yPieces83 P Pr hc hcoh hY))
    (ch : ∀ k, PieceChart P.E (FX.obj k) k) : Prop :=
  ∀ k, XChartFactsAt83 P Pr hc hcoh hY FX η k (ch k)

/-- The chart of one `X`-piece (the content of `infra_83_XH_coord` at one arity). -/
theorem xSort_chart_at (hθ : ∀ (m : ℕ) (hm : 0 < m) (a : Fin m) (i : Fin 3),
      (thetaM P.E Pr.n i).relabel (fun _ => (a, i)) ∈ c m hm)
    (hρ : ∀ (m : ℕ) (hm : 0 < m) (a b : Fin m), a < b → ∀ i : Fin 3,
      (rhoM P.E Pr.n i).relabel ![(a, i), (b, i)] ∈ c m hm)
    (FX : EM83.FinPieces K) (η : EM83.PiecesHom FX (yPieces83 P Pr hc hcoh hY))
    (hη : ∀ k y, y ∈ Set.range (η.app k) ↔ y ∈ xSortSet83 P Pr hc hcoh hY k) (k : ℕ) :
    ∃ ch : PieceChart P.E (FX.obj k) k, XChartFactsAt83 P Pr hc hcoh hY FX η k ch := by
  obtain ⟨J, Jp, i1, i2, i3, i4, emb, g, hf, hr, T, hne, hT1, hT2, hsort, hiff, hcx, hlt, hlab⟩ :=
    xSort_package P Pr hc hcoh hY hθ k
  have := hne
  let f : (FX.obj k).carrier ↪[K.τ] (P.E.obj Jp).carrier :=
    ((sampleEmb P.E Pr.n g hf hr).comp (Hull83.subHullEmb (psiM P.E Pr.n)
      ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K)))
      ((Hull83.witB hc k).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc)))).comp (η.app k)
  have hfapp : ∀ x, f x = g (yPieceVal83 P Pr hc hcoh hY k (η.app k x)) := fun x => rfl
  have hrange : Set.range f = Set.range (P.E.map (Lab83.chartEmb emb T)) := by
    rw [← hsort]
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      rw [hfapp]
      exact ⟨hT1 _, (hiff _).1 ((hη k _).1 ⟨x, rfl⟩)⟩
    · rintro ⟨hz, hz2⟩
      obtain ⟨y, rfl⟩ := hT2 _ hz
      obtain ⟨x, rfl⟩ := (hη k y).2 ((hiff y).2 hz2)
      exact ⟨x, rfl⟩
  obtain ⟨eps, hbij, hε⟩ := emb_equiv_of_range f _ hrange
  have hε' : ∀ x, P.E.map (Lab83.chartEmb emb T) (eps x) =
      g (yPieceVal83 P Pr hc hcoh hY k (η.app k x)) := fun x => (hε x).trans (hfapp x)
  have hpt : ∀ a : Fin (k + 1), ∃ j, P.E.skeleton (emb j) = g ((Hull83.witB hc k).v (a, 0)) :=
    fun a => (hcx _).1 ((thetaM_zero _ _ _).1 (Hull83.witB_realize hc hθ k a 0))
  choose j hj using hpt
  have hmem : ∀ a : Fin (k + 1), j a ∈ Lab83.chart emb T := fun a => by
    show P.E.skeleton (emb (j a)) ∈ T
    rw [hj a]
    exact hT1 (Quotient.mk _ (Term.var (a, (0 : Fin 2))))
  refine ⟨@PieceChart.mk _ P.E (FX.obj k) k J i1 i2 (Lab83.chart emb T) hne eps hbij
    (fun a => ⟨j a, hmem a⟩) ?_ ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    have h2 : j a = j b := congrArg Subtype.val hab
    have h3 := (hj a).symm.trans ((congrArg (fun z => P.E.skeleton (emb z)) h2).trans (hj b))
    exact (Hull83.witB hc k).inj 0 (g.injective h3)
  · intro a b hab
    obtain ⟨j1, j2, h12, h1, h2⟩ := (hlt _ _).1
      ((rhoM_zero _ _ _ _).1 (Hull83.witB_realize2 hc hρ k hab 0))
    have e1 : j1 = j a := emb.injective (P.E.skeleton.injective (h1.trans (hj a).symm))
    have e2 : j2 = j b := emb.injective (P.E.skeleton.injective (h2.trans (hj b).symm))
    show j a < j b
    rw [← e1, ← e2]
    exact h12
  · intro x a hx
    apply (P.E.map (Lab83.chartEmb emb T)).injective
    rw [hε' x, P.E.skeleton_natural]
    show g _ = _
    rw [hx]
    exact (hj a).symm
  · intro x
    constructor
    · rintro ⟨p, hp⟩
      have h1 := hε' x
      rw [hp, P.E.skeleton_natural] at h1
      exact (hcx _).2 ⟨p.1, h1⟩
    · intro hx
      obtain ⟨j0, hj0⟩ := (hcx _).1 hx
      have h1 : P.E.skeleton (emb j0) ∈ Set.range (P.E.map (Lab83.chartEmb emb T)) := by
        rw [← hsort, hj0]
        exact ⟨hT1 _, (hiff _).1 ((hη k _).1 ⟨x, rfl⟩)⟩
      obtain ⟨y, hy⟩ := Lab83.skeleton_mem_range (E := P.E) (Lab83.chartEmb emb T) h1
      refine ⟨y, (P.E.map (Lab83.chartEmb emb T)).injective ?_⟩
      rw [hε' x, P.E.skeleton_natural, hy]
      exact hj0.symm
  · intro x x' p p' hp hp'
    have h1 := hε' x
    rw [hp, P.E.skeleton_natural] at h1
    have h2 := hε' x'
    rw [hp', P.E.skeleton_natural] at h2
    constructor
    · intro hpp
      exact (hlt _ _).2 ⟨p.1, p'.1, hpp, h1, h2⟩
    · intro hl
      obtain ⟨j1, j2, h12, e1, e2⟩ := (hlt _ _).1 hl
      have f1 : j1 = p.1 := emb.injective (P.E.skeleton.injective (e1.trans h1.symm))
      have f2 : j2 = p'.1 := emb.injective (P.E.skeleton.injective (e2.trans h2.symm))
      show p.1 < p'.1
      rw [← f1, ← f2]
      exact h12
  · intro m a xs x hx
    have hmem' : ∀ i, g (yPieceVal83 P Pr hc hcoh hY k (η.app k (xs i))) ∈
        Set.range (P.E.map emb) := fun i => (hiff _).1 ((hη k _).1 ⟨xs i, rfl⟩)
    apply (P.E.map (Lab83.chartEmb emb T)).injective
    rw [hε' x, ← Lab83.labFun_map]
    simp only [hε']
    show g _ = _
    rw [hx]
    exact hlab a _ hmem'

/-- **Stub 3 (charts of the `X`-pieces).** Each `X'_k ≅ F(H'_k)` with `H'_k` the `X`-chart of
`Y_k` (nonempty: it contains the coordinates; chart facts `XChartFacts83`), bijective. Sample-level
input: `infra_83_XH_sort_sample_iso` and the `X`-sample iso `E.map emb`. -/
theorem infra_83_XH_coord (hθ : ∀ (m : ℕ) (hm : 0 < m) (a : Fin m) (i : Fin 3),
      (thetaM P.E Pr.n i).relabel (fun _ => (a, i)) ∈ c m hm)
    (hρ : ∀ (m : ℕ) (hm : 0 < m) (a b : Fin m), a < b → ∀ i : Fin 3,
      (rhoM P.E Pr.n i).relabel ![(a, i), (b, i)] ∈ c m hm)
    (FX : EM83.FinPieces K) (η : EM83.PiecesHom FX (yPieces83 P Pr hc hcoh hY))
    (hη : ∀ k y, y ∈ Set.range (η.app k) ↔ y ∈ xSortSet83 P Pr hc hcoh hY k) :
    ∃ ch : ∀ k, PieceChart P.E (FX.obj k) k,
      (∀ k, Function.Bijective (ch k).ε) ∧ XChartFacts83 P Pr hc hcoh hY FX η ch := by
  choose ch hch using fun k => xSort_chart_at P Pr hc hcoh hY hθ hρ FX η hη k
  exact ⟨ch, fun k => (ch k).bij, hch⟩

/-- **Stub 4 (piece maps are `F` of order embeddings).** With charts `ch` of `X'` carrying the
chart facts, every `X'`-piece map is `F(h_e)` for an order embedding `h_e : H'_k ↪o H'_l`
(chart-`X` points and the chart-`X` order are preserved by the `Y`-piece maps,
`Hull83.subLangPieces_rel`; label functions are preserved as `Y`-language functions). -/
theorem infra_83_XH_chart_natural (FX : EM83.FinPieces K)
    (η : EM83.PiecesHom FX (yPieces83 P Pr hc hcoh hY))
    (hη : ∀ k y, y ∈ Set.range (η.app k) ↔ y ∈ xSortSet83 P Pr hc hcoh hY k)
    (ch : ∀ k, PieceChart P.E (FX.obj k) k) (hbij : ∀ k, Function.Bijective (ch k).ε)
    (hf : XChartFacts83 P Pr hc hcoh hY FX η ch) {k l : ℕ}
    (e : Fin (k + 1) ↪o Fin (l + 1)) :
    ∃ h : (ch k).H ↪o (ch l).H, ∀ x, (ch l).ε (FX.map e x) = P.E.map h ((ch k).ε x) := by
  have hnat : ∀ x, η.app l (FX.map e x) = (yPieces83 P Pr hc hcoh hY).map e (η.app k x) :=
    fun x => congrFun (congrArg (⇑) (η.natural e)) x
  have hx : ∀ p : (ch k).H, ∃ x, (ch k).ε x = P.E.skeleton p := fun p => (hbij k).2 _
  choose xp hxp using hx
  have hq : ∀ p : (ch k).H, ∃ q : (ch l).H, (ch l).ε (FX.map e (xp p)) = P.E.skeleton q :=
    fun p => ((hf l).2.1 _).2 (by
      rw [hnat]
      exact yPieces83_map_chartX P Pr hc hcoh hY e (((hf k).2.1 _).1 ⟨p, hxp p⟩))
  choose q hq using hq
  have hmono : StrictMono q := fun p p' hpp =>
    ((hf l).2.2.1 _ _ _ _ (hq p) (hq p')).2 (by
      rw [hnat, hnat]
      exact yPieces83_map_chartLt P Pr hc hcoh hY e
        (((hf k).2.2.1 _ _ p p' (hxp p) (hxp p')).1 hpp))
  refine ⟨OrderEmbedding.ofStrictMono q hmono, fun x => ?_⟩
  obtain ⟨m, a, p, hp, hy⟩ := Lab83.exists_label_value (E := P.E) ((ch k).ε x)
  obtain ⟨y'', hy'', hmem''⟩ := yPieces83_xFun_mem P Pr hc hcoh hY k a
    (fun i => η.app k (xp (p i))) (fun i => (hη k _).1 ⟨_, rfl⟩)
  obtain ⟨x'', rfl⟩ := (hη k y'').2 hmem''
  have hx'' : x'' = x := by
    apply (hbij k).1
    rw [(hf k).2.2.2 a (fun i => xp (p i)) x'' hy'']
    simp only [hxp]
    exact hy
  subst hx''
  have hl := (hf l).2.2.2 a (fun i => FX.map e (xp (p i))) (FX.map e x'') (by
    rw [hnat]
    simp only [hnat]
    exact yPieces83_map_xFun P Pr hc hcoh hY e a (fun i => η.app k (xp (p i))) _ hy'')
  rw [hl]
  show _ = P.E.map _ ((ch k).ε x'')
  rw [← hy, ← Lab83.labFun_map]
  congr 1
  funext i
  rw [hq, P.E.skeleton_natural]
  rfl

/-- **Stub 5 (the chart embeddings form a functor).** The chosen `h_e` satisfy `h_id = id`,
`h_(e ≫ f) = h_f ∘ h_e` and carry the coordinates `j a` to `j (e a)`. -/
theorem infra_83_XH_chart_functor
    (hθ : ∀ (m : ℕ) (hm : 0 < m) (a : Fin m) (i : Fin 3),
      (thetaM P.E Pr.n i).relabel (fun _ => (a, i)) ∈ c m hm)
    (FX : EM83.FinPieces K)
    (η : EM83.PiecesHom FX (yPieces83 P Pr hc hcoh hY))
    (hη : ∀ k y, y ∈ Set.range (η.app k) ↔ y ∈ xSortSet83 P Pr hc hcoh hY k)
    (ch : ∀ k, PieceChart P.E (FX.obj k) k) (hbij : ∀ k, Function.Bijective (ch k).ε)
    (hf : XChartFacts83 P Pr hc hcoh hY FX η ch) :
    ∃ h : ∀ {k l : ℕ}, (Fin (k + 1) ↪o Fin (l + 1)) → (ch k).H ↪o (ch l).H,
      (∀ {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) x,
        (ch l).ε (FX.map e x) = P.E.map (h e) ((ch k).ε x)) ∧
      (∀ {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (a : Fin (k + 1)),
        h e ((ch k).j a) = (ch l).j (e a)) ∧
      (∀ k (p : (ch k).H), h (idEmb (α := Fin (k + 1))) p = p) ∧
      ∀ {k l m : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (f : Fin (l + 1) ↪o Fin (m + 1))
        (p : (ch k).H), h (e.trans f) p = h f (h e p) := by
  have hn' := fun (k l : ℕ) (e : Fin (k + 1) ↪o Fin (l + 1)) =>
    infra_83_XH_chart_natural P Pr hc hcoh hY FX η hη ch hbij hf e
  choose h hh using hn'
  have hnat : ∀ {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) x,
      η.app l (FX.map e x) = (yPieces83 P Pr hc hcoh hY).map e (η.app k x) :=
    fun {k l} e x => congrFun (congrArg (⇑) (η.natural e)) x
  have key : ∀ (k l : ℕ) (e : Fin (k + 1) ↪o Fin (l + 1)) (p : (ch k).H) x,
      (ch k).ε x = P.E.skeleton p → (ch l).ε (FX.map e x) = P.E.skeleton (h k l e p) := by
    intro k l e p x hx
    rw [hh, hx, P.E.skeleton_natural]
  refine ⟨fun {k l} e => h k l e, fun {k l} e x => hh k l e x, ?_, ?_, ?_⟩
  · intro k l e a
    have hmem : (Quotient.mk _ (Term.var (a, (0 : Fin 2))) :
        ((yPieces83 P Pr hc hcoh hY).obj k).carrier) ∈ xSortSet83 P Pr hc hcoh hY k :=
      ⟨Term.var ⟨_, (thetaM_zero _ _ _).1 (Hull83.witB_realize hc hθ k a 0)⟩, rfl⟩
    obtain ⟨x, hx⟩ := (hη k _).2 hmem
    have hx' : yPieceVal83 P Pr hc hcoh hY k (η.app k x) = (Hull83.witB hc k).v (a, 0) := by
      rw [hx]; rfl
    have h1 := (hf k).1 x a hx'
    have h2 := (hf l).1 (FX.map e x) (e a) (by
      rw [hnat, hx]
      exact Hull83.subLangPieces_coord _ _ hc hcoh _ hY e _ a 0 rfl)
    exact P.E.skeleton.injective ((key k l e _ x h1).symm.trans h2)
  · intro k p
    obtain ⟨x, hx⟩ := (hbij k).2 (P.E.skeleton p)
    have h1 := key k k idEmb p x hx
    rw [EM83.FinPieces.map_refl, Language.Embedding.refl_apply] at h1
    exact (P.E.skeleton.injective (hx.symm.trans h1)).symm
  · intro k l m e f p
    obtain ⟨x, hx⟩ := (hbij k).2 (P.E.skeleton p)
    have h1 := key k m (e.trans f) p x hx
    rw [EM83.FinPieces.map_trans, Language.Embedding.comp_apply] at h1
    have h2 := key l m f (h k l e p) _ (key k l e p x hx)
    exact P.E.skeleton.injective (h1.symm.trans h2)

/-- **Stub 6 (`X' ≅ F ∘ H'` as piece functors).** The chart isomorphisms `ε'_k` form a natural
bijective strong morphism `X' → orderPieces83 E H' h`, with bijective strong limit maps. -/
theorem infra_83_XH_F_pieces (FX : EM83.FinPieces K)
    (ch : ∀ k, PieceChart P.E (FX.obj k) k)
    (h : ∀ {k l : ℕ}, (Fin (k + 1) ↪o Fin (l + 1)) → (ch k).H ↪o (ch l).H)
    (hid : ∀ k (p : (ch k).H), h (idEmb (α := Fin (k + 1))) p = p)
    (hcomp : ∀ {k l m : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (f : Fin (l + 1) ↪o Fin (m + 1))
      (p : (ch k).H), h (e.trans f) p = h f (h e p))
    (hnat : ∀ {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) x,
      (ch l).ε (FX.map e x) = P.E.map (h e) ((ch k).ε x)) :
    ∃ η' : EM83.PiecesHom FX (orderPieces83 P.E (fun k => (ch k).H) h hid hcomp),
      (∀ k x, η'.app k x = (ch k).ε x) ∧ (∀ k, Function.Bijective (η'.app k)) ∧
      ∀ (I : Type u) [LinearOrder I] [Nonempty I],
        Function.Bijective (η'.limMap I) ∧ K.Strong (η'.limMap I) := by
  refine ⟨{ app := fun k => (ch k).ε
            strong := fun k => strong_of_equiv K
              (embeddingEquivOfSurjective (ch k).ε (ch k).bij.2) (FX.mem k)
            natural := fun e => by ext x; exact hnat e x }, fun _ _ => rfl,
    fun k => (ch k).bij, fun I _ _ => ⟨EM83.PiecesHom.limMap_bijective _ I (fun k => (ch k).bij.2),
      EM83.PiecesHom.limMap_strong _ I⟩⟩

/-- **Colimit data of a piece functor** (the shape of the `X`- and `Y`-sides of
`infra_83_pairMS3_joint`): charts `ε_k : F_k ≅ F(H_k)`, a functor of chart orders `h`, and
natural strong bijective identifications `m_I : F(I) ≅ F(Col_I)` with the colimit orders `J_I`
functorial in `I`, coordinate embeddings `g_I : I ↪o J_I` natural in `I`, the canonical images
of the coordinate-charted elements being the skeleton points of `g_I`, and `#J_I` bounded. -/
structure ColimitDataT83 (F : EM83.FinPieces K) (d : ∀ k, Fin (k + 1) → (F.obj k).carrier)
    (ch : ∀ k, PieceChart P.E (F.obj k) k)
    (h : ∀ {k l : ℕ}, (Fin (k + 1) ↪o Fin (l + 1)) → (ch k).H ↪o (ch l).H)
    (hid : ∀ k (p : (ch k).H), h (idEmb (α := Fin (k + 1))) p = p)
    (hcomp : ∀ {k l m : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (f : Fin (l + 1) ↪o Fin (m + 1))
      (p : (ch k).H), h (e.trans f) p = h f (h e p)) : Type (u + 1) where
  /-- The identification `F(I) ≅ F(Col_I)`. -/
  m : ∀ (I : Type u) [LinearOrder I] [Nonempty I], (F.limit I).obj.carrier ↪[K.τ]
    (P.E.obj (OCol83.Col (OCol83.phiH h I) (OCol83.phiH_comp h hcomp I))).carrier
  hv : ∀ k (a : Fin (k + 1)), (ch k).ε (d k a) = P.E.skeleton ((ch k).j a)
  hm : ∀ (I : Type u) [LinearOrder I] [Nonempty I], K.Strong (m I) ∧ Function.Bijective (m I)
  hsq : ∀ (I I' : Type u) [LinearOrder I] [Nonempty I] [LinearOrder I'] [Nonempty I']
      (f : I ↪o I') x,
      m I' (EM83.gEmMap (F := F) f x) = P.E.map (OCol83.colMap h hid hcomp f) (m I x)
  colMap_id : ∀ (I : Type u) [LinearOrder I] [Nonempty I],
      OCol83.colMap h hid hcomp (OrderIso.refl I).toOrderEmbedding =
        (OrderIso.refl _).toOrderEmbedding
  colMap_comp : ∀ (I I' I'' : Type u) [LinearOrder I] [Nonempty I] [LinearOrder I'] [Nonempty I']
      [LinearOrder I''] [Nonempty I''] (f : I ↪o I') (g : I' ↪o I''),
      OCol83.colMap h hid hcomp (f.trans g) =
        (OCol83.colMap h hid hcomp f).trans (OCol83.colMap h hid hcomp g)
  /-- The coordinate embeddings `I ↪o Col_I`. -/
  g : ∀ (I : Type u) [LinearOrder I],
        I ↪o OCol83.Col (OCol83.phiH h I) (OCol83.phiH_comp h hcomp I)
  hg : ∀ (I : Type u) [LinearOrder I] (s : OCol83.Idx I) (i : I) (hi : i ∈ s.1),
        g I i = OCol83.iota (OCol83.phiH h I) (OCol83.phiH_comp h hcomp I)
          (OCol83.phiH_id h hid I) s ((ch s.1.card.pred).j (OCol83.pos s i hi))
  hgnat : ∀ (I I' : Type u) [LinearOrder I] [LinearOrder I'] (f : I ↪o I') (i : I),
        OCol83.colMap h hid hcomp f (g I i) = g I' (f i)
  hgsk : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (s : OCol83.Idx I) (i : I) (hi : i ∈ s.1)
        (x : (F.obj s.1.card.pred).carrier),
        (ch s.1.card.pred).ε x = P.E.skeleton ((ch s.1.card.pred).j (OCol83.pos s i hi)) →
        m I ((F.limit I).canon s x) = P.E.skeleton (g I i)
  hcard : ∀ (I : Type u) [LinearOrder I],
        #(OCol83.Col (OCol83.phiH h I) (OCol83.phiH_comp h hcomp I)) ≤ #(Finset I) * ls K
  /-- **The canonical maps are `F` of the colimit injections** (full form, not only on
  skeleton points): `m_I (canon_s x) = F(ι_s)(ε_s x)`. -/
  hcanon : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (s : OCol83.Idx I)
        (x : (F.obj s.1.card.pred).carrier),
        m I ((F.limit I).canon s x) =
          P.E.map (OCol83.iota (OCol83.phiH h I) (OCol83.phiH_comp h hcomp I)
            (OCol83.phiH_id h hid I) s) ((ch s.1.card.pred).ε x)

/-- **Colimit data (Prop)**: some charts, functor `h` and `ColimitDataT83` over them. -/
def ColimitData83 (F : EM83.FinPieces K) (d : ∀ k, Fin (k + 1) → (F.obj k).carrier) : Prop :=
  ∃ (ch : ∀ k, PieceChart P.E (F.obj k) k)
    (h : ∀ {k l : ℕ}, (Fin (k + 1) ↪o Fin (l + 1)) → (ch k).H ↪o (ch l).H)
    (hid : ∀ k (p : (ch k).H), h (idEmb (α := Fin (k + 1))) p = p)
    (hcomp : ∀ {k l m : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (f : Fin (l + 1) ↪o Fin (m + 1))
      (p : (ch k).H), h (e.trans f) p = h f (h e p)),
    Nonempty (ColimitDataT83 P F d ch h hid hcomp)

/-- **Colimit data from chart pieces.** For a piece functor `FX` with charts `ε_k : FX k ≅ F(H_k)`
forming a functor of orders `h` whose coordinates `d k a` go to the skeleton points `j a`, and
with `FX ≅ F ∘ H` as piece functors (strong bijective limit maps), the order colimits `J_I` of the
chart orders carry the colimit data (the colimit construction). -/
theorem colimitDataT83_of_pieces (FX : EM83.FinPieces K)
    (d : ∀ k, Fin (k + 1) → (FX.obj k).carrier)
    (ch : ∀ k, PieceChart P.E (FX.obj k) k)
    (h : ∀ {k l : ℕ}, (Fin (k + 1) ↪o Fin (l + 1)) → (ch k).H ↪o (ch l).H)
    (hid : ∀ k (p : (ch k).H), h (idEmb (α := Fin (k + 1))) p = p)
    (hcomp : ∀ {k l m : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (f : Fin (l + 1) ↪o Fin (m + 1))
      (p : (ch k).H), h (e.trans f) p = h f (h e p))
    (hjc : ∀ {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (a : Fin (k + 1)),
      h e ((ch k).j a) = (ch l).j (e a))
    (η : EM83.PiecesHom FX (orderPieces83 P.E (fun k => (ch k).H) h hid hcomp))
    (hv : ∀ k (a : Fin (k + 1)), (ch k).ε (d k a) = P.E.skeleton ((ch k).j a))
    (happ : ∀ k x, η.app k x = (ch k).ε x)
    (hlim : ∀ (I : Type u) [LinearOrder I] [Nonempty I],
      Function.Bijective (η.limMap I) ∧ K.Strong (η.limMap I))
    (hpc : ∀ k, #((ch k).H) ≤ ls K) :
    Nonempty (ColimitDataT83 P FX d ch h hid hcomp) := by
  have hco : ∀ (I : Type u) [LinearOrder I] [Nonempty I], ∃ m' : ((orderPieces83 P.E (fun k => (ch k).H) h hid hcomp).limit I).obj.carrier ↪[K.τ]
        (P.E.obj (OCol83.Col (OCol83.phiH h I) (OCol83.phiH_comp h hcomp I))).carrier,
      K.Strong m' ∧ Function.Bijective m' ∧ ∀ s, m'.comp
        (((orderPieces83 P.E (fun k => (ch k).H) h hid hcomp).limit I).canon s) =
        P.E.map (OCol83.iota (OCol83.phiH h I) (OCol83.phiH_comp h hcomp I) (OCol83.phiH_id h hid I) s) :=
    fun I _ _ => infra_83_orderPieces_cocone_bij P.E I _ _
      (fun {s t} hst => OCol83.iota_compat _ _ _ hst) (fun y => OCol83.cover _ _ _ P.E y)
  have hsq : ∀ (I I' : Type u) [LinearOrder I] [Nonempty I] [LinearOrder I'] [Nonempty I'] (f : I ↪o I') x,
      (Classical.choose (hco I')).comp (η.limMap I') (EM83.gEmMap (F := FX) f x) =
        P.E.map (OCol83.colMap h hid hcomp f) ((Classical.choose (hco I)).comp (η.limMap I) x) := by
    intro I I' _ _ _ _ f x
    obtain ⟨s, y, rfl⟩ := (FX.limit I).joint x
    have e1 := congrFun (congrArg (⇑) (EM83.gEmMap_canon (F := FX) f s)) y
    have e2 : ∀ (J : Type u) [LinearOrder J] [Nonempty J] t z,
        η.limMap J ((FX.limit J).canon t z) =
          ((orderPieces83 P.E (fun k => (ch k).H) h hid hcomp).limit J).canon t (η.app _ z) :=
      fun J _ _ t z => congrFun (congrArg (⇑) (η.limMap_canon J t)) z
    have e3 : ∀ (J : Type u) [LinearOrder J] [Nonempty J] t w,
        Classical.choose (hco J) (((orderPieces83 P.E (fun k => (ch k).H) h hid hcomp).limit J).canon t w) =
          P.E.map (OCol83.iota (OCol83.phiH h J) (OCol83.phiH_comp h hcomp J) (OCol83.phiH_id h hid J) t) w :=
      fun J _ _ t w => congrFun (congrArg (⇑) ((Classical.choose_spec (hco J)).2.2 t)) w
    have e4 := congrFun (congrArg (⇑) (η.natural (indexCast f s))) y
    simp only [Language.Embedding.comp_apply] at e1 e4 ⊢
    rw [e1]
    show Classical.choose (hco I') (η.limMap I' ((FX.limit I').canon _
        (FX.map (indexCast f s) y))) = _
    have L1 := e2 I' (EM83.gSystemImage (F := FX) f s)
      (FX.map (indexCast f s) y)
    have L2 := e3 I' (EM83.gSystemImage (F := FX) f s)
      (η.app _ (FX.map (indexCast f s) y))
    refine (congrArg (fun z => Classical.choose (hco I') z) L1).trans (L2.trans ?_)
    rw [e2]
    refine Eq.trans ?_ (congrArg (fun z => P.E.map (OCol83.colMap h hid hcomp f) z)
      (e3 I s (η.app _ y))).symm
    refine (congrArg (fun z => P.E.map (OCol83.iota (OCol83.phiH h I') (OCol83.phiH_comp h hcomp I')
      (OCol83.phiH_id h hid I') (imageIndex f s)) z) e4).trans ?_
    show P.E.map _ (P.E.map (h (indexCast f s)) _) = P.E.map _ (P.E.map _ _)
    have key : (h (indexCast f s)).trans (OCol83.iota (OCol83.phiH h I') (OCol83.phiH_comp h hcomp I')
        (OCol83.phiH_id h hid I') (imageIndex f s)) =
        (OCol83.iota (OCol83.phiH h I) (OCol83.phiH_comp h hcomp I) (OCol83.phiH_id h hid I) s).trans
          (OCol83.colMap h hid hcomp f) := RelEmbedding.ext fun z => rfl
    exact (congrFun (congrArg (⇑) (P.E.map_comp _ _)) _).symm.trans
      ((congrArg (fun g => P.E.map g (η.app _ y)) key).trans
        (congrFun (congrArg (⇑) (P.E.map_comp _ _)) _))
  have hsurj : ∀ (I : Type u) [LinearOrder I] [Nonempty I],
      Function.Surjective ((Classical.choose (hco I)).comp (η.limMap I)) :=
    fun I _ _ => ((Classical.choose_spec (hco I)).2.1.comp (hlim I).1).2
  have hg : ∀ (I : Type u) [LinearOrder I], ∃ g : I ↪o OCol83.Col (OCol83.phiH h I) (OCol83.phiH_comp h hcomp I),
      ∀ (s : OCol83.Idx I) (i : I) (hi : i ∈ s.1),
        g i = OCol83.iota (OCol83.phiH h I) (OCol83.phiH_comp h hcomp I) (OCol83.phiH_id h hid I) s
          ((ch s.1.card.pred).j (OCol83.pos s i hi)) := fun I _ =>
    OCol83.exists_coord_embedding (OCol83.phiH h I) (OCol83.phiH_comp h hcomp I) (OCol83.phiH_id h hid I)
      (fun s i hi => (ch s.1.card.pred).j (OCol83.pos s i hi))
      (fun {s t} hst i hi => by
        show h (placeSucc hst s.2 t.2) _ = _
        rw [hjc, OCol83.pos_place])
      (fun s i i' hi hi' hii' => (ch s.1.card.pred).mono (OCol83.pos_strictMono s i i' hi hi' hii'))
  refine ⟨⟨fun I _ _ => (Classical.choose (hco I)).comp (η.limMap I),
    hv,
    fun I _ _ => ⟨K.strong_trans _ _ (hlim I).2 (Classical.choose_spec (hco I)).1,
      (Classical.choose_spec (hco I)).2.1.comp (hlim I).1⟩,
    hsq, fun I _ _ => ?_, fun I I' I'' _ _ _ _ _ _ f g => ?_,
    fun I _ => Classical.choose (hg I), fun I _ => Classical.choose_spec (hg I), ?_, ?_, fun I _ =>
    (OCol83.card_col_le (OCol83.phiH h I) (OCol83.phiH_comp h hcomp I) (ls K) (fun s => hpc s.1.card.pred)).trans
      (mul_le_mul_left (Cardinal.mk_subtype_le _) _), ?_⟩⟩
  rotate_left 2
  · intro I I' _ _ f i
    let s : OCol83.Idx I := ⟨{i}, Finset.singleton_nonempty i⟩
    have hi : i ∈ s.1 := Finset.mem_singleton_self i
    rw [Classical.choose_spec (hg I) s i hi, OCol83.colMap_iota, hjc, OCol83.pos_indexCast,
      ← Classical.choose_spec (hg I') (imageIndex f s) (f i) (Finset.mem_map_of_mem f.toEmbedding hi)]
  · intro I _ _ s i hi x hx
    have e2 := congrFun (congrArg (⇑) (η.limMap_canon I s)) x
    have e3 := congrFun (congrArg (⇑) ((Classical.choose_spec (hco I)).2.2 s)) (η.app _ x)
    refine (congrArg (fun z => Classical.choose (hco I) z) e2).trans (e3.trans ?_)
    rw [happ, hx]
    exact (P.E.skeleton_natural _ _).trans (congrArg (fun z => P.E.skeleton z) (Classical.choose_spec (hg I) s i hi).symm)
  · intro I _ _ s x
    have e2 := congrFun (congrArg (⇑) (η.limMap_canon I s)) x
    have e3 := congrFun (congrArg (⇑) ((Classical.choose_spec (hco I)).2.2 s)) (η.app _ x)
    refine (congrArg (fun z => Classical.choose (hco I) z) e2).trans (e3.trans ?_)
    rw [happ]
    rfl
  · apply infra_83_map_faithful P.E
    intro y
    obtain ⟨x, rfl⟩ := hsurj I y
    rw [← hsq, EM83.gEmMap_id, P.E.map_id]
    rfl
  · apply infra_83_map_faithful P.E
    intro y
    obtain ⟨x, rfl⟩ := hsurj I y
    refine (hsq I I'' (f.trans g) x).symm.trans ?_
    rw [EM83.gEmMap_comp]
    refine (hsq I' I'' g _).trans ?_
    rw [hsq I I' f x]
    exact (congrFun (congrArg (⇑) (P.E.map_comp (OCol83.colMap h hid hcomp f)
      (OCol83.colMap h hid hcomp g))) _).symm

/-- **Colimit data from chart pieces (Prop form).** -/
theorem colimitData83_of_pieces (FX : EM83.FinPieces K)
    (d : ∀ k, Fin (k + 1) → (FX.obj k).carrier)
    (ch : ∀ k, PieceChart P.E (FX.obj k) k)
    (h : ∀ {k l : ℕ}, (Fin (k + 1) ↪o Fin (l + 1)) → (ch k).H ↪o (ch l).H)
    (hid : ∀ k (p : (ch k).H), h (idEmb (α := Fin (k + 1))) p = p)
    (hcomp : ∀ {k l m : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (f : Fin (l + 1) ↪o Fin (m + 1))
      (p : (ch k).H), h (e.trans f) p = h f (h e p))
    (hjc : ∀ {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (a : Fin (k + 1)),
      h e ((ch k).j a) = (ch l).j (e a))
    (η : EM83.PiecesHom FX (orderPieces83 P.E (fun k => (ch k).H) h hid hcomp))
    (hv : ∀ k (a : Fin (k + 1)), (ch k).ε (d k a) = P.E.skeleton ((ch k).j a))
    (happ : ∀ k x, η.app k x = (ch k).ε x)
    (hlim : ∀ (I : Type u) [LinearOrder I] [Nonempty I],
      Function.Bijective (η.limMap I) ∧ K.Strong (η.limMap I))
    (hpc : ∀ k, #((ch k).H) ≤ ls K) :
    ColimitData83 P FX d :=
  ⟨ch, h, hid, hcomp, colimitDataT83_of_pieces P FX d ch h hid hcomp hjc η hv happ hlim hpc⟩

/-- **Type-level colimit data of the `X`-pieces** (sub-plan 3a): the charts `ε_k : X'_k ≅ F(H_k)`
with their chart facts (`XChartFacts83`: skeleton points are the chart-`X` points, the skeleton order
is the chart-`X` order, the label functions of `X` are `F`'s), the functor `h` of chart orders,
naturality of the charts and the colimit data over them. -/
structure XColimit83 (FX : EM83.FinPieces K) (η : EM83.PiecesHom FX (yPieces83 P Pr hc hcoh hY))
    (d : ∀ k, Fin (k + 1) → (FX.obj k).carrier) : Type (u + 1) where
  ch : ∀ k, PieceChart P.E (FX.obj k) k
  h : ∀ {k l : ℕ}, (Fin (k + 1) ↪o Fin (l + 1)) → (ch k).H ↪o (ch l).H
  hid : ∀ k (p : (ch k).H), h (idEmb (α := Fin (k + 1))) p = p
  hcomp : ∀ {k l m : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (f : Fin (l + 1) ↪o Fin (m + 1))
    (p : (ch k).H), h (e.trans f) p = h f (h e p)
  facts : XChartFacts83 P Pr hc hcoh hY FX η ch
  hnat : ∀ {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) x,
    (ch l).ε (FX.map e x) = P.E.map (h e) ((ch k).ε x)
  hjc : ∀ {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (a : Fin (k + 1)),
    h e ((ch k).j a) = (ch l).j (e a)
  cd : ColimitDataT83 P FX d ch h hid hcomp

/-- **Stub 7 (type-level form).** The colimit data of the `X`-pieces, with the chart facts. -/
theorem infra_83_XH_colimit_dataT (hθ : ∀ (m : ℕ) (hm : 0 < m) (a : Fin m) (i : Fin 3),
      (thetaM P.E Pr.n i).relabel (fun _ => (a, i)) ∈ c m hm)
    (hρ : ∀ (m : ℕ) (hm : 0 < m) (a b : Fin m), a < b → ∀ i : Fin 3,
      (rhoM P.E Pr.n i).relabel ![(a, i), (b, i)] ∈ c m hm)
    (FX : EM83.FinPieces K) (η : EM83.PiecesHom FX (yPieces83 P Pr hc hcoh hY))
    (hη : ∀ k y, y ∈ Set.range (η.app k) ↔ y ∈ xSortSet83 P Pr hc hcoh hY k)
    (d : ∀ k, Fin (k + 1) → (FX.obj k).carrier)
    (hd : ∀ k a, yPieceVal83 P Pr hc hcoh hY k (η.app k (d k a)) = (Hull83.witB hc k).v (a, 0)) :
    Nonempty (XColimit83 P Pr hc hcoh hY FX η d) := by
  obtain ⟨ch, hbij, hf⟩ := infra_83_XH_coord P Pr hc hcoh hY hθ hρ FX η hη
  obtain ⟨h, hnat, hjc, hid, hcomp⟩ :=
    infra_83_XH_chart_functor P Pr hc hcoh hY hθ FX η hη ch hbij hf
  obtain ⟨η', happ, -, hlim⟩ := infra_83_XH_F_pieces P FX ch h hid hcomp hnat
  refine ⟨⟨ch, h, hid, hcomp, hf, hnat, hjc, ?_⟩⟩
  refine (colimitDataT83_of_pieces P FX d ch h hid hcomp hjc η' (fun k a => (hf k).1 _ a (hd k a))
    happ hlim ?_).some
  intro k
  have hsurj : Function.Surjective
      (fun t : (LS83.pairLangM2 P.E Pr.n).Term (Fin (k + 1) × Fin 2) =>
        (Quotient.mk _ t : ((yPieces83 P Pr hc hcoh hY).obj k).carrier)) :=
    fun x => Quotient.exists_rep x
  refine P.E.card_lower.trans ?_
  refine (Cardinal.mk_congr (Equiv.ofBijective _ (hbij k))).symm.le.trans ?_
  refine (Cardinal.mk_le_of_injective (η.app k).injective).trans ?_
  exact (Cardinal.mk_le_of_surjective hsurj).trans
    ((Cardinal.mk_le_of_injective (sigma_mk_injective
      (β := fun n => (LS83.pairLangM2 P.E Pr.n).Term (Fin n × Fin 2)) (i := k + 1))).trans
      (Hull83.card_bundle_terms_le 2 (LS83.pairLangM2_functions_le P.E Pr.n)))

/-- **Stub 7 (colimit data for `X'`).** From the charts, the functor `h` and the limit
bijections of `infra_83_XH_F_pieces` (with `orderPieces_cocone_bij`) the `X'`-side colimit data,
for coordinates `d k a` the preimages in `X'_k` of the `Y`-coordinates `(a, 0)`. -/
theorem infra_83_XH_colimit_data (hθ : ∀ (m : ℕ) (hm : 0 < m) (a : Fin m) (i : Fin 3),
      (thetaM P.E Pr.n i).relabel (fun _ => (a, i)) ∈ c m hm)
    (hρ : ∀ (m : ℕ) (hm : 0 < m) (a b : Fin m), a < b → ∀ i : Fin 3,
      (rhoM P.E Pr.n i).relabel ![(a, i), (b, i)] ∈ c m hm)
    (FX : EM83.FinPieces K) (η : EM83.PiecesHom FX (yPieces83 P Pr hc hcoh hY))
    (hη : ∀ k y, y ∈ Set.range (η.app k) ↔ y ∈ xSortSet83 P Pr hc hcoh hY k)
    (d : ∀ k, Fin (k + 1) → (FX.obj k).carrier)
    (hd : ∀ k a, yPieceVal83 P Pr hc hcoh hY k (η.app k (d k a)) = (Hull83.witB hc k).v (a, 0)) :
    ColimitData83 P FX d := by
  obtain ⟨X⟩ := infra_83_XH_colimit_dataT P Pr hc hcoh hY hθ hρ FX η hη d hd
  exact ⟨X.ch, X.h, X.hid, X.hcomp, ⟨X.cd⟩⟩

/-- **Colimit data for the `Y`-pieces** (from `infra_83_pairMS2_Y_hull_natural_c`). -/
theorem infra_83_Y_colimit_data
    (hθ : ∀ (m : ℕ) (hm : 0 < m) (a : Fin m) (i : Fin 3),
      (thetaM P.E Pr.n i).relabel (fun _ => (a, i)) ∈ c m hm)
    (hρ : ∀ (m : ℕ) (hm : 0 < m) (a b : Fin m), a < b → ∀ i : Fin 3,
      (rhoM P.E Pr.n i).relabel ![(a, i), (b, i)] ∈ c m hm) :
    ColimitData83 P (yPieces83 P Pr hc hcoh hY)
      (fun _ a => Quotient.mk _ (Term.var (a, (1 : Fin 2)))) := by
  obtain ⟨ch, h, hid, hcomp, m, h1, h2, h3, h4, h5, g, hg1, hg2, hg3, hg4, hcan⟩ :=
    infra_83_pairMS2_Y_hull_natural_c P Pr c hc hcoh hθ hρ hY
  exact ⟨ch, h, hid, hcomp, ⟨⟨m, h1, h2, h3, h4, h5, g, hg1, hg2, hg3, hg4, hcan⟩⟩⟩

/-- **Stub 8 (the pair template with `X_H` the `X`-sort of `Y_H`: joint theorem).** One coherent
choice of colors gives the `Y`-pieces, the `X`-sort pieces `X'` with the strong natural inclusion
`η : X' → Y`, the `L`-pieces with `Y → L`, and colimit data (`ColimitData83`) for both `X'` and
`Y`, with naturality and strength facts for the maps `X' → Y → L`. -/
theorem infra_83_pairMS3_joint :
    ∃ (c : (m : ℕ) → 0 < m → Hull83.TpColorB (LS83.pairLangM3 P.E Pr.n) 3 m)
      (hc : ∀ (n : ℕ) (κ : Cardinal.{u}),
        Hull83.Joint (Hull83.TpSampleB (fun N _ => pairMAdmittedS2 P.E Pr.n N) 3) n c κ)
      (hcoh : ∀ {m m' : ℕ} (hm' : 0 < m') (hm : 0 < m) (f : Fin m' ↪o Fin m),
        c m' hm' = Hull83.tpResB 3 f (c m hm))
      (hY : Hull83.SubHullStrong (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K)))
        (fun N _ => pairMAdmittedS2 P.E Pr.n N))
      (FX : EM83.FinPieces K) (η : EM83.PiecesHom FX (yPieces83 P Pr hc hcoh hY))
      (FL : EM83.FinPieces K) (ηYL : EM83.PiecesHom (yPieces83 P Pr hc hcoh hY) FL)
      (E : OrderPresentation K) (dX : ∀ k, Fin (k + 1) → (FX.obj k).carrier),
      (∀ (m : ℕ) (hm : 0 < m) (a : Fin m) (i : Fin 3),
        (thetaM P.E Pr.n i).relabel (fun _ => (a, i)) ∈ c m hm) ∧
      (∀ (m : ℕ) (hm : 0 < m) (a b : Fin m), a < b → ∀ i : Fin 3,
        (rhoM P.E Pr.n i).relabel ![(a, i), (b, i)] ∈ c m hm) ∧
      (∀ k y, y ∈ Set.range (η.app k) ↔ y ∈ xSortSet83 P Pr hc hcoh hY k) ∧
      (∀ (I : Type u) [LinearOrder I] [Nonempty I], E.obj I = (FL.limit I).obj) ∧
      (∀ (I : Type u) [LinearOrder I] [Nonempty I],
        K.Strong (η.limMap I) ∧ K.Strong (ηYL.limMap I)) ∧
      (∀ {I J : Type u} [LinearOrder I] [LinearOrder J] [Nonempty I] [Nonempty J] (f : I ↪o J),
        (η.limMap J).comp (EM83.gEmMap (F := FX) f) =
            (EM83.gEmMap (F := yPieces83 P Pr hc hcoh hY) f).comp (η.limMap I) ∧
          (ηYL.limMap J).comp (EM83.gEmMap (F := yPieces83 P Pr hc hcoh hY) f) =
            (EM83.gEmMap (F := FL) f).comp (ηYL.limMap I)) ∧
      (∀ k a, yPieceVal83 P Pr hc hcoh hY k (η.app k (dX k a)) = (Hull83.witB hc k).v (a, 0)) ∧
      ColimitData83 P FX dX ∧
      ColimitData83 P (yPieces83 P Pr hc hcoh hY) (fun _ a => Quotient.mk _ (Term.var (a, (1 : Fin 2)))) ∧
      (∀ (n : ℕ) (κ : Cardinal.{u}),
        Hull83.Joint (Hull83.TpSampleB (fun N _ => pairMAdmittedS3 P Pr N) 3) n c κ) ∧
      S3JointDemand P Pr c := by
  obtain ⟨c, hc, hcoh, hθ, hρ, hc3⟩ := infra_83_pairMS2_coherent_colors P Pr
  have hY : Hull83.SubHullStrong (psiM P.E Pr.n)
      ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K)))
      (fun N _ => pairMAdmittedS2 P.E Pr.n N) :=
    fun M _ hM => pairM_subHullStrongY P.E Pr.n M hM.1.1
  have hL : Hull83.HullStrong ((psiM P.E Pr.n).comp ((chiM P.E Pr.n).comp
      ((LS83.pairInlR P.E).comp (LS83.lsInl K)))) (fun N _ => pairMAdmittedS2 P.E Pr.n N) :=
    fun M _ hM => pairM_hullStrong P.E Pr.n M hM.1.1
  obtain ⟨FX, η, hη⟩ := infra_83_XH_pieces P Pr hc hcoh hY hθ
  have hex : ∀ k (a : Fin (k + 1)), ∃ x, yPieceVal83 P Pr hc hcoh hY k (η.app k x) =
      (Hull83.witB hc k).v (a, 0) := by
    intro k a
    have hmem : (Quotient.mk _ (Term.var (a, (0 : Fin 2))) :
        ((yPieces83 P Pr hc hcoh hY).obj k).carrier) ∈ xSortSet83 P Pr hc hcoh hY k :=
      ⟨Term.var ⟨_, (thetaM_zero _ _ _).1 (Hull83.witB_realize hc hθ k a 0)⟩, rfl⟩
    obtain ⟨x, hx⟩ := (hη k _).2 hmem
    exact ⟨x, by rw [hx]; rfl⟩
  choose dX hdX using hex
  let ηYL := Hull83.subLangChain (psiM P.E Pr.n)
    ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K)))
    hc hcoh (fun i : Fin 2 => i.castSucc) hY hL
  exact ⟨c, hc, hcoh, hY, FX, η, _, ηYL,
    Hull83.tpPresentationB hc hcoh (by norm_num)
      ((psiM P.E Pr.n).comp ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))))
      hL (LS83.pairLangM3_functions_le P.E Pr.n), dX, hθ, hρ, hη, fun I _ _ => rfl,
    fun I _ _ => ⟨η.limMap_strong I, ηYL.limMap_strong I⟩,
    fun f => ⟨η.limMap_natural f, ηYL.limMap_natural f⟩, hdX,
    infra_83_XH_colimit_data P Pr hc hcoh hY hθ hρ FX η hη dX hdX,
    infra_83_Y_colimit_data P Pr hc hcoh hY hθ hρ, hc3⟩

/-- **Lemma 8.3: `X_H` as the `X`-sort part of the `Y_H` term hull (template level).** English
(Lemma 8.3 proof): "write the resulting chart orders as `J_H` … `X_H = F(J_H)`", both directions of
generation. For one coherent choice of colors, the `X`-sort parts `X'_k` of the `Y`-pieces form a
piece functor with a strong natural inclusion `η : X' → Y`, whose image in each `Y_k` is exactly
the `X`-sort set (the `X`-language closure of its chart-`X` points); and `X'` carries the colimit
data `X'(I) ≅ F(J'_I)` (charts `X'_k ≅ F(H'_k)`, functorial orders `H'`, natural in `I`), with
coordinates the preimages of the `Y`-coordinates `(a, 0)`. -/
theorem infra_83_XH_sort :
    ∃ (c : (m : ℕ) → 0 < m → Hull83.TpColorB (LS83.pairLangM3 P.E Pr.n) 3 m)
      (hc : ∀ (n : ℕ) (κ : Cardinal.{u}),
        Hull83.Joint (Hull83.TpSampleB (fun N _ => pairMAdmittedS2 P.E Pr.n N) 3) n c κ)
      (hcoh : ∀ {m m' : ℕ} (hm' : 0 < m') (hm : 0 < m) (f : Fin m' ↪o Fin m),
        c m' hm' = Hull83.tpResB 3 f (c m hm))
      (hY : Hull83.SubHullStrong (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K)))
        (fun N _ => pairMAdmittedS2 P.E Pr.n N))
      (FX : EM83.FinPieces K) (η : EM83.PiecesHom FX (yPieces83 P Pr hc hcoh hY))
      (dX : ∀ k, Fin (k + 1) → (FX.obj k).carrier),
      (∀ k y, y ∈ Set.range (η.app k) ↔ y ∈ xSortSet83 P Pr hc hcoh hY k) ∧
      (∀ (I : Type u) [LinearOrder I] [Nonempty I], K.Strong (η.limMap I)) ∧
      (∀ k a, yPieceVal83 P Pr hc hcoh hY k (η.app k (dX k a)) = (Hull83.witB hc k).v (a, 0)) ∧
      ColimitData83 P FX dX := by
  obtain ⟨c, hc, hcoh, hY, FX, η, FL, ηYL, E, dX, -, -, hη, -, hstr, -, hd, hXc, -, -⟩ :=
    infra_83_pairMS3_joint P Pr
  exact ⟨c, hc, hcoh, hY, FX, η, dX, hη, fun I _ _ => (hstr I).1, hd, hXc⟩

end XSort

section PairValues

variable {K : AbstractElementaryClass.{u}}

/-- **Lemma 8.3, clauses (1)–(2) without the mark**: from one coherent color family, the pair
template `F_X → F_Y` (strong inclusion `η`) has, at every `I` of eligible size, values that are
scheme objects `X_I ⊆ Y_I` at level `|I|` (`τ`-isomorphisms `e_X`, `e_Y` carrying `η_I` to the
inclusion), and every order embedding `f : I ↪o J` gives strong arrows `X_I → X_J`, `Y_I → Y_J`
equal to `F_X(f)`, `F_Y(f)` under the isomorphisms and commuting with the inclusions. The mark
constants give mark tuples `b_I` in `F_Y(I)` fixed by `F_Y(f)`, so the `Y`-arrows carry the
transported marks to the marks. (The realized type of the mark and domination remain.) -/
theorem infra_83_pair_values (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) :
    ∃ (FX FY : EM83.FinPieces K) (η : EM83.PiecesHom FX FY)
      (b : ∀ (I : Type u) [LinearOrder I] [Nonempty I], Fin Pr.n → (FY.limit I).obj.carrier),
      (∀ (I J : Type u) [LinearOrder I] [Nonempty I] [LinearOrder J] [Nonempty J] (f : I ↪o J)
        (i : Fin Pr.n), EM83.gEmMap (F := FY) f (b I i) = b J i) ∧
      (∀ (I : Type u) [LinearOrder I] [Nonempty I], K.Strong (η.limMap I)) ∧
      ∃ (X Y : ∀ (I : Type u) [LinearOrder I] [Nonempty I], #I ∈ P.eligible → SMObject K #I)
        (eX : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
          (FX.limit I).obj.carrier ≃[K.τ] (X I hI).model.carrier)
        (eY : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
          (FY.limit I).obj.carrier ≃[K.τ] (Y I hI).model.carrier)
        (incl : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
          (X I hI).model.carrier ↪[K.τ] (Y I hI).model.carrier),
        (∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
          K.Strong (incl I hI) ∧ ∀ a, incl I hI (eX I hI a) = eY I hI (η.limMap I a)) ∧
        ∀ (I J : Type u) [LinearOrder I] [Nonempty I] [LinearOrder J] [Nonempty J] (f : I ↪o J)
          (hI : #I ∈ P.eligible) (hJ : #J ∈ P.eligible),
          ∃ (onX : (X I hI).model.carrier ↪[K.τ] (X J hJ).model.carrier)
            (onY : (Y I hI).model.carrier ↪[K.τ] (Y J hJ).model.carrier),
            K.Strong onX ∧ K.Strong onY ∧
            (∀ a, onX (eX I hI a) = eX J hJ (EM83.gEmMap (F := FX) f a)) ∧
            (∀ b, onY (eY I hI b) = eY J hJ (EM83.gEmMap (F := FY) f b)) ∧
            (∀ x, onY (incl I hI x) = incl J hJ (onX x)) ∧
            ∀ i, onY (eY I hI (b I i)) = eY J hJ (b J i) := by
  obtain ⟨c, hc, hcoh, hYs, FX, ηXY, FL, ηYL, E, dX, -, -, -, hE, hstr, hnat, -, hXb, hYb, -⟩ :=
    infra_83_pairMS3_joint P Pr
  unfold ColimitData83 at hXb hYb
  obtain ⟨chX, hX', hidX, hcompX, mX, hvX, hmX, -, -, -, gX, -, -, -, hcX⟩ := hXb
  obtain ⟨chY, hY', hidY, hcompY, mY, hvY, hmY, -, -, -, gY, -, -, -, hcY⟩ := hYb
  have key : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible), _ :=
    fun I _ _ hI => infra_83_value_pair (J := OCol83.Col (OCol83.phiH hX' I) (OCol83.phiH_comp hX' hcompX I))
      (Z := OCol83.Col (OCol83.phiH hY' I) (OCol83.phiH_comp hY' hcompY I)) P hI rfl (gX I) (hcX I) (gY I) (hcY I) _ _
      (EM83.FinPieces.limit_spec _ I).1 (ηXY.limMap I) (hstr I).1 (mX I) (hmX I).2 (mY I) (hmY I).2
  choose X Y eX eY incl hincl using key
  obtain ⟨b, -, hb, -⟩ := infra_83_pairMS2_Y_marks_c P Pr c hc hcoh hYs
  refine ⟨_, _, ηXY, b, fun I J _ _ _ _ f i => hb I J f i, fun I _ _ => (hstr I).1, X, Y, eX, eY,
    incl, hincl, ?_⟩
  intro I J _ _ _ _ f hI hJ
  obtain ⟨onX, onY, h1, h2, h3, h4, h5⟩ := infra_83_value_arrow (X I hI).mem (Y I hI).mem (EM83.FinPieces.limit_spec _ J).1
    (EM83.FinPieces.limit_spec _ J).1 (ηXY.limMap I) (ηXY.limMap J) (eX I hI) (eY I hI)
    (eX J hJ) (eY J hJ) (incl I hI) (incl J hJ) (hincl I hI).2 (hincl J hJ).2
    (EM83.gEmMap f) (EM83.gEmMap f) (EM83.gEmMap_strong f) (EM83.gEmMap_strong f)
    (fun a => congrFun (congrArg (⇑) ((hnat f).1)) a)
  exact ⟨onX, onY, h1, h2, h3, h4, h5, fun i => (h4 _).trans (congrArg _ (hb I J f i))⟩

/-- **Lemma 8.3 clauses (1)–(2), unmarked, in the format of `Lemma83Conclusion`**: the pair
template `F^b` is a `TermTemplate` on the doubled shape; at every `I` of eligible size its base and
extension copies are `τ`-isomorphic to scheme objects `X_I`, `Y_I`, with a system arrow
`X_I → Y_I` carrying the template edge; and every order embedding gives commuting system arrows
`X_I → X_J`, `Y_I → Y_J` equal to `F^b(f)` under the isomorphisms, the `Y`-arrows carrying the mark
occurrences (mark constants) of `Y_I` to those of `Y_J`. -/
theorem infra_83_pair_template_clauses (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) :
    ∃ (F : TermTemplate K oneVertexShape.{u}.doubled)
      (X Y : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible), P.scheme.Object #I hI)
      (eX : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible) v,
        ((F.present I).obj (Sum.inl v)).carrier ≃[K.τ] ((P.scheme.asSystem hI (X I hI)).obj v).carrier)
      (eY : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible) v,
        ((F.present I).obj (Sum.inr v)).carrier ≃[K.τ] ((P.scheme.asSystem hI (Y I hI)).obj v).carrier)
      (incl : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        SystemArrow K oneVertexShape (P.scheme.asSystem hI (X I hI)) (P.scheme.asSystem hI (Y I hI)))
      (mk : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        Fin Pr.n → Occurrence K oneVertexShape (P.scheme.asSystem hI (Y I hI))),
      (∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible) v x,
        (incl I hI).onVertex v (eX I hI v x) =
          eY I hI v ((F.present I).edge
            (show (oneVertexShape.{u}).doubled.specified (Sum.inl v) (Sum.inr v) from rfl) x)) ∧
      ∀ (I J : Type u) [LinearOrder I] [Nonempty I] [LinearOrder J] [Nonempty J] (f : I ↪o J)
        (hI : #I ∈ P.eligible) (hJ : #J ∈ P.eligible),
        ∃ (onX : SystemArrow K oneVertexShape (P.scheme.asSystem hI (X I hI)) (P.scheme.asSystem hJ (X J hJ)))
          (onY : SystemArrow K oneVertexShape (P.scheme.asSystem hI (Y I hI)) (P.scheme.asSystem hJ (Y J hJ))),
          SystemArrow.comp (incl I hI) onY = SystemArrow.comp onX (incl J hJ) ∧
          (∀ v x, onX.onVertex v (eX I hI v x) = eX J hJ v ((F.onOrder f).onVertex (Sum.inl v) x)) ∧
          (∀ v x, onY.onVertex v (eY I hI v x) = eY J hJ v ((F.onOrder f).onVertex (Sum.inr v) x)) ∧
          ∀ i, (⟨(mk I hI i).1, onY.onVertex (mk I hI i).1 (mk I hI i).2⟩ :
            Occurrence K oneVertexShape (P.scheme.asSystem hJ (Y J hJ))) = mk J hJ i := by
  obtain ⟨FX, FY, η, b, -, hη, X, Y, eX, eY, incl, hincl, harr⟩ := infra_83_pair_values P Pr
  refine ⟨pairTemplate83 FX FY η, X, Y, fun I _ _ hI _ => eX I hI, fun I _ _ hI _ => eY I hI,
    fun I _ _ hI => oneVertexArrow (incl I hI) (hincl I hI).1,
    fun I _ _ hI i => ⟨PUnit.unit, eY I hI (b I i)⟩, fun I _ _ hI v x => (hincl I hI).2 x,
    fun I J _ _ _ _ f hI hJ => ?_⟩
  obtain ⟨onX, onY, h1, h2, h3, h4, h5, h6⟩ := harr I J f hI hJ
  refine ⟨oneVertexArrow onX h1, oneVertexArrow onY h2, ?_, fun v x => h3 x, fun v x => h4 x,
    fun i => Sigma.ext rfl (heq_of_eq (h6 i))⟩
  show SystemArrow.mk _ _ _ = SystemArrow.mk _ _ _
  congr 1
  funext v
  ext x
  exact h5 x

end PairValues

end AEC
