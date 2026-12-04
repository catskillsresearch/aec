module

public import AEC.Section8.XSortPieces83

@[expose] public section

/-!
# Lemma 8.3, stage 3, sub-stage (3d): chart and colimit data for the `L`-pieces

Paper (proof of Lemma 8.3, "Homogeneous finite hulls"): "Write the resulting chart orders as
`J_H, W_H, Z_H`, and the underlying objects as `X_H, Y_H, L_H`. The evaluation and representation
functions give both directions of generation: `X_H = F(J_H)`, `Y_H ≃ F(Z_H)`,
`L_H = F(J_H + W_H)`." The `X`- and `Y`-pieces carry this data (`ColimitData83`); the `L`-pieces
(`tpFinPiecesB` for the full language, the template's `FL`) did not, because the colored language
had no `L`-chart sort. Since sub-plan (3c) the third sort of `chartLang` is the full `J⁺`-chart,
and `thetaM 2`, `rhoM 2` are its (unary, binary) chart relations.
-/

universe u

open Cardinal FirstOrder FirstOrder.Language

namespace AEC

variable {K : AbstractElementaryClass.{u}}

/-- **(3d.2) The full-language hull is an `L`-chart image (set level; open).** Paper (Lemma 8.3
proof): "The evaluation and representation functions give both directions of generation ...
`L_H = F(J_H + W_H)`". In a structure `N` with `g : N ≃ E(J⁺)` carrying the `L`-chart data
(`LLink0`: chart points, order, `L`-labels, coordinate functions `rep_i`), a set `S` of `N` closed
under all functions of the full language that contains one `L`-chart point is, read through `g`,
exactly `E` of its chart: `g '' S` is the image of `E(J_S)` for the chart `J_S ⊆ J⁺` of the
skeleton points in `g '' S`. Closure under the `L`-labels and the `L`-coordinate functions gives
both directions (`Lab83.inter_eq_chart` for the identity embedding of `J⁺`). -/
theorem infra_83_L_hull_eq_chart (E : OrderPresentation K) (n : ℕ) {N : Type u}
    [(LS83.pairLangM3 E n).Structure N] {Jp : Type u} [LinearOrder Jp] [Nonempty Jp]
    (g : N ≃ (E.obj Jp).carrier) (hg : LLink0 E n g) (S : Set N)
    (hS : ∀ {k} (f : (LS83.pairLangM3 E n).Functions k) (x : Fin k → N),
      (∀ i, x i ∈ S) → Structure.funMap f x ∈ S)
    (hne : ∃ x ∈ S, chartLM E n x) :
    ∃ _ : Nonempty (Lab83.chart (OrderIso.refl Jp).toOrderEmbedding (g '' S)),
      g '' S = Set.range (E.map (Lab83.chartEmb (OrderIso.refl Jp).toOrderEmbedding
        (g '' S))) := by
  obtain ⟨hchart, -, hrep, hlab, -⟩ := hg
  set e : Jp ↪o Jp := (OrderIso.refl Jp).toOrderEmbedding with he
  obtain ⟨x0, hx0S, hx0⟩ := hne
  obtain ⟨j0, hj0⟩ := (hchart x0).1 hx0
  have hne' : Nonempty (Lab83.chart e (g '' S)) :=
    ⟨⟨j0, show E.skeleton (e j0) ∈ g '' S from ⟨x0, hx0S, by rw [← hj0]; rfl⟩⟩⟩
  refine ⟨hne', ?_⟩
  have hX : Set.range (E.map e) = Set.univ := by
    ext y
    simp only [Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨y, by rw [he, E.map_id]; rfl⟩
  haveI := hne'
  have h1 := @Lab83.inter_eq_chart _ E Jp Jp _ _ _ _ e (g '' S) hne'
    (fun {m} a y hy => by
      rw [Lab83.labR_of_mem a y (fun k => by rw [hX]; trivial)]
      obtain ⟨z, hzS, hz⟩ : ∃ z : Fin m → N, (∀ k, z k ∈ S) ∧ g ∘ z = y :=
        ⟨fun k => g.symm (y k), fun k => by
          obtain ⟨w, hw, hwy⟩ := hy k
          show g.symm (y k) ∈ S
          rw [← hwy]; simpa using hw, funext fun k => by simp⟩
      rw [← hz, ← hlab a z]
      exact ⟨_, hS _ z hzS, rfl⟩)
    (fun x hx k => by
      obtain ⟨w, hwS, hw⟩ := hx
      have h2 := hrep k.1 w
      rw [hw, Lab83.repFun_map, dite_eq_left k.2] at h2
      exact ⟨_, hS (show (LS83.pairLangM3 E n).Functions 1 from Sum.inr ⟨⟨k.1⟩, rfl⟩) ![w]
        (fun i => by simpa using hwS), h2⟩)
  rw [hX, Set.inter_univ] at h1
  exact h1

/-- The `L`-chart predicate of a hull is that of its value in the ambient structure. -/
theorem chartLM_hull (E : OrderPresentation K) (n : ℕ) {M : Type u}
    [(LS83.pairLangM3 E n).Structure M] {ι : Type} (v : ι → M)
    (x : Hull83.Hull (L := LS83.pairLangM3 E n) v) :
    chartLM E n x ↔ chartLM E n (Hull83.hullVal v x) :=
  ((Hull83.hullEmb (L := LS83.pairLangM3 E n) v).map_rel
    (Sum.inr (Sum.inl ⟨⟨2⟩, rfl⟩) : (LS83.pairLangM3 E n).Relations 1) ![x]).symm.trans
    (iff_of_eq (by
      show Structure.RelMap _ (fun i => Hull83.hullVal v (![x] i)) =
        Structure.RelMap _ ![Hull83.hullVal v x]
      congr 1
      funext i
      fin_cases i
      rfl))

/-- The `L`-chart order of a hull is that of the values in the ambient structure. -/
theorem chartLtLM_hull (E : OrderPresentation K) (n : ℕ) {M : Type u}
    [(LS83.pairLangM3 E n).Structure M] {ι : Type} (v : ι → M)
    (x y : Hull83.Hull (L := LS83.pairLangM3 E n) v) :
    chartLtLM E n x y ↔ chartLtLM E n (Hull83.hullVal v x) (Hull83.hullVal v y) :=
  ((Hull83.hullEmb (L := LS83.pairLangM3 E n) v).map_rel
    (Sum.inr (Sum.inr ⟨⟨2⟩, rfl⟩) : (LS83.pairLangM3 E n).Relations 2) ![x, y]).symm.trans
    (iff_of_eq (by
      show Structure.RelMap _ (fun i => Hull83.hullVal v (![x, y] i)) =
        Structure.RelMap _ ![Hull83.hullVal v x, Hull83.hullVal v y]
      congr 1
      funext i
      fin_cases i <;> rfl))

section LPieces
variable (P : SingleModelData K) (Pr : StationaryPrescription K oneVertexShape P.scheme)
  {c : (m : ℕ) → 0 < m → Hull83.TpColorB (LS83.pairLangM3 P.E Pr.n) 3 m}
  (hc : ∀ (n : ℕ) (κ : Cardinal.{u}),
    Hull83.Joint (Hull83.TpSampleB (fun N _ => pairMAdmittedS2 P.E Pr.n N) 3) n c κ)
  (hcoh : ∀ {m m' : ℕ} (hm' : 0 < m') (hm : 0 < m) (f : Fin m' ↪o Fin m),
    c m' hm' = Hull83.tpResB 3 f (c m hm))
  (hL : Hull83.HullStrong ((psiM P.E Pr.n).comp ((chiM P.E Pr.n).comp
      ((LS83.pairInlR P.E).comp (LS83.lsInl K)))) (fun N _ => pairMAdmittedS2 P.E Pr.n N))

/-- **The `L`-pieces** `L_k` (paper: `L_H`): the full-language term hulls of the bundles of the
witnesses, read as `τ`-structures (the `FL` of `infra_83_pairMS3_joint`). -/
noncomputable abbrev LPieces83 : EM83.FinPieces K :=
  Hull83.tpFinPiecesB (hc := hc) (hcoh := hcoh)
    (φ := (psiM P.E Pr.n).comp ((chiM P.E Pr.n).comp
      ((LS83.pairInlR P.E).comp (LS83.lsInl K)))) hL

/-- The coordinate `(a, 2)` of the `L`-piece `L_k`: the hull element of the slot-2 point of the
`a`-th bundle (the `W`-sequence). -/
noncomputable def lCoord83 (k : ℕ) (a : Fin (k + 1)) : ((LPieces83 P Pr hc hcoh hL).obj k).carrier :=
  Quotient.mk _ (Term.var (a, (2 : Fin 3)))

/-- The coordinate `(a, 2)` as an element of the hull (full-language structure). -/
noncomputable def lCoordH (k : ℕ) (a : Fin (k + 1)) :
    Hull83.Hull (L := LS83.pairLangM3 P.E Pr.n) (Hull83.witB hc k).v :=
  Quotient.mk _ (Term.var (a, (2 : Fin 3)))

/-- **Chart facts of one `L`-piece** (the `L`-analogue of `XChartFactsAt83`): the chart
`ε : L_k ≅ F(H_k)` sends the coordinate `(a, 2)` to the skeleton point `j a`; its chart points
(sort-`2` points of the hull, read in the hull's full-language structure) are exactly the
skeleton points `skeleton p`, `p ∈ H_k`; the sort-`2` chart order of the hull is the order of `H_k`;
and `ε` carries the `L`-labels of the hull to the labels of `E(H_k)`. -/
def LChartFactsAt83 (k : ℕ) (ch : PieceChart P.E ((LPieces83 P Pr hc hcoh hL).obj k) k) : Prop :=
  (∀ a, ch.ε (lCoord83 P Pr hc hcoh hL k a) = P.E.skeleton (ch.j a)) ∧
  (∀ x : Hull83.Hull (L := LS83.pairLangM3 P.E Pr.n) (Hull83.witB hc k).v,
    chartLM P.E Pr.n x ↔ ∃ p, ch.ε x = P.E.skeleton p) ∧
  (∀ (x x' : Hull83.Hull (L := LS83.pairLangM3 P.E Pr.n) (Hull83.witB hc k).v) (p p' : ch.H),
    ch.ε x = P.E.skeleton p → ch.ε x' = P.E.skeleton p' →
      (chartLtLM P.E Pr.n x x' ↔ p < p')) ∧
  ∀ {m} (a : (Lab83.labLang P.E).Functions m)
    (xs : Fin m → Hull83.Hull (L := LS83.pairLangM3 P.E Pr.n) (Hull83.witB hc k).v)
    (x : Hull83.Hull (L := LS83.pairLangM3 P.E Pr.n) (Hull83.witB hc k).v),
    x = lLabFun P.E Pr.n a xs → ch.ε x = Lab83.labFun a (fun i => ch.ε (xs i))

/-- The chart facts of all the `L`-pieces. -/
def LChartFacts83 (ch : ∀ k, PieceChart P.E ((LPieces83 P Pr hc hcoh hL).obj k) k) : Prop :=
  ∀ k, LChartFactsAt83 P Pr hc hcoh hL k (ch k)

/-- **(3d.3a) The coordinates are chart points, in increasing order (open).** Paper (Lemma 8.3
proof): "each position ... a sequence of distinct elements in each order sort": by `θ₂` the
coordinate `(a, 2)` of the hull is a sort-`2` chart point, and by `ρ₂` the sort-`2` chart order
increases with `a`. Only the colour membership `hθ`, `hρ` (satisfaction of the formulas in the
hull, `Hull83.Hull` of the witness) is used. -/
theorem infra_83_L_coord_pts
    (hθ : ∀ (m : ℕ) (hm : 0 < m) (a : Fin m) (i : Fin 3),
      (thetaM P.E Pr.n i).relabel (fun _ => (a, i)) ∈ c m hm)
    (hρ : ∀ (m : ℕ) (hm : 0 < m) (a b : Fin m), a < b → ∀ i : Fin 3,
      (rhoM P.E Pr.n i).relabel ![(a, i), (b, i)] ∈ c m hm) (k : ℕ) :
    (∀ a : Fin (k + 1), chartLM P.E Pr.n
      (lCoordH P Pr hc k a)) ∧
    ∀ a b : Fin (k + 1), a < b → chartLtLM P.E Pr.n
      (lCoordH P Pr hc k a)
      (lCoordH P Pr hc k b) := by
  refine ⟨fun a => ?_, fun a b hab => ?_⟩
  · refine (chartLM_hull _ _ _ _).2 ?_
    exact ((thetaM_two _ _ _).1 (Hull83.witB_realize hc hθ k a 2)).1
  · refine (chartLtLM_hull _ _ _ _ _).2 ?_
    exact (rhoM_two _ _ _ _).1 (Hull83.witB_realize2 hc hρ k hab 2)

/-- **(3d.3b) Chart of one `L`-piece (open).** Paper (Lemma 8.3 proof): "`L_H = F(J_H + W_H)`",
"for each element of a chart choose a representing label and its finite list of positions". The
piece `L_k ≅ F(H_k)` with `H_k` the sort-`2` chart of the hull (nonempty: it contains the
coordinates), bijective, with the chart facts. Input: the `L`-side data (`LSampleLike`, a
`g : N ≃ E(J⁺)` with `LLink0`) of the `S2`-witness `N` of `witB hc k`; the hull is a set of `N`
closed under the full language (`hullVal`), so `infra_83_L_hull_eq_chart` makes it `E` of its
chart and `ε := g ∘ hullVal` pulled back along `E.map chartEmb` (a `τ`-embedding: the `τ`-clause of
`LLink0`); `j a` = the skeleton point of the coordinate (`infra_83_L_coord_pts`). -/
theorem infra_83_L_chart_at
    (hθ : ∀ (m : ℕ) (hm : 0 < m) (a : Fin m) (i : Fin 3),
      (thetaM P.E Pr.n i).relabel (fun _ => (a, i)) ∈ c m hm)
    (hρ : ∀ (m : ℕ) (hm : 0 < m) (a b : Fin m), a < b → ∀ i : Fin 3,
      (rhoM P.E Pr.n i).relabel ![(a, i), (b, i)] ∈ c m hm) (k : ℕ) :
    ∃ ch : PieceChart P.E ((LPieces83 P Pr hc hcoh hL).obj k) k,
      Function.Bijective ch.ε ∧ LChartFactsAt83 P Pr hc hcoh hL k ch := by
  obtain ⟨Z, Jy, -, -, -, -, e₀, gy, -, -, -, -, -, -, -, -, ⟨⟨Jp, i1, i2, g, hg⟩, -⟩⟩ :=
    (Hull83.witB hc k).mem.2
  have hgτ := hg
  obtain ⟨hchart, hlt, hrep, hlab, hτf, hτr⟩ := hg
  set v := (Hull83.witB hc k).v with hv
  let S : Set (Hull83.witB hc k).M := Set.range (Hull83.hullVal (L := LS83.pairLangM3 P.E Pr.n) v)
  have hS : ∀ {m} (f : (LS83.pairLangM3 P.E Pr.n).Functions m) (x : Fin m → (Hull83.witB hc k).M),
      (∀ i, x i ∈ S) → Structure.funMap (L := LS83.pairLangM3 P.E Pr.n) f x ∈ S := by
    intro m f x hx
    choose y hy using hx
    refine ⟨Structure.funMap (L := LS83.pairLangM3 P.E Pr.n) f y, ?_⟩
    refine ((Hull83.hullEmb (L := LS83.pairLangM3 P.E Pr.n) v).map_fun f y).trans ?_
    congr 1
    funext i
    exact hy i
  have hne : ∃ x ∈ S, chartLM P.E Pr.n x :=
    ⟨Hull83.hullVal (L := LS83.pairLangM3 P.E Pr.n) v (lCoordH P Pr hc k 0), ⟨_, rfl⟩,
      (chartLM_hull _ _ _ _).1 ((infra_83_L_coord_pts P Pr hc hθ hρ k).1 0)⟩
  obtain ⟨hne', hrange⟩ := infra_83_L_hull_eq_chart P.E Pr.n g hgτ S hS hne
  letI := hne'
  set e : Jp ↪o Jp := (OrderIso.refl Jp).toOrderEmbedding with he
  set T := g '' S with hT
  let f : ((LPieces83 P Pr hc hcoh hL).obj k).carrier ↪[K.τ] (P.E.obj Jp).carrier :=
    (sampleEmb P.E Pr.n g hτf hτr).comp
      (Hull83.redEmb (tauRed P.E Pr.n) (Hull83.hullEmb (L := LS83.pairLangM3 P.E Pr.n) v))
  have hfapp : ∀ x, f x = g (Hull83.hullVal (L := LS83.pairLangM3 P.E Pr.n) v x) := fun x => rfl
  have hrange2 : Set.range f = Set.range (P.E.map (Lab83.chartEmb e T)) := by
    rw [← hrange]
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, ⟨x, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, rfl⟩
  obtain ⟨eps, hbij, hε⟩ := emb_equiv_of_range f _ hrange2
  have hε' : ∀ x, P.E.map (Lab83.chartEmb e T) (eps x) =
      g (Hull83.hullVal (L := LS83.pairLangM3 P.E Pr.n) v x) := fun x => (hε x).trans (hfapp x)
  have hcv : ∀ a : Fin (k + 1), Hull83.hullVal (L := LS83.pairLangM3 P.E Pr.n) v (lCoordH P Pr hc k a)
      = v (a, 2) := fun a => rfl
  have hpt : ∀ a : Fin (k + 1), ∃ j, P.E.skeleton j =
      g (Hull83.hullVal (L := LS83.pairLangM3 P.E Pr.n) v (lCoordH P Pr hc k a)) :=
    fun a => (hchart _).1 ((chartLM_hull _ _ _ _).1
      ((infra_83_L_coord_pts P Pr hc hθ hρ k).1 a))
  choose j hj using hpt
  have hmem : ∀ a : Fin (k + 1), j a ∈ Lab83.chart e T := fun a => by
    show P.E.skeleton (e (j a)) ∈ T
    have : e (j a) = j a := rfl
    rw [this, hj a]
    exact ⟨_, ⟨_, rfl⟩, rfl⟩
  refine ⟨@PieceChart.mk _ P.E ((LPieces83 P Pr hc hcoh hL).obj k) k Jp i1 i2 (Lab83.chart e T) hne'
    eps hbij (fun a => ⟨j a, hmem a⟩) ?_ ?_, hbij, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    have h2 : j a = j b := congrArg Subtype.val hab
    have h3 := (hj a).symm.trans ((congrArg (fun z => P.E.skeleton z) h2).trans (hj b))
    exact (Hull83.witB hc k).inj 2 (g.injective h3)
  · intro a b hab
    obtain ⟨j1, j2, h12, h1, h2⟩ := (hlt _ _).1 ((chartLtLM_hull _ _ _ _ _).1
      ((infra_83_L_coord_pts P Pr hc hθ hρ k).2 a b hab))
    have e1 : j1 = j a := P.E.skeleton.injective (h1.trans (hj a).symm)
    have e2 : j2 = j b := P.E.skeleton.injective (h2.trans (hj b).symm)
    show j a < j b
    rw [← e1, ← e2]
    exact h12
  · -- coordinates
    intro a
    apply (P.E.map (Lab83.chartEmb e T)).injective
    rw [hε', P.E.skeleton_natural]
    exact (hj a).symm
  · -- chart points
    intro x
    constructor
    · intro hx
      obtain ⟨j0, hj0⟩ := (hchart _).1 ((chartLM_hull _ _ _ _).1 hx)
      have h1 : P.E.skeleton j0 ∈ Set.range (P.E.map (Lab83.chartEmb e T)) := by
        rw [← hrange, hj0]
        exact ⟨_, ⟨x, rfl⟩, rfl⟩
      obtain ⟨y, hy⟩ := Lab83.skeleton_mem_range (E := P.E) (Lab83.chartEmb e T) h1
      refine ⟨y, (P.E.map (Lab83.chartEmb e T)).injective ?_⟩
      refine (hε' x).trans ?_
      rw [P.E.skeleton_natural, hy]
      exact hj0.symm
    · rintro ⟨p, hp⟩
      have h1 := hε' x
      rw [hp, P.E.skeleton_natural] at h1
      exact (chartLM_hull _ _ _ _).2 ((hchart _).2 ⟨p.1, h1⟩)
  · -- chart order
    intro x x' p p' hp hp'
    have h1 := hε' x
    rw [hp, P.E.skeleton_natural] at h1
    have h2 := hε' x'
    rw [hp', P.E.skeleton_natural] at h2
    refine (chartLtLM_hull _ _ _ _ _).trans ?_
    constructor
    · intro hl
      obtain ⟨j1, j2, h12, e1, e2⟩ := (hlt _ _).1 hl
      have f1 : j1 = p.1 := P.E.skeleton.injective (e1.trans h1.symm)
      have f2 : j2 = p'.1 := P.E.skeleton.injective (e2.trans h2.symm)
      show p.1 < p'.1
      rw [← f1, ← f2]
      exact h12
    · intro hpp
      exact (hlt _ _).2 ⟨p.1, p'.1, hpp, h1, h2⟩
  · -- labels
    intro m a xs x hx
    apply (P.E.map (Lab83.chartEmb e T)).injective
    show P.E.map (Lab83.chartEmb e T) (eps x) =
      P.E.map (Lab83.chartEmb e T) (Lab83.labFun a fun i => eps (xs i))
    refine (hε' x).trans ?_
    rw [← Lab83.labFun_map, show (fun i => P.E.map (Lab83.chartEmb e T) (eps (xs i))) =
      fun i => g (Hull83.hullVal (L := LS83.pairLangM3 P.E Pr.n) v (xs i)) from
        funext fun i => hε' (xs i)]
    have hm : Hull83.hullVal (L := LS83.pairLangM3 P.E Pr.n) v (lLabFun P.E Pr.n a xs) =
        lLabFun P.E Pr.n a (fun i => Hull83.hullVal (L := LS83.pairLangM3 P.E Pr.n) v (xs i)) :=
      (Hull83.hullEmb (L := LS83.pairLangM3 P.E Pr.n) v).map_fun
        (show (LS83.pairLangM3 P.E Pr.n).Functions m from Sum.inl (Sum.inr a)) xs
    rw [hx, hm]
    exact hlab a _

/-- **(3d.3) Charts of the `L`-pieces (proved from `infra_83_L_chart_at`).** Paper: "`L_H =
F(J_H + W_H)`". -/
theorem infra_83_L_coord
    (hθ : ∀ (m : ℕ) (hm : 0 < m) (a : Fin m) (i : Fin 3),
      (thetaM P.E Pr.n i).relabel (fun _ => (a, i)) ∈ c m hm)
    (hρ : ∀ (m : ℕ) (hm : 0 < m) (a b : Fin m), a < b → ∀ i : Fin 3,
      (rhoM P.E Pr.n i).relabel ![(a, i), (b, i)] ∈ c m hm) :
    ∃ ch : ∀ k, PieceChart P.E ((LPieces83 P Pr hc hcoh hL).obj k) k,
      (∀ k, Function.Bijective (ch k).ε) ∧ LChartFacts83 P Pr hc hcoh hL ch := by
  choose ch hb hf using fun k => infra_83_L_chart_at P Pr hc hcoh hL hθ hρ k
  exact ⟨ch, hb, hf⟩

/-- **(3d.4) The `L`-piece maps are `F` of order embeddings (open).** With charts carrying the
chart facts, every piece map `L_k → L_l` is `F(h_e)` for an order embedding
`h_e : H_k ↪o H_l`: the hull maps are embeddings of the full-language hulls, so they preserve the
sort-`2` chart points, the chart order and the `L`-labels. -/
theorem infra_83_L_chart_natural
    (ch : ∀ k, PieceChart P.E ((LPieces83 P Pr hc hcoh hL).obj k) k)
    (hbij : ∀ k, Function.Bijective (ch k).ε) (hf : LChartFacts83 P Pr hc hcoh hL ch)
    {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) :
    ∃ h : (ch k).H ↪o (ch l).H, ∀ x,
      (ch l).ε ((LPieces83 P Pr hc hcoh hL).map e x) = P.E.map h ((ch k).ε x) := by
  let F := Hull83.hullMapEmb (L := LS83.pairLangM3 P.E Pr.n) (Prod.map e id)
    (Hull83.tpPieceB_tp hc hcoh e)
  have hmap : ∀ x, (LPieces83 P Pr hc hcoh hL).map e x = F x := fun _ => rfl
  have hcp : ∀ x, chartLM P.E Pr.n (F x) ↔ chartLM P.E Pr.n x := fun x => by
    have h := F.map_rel (Sum.inr (Sum.inl ⟨⟨2⟩, rfl⟩) : (LS83.pairLangM3 P.E Pr.n).Relations 1) ![x]
    have e1 : (F ∘ ![x]) = ![F x] := by
      funext i
      fin_cases i
      rfl
    rw [e1] at h
    exact h
  have hlp : ∀ x y, chartLtLM P.E Pr.n (F x) (F y) ↔ chartLtLM P.E Pr.n x y := fun x y => by
    have h := F.map_rel (Sum.inr (Sum.inr ⟨⟨2⟩, rfl⟩) : (LS83.pairLangM3 P.E Pr.n).Relations 2)
      ![x, y]
    have e1 : (F ∘ ![x, y]) = ![F x, F y] := by
      funext i
      fin_cases i <;> rfl
    rw [e1] at h
    exact h
  have hx : ∀ p : (ch k).H, ∃ x, (ch k).ε x = P.E.skeleton p := fun p => (hbij k).2 _
  choose xp hxp using hx
  have hq : ∀ p : (ch k).H, ∃ q : (ch l).H, (ch l).ε (F (xp p)) = P.E.skeleton q :=
    fun p => ((hf l).2.1 (F (xp p))).1 ((hcp _).2 (((hf k).2.1 _).2 ⟨p, hxp p⟩))
  choose q hq using hq
  have hmono : StrictMono q := fun p p' hpp =>
    ((hf l).2.2.1 _ _ _ _ (hq p) (hq p')).1 ((hlp _ _).2
      (((hf k).2.2.1 _ _ p p' (hxp p) (hxp p')).2 hpp))
  refine ⟨OrderEmbedding.ofStrictMono q hmono, fun x => ?_⟩
  obtain ⟨m, a, p, hp, hy⟩ := Lab83.exists_label_value (E := P.E) ((ch k).ε x)
  have hx'' : lLabFun (N := Hull83.Hull (L := LS83.pairLangM3 P.E Pr.n) (Hull83.witB hc k).v) P.E Pr.n a
      (fun i => xp (p i)) = x := by
    apply (hbij k).1
    rw [(hf k).2.2.2 a (fun i => xp (p i)) _ rfl]
    simp only [hxp]
    exact hy
  have hl := (hf l).2.2.2 a (fun i => F (xp (p i))) (F (lLabFun (N := Hull83.Hull (L := LS83.pairLangM3 P.E Pr.n) (Hull83.witB hc k).v) P.E Pr.n a
      (fun i => xp (p i))))
    (F.map_fun (show (LS83.pairLangM3 P.E Pr.n).Functions m from Sum.inl (Sum.inr a)) _)
  rw [hmap, ← hx'', hl]
  show _ = P.E.map _ ((ch k).ε (lLabFun (N := Hull83.Hull (L := LS83.pairLangM3 P.E Pr.n) (Hull83.witB hc k).v) P.E Pr.n a
      (fun i => xp (p i))))
  rw [hx'', ← hy, ← Lab83.labFun_map]
  congr 1
  funext i
  rw [hq, P.E.skeleton_natural]
  rfl

/-- **The `L`-chart embeddings form a functor (proved from `infra_83_L_chart_natural`).** The
chosen `h_e` satisfy `h_id = id`, `h_(e ≫ f) = h_f ∘ h_e` and carry the coordinates `j a` to
`j (e a)` (the piece maps move the coordinate `(a, 2)` to `(e a, 2)`). -/
theorem infra_83_L_chart_functor
    (ch : ∀ k, PieceChart P.E ((LPieces83 P Pr hc hcoh hL).obj k) k)
    (hbij : ∀ k, Function.Bijective (ch k).ε) (hf : LChartFacts83 P Pr hc hcoh hL ch) :
    ∃ h : ∀ {k l : ℕ}, (Fin (k + 1) ↪o Fin (l + 1)) → (ch k).H ↪o (ch l).H,
      (∀ {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) x,
        (ch l).ε ((LPieces83 P Pr hc hcoh hL).map e x) = P.E.map (h e) ((ch k).ε x)) ∧
      (∀ {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (a : Fin (k + 1)),
        h e ((ch k).j a) = (ch l).j (e a)) ∧
      (∀ k (p : (ch k).H), h (idEmb (α := Fin (k + 1))) p = p) ∧
      ∀ {k l m : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (f : Fin (l + 1) ↪o Fin (m + 1))
        (p : (ch k).H), h (e.trans f) p = h f (h e p) := by
  have hn' := fun (k l : ℕ) (e : Fin (k + 1) ↪o Fin (l + 1)) =>
    infra_83_L_chart_natural P Pr hc hcoh hL ch hbij hf e
  choose h hh using hn'
  have key : ∀ (k l : ℕ) (e : Fin (k + 1) ↪o Fin (l + 1)) (p : (ch k).H) x,
      (ch k).ε x = P.E.skeleton p →
        (ch l).ε ((LPieces83 P Pr hc hcoh hL).map e x) = P.E.skeleton (h k l e p) := by
    intro k l e p x hx
    rw [hh, hx, P.E.skeleton_natural]
  refine ⟨fun {k l} e => h k l e, fun {k l} e x => hh k l e x, ?_, ?_, ?_⟩
  · intro k l e a
    have h1 := (hf k).1 a
    have h2 := (hf l).1 (e a)
    have hmap : (LPieces83 P Pr hc hcoh hL).map e (lCoord83 P Pr hc hcoh hL k a) =
        lCoord83 P Pr hc hcoh hL l (e a) := rfl
    have h3 := key k l e _ _ h1
    rw [hmap] at h3
    exact P.E.skeleton.injective (h3.symm.trans h2)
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

/-- **Type-level colimit data of the `L`-pieces** (the `L`-analogue of `XColimit83`): the charts
`ε_k : L_k ≅ F(H^L_k)` with their chart facts, the functor `h` of chart orders, naturality of the
charts, the coordinates and the colimit data over them. -/
structure LColimit83 where
  ch : ∀ k, PieceChart P.E ((LPieces83 P Pr hc hcoh hL).obj k) k
  h : ∀ {k l : ℕ}, (Fin (k + 1) ↪o Fin (l + 1)) → (ch k).H ↪o (ch l).H
  hid : ∀ k (p : (ch k).H), h (idEmb (α := Fin (k + 1))) p = p
  hcomp : ∀ {k l m : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (f : Fin (l + 1) ↪o Fin (m + 1))
    (p : (ch k).H), h (e.trans f) p = h f (h e p)
  facts : LChartFacts83 P Pr hc hcoh hL ch
  hbij : ∀ k, Function.Bijective (ch k).ε
  hnat : ∀ {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) x,
    (ch l).ε ((LPieces83 P Pr hc hcoh hL).map e x) = P.E.map (h e) ((ch k).ε x)
  hjc : ∀ {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (a : Fin (k + 1)),
    h e ((ch k).j a) = (ch l).j (e a)
  cd : ColimitDataT83 P (LPieces83 P Pr hc hcoh hL)
    (fun _ a => Quotient.mk _ (Term.var (a, (2 : Fin 3)))) ch h hid hcomp

/-- **(3d) Colimit data for the `L`-pieces, type level (proved from the stubs `infra_83_L_coord`
and `infra_83_L_chart_natural`).** Paper (Lemma 8.3, proof): "`L_H = F(J_H + W_H)`". -/
theorem infra_83_L_colimit_dataT
    (hθ : ∀ (m : ℕ) (hm : 0 < m) (a : Fin m) (i : Fin 3),
      (thetaM P.E Pr.n i).relabel (fun _ => (a, i)) ∈ c m hm)
    (hρ : ∀ (m : ℕ) (hm : 0 < m) (a b : Fin m), a < b → ∀ i : Fin 3,
      (rhoM P.E Pr.n i).relabel ![(a, i), (b, i)] ∈ c m hm) :
    Nonempty (LColimit83 P Pr hc hcoh hL) := by
  obtain ⟨ch, hbij, hf⟩ := infra_83_L_coord P Pr hc hcoh hL hθ hρ
  obtain ⟨h, hnat, hjc, hid, hcomp⟩ := infra_83_L_chart_functor P Pr hc hcoh hL ch hbij hf
  obtain ⟨η', happ, -, hlim⟩ := infra_83_XH_F_pieces P (LPieces83 P Pr hc hcoh hL) ch h hid hcomp hnat
  refine ⟨⟨ch, h, hid, hcomp, hf, hbij, hnat, hjc, ?_⟩⟩
  refine (colimitDataT83_of_pieces P (LPieces83 P Pr hc hcoh hL) (fun _ a => lCoord83 P Pr hc hcoh hL _ a)
    ch h hid hcomp hjc η' (fun k a => (hf k).1 a) happ hlim ?_).some
  intro k
  have hsurj : Function.Surjective
      (fun t : (LS83.pairLangM3 P.E Pr.n).Term (Fin (k + 1) × Fin 3) =>
        (Quotient.mk _ t : ((LPieces83 P Pr hc hcoh hL).obj k).carrier)) :=
    fun x => Quotient.exists_rep x
  refine P.E.card_lower.trans ?_
  refine (Cardinal.mk_congr (Equiv.ofBijective _ (hbij k))).symm.le.trans ?_
  exact (Cardinal.mk_le_of_surjective hsurj).trans
    ((Cardinal.mk_le_of_injective (sigma_mk_injective
      (β := fun n => (LS83.pairLangM3 P.E Pr.n).Term (Fin n × Fin 3)) (i := k + 1))).trans
      (Hull83.card_bundle_terms_le 3 (LS83.pairLangM3_functions_le P.E Pr.n)))

/-- **(3d) Colimit data for the `L`-pieces.** Paper (Lemma 8.3, proof): "`L_H = F(J_H + W_H)`".
(`Prop` form of `infra_83_L_colimit_dataT`.) -/
theorem infra_83_L_colimit_data
    (hθ : ∀ (m : ℕ) (hm : 0 < m) (a : Fin m) (i : Fin 3),
      (thetaM P.E Pr.n i).relabel (fun _ => (a, i)) ∈ c m hm)
    (hρ : ∀ (m : ℕ) (hm : 0 < m) (a b : Fin m), a < b → ∀ i : Fin 3,
      (rhoM P.E Pr.n i).relabel ![(a, i), (b, i)] ∈ c m hm) :
    ColimitData83 P (LPieces83 P Pr hc hcoh hL)
      (fun _ a => Quotient.mk _ (Term.var (a, (2 : Fin 3)))) := by
  obtain ⟨L⟩ := infra_83_L_colimit_dataT P Pr hc hcoh hL hθ hρ
  exact ⟨L.ch, L.h, L.hid, L.hcomp, ⟨L.cd⟩⟩

end LPieces
end AEC
