module

public import AEC.Section8.Lemma83Stage3X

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
      rw [hw, Lab83.repFun_map, dif_pos k.2] at h2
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
    exact (thetaM_two _ _ _).1 (Hull83.witB_realize hc hθ k a 2)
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
  sorry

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
  sorry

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

/-- **(3d) Colimit data for the `L`-pieces (proved from the stubs `infra_83_L_coord` and
`infra_83_L_chart_natural`).** Paper (Lemma 8.3, proof): "`L_H = F(J_H + W_H)`". The `L`-pieces
with the coordinates `(a, 2)` carry the colimit data `L_k ≅ F(H^L_k)` with chart orders `H^L_k`
(the sort-`2` chart points of the hull piece, i.e. `J_k + W_k`), functorial in
`Fin (k+1) ↪o Fin (l+1)`, and colimit orders `Col_I` with `L(I) ≅ F(Col_I)` natural in `I`: the
`X`-chart assembly (`infra_83_XH_F_pieces`, `colimitDataT83_of_pieces`) applied to the `L`-charts. -/
theorem infra_83_L_colimit_data
    (hθ : ∀ (m : ℕ) (hm : 0 < m) (a : Fin m) (i : Fin 3),
      (thetaM P.E Pr.n i).relabel (fun _ => (a, i)) ∈ c m hm)
    (hρ : ∀ (m : ℕ) (hm : 0 < m) (a b : Fin m), a < b → ∀ i : Fin 3,
      (rhoM P.E Pr.n i).relabel ![(a, i), (b, i)] ∈ c m hm) :
    ColimitData83 P (LPieces83 P Pr hc hcoh hL)
      (fun _ a => Quotient.mk _ (Term.var (a, (2 : Fin 3)))) := by
  obtain ⟨ch, hbij, hf⟩ := infra_83_L_coord P Pr hc hcoh hL hθ hρ
  obtain ⟨h, hnat, hjc, hid, hcomp⟩ := infra_83_L_chart_functor P Pr hc hcoh hL ch hbij hf
  obtain ⟨η', happ, -, hlim⟩ := infra_83_XH_F_pieces P (LPieces83 P Pr hc hcoh hL) ch h hid hcomp hnat
  refine ⟨ch, h, hid, hcomp, ?_⟩
  refine colimitDataT83_of_pieces P (LPieces83 P Pr hc hcoh hL) (fun _ a => lCoord83 P Pr hc hcoh hL _ a)
    ch h hid hcomp hjc η' (fun k a => (hf k).1 a) happ hlim ?_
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

end LPieces
end AEC
