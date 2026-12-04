module

public import AEC.Section8.Lemma83Stage3X

@[expose] public section

/-!
# Lemma 8.3, stage 3, sub-stage (3f): the `L`-positions of the hull match

Paper (proof of Lemma 8.3): "`X_H = F(J_H)`, `Y_H ≃ F(Z_H)`, `L_H = F(J_H + W_H)`" and "Proposition
6.15 ... puts `Y` over `X` into `L = F(J + W)`". The `X`-chart orders of the template are
naturally sub-orders of the `L`-chart orders (`X ⊆ L`, `XLLink0` of the `S2` class), and the stage-2
hull match sends the chart points of the `L`-pieces to sample points whose `g`-values are skeleton
points of `E(J⁺)`: the sort-`2` analogue `κ^L_s` of `Stage2Data83.kap`.
-/

universe u

open Cardinal FirstOrder FirstOrder.Language

namespace AEC

variable {K : AbstractElementaryClass.{u}}

section Stage3F

variable {P : SingleModelData K} {Pr : StationaryPrescription K oneVertexShape P.scheme}
  {X Y : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
    P.scheme.Object #I hI}
  {incl : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
    SystemArrow K oneVertexShape (P.scheme.asSystem hI (X I hI)) (P.scheme.asSystem hI (Y I hI))}
  {mk : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
    Fin Pr.n → Occurrence K oneVertexShape (P.scheme.asSystem hI (Y I hI))}

variable (T : Template83Data P Pr X Y incl mk)

/-- **The type-level `L`-colimit data of the template**, chosen once. -/
noncomputable def Template83Data.lcol : LColimit83 P Pr T.hc T.hcoh T.hL := T.hLb.some

/-- **(3f.1) `X_H ⊆ L_H` on the chart orders.** Paper: "`X_H = F(J_H)`, `L_H = F(J_H + W_H)`",
`Y` over `X` in `L`. The chart orders of the `X`-pieces embed in those of the `L`-pieces, naturally:
the `L`-hull element of the `X`-piece element with chart point `p` is the `L`-chart point `ι_k p`,
and `ι` commutes with the piece maps. From the `X ⊆ L` clause of the `S2` class (`XLLink0`):
chart-`X` points are chart-`L` points and the chart order restricts. -/
theorem infra_83_X_to_L_chart :
    ∃ ι : ∀ k, ↥(T.xcol.ch k).H ↪o ↥(T.lcol.ch k).H,
      (∀ k p, (T.lcol.ch k).ε
        (yHull83 P Pr T.hc T.hcoh T.hY k (T.η.app k (T.xPt k p))) =
          P.E.skeleton (ι k p)) ∧
      ∀ {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (p : ↥(T.xcol.ch k).H),
        ι l (T.xcol.h e p) = T.lcol.h e (ι k p) := by
  have hXL : ∀ k, XLLink0 P.E Pr.n (Hull83.witB T.hc k).M := fun k => by
    obtain ⟨Z, Jy, -, -, -, -, e₀, gy, -, -, -, -, -, -, -, -, ⟨-, hXL⟩⟩ := (Hull83.witB T.hc k).mem.2
    exact hXL
  have hnat : ∀ {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) x,
      T.η.app l (T.FX.map e x) = (yPieces83 P Pr T.hc T.hcoh T.hY).map e (T.η.app k x) :=
    fun {k l} e x => congrFun (congrArg (⇑) (T.η.natural e)) x
  have hch : ∀ k p, chartLM P.E Pr.n
      (yHull83 P Pr T.hc T.hcoh T.hY k (T.η.app k (T.xPt k p))) := fun k p =>
    (chartLM_hull _ _ _ _).2 (by
      rw [hullVal_yHull83]
      exact (hXL k).1 _ (T.chartX_xPt k p))
  have hq : ∀ k p, ∃ q : ↥(T.lcol.ch k).H, (T.lcol.ch k).ε
      (yHull83 P Pr T.hc T.hcoh T.hY k (T.η.app k (T.xPt k p))) = P.E.skeleton q :=
    fun k p => ((T.lcol.facts k).2.1 _).1 (hch k p)
  choose q hq using hq
  have hmono : ∀ k, StrictMono (q k) := fun k p p' hpp =>
    ((T.lcol.facts k).2.2.1 _ _ _ _ (hq k p) (hq k p')).1 ((chartLtLM_hull _ _ _ _ _).2 (by
      rw [hullVal_yHull83, hullVal_yHull83]
      exact (hXL k).2.1 _ _
        (((T.xcol.facts k).2.2.1 (T.xPt k p) (T.xPt k p') p p' (T.xPt_eps k p)
          (T.xPt_eps k p')).1 hpp)))
  refine ⟨fun k => OrderEmbedding.ofStrictMono (q k) (hmono k), hq, ?_⟩
  intro k l e p
  apply P.E.skeleton.injective
  show P.E.skeleton (q l (T.xcol.h e p)) = P.E.skeleton (T.lcol.h e (q k p))
  rw [← hq l, ← P.E.skeleton_natural, ← hq k p]
  have h1 := (T.lcol.hnat e (yHull83 P Pr T.hc T.hcoh T.hY k (T.η.app k (T.xPt k p))))
  rw [← h1]
  show _ = (T.lcol.ch l).ε (Hull83.hullMapEmb (L := LS83.pairLangM3 P.E Pr.n) (Prod.map e id)
    (Hull83.tpPieceB_tp T.hc T.hcoh e) (yHull83 P Pr T.hc T.hcoh T.hY k (T.η.app k (T.xPt k p))))
  rw [yHull83_map, ← hnat, T.xPt_map]



/-- The `L`-piece element whose chart image is the skeleton point `p`. -/
noncomputable def Template83Data.lPt (k : ℕ) (p : ↥(T.lcol.ch k).H) :
    Hull83.Hull (L := LS83.pairLangM3 P.E Pr.n) (Hull83.witB T.hc k).v :=
  Function.surjInv (T.lcol.hbij k).2 (P.E.skeleton p)

theorem Template83Data.lPt_eps (k : ℕ) (p : ↥(T.lcol.ch k).H) :
    (T.lcol.ch k).ε (T.lPt k p) = P.E.skeleton p :=
  Function.surjInv_eq (T.lcol.hbij k).2 _

theorem Template83Data.chartL_lPt (k : ℕ) (p : ↥(T.lcol.ch k).H) :
    chartLM P.E Pr.n (T.lPt k p) :=
  (((T.lcol.facts k).2.1 (T.lPt k p)).2 ⟨p, T.lPt_eps k p⟩)

theorem chartLM_emb {A B : Type u} [(LS83.pairLangM3 P.E Pr.n).Structure A]
    [(LS83.pairLangM3 P.E Pr.n).Structure B] (f : A ↪[LS83.pairLangM3 P.E Pr.n] B) (a : A) :
    chartLM P.E Pr.n (f a) ↔ chartLM P.E Pr.n a := by
  have h := f.map_rel (Sum.inr (Sum.inl ⟨⟨2⟩, rfl⟩) : (LS83.pairLangM3 P.E Pr.n).Relations 1) ![a]
  have h2 : (⇑f ∘ ![a]) = ![f a] := by funext i; fin_cases i; rfl
  rw [h2] at h
  exact h

theorem chartLtLM_emb {A B : Type u} [(LS83.pairLangM3 P.E Pr.n).Structure A]
    [(LS83.pairLangM3 P.E Pr.n).Structure B] (f : A ↪[LS83.pairLangM3 P.E Pr.n] B) (a b : A) :
    chartLtLM P.E Pr.n (f a) (f b) ↔ chartLtLM P.E Pr.n a b := by
  have h := f.map_rel (Sum.inr (Sum.inr ⟨⟨2⟩, rfl⟩) : (LS83.pairLangM3 P.E Pr.n).Relations 2) ![a, b]
  have h2 : (⇑f ∘ ![a, b]) = ![f a, f b] := by funext i; fin_cases i <;> rfl
  rw [h2] at h
  exact h

variable {n : ℕ} {lam : Cardinal.{u}} (sd : SampleData83 P Pr T.c (arity83 n) lam)
  {I : Type u} [LinearOrder I]

/-- The sample point matched to the `L`-chart point `p` of the support `s`: the stage-2 hull match
of the `L`-piece element of `p`. -/
noncomputable def Stage2Data83.valNL (s2 : Stage2Data83 T n sd I)
    (s : {s : Finset I // s.Nonempty ∧ s.card ≤ arity83 n})
    (p : ↥(T.lcol.ch s.1.card.pred).H) : sd.N :=
  s2.m s (T.lPt _ p)

theorem Stage2Data83.valNL_chart (s2 : Stage2Data83 T n sd I)
    (s : {s : Finset I // s.Nonempty ∧ s.card ≤ arity83 n})
    (p : ↥(T.lcol.ch s.1.card.pred).H) :
    ∃ j : sd.Jp, P.E.skeleton j = sd.g (Stage2Data83.valNL T sd s2 s p) :=
  (sd.chart_L _).1 ((chartLM_emb (s2.m s) _).2 (T.chartL_lPt _ p))

/-- The sample `J⁺`-point matched to the `L`-chart point `p` of the support `s` (`κ^L_s`). -/
noncomputable def Stage2Data83.kapL (s2 : Stage2Data83 T n sd I)
    (s : {s : Finset I // s.Nonempty ∧ s.card ≤ arity83 n})
    (p : ↥(T.lcol.ch s.1.card.pred).H) : sd.Jp :=
  (Stage2Data83.valNL_chart T sd s2 s p).choose

theorem Stage2Data83.kapL_spec (s2 : Stage2Data83 T n sd I)
    (s : {s : Finset I // s.Nonempty ∧ s.card ≤ arity83 n})
    (p : ↥(T.lcol.ch s.1.card.pred).H) :
    P.E.skeleton (Stage2Data83.kapL T sd s2 s p) = sd.g (Stage2Data83.valNL T sd s2 s p) :=
  (Stage2Data83.valNL_chart T sd s2 s p).choose_spec

/-- **(3f.2) `κ^L_s` is strictly monotone.** The `L`-chart order of the hull is preserved by
the full-language match and read as the order of `J⁺` by `chart_ltL`. -/
theorem infra_83_kapL_strictMono (s2 : Stage2Data83 T n sd I)
    (s : {s : Finset I // s.Nonempty ∧ s.card ≤ arity83 n}) :
    StrictMono (Stage2Data83.kapL T sd s2 s) := by
  intro p p' hpp
  have h1 := ((T.lcol.facts _).2.2.1 (T.lPt _ p) (T.lPt _ p') p p' (T.lPt_eps _ p)
    (T.lPt_eps _ p')).2 hpp
  have h2 : chartLtLM P.E Pr.n (Stage2Data83.valNL T sd s2 s p)
      (Stage2Data83.valNL T sd s2 s p') := (chartLtLM_emb (s2.m s) _ _).2 h1
  obtain ⟨j, j', hjj, hj, hj'⟩ := (sd.chart_ltL _ _).1 h2
  have e1 := P.E.skeleton.injective (hj.trans (Stage2Data83.kapL_spec T sd s2 s p).symm)
  have e2 := P.E.skeleton.injective (hj'.trans (Stage2Data83.kapL_spec T sd s2 s p').symm)
  rw [← e1, ← e2]
  exact hjj

theorem Template83Data.lPt_map (k l : ℕ) (e : Fin (k + 1) ↪o Fin (l + 1))
    (p : ↥(T.lcol.ch k).H) :
    T.lPt l (T.lcol.h e p) = (LPieces83 P Pr T.hc T.hcoh T.hL).map e (T.lPt k p) := by
  apply (T.lcol.ch l).ε.injective
  refine (T.lPt_eps l _).trans ?_
  refine Eq.trans ?_ (T.lcol.hnat e (T.lPt k p)).symm
  rw [T.lPt_eps, P.E.skeleton_natural]

theorem Stage2Data83.valNL_compat (s2 : Stage2Data83 T n sd I)
    {s t : {s : Finset I // s.Nonempty ∧ s.card ≤ arity83 n}} (h : s.1 ⊆ t.1)
    (p : ↥(T.lcol.ch s.1.card.pred).H) :
    Stage2Data83.valNL T sd s2 t (T.lcol.h (placeSucc h s.2.1 t.2.1) p) =
      Stage2Data83.valNL T sd s2 s p := by
  have hc := congrArg (fun f => f (T.lPt s.1.card.pred p)) (s2.compat h)
  simp only [Language.Embedding.comp_apply] at hc
  unfold Stage2Data83.valNL
  rw [T.lPt_map, ← hc]
  rfl

/-- **(3f.3) `κ^L_s` is compatible along `s ⊆ t`.** From the stage-2 `compat` and the
naturality `T.lcol.hnat` of the `L`-charts. -/
theorem infra_83_kapL_compat (s2 : Stage2Data83 T n sd I)
    {s t : {s : Finset I // s.Nonempty ∧ s.card ≤ arity83 n}} (h : s.1 ⊆ t.1)
    (p : ↥(T.lcol.ch s.1.card.pred).H) :
    Stage2Data83.kapL T sd s2 t (T.lcol.h (placeSucc h s.2.1 t.2.1) p) =
      Stage2Data83.kapL T sd s2 s p := by
  apply P.E.skeleton.injective
  rw [Stage2Data83.kapL_spec, Stage2Data83.kapL_spec, Stage2Data83.valNL_compat]

/-- **(3f.4) `κ^L_s` extends the `X`-match.** On the image of the `X`-chart orders,
`κ^L_s (ι p) = emb (κ_s p)`: the sample identifies the chart-`X` points of `N` with the chart-`L`
points inside `emb[J]` (`X ⊆ L`), and both `κ`'s are read from the same stage-2 match. -/
theorem infra_83_kapL_X (s2 : Stage2Data83 T n sd I)
    (ι : ∀ k, ↥(T.xcol.ch k).H ↪o ↥(T.lcol.ch k).H)
    (hι : ∀ k p, (T.lcol.ch k).ε (yHull83 P Pr T.hc T.hcoh T.hY k (T.η.app k (T.xPt k p))) =
      P.E.skeleton (ι k p))
    (s : {s : Finset I // s.Nonempty ∧ s.card ≤ arity83 n}) (p : ↥(T.xcol.ch s.1.card.pred).H) :
    Stage2Data83.kapL T sd s2 s (ι _ p) = sd.emb (Stage2Data83.kap T sd s2 s p) := by
  have hl : T.lPt _ (ι _ p) = yHull83 P Pr T.hc T.hcoh T.hY _ (T.η.app _ (T.xPt _ p)) :=
    (T.lcol.ch _).ε.injective ((T.lPt_eps _ _).trans (hι _ p).symm)
  apply P.E.skeleton.injective
  rw [Stage2Data83.kapL_spec, Stage2Data83.kap_spec]
  unfold Stage2Data83.valNL Stage2Data83.valN
  rw [hl]


/-- **(3g.5) The hull match is read through `κ^L_s` on the whole `L`-hull (proved).** Paper (Lemma 8.3:
"The specified positions match those representing an actual tuple"): every element of the `L`-piece
of a support `s` of at most `arity83 n` indices is a label value on chart points (`L_H ≅ F(H^L_s)`), the
hull match `m_s` preserves the `L`-labels and sends the chart point `p` to the skeleton point `κ^L_s p`
(`L_lab`, `kapL_spec`): so `g (m_s hl) = F(κ^L_s)(ε_s hl)` for every element `hl` of the hull. -/
theorem infra_83_kapL_val (s2 : Stage2Data83 T n sd I)
    (s : {s : Finset I // s.Nonempty ∧ s.card ≤ arity83 n})
    (hl : Hull83.Hull (L := LS83.pairLangM3 P.E Pr.n) (Hull83.witB T.hc s.1.card.pred).v) :
    P.E.map (OrderEmbedding.ofStrictMono (Stage2Data83.kapL T sd s2 s)
      (infra_83_kapL_strictMono T sd s2 s)) ((T.lcol.ch s.1.card.pred).ε hl) =
      sd.g (s2.m s hl) := by
  obtain ⟨m, a, p, -, hy⟩ := Lab83.exists_label_value (E := P.E) ((T.lcol.ch s.1.card.pred).ε hl)
  have hx'' : lLabFun (N := Hull83.Hull (L := LS83.pairLangM3 P.E Pr.n)
      (Hull83.witB T.hc s.1.card.pred).v) P.E Pr.n a (fun i => T.lPt _ (p i)) = hl := by
    apply (T.lcol.hbij _).1
    rw [(T.lcol.facts _).2.2.2 a (fun i => T.lPt _ (p i)) _ rfl]
    simp only [T.lPt_eps]
    exact hy
  have e2 : s2.m s hl = lLabFun (N := sd.N) P.E Pr.n a (fun i => s2.m s (T.lPt _ (p i))) := by
    rw [← hx'']
    exact (s2.m s).map_fun
      (show (LS83.pairLangM3 P.E Pr.n).Functions m from Sum.inl (Sum.inr a)) _
  rw [e2, sd.L_lab, ← hy, ← Lab83.labFun_map]
  congr 1
  funext i
  rw [P.E.skeleton_natural]
  exact (Stage2Data83.kapL_spec T sd s2 s (p i))

/-! ### Joint extension of `J_H` and `W_H` (refactor 2)

Paper (proof of Lemma 8.3, p. 63): "Extend the partial matches to embeddings of the entire orders
`J_H`, `W_H` into the respective sample orders. In a recursion of at most `λ` steps, each next position
specifies an order pattern over at most `λ` earlier positions, and sample order saturation realizes
it. The initial partial maps are order embeddings by the recorded comparisons." The template side is
`L_H = F(J_H + W_H)`: `J^L_I` is the colimit of the `L`-chart orders, `J^L_X ⊆ J^L_I` its `X`-chart
part (the paper's `J_H`), and `W_H` the complement. The sample side is `J⁺ = A + W + Aᶜ`, the strip `W`
inserted at a `λ`-gap `(A, Aᶜ)` of `J` (`StripSat83`, `SampleData83.W_gap`). The sample `W` is convex, so
by `XLLink0` `W_H` is convex in `J^L_I` and each `J_H`-point lies below all of `W_H` (it goes into `A`)
or above all of it (it goes into `Aᶜ`); the three extensions (into `A`, `W`, `Aᶜ`, all `λ`-saturated)
glue to one order embedding `e_L : J^L_I ↪o J⁺`. -/

/-- **`J^L_I`: the colimit of the `L`-chart orders over the finite supports of `I`** (`L_H = F(J_H + W_H)`). -/
abbrev Template83Data.JL (I : Type u) [LinearOrder I] : Type u :=
  OCol83.Col (OCol83.phiH T.lcol.h I) (OCol83.phiH_comp T.lcol.h T.lcol.hcomp I)

noncomputable instance (I : Type u) [LinearOrder I] : LinearOrder (T.JL I) :=
  OCol83.instLinearOrderCol _ (OCol83.phiH_comp T.lcol.h T.lcol.hcomp I)

/-- `J^L_I` is nonempty for nonempty `I` (the coordinate `(i, 2)` of the support `{i}`). -/
noncomputable instance {I' : Type u} [LinearOrder I'] [Nonempty I'] : Nonempty (T.JL I') := by
  obtain ⟨i⟩ := ‹Nonempty I'›
  exact ⟨OCol83.iota (OCol83.phiH T.lcol.h I') (OCol83.phiH_comp T.lcol.h T.lcol.hcomp I')
    (OCol83.phiH_id T.lcol.h T.lcol.hid I') ⟨{i}, Finset.singleton_nonempty i⟩
    ((T.lcol.ch _).j ⟨0, Nat.succ_pos _⟩)⟩

/-- `J_H` is nonempty for nonempty `I`. -/
noncomputable instance {I' : Type u} [LinearOrder I'] [Nonempty I'] : Nonempty (T.JH I') := by
  obtain ⟨i⟩ := ‹Nonempty I'›
  exact ⟨OCol83.iota (OCol83.phiH T.xcol.h I') (OCol83.phiH_comp T.xcol.h T.xcol.hcomp I')
    (OCol83.phiH_id T.xcol.h T.xcol.hid I') ⟨{i}, Finset.singleton_nonempty i⟩
    ((T.xcol.ch _).j ⟨0, Nat.succ_pos _⟩)⟩

/-- The colimit injection of a support, `ι_s : H^L_{|s|-1} ↪o J^L_I`. -/
noncomputable abbrev Template83Data.JLinj (I : Type u) [LinearOrder I] (s : OCol83.Idx I) :=
  OCol83.iota (OCol83.phiH T.lcol.h I) (OCol83.phiH_comp T.lcol.h T.lcol.hcomp I)
    (OCol83.phiH_id T.lcol.h T.lcol.hid I) s

/-- The `L`-chart point `p` of the `k`-th piece is an `X`-chart point of the hull. -/
def Template83Data.XL (k : ℕ) (p : ↥(T.lcol.ch k).H) : Prop :=
  chartXM P.E Pr.n (T.lPt k p)

/-- `XL` is invariant along the `L`-chart maps: `h e` is induced by an `L`-embedding of the hulls
(`lPt_map`), which preserves and reflects the `X`-chart predicate (`chartXM_emb`). -/
theorem Template83Data.XL_h (k l : ℕ) (e : Fin (k + 1) ↪o Fin (l + 1)) (p : ↥(T.lcol.ch k).H) :
    T.XL l (T.lcol.h e p) ↔ T.XL k p := by
  unfold Template83Data.XL
  rw [T.lPt_map]
  exact chartXM_emb P Pr (Hull83.hullMapEmb (L := LS83.pairLangM3 P.E Pr.n) (Prod.map e id)
    (Hull83.tpPieceB_tp T.hc T.hcoh e)) _

theorem Template83Data.XL_phiH (I : Type u) [LinearOrder I] {s t : OCol83.Idx I} (hst : s.1 ⊆ t.1)
    (p : ↥(T.lcol.ch s.1.card.pred).H) :
    T.XL _ (OCol83.phiH T.lcol.h I hst p) ↔ T.XL _ p :=
  T.XL_h _ _ _ p

/-- **`J^L_X`: the `X`-chart part of `J^L_I`** (the paper's `J_H`). -/
def Template83Data.JLX (I : Type u) [LinearOrder I] : Set (T.JL I) :=
  {x | ∃ (s : OCol83.Idx I) (p : ↥(T.lcol.ch s.1.card.pred).H), T.XL _ p ∧ x = T.JLinj I s p}

/-- **(3f.5) The `X`-part of `J^L_I` is well defined (proved).** Along `e`, the hull element of
`h e p` is the image of that of `p` under an `L`-embedding (`lPt_map`), which preserves the `X`-chart
predicate both ways (`chartXM_emb`); two representatives of one point meet at a common support. -/
theorem infra_83_JLX_mem (I : Type u) [LinearOrder I] (s : OCol83.Idx I)
    (p : ↥(T.lcol.ch s.1.card.pred).H) : T.JLinj I s p ∈ T.JLX I ↔ T.XL _ p := by
  constructor
  · rintro ⟨t, q, hq, he⟩
    have h2 : OCol83.eqS (OCol83.phiH T.lcol.h I) ⟨s, p⟩ ⟨t, q⟩ :=
      Quotient.exact (s := OCol83.setoid (OCol83.phiH T.lcol.h I)
        (OCol83.phiH_comp T.lcol.h T.lcol.hcomp I)) he
    have h3 : OCol83.phiH T.lcol.h I (s := s) (t := OCol83.up s t) Finset.subset_union_left p =
        OCol83.phiH T.lcol.h I (s := t) (t := OCol83.up s t) Finset.subset_union_right q := h2
    have e1 := T.XL_phiH I (s := s) (t := OCol83.up s t) Finset.subset_union_left p
    have e2 := T.XL_phiH I (s := t) (t := OCol83.up s t) Finset.subset_union_right q
    exact e1.mp (by rw [h3]; exact e2.mpr hq)
  · intro h
    exact ⟨s, p, h, rfl⟩

/-- **(3f.6) `W_H` is convex in `J^L_I` (proved).** Paper: "Insert into `J` a fresh convex strip".
From the `XLLink0` clause of the `S2` class (the non-`X` chart points of a hull form a convex
region of the `L`-chart order), at a support containing the supports of the three points. -/
theorem infra_83_JLW_convex (I : Type u) [LinearOrder I] :
    IsConvexRegion (T.JLX I)ᶜ := by
  intro a ha b hb c hac hcb
  obtain ⟨s0, -, -⟩ := OCol83.iota_surj (OCol83.phiH T.lcol.h I)
    (OCol83.phiH_comp T.lcol.h T.lcol.hcomp I) (OCol83.phiH_id T.lcol.h T.lcol.hid I) a
  haveI : Nonempty I := ⟨s0.1.min' s0.2⟩
  obtain ⟨u, x, hx⟩ := OCol83.exists_common (OCol83.phiH T.lcol.h I)
    (OCol83.phiH_comp T.lcol.h T.lcol.hcomp I) (OCol83.phiH_id T.lcol.h T.lcol.hid I)
    ![a, c, b]
  have ha' : T.JLinj I u (x 0) = a := hx 0
  have hc' : T.JLinj I u (x 1) = c := hx 1
  have hb' : T.JLinj I u (x 2) = b := hx 2
  have hXL : ∀ k, XLLink0 P.E Pr.n (Hull83.witB T.hc k).M := fun k => by
    obtain ⟨Z, Jy, -, -, -, -, e₀, gy, -, -, -, -, -, -, -, -, ⟨-, hXL⟩⟩ := (Hull83.witB T.hc k).mem.2
    exact hXL
  have hnX : ∀ y, ¬ T.XL _ y → ¬ chartXM P.E Pr.n
      (Hull83.hullVal (L := LS83.pairLangM3 P.E Pr.n) (Hull83.witB T.hc u.1.card.pred).v
        (T.lPt _ y)) := fun y hy h =>
    hy ((chartXM_emb P Pr (Hull83.hullEmb (L := LS83.pairLangM3 P.E Pr.n)
      (Hull83.witB T.hc u.1.card.pred).v) (T.lPt _ y)).1 h)
  have hna : ¬ T.XL _ (x 0) := fun h => ha ((infra_83_JLX_mem T I u (x 0)).2 h |> fun h' => by
    rw [ha'] at h'; exact h')
  have hnb : ¬ T.XL _ (x 2) := fun h => hb ((infra_83_JLX_mem T I u (x 2)).2 h |> fun h' => by
    rw [hb'] at h'; exact h')
  have h01 : x 0 ≤ x 1 := by
    rw [← (OCol83.iota (OCol83.phiH T.lcol.h I) (OCol83.phiH_comp T.lcol.h T.lcol.hcomp I)
      (OCol83.phiH_id T.lcol.h T.lcol.hid I) u).le_iff_le]
    exact ha'.symm ▸ hc'.symm ▸ hac
  have h12 : x 1 ≤ x 2 := by
    rw [← (OCol83.iota (OCol83.phiH T.lcol.h I) (OCol83.phiH_comp T.lcol.h T.lcol.hcomp I)
      (OCol83.phiH_id T.lcol.h T.lcol.hid I) u).le_iff_le]
    exact hc'.symm ▸ hb'.symm ▸ hcb
  rcases h01.eq_or_lt with h01 | h01
  · have : c = a := by rw [← hc', ← ha', h01]
    rw [this]; exact ha
  rcases h12.eq_or_lt with h12 | h12
  · have : c = b := by rw [← hc', ← hb', h12]
    rw [this]; exact hb
  intro hcX
  have hxc : T.XL _ (x 1) := (infra_83_JLX_mem T I u (x 1)).1 (hc' ▸ hcX)
  have hlt : ∀ y y' : ↥(T.lcol.ch u.1.card.pred).H, y < y' →
      chartLtLM P.E Pr.n
        (Hull83.hullVal (L := LS83.pairLangM3 P.E Pr.n) (Hull83.witB T.hc u.1.card.pred).v
          (T.lPt _ y))
        (Hull83.hullVal (L := LS83.pairLangM3 P.E Pr.n) (Hull83.witB T.hc u.1.card.pred).v
          (T.lPt _ y')) := fun y y' hyy =>
    (chartLtLM_hull _ _ _ _ _).1
      (((T.lcol.facts _).2.2.1 (T.lPt _ y) (T.lPt _ y') y y' (T.lPt_eps _ y)
        (T.lPt_eps _ y')).2 hyy)
  exact (hXL u.1.card.pred).2.2.2 _ _ _ (hlt _ _ h01) (hlt _ _ h12) (hnX _ hna) (hnX _ hnb)
    ((chartXM_emb P Pr (Hull83.hullEmb (L := LS83.pairLangM3 P.E Pr.n)
      (Hull83.witB T.hc u.1.card.pred).v) (T.lPt _ (x 1))).2 hxc)

/-- **(3f.7) `J_H ↪o J^L_X` (proved).** Paper: "`X_H = F(J_H)`, `L_H = F(J_H + W_H)`". The colimit of the
embeddings `ι_k` of `infra_83_X_to_L_chart` (`OCol83.lift`), landing in the `X`-part. -/
theorem infra_83_X_to_L_colimit
    (ι : ∀ k, ↥(T.xcol.ch k).H ↪o ↥(T.lcol.ch k).H)
    (hι : ∀ k p, (T.lcol.ch k).ε (yHull83 P Pr T.hc T.hcoh T.hY k (T.η.app k (T.xPt k p))) =
      P.E.skeleton (ι k p))
    (hιh : ∀ {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (p : ↥(T.xcol.ch k).H),
      ι l (T.xcol.h e p) = T.lcol.h e (ι k p))
    (I : Type u) [LinearOrder I] :
    ∃ ιI : T.JH I ↪o T.JL I, (∀ s p, ιI (T.JHinj I s p) = T.JLinj I s (ι _ p)) ∧
      ∀ x, ιI x ∈ T.JLX I := by
  let ιI : T.JH I ↪o T.JL I := OCol83.lift (OCol83.phiH T.xcol.h I)
    (OCol83.phiH_comp T.xcol.h T.xcol.hcomp I)
    (fun s => (ι s.1.card.pred).trans (T.JLinj I s))
    (fun {s t} hst x => by
      show T.JLinj I t (ι _ (T.xcol.h (placeSucc hst s.2 t.2) x)) = T.JLinj I s (ι _ x)
      rw [hιh]
      exact OCol83.iota_comp (OCol83.phiH T.lcol.h I)
        (OCol83.phiH_comp T.lcol.h T.lcol.hcomp I) (OCol83.phiH_id T.lcol.h T.lcol.hid I) hst _)
  have hιi : ∀ s p, ιI (T.JHinj I s p) = T.JLinj I s (ι _ p) := fun s p => rfl
  refine ⟨ιI, hιi, fun x => ?_⟩
  obtain ⟨s, p, rfl⟩ := OCol83.iota_surj (OCol83.phiH T.xcol.h I)
    (OCol83.phiH_comp T.xcol.h T.xcol.hcomp I) (OCol83.phiH_id T.xcol.h T.xcol.hid I) x
  show T.JLinj I s (ι _ p) ∈ T.JLX I
  rw [infra_83_JLX_mem]
  have hl : T.lPt _ (ι _ p) = yHull83 P Pr T.hc T.hcoh T.hY _ (T.η.app _ (T.xPt _ p)) :=
    (T.lcol.ch _).ε.injective ((T.lPt_eps _ _).trans (hι _ p).symm)
  unfold Template83Data.XL
  rw [hl]
  refine (chartXM_emb P Pr (Hull83.hullEmb (L := LS83.pairLangM3 P.E Pr.n)
    (Hull83.witB T.hc s.1.card.pred).v) _).1 ?_
  show chartXM P.E Pr.n (Hull83.hullVal (L := LS83.pairLangM3 P.E Pr.n)
    (Hull83.witB T.hc s.1.card.pred).v _)
  rw [hullVal_yHull83]
  exact T.chartX_xPt _ p

/-- **(3f.8) Cut of `J_H` in `J^L_I` (proved from 3f.6).** A point of `J^L_X` lies below all of `W_H` or above all
of it (order theory, from the convexity (3f.6): a point of `J^L_X` between two points of `W_H` would
lie in `W_H`). -/
theorem infra_83_JLX_cut (I : Type u) [LinearOrder I] {x : T.JL I} (hx : x ∈ T.JLX I) :
    (∀ w ∈ (T.JLX I)ᶜ, x < w) ∨ ∀ w ∈ (T.JLX I)ᶜ, w < x := by
  have hx' : x ∉ (T.JLX I)ᶜ := fun h => h hx
  by_cases h : ∃ w ∈ (T.JLX I)ᶜ, w < x
  · right
    obtain ⟨w, hw, hwx⟩ := h
    intro w' hw'
    by_contra hle
    have hxw' : x ≤ w' := not_lt.mp hle
    exact hx' ((infra_83_JLW_convex T I) w hw w' hw' x hwx.le hxw')
  · left
    simp only [not_exists, not_and, not_lt] at h
    intro w hw
    exact lt_of_le_of_ne (h w hw) (fun e => hx' (e ▸ hw))

/-- The positions of `J^L_I` given by supports of at most `n + 2` indices. -/
abbrev RepL83 (n : ℕ) (I : Type u) [LinearOrder I] :=
  Σ s : {s : OCol83.Idx I // s.1.card ≤ n + 2}, ↥(T.lcol.ch s.1.1.card.pred).H

/-- **(3f.9) The matches `κ^L_s` glue to a strictly monotone partial map on `J^L_I` (proved).** As
`Stage2Data83.kap_le_iff` (from `infra_83_kapL_strictMono` and `infra_83_kapL_compat`; two supports of at
most `n + 2` indices have union of at most `arity83 n`). -/
theorem infra_83_kapL_le_iff [Nonempty I] (s2 : Stage2Data83 T n sd I)
    (r r' : RepL83 T n I) :
    T.JLinj I r.1.1 r.2 ≤ T.JLinj I r'.1.1 r'.2 ↔
      Stage2Data83.kapL T sd s2 (smallSup83 n r.1.1 r.1.2) r.2 ≤
        Stage2Data83.kapL T sd s2 (smallSup83 n r'.1.1 r'.1.2) r'.2 := by
  obtain ⟨⟨s, hs⟩, p⟩ := r
  obtain ⟨⟨t, ht⟩, p'⟩ := r'
  let u : OCol83.Idx I := OCol83.up s t
  have hsu : s.1 ⊆ u.1 := Finset.subset_union_left
  have htu : t.1 ⊆ u.1 := Finset.subset_union_right
  have hu : u.1.card ≤ arity83 n := by
    refine (Finset.card_union_le _ _).trans ?_
    unfold arity83; omega
  let uS : {s : Finset I // s.Nonempty ∧ s.card ≤ arity83 n} := ⟨u.1, u.2, hu⟩
  have h1 := OCol83.leS_iff (OCol83.phiH T.lcol.h I) (OCol83.phiH_comp T.lcol.h T.lcol.hcomp I)
    (a := (⟨s, p⟩ : Σ s : OCol83.Idx I, ↥(T.lcol.ch s.1.card.pred).H))
    (b := (⟨t, p'⟩ : Σ s : OCol83.Idx I, ↥(T.lcol.ch s.1.card.pred).H)) (u := u) hsu htu
  have h2 := (infra_83_kapL_strictMono T sd s2 uS).le_iff_le
    (a := T.lcol.h (placeSucc hsu s.2 u.2) p) (b := T.lcol.h (placeSucc htu t.2 u.2) p')
  have h3 := infra_83_kapL_compat T sd s2 (s := smallSup83 n s hs) (t := uS) hsu p
  have h4 := infra_83_kapL_compat T sd s2 (s := smallSup83 n t ht) (t := uS) htu p'
  show OCol83.leS _ (⟨s, p⟩ : Σ s : OCol83.Idx I, ↥(T.lcol.ch s.1.card.pred).H) ⟨t, p'⟩ ↔ _
  rw [h1, ← h3, ← h4]
  exact h2.symm

theorem infra_83_JL_card_lt [Nonempty I] (hI : #I ∈ P.eligible) (hlam : #I < lam) :
    #(T.JL I) < lam := by
  have h1 : #(T.JL I) ≤ #(Finset I) * ls K := T.lcol.cd.hcard I
  have hinf : Infinite I := Cardinal.infinite_iff.2 (P.aleph0_le hI)
  rw [Cardinal.mk_finset_of_infinite] at h1
  have h2 : #I * ls K ≤ #I * #I := mul_le_mul' le_rfl (P.ls_lt hI).le
  rw [Cardinal.mul_eq_self (P.aleph0_le hI)] at h2
  exact lt_of_le_of_lt (h1.trans h2) hlam

/-- The coordinate `(a, 2)` of the piece `L_k` is an `L`-chart point that is not an `X`-chart point
(`thetaM 2`, refactor 2b). -/
theorem Template83Data.coord_not_XL (k : ℕ) (a : Fin (k + 1)) :
    ¬ T.XL k ((T.lcol.ch k).j a) := by
  intro hXL
  have hεq : T.lPt k ((T.lcol.ch k).j a) = lCoordH P Pr T.hc k a :=
    (T.lcol.ch _).ε.injective ((T.lPt_eps _ _).trans (T.lcol.cd.hv _ _).symm)
  have hnX : ¬ chartXM P.E Pr.n
      (Hull83.hullVal (L := LS83.pairLangM3 P.E Pr.n) (Hull83.witB T.hc k).v
        (lCoordH P Pr T.hc k a)) :=
    ((thetaM_two _ _ _).1 (Hull83.witB_realize T.hc T.hθ k a 2)).2
  apply hnX
  have hX : chartXM P.E Pr.n (lCoordH P Pr T.hc k a) := by
    rw [← hεq]; exact hXL
  exact (chartXM_emb P Pr (Hull83.hullEmb (L := LS83.pairLangM3 P.E Pr.n)
    (Hull83.witB T.hc k).v) _).2 hX

/-- **(3f.9c) `W_H` is nonempty (proved).** For `I` nonempty, the `W`-coordinate `(i, 2)` of a hull is an
`L`-chart point that is not an `X`-chart point (`thetaM_two`, refactor 2b), so `J^L_I \ J^L_X ≠ ∅`. -/
theorem infra_83_JLW_nonempty (I : Type u) [LinearOrder I] [Nonempty I] :
    ((T.JLX I)ᶜ).Nonempty := by
  obtain ⟨i⟩ := ‹Nonempty I›
  let s : OCol83.Idx I := ⟨{i}, Finset.singleton_nonempty i⟩
  refine ⟨T.JLinj I s ((T.lcol.ch _).j ⟨0, Nat.succ_pos _⟩), ?_⟩
  rw [Set.mem_compl_iff, infra_83_JLX_mem]
  exact T.coord_not_XL _ _

/-- The sample match of an `L`-chart point is in `emb[J]` exactly for the `X`-chart points: the
sample's chart-`X` points are the skeleton points of `emb[J]` (`chart_X`) and the match preserves the
`X`-chart predicate (`chartXM_emb`). -/
theorem Stage2Data83.kapL_X_iff (s2 : Stage2Data83 T n sd I)
    (s : {s : Finset I // s.Nonempty ∧ s.card ≤ arity83 n})
    (p : ↥(T.lcol.ch s.1.card.pred).H) :
    T.XL _ p ↔ ∃ j, Stage2Data83.kapL T sd s2 s p = sd.emb j := by
  have hspec : P.E.skeleton (Stage2Data83.kapL T sd s2 s p) = sd.g (s2.m s (T.lPt _ p)) :=
    Stage2Data83.kapL_spec T sd s2 s p
  unfold Template83Data.XL
  rw [← chartXM_emb P Pr (s2.m s) (T.lPt _ p), sd.chart_X]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j, P.E.skeleton.injective (hspec.trans hj.symm)⟩
  · rintro ⟨j, hj⟩
    exact ⟨j, by rw [← hj]; exact hspec⟩

/-- The sample match of a non-`X` `L`-chart point lies in the strip `W` (`W_cover`). -/
theorem Stage2Data83.kapL_W (s2 : Stage2Data83 T n sd I)
    (s : {s : Finset I // s.Nonempty ∧ s.card ≤ arity83 n})
    (p : ↥(T.lcol.ch s.1.card.pred).H) (hp : ¬ T.XL _ p) :
    Stage2Data83.kapL T sd s2 s p ∈ sd.W := by
  rcases sd.W_cover (Stage2Data83.kapL T sd s2 s p) with ⟨j, hj⟩ | hW
  · exact absurd ((Stage2Data83.kapL_X_iff T sd s2 s p).2 ⟨j, hj.symm⟩) hp
  · exact hW

/-- **(3f.10) The matched positions respect the cut (proved).** Paper: the recorded comparisons. Let
`(A, Aᶜ)` be the gap of the sample (`W_gap`: `emb[A] < W < emb[Aᶜ]`). A matched `X`-chart position below
`W_H` goes to `emb[A]`, one above `W_H` to `emb[Aᶜ]`; a matched `W_H` position goes to `W`. Uses the
`W`-coordinate `(i, 2)`, `i ∈ s`, of the hull of `s` (`thetaM 2`: an `L`-chart point that is not an
`X`-chart point), which is comparable with the position at the support `s` itself, and
`infra_83_kapL_strictMono`; the chart sort of the match is preserved (`chartXM_emb`). -/
theorem infra_83_match_cut [Nonempty I] (s2 : Stage2Data83 T n sd I) (A : Set sd.J)
    (hAW : ∀ y ∈ sd.W, (∀ a ∈ A, sd.emb a < y) ∧ ∀ b, b ∉ A → y < sd.emb b)
    (r : RepL83 T n I) :
    (T.JLinj I r.1.1 r.2 ∈ T.JLX I →
      ((∀ w ∈ (T.JLX I)ᶜ, T.JLinj I r.1.1 r.2 < w) →
        ∃ j ∈ A, Stage2Data83.kapL T sd s2 (smallSup83 n r.1.1 r.1.2) r.2 = sd.emb j) ∧
      ((∀ w ∈ (T.JLX I)ᶜ, w < T.JLinj I r.1.1 r.2) →
        ∃ j, j ∉ A ∧ Stage2Data83.kapL T sd s2 (smallSup83 n r.1.1 r.1.2) r.2 = sd.emb j)) ∧
    (T.JLinj I r.1.1 r.2 ∉ T.JLX I →
      Stage2Data83.kapL T sd s2 (smallSup83 n r.1.1 r.1.2) r.2 ∈ sd.W) := by
  rcases r with ⟨⟨s, hs⟩, p⟩
  -- the `W`-point of the same support
  let q : ↥(T.lcol.ch s.1.card.pred).H := (T.lcol.ch _).j ⟨0, Nat.succ_pos _⟩
  have hqW : T.JLinj I s q ∈ (T.JLX I)ᶜ := by
    rw [Set.mem_compl_iff, infra_83_JLX_mem]
    exact T.coord_not_XL _ _
  have hyW : Stage2Data83.kapL T sd s2 (smallSup83 n s hs) q ∈ sd.W :=
    Stage2Data83.kapL_W T sd s2 (smallSup83 n s hs) q (T.coord_not_XL _ _)
  have hlt := infra_83_kapL_strictMono T sd s2 (smallSup83 n s hs)
  refine ⟨fun hmem => ⟨fun hlow => ?_, fun hup => ?_⟩, fun hnm => ?_⟩
  · obtain ⟨j, hj⟩ := (Stage2Data83.kapL_X_iff T sd s2 (smallSup83 n s hs) p).1
      ((infra_83_JLX_mem T I s p).1 hmem)
    have hpq : p < q := (OCol83.iota (OCol83.phiH T.lcol.h I)
      (OCol83.phiH_comp T.lcol.h T.lcol.hcomp I) (OCol83.phiH_id T.lcol.h T.lcol.hid I) s).lt_iff_lt.1
      (hlow _ hqW)
    have h1 := hlt hpq
    rw [hj] at h1
    refine ⟨j, ?_, hj⟩
    by_contra hjA
    exact lt_asymm h1 ((hAW _ hyW).2 j hjA)
  · obtain ⟨j, hj⟩ := (Stage2Data83.kapL_X_iff T sd s2 (smallSup83 n s hs) p).1
      ((infra_83_JLX_mem T I s p).1 hmem)
    have hqp : q < p := (OCol83.iota (OCol83.phiH T.lcol.h I)
      (OCol83.phiH_comp T.lcol.h T.lcol.hcomp I) (OCol83.phiH_id T.lcol.h T.lcol.hid I) s).lt_iff_lt.1
      (hup _ hqW)
    have h1 := hlt hqp
    rw [hj] at h1
    refine ⟨j, fun hjA => ?_, hj⟩
    exact lt_asymm h1 ((hAW _ hyW).1 j hjA)
  · exact Stage2Data83.kapL_W T sd s2 (smallSup83 n s hs) p (fun h => hnm ((infra_83_JLX_mem T I s p).2 h))

/-- **(3f.11) The order-theoretic joint extension (proved).** Paper: "Extend the partial matches to
embeddings of the entire orders `J_H`, `W_H` into the respective sample orders. In a recursion of at
most `λ` steps, each next position specifies an order pattern over at most `λ` earlier positions, and
sample order saturation realizes it." Pure order theory. `Jp = emb[A] + W + emb[Aᶜ]` with `(A, Aᶜ)` a
`κ`-gap of the `κ`-saturated `J` and `W` a convex `κ`-saturated strip; `Q` is an order of size `< κ`
with a convex region `Qᶜ` (`W_H`), `D ⊆ Q` the matched positions, `f : D → Jp` strictly monotone with
`f[D ∩ Xs] ⊆ emb[A]` below `Qᶜ`, `⊆ emb[Aᶜ]` above it, and `f[D ∩ Qᶜ] ⊆ W`. Then `f` extends to
`g : Q ↪o Jp` with `g[Xs] ⊆ emb[J]`, `g[Xsᶜ] ⊆ W`. Proof: `Q = Low + Qᶜ + Up`; the three pieces extend
into `emb[A]`, `W`, `emb[Aᶜ]` by `OrderSat83.extend_orderEmbedding_linear` (`emb[A]`, `emb[Aᶜ]` are
`κ`-saturated: `IsGap`, `OrderSaturated`), and the three maps glue. -/
theorem infra_83_joint_extension_abstract {κ : Cardinal.{u}} {J Jp Q : Type u} [LinearOrder J]
    [LinearOrder Jp] [LinearOrder Q] (hJsat : OrderSat83.OrderSaturated κ J)
    (emb : J ↪o Jp) (W : Set Jp) (hWsat : OrderSat83.OrderSaturated κ W)
    (hWconv : IsConvexRegion W) (hcover : ∀ y, y ∈ W ∨ y ∈ Set.range emb)
    (A : Set J) (hA : OrderSat83.IsGap κ A)
    (hAW : ∀ y ∈ W, (∀ a ∈ A, emb a < y) ∧ ∀ b, b ∉ A → y < emb b)
    (hQ : #Q < κ) (Xs : Set Q) (hXs : IsConvexRegion Xsᶜ) (hne : Xsᶜ.Nonempty)
    (D : Set Q) (f : D → Jp) (hf : StrictMono f)
    (hfX : ∀ d : D, d.1 ∈ Xs → f d ∈ Set.range emb) (hfW : ∀ d : D, d.1 ∉ Xs → f d ∈ W)
    (hlow : ∀ d : D, d.1 ∈ Xs → (∀ w ∈ Xsᶜ, d.1 < w) → ∃ j ∈ A, f d = emb j)
    (hup : ∀ d : D, d.1 ∈ Xs → (∀ w ∈ Xsᶜ, w < d.1) → ∃ j, j ∉ A ∧ f d = emb j) :
    ∃ g : Q ↪o Jp, (∀ d : D, g d = f d) ∧ (∀ x ∈ Xs, g x ∈ Set.range emb) ∧
      ∀ x, x ∉ Xs → g x ∈ W := by
  classical
  have hκ0 : (0 : Cardinal) < κ := lt_of_le_of_lt zero_le hQ
  obtain ⟨w0, hw0⟩ := hne
  -- the three pieces `Low`, `Xsᶜ`, `Up` of `Q`
  let Low : Set Q := {x | x ∈ Xs ∧ ∀ w ∈ Xsᶜ, x < w}
  let Up : Set Q := {x | x ∈ Xs ∧ ∀ w ∈ Xsᶜ, w < x}
  have hcls : ∀ x ∈ Xs, x ∈ Low ∨ x ∈ Up := by
    intro x hx
    have hx' : x ∉ Xsᶜ := fun h => h hx
    by_cases h : ∃ w ∈ Xsᶜ, w < x
    · right
      obtain ⟨w, hw, hwx⟩ := h
      refine ⟨hx, fun w' hw' => ?_⟩
      by_contra hle
      exact hx' (hXs w hw w' hw' x hwx.le (not_lt.mp hle))
    · left
      simp only [not_exists, not_and, not_lt] at h
      exact ⟨hx, fun w hw => lt_of_le_of_ne (h w hw) (fun e => hx' (e ▸ hw))⟩
  -- saturation of `A`, `Aᶜ`
  have satA : OrderSat83.OrderSaturated κ A := by
    intro S T hS hT hST
    have hST' : ∀ a ∈ Subtype.val '' S, ∀ b ∈ Subtype.val '' T, a < b := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact hST a ha b hb
    by_cases hTe : T.Nonempty
    · obtain ⟨x, hx1, hx2⟩ := hJsat _ _ (lt_of_le_of_lt Cardinal.mk_image_le hS)
        (lt_of_le_of_lt Cardinal.mk_image_le hT) hST'
      obtain ⟨t, ht⟩ := hTe
      have hxA : x ∈ A := hA.1 (hx2 _ ⟨t, ht, rfl⟩).le t.2
      exact ⟨⟨x, hxA⟩, fun a ha => hx1 _ ⟨a, ha, rfl⟩, fun b hb => hx2 _ ⟨b, hb, rfl⟩⟩
    · obtain ⟨a, haA, hsa⟩ := hA.2.1 (Subtype.val '' S) (by rintro _ ⟨s, _, rfl⟩; exact s.2)
        (lt_of_le_of_lt Cardinal.mk_image_le hS)
      exact ⟨⟨a, haA⟩, fun s hs => hsa _ ⟨s, hs, rfl⟩, fun b hb => (hTe ⟨b, hb⟩).elim⟩
  have satB : OrderSat83.OrderSaturated κ (Aᶜ : Set J) := by
    intro S T hS hT hST
    have hST' : ∀ a ∈ Subtype.val '' S, ∀ b ∈ Subtype.val '' T, a < b := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact hST a ha b hb
    by_cases hSe : S.Nonempty
    · obtain ⟨x, hx1, hx2⟩ := hJsat _ _ (lt_of_le_of_lt Cardinal.mk_image_le hS)
        (lt_of_le_of_lt Cardinal.mk_image_le hT) hST'
      obtain ⟨t, ht⟩ := hSe
      have hxA : x ∉ A := fun hx => t.2 (hA.1 (hx1 _ ⟨t, ht, rfl⟩).le hx)
      exact ⟨⟨x, hxA⟩, fun a ha => hx1 _ ⟨a, ha, rfl⟩, fun b hb => hx2 _ ⟨b, hb, rfl⟩⟩
    · obtain ⟨b, hbA, hbs⟩ := hA.2.2 (Subtype.val '' T) (by rintro _ ⟨s, _, rfl⟩; exact s.2)
        (lt_of_le_of_lt Cardinal.mk_image_le hT)
      exact ⟨⟨b, hbA⟩, fun a ha => (hSe ⟨a, ha⟩).elim, fun s hs => hbs _ ⟨s, hs, rfl⟩⟩
  -- the three partial maps
  have hcardsub : ∀ S : Set Q, #S < κ := fun S => lt_of_le_of_lt (Cardinal.mk_set_le _) hQ
  -- low
  let DL : Set Low := {x | x.1 ∈ D}
  have hl : ∀ d : DL, ∃ j : A, f ⟨d.1.1, d.2⟩ = emb j.1 := fun d => by
    obtain ⟨j, hj, e⟩ := hlow ⟨d.1.1, d.2⟩ d.1.2.1 d.1.2.2
    exact ⟨⟨j, hj⟩, e⟩
  choose jA hjA using hl
  have hmA : StrictMono jA := fun d d' hdd => by
    have h1 : f ⟨d.1.1, d.2⟩ < f ⟨d'.1.1, d'.2⟩ := hf (show (⟨d.1.1, d.2⟩ : D) < ⟨d'.1.1, d'.2⟩ from hdd)
    rw [hjA d, hjA d'] at h1
    exact emb.lt_iff_lt.1 h1
  obtain ⟨gA, hgA⟩ := OrderSat83.extend_orderEmbedding_linear satA (hcardsub Low) DL
    (OrderEmbedding.ofStrictMono jA hmA)
  -- up
  let DU : Set Up := {x | x.1 ∈ D}
  have hu : ∀ d : DU, ∃ j : (Aᶜ : Set J), f ⟨d.1.1, d.2⟩ = emb j.1 := fun d => by
    obtain ⟨j, hj, e⟩ := hup ⟨d.1.1, d.2⟩ d.1.2.1 d.1.2.2
    exact ⟨⟨j, hj⟩, e⟩
  choose jU hjU using hu
  have hmU : StrictMono jU := fun d d' hdd => by
    have h1 : f ⟨d.1.1, d.2⟩ < f ⟨d'.1.1, d'.2⟩ := hf (show (⟨d.1.1, d.2⟩ : D) < ⟨d'.1.1, d'.2⟩ from hdd)
    rw [hjU d, hjU d'] at h1
    exact emb.lt_iff_lt.1 h1
  obtain ⟨gU, hgU⟩ := OrderSat83.extend_orderEmbedding_linear satB (hcardsub Up) DU
    (OrderEmbedding.ofStrictMono jU hmU)
  -- the strip
  let DW : Set (Xsᶜ : Set Q) := {x | x.1 ∈ D}
  have hw : ∀ d : DW, ∃ y : W, f ⟨d.1.1, d.2⟩ = y.1 := fun d =>
    ⟨⟨f ⟨d.1.1, d.2⟩, hfW ⟨d.1.1, d.2⟩ d.1.2⟩, rfl⟩
  choose jW hjW using hw
  have hmW : StrictMono jW := fun d d' hdd => by
    have h1 : f ⟨d.1.1, d.2⟩ < f ⟨d'.1.1, d'.2⟩ := hf (show (⟨d.1.1, d.2⟩ : D) < ⟨d'.1.1, d'.2⟩ from hdd)
    rw [hjW d, hjW d'] at h1
    exact h1
  obtain ⟨gW, hgW⟩ := OrderSat83.extend_orderEmbedding_linear hWsat (hcardsub (Xsᶜ)) DW
    (OrderEmbedding.ofStrictMono jW hmW)
  -- gluing
  obtain ⟨y0, -⟩ := hWsat ∅ ∅ (by simpa using hκ0) (by simpa using hκ0) (by simp)
  let g : Q → Jp := fun x =>
    if h : x ∈ Low then emb (gA ⟨x, h⟩).1
    else if h' : x ∈ (Xsᶜ : Set Q) then (gW ⟨x, h'⟩).1
    else if h'' : x ∈ Up then emb (gU ⟨x, h''⟩).1 else y0.1
  have hXin : ∀ x : Q, x ∉ (Xsᶜ : Set Q) → x ∈ Xs := fun x h => by simpa using h
  have hgL : ∀ x (h : x ∈ Low), g x = emb (gA ⟨x, h⟩).1 := fun x h => by simp [g, h]
  have hgW' : ∀ x (h : x ∈ (Xsᶜ : Set Q)), g x = (gW ⟨x, h⟩).1 := fun x h => by
    have : x ∉ Low := fun hl => h hl.1
    simp only [g, dite_eq_right_of_eq_false (eq_false this), dite_eq_left_of_eq_true (eq_true h)]
  have hgU' : ∀ x (h : x ∈ Up), g x = emb (gU ⟨x, h⟩).1 := fun x h => by
    have h1 : x ∉ Low := fun hl => lt_asymm (hl.2 w0 hw0) (h.2 w0 hw0)
    have h2 : x ∉ (Xsᶜ : Set Q) := fun hx => hx h.1
    simp only [g, dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2),
      dite_eq_left_of_eq_true (eq_true h)]
  have hlowW : ∀ x ∈ Low, ∀ y ∈ (Xsᶜ : Set Q), x < y := fun x hx y hy => hx.2 y hy
  have hWup : ∀ x ∈ Up, ∀ y ∈ (Xsᶜ : Set Q), y < x := fun x hx y hy => hx.2 y hy
  have hAemb : ∀ (a : A) (b : (Aᶜ : Set J)), emb a.1 < emb b.1 := fun a b =>
    emb.lt_iff_lt.2 (lt_of_not_ge fun hba => b.2 (hA.1 hba a.2))
  have hmono : StrictMono g := by
    intro x y hxy
    by_cases hxL : x ∈ Low <;> by_cases hyL : y ∈ Low
    · rw [hgL x hxL, hgL y hyL]
      exact emb.lt_iff_lt.2 (gA.lt_iff_lt.2 (show (⟨x, hxL⟩ : Low) < ⟨y, hyL⟩ from hxy))
    · -- x low, y not low
      by_cases hyW : y ∈ (Xsᶜ : Set Q)
      · rw [hgL x hxL, hgW' y hyW]
        exact (hAW _ (gW ⟨y, hyW⟩).2).1 _ (gA ⟨x, hxL⟩).2
      · have hyU : y ∈ Up := by
            exact (hcls y (hXin y hyW)).resolve_left hyL
        rw [hgL x hxL, hgU' y hyU]
        exact hAemb _ _
    · -- x not low, y low : impossible
      exfalso
      by_cases hxW : x ∈ (Xsᶜ : Set Q)
      · exact lt_asymm hxy (hlowW y hyL x hxW)
      · have hxU : x ∈ Up := (hcls x (hXin x hxW)).resolve_left hxL
        have := hlowW y hyL w0 hw0
        exact lt_asymm (lt_trans hxy this) (hWup x hxU w0 hw0)
    · by_cases hxW : x ∈ (Xsᶜ : Set Q) <;> by_cases hyW : y ∈ (Xsᶜ : Set Q)
      · rw [hgW' x hxW, hgW' y hyW]
        exact gW.lt_iff_lt.2 (show (⟨x, hxW⟩ : (Xsᶜ : Set Q)) < ⟨y, hyW⟩ from hxy)
      · have hyU : y ∈ Up := (hcls y (hXin y hyW)).resolve_left hyL
        rw [hgW' x hxW, hgU' y hyU]
        exact (hAW _ (gW ⟨x, hxW⟩).2).2 _ (gU ⟨y, hyU⟩).2
      · exfalso
        have hxU : x ∈ Up := (hcls x (hXin x hxW)).resolve_left hxL
        exact lt_asymm hxy (lt_trans (hWup x hxU y hyW) hxy |> fun _ => hWup x hxU y hyW)
      · have hxU : x ∈ Up := (hcls x (hXin x hxW)).resolve_left hxL
        have hyU : y ∈ Up := (hcls y (hXin y hyW)).resolve_left hyL
        rw [hgU' x hxU, hgU' y hyU]
        exact emb.lt_iff_lt.2 (gU.lt_iff_lt.2 (show (⟨x, hxU⟩ : Up) < ⟨y, hyU⟩ from hxy))
  refine ⟨OrderEmbedding.ofStrictMono g hmono, fun d => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · show g d.1 = f d
    rcases em (d.1 ∈ Xs) with hX | hX
    · rcases hcls d.1 hX with hL | hU
      · rw [hgL _ hL]
        have := hgA (⟨⟨d.1, hL⟩, d.2⟩ : DL)
        rw [show (gA ⟨d.1, hL⟩) = jA ⟨⟨d.1, hL⟩, d.2⟩ from this]
        exact (hjA ⟨⟨d.1, hL⟩, d.2⟩).symm
      · rw [hgU' _ hU]
        have := hgU (⟨⟨d.1, hU⟩, d.2⟩ : DU)
        rw [show (gU ⟨d.1, hU⟩) = jU ⟨⟨d.1, hU⟩, d.2⟩ from this]
        exact (hjU ⟨⟨d.1, hU⟩, d.2⟩).symm
    · rw [hgW' _ hX]
      have := hgW (⟨⟨d.1, hX⟩, d.2⟩ : DW)
      rw [show (gW ⟨d.1, hX⟩) = jW ⟨⟨d.1, hX⟩, d.2⟩ from this]
      exact (hjW ⟨⟨d.1, hX⟩, d.2⟩).symm
  · show g x ∈ Set.range emb
    rcases hcls x hx with hL | hU
    · rw [hgL _ hL]; exact ⟨_, rfl⟩
    · rw [hgU' _ hU]; exact ⟨_, rfl⟩
  · show g x ∈ W
    rw [hgW' x hx]; exact (gW ⟨x, hx⟩).2

/-- **(3f.12) The joint extension `e_L : J^L_I ↪o J⁺` (proved).** From the matched positions
(`kapL`, strictly monotone and compatible: 3f.2, 3f.3, 3f.9), their respect of the cut (3f.10), the
convexity of `W_H` (3f.6), and the abstract extension (3f.11) with `Q = J^L_I`, `Xs = J^L_X`,
`D` the matched positions. `#J^L_I < λ` (`infra_83_JL_card_lt`). -/
theorem infra_83_joint_extension [Nonempty I] (s2 : Stage2Data83 T n sd I) (hI : #I ∈ P.eligible)
    (hlam : #I < lam) :
    ∃ eL : T.JL I ↪o sd.Jp,
      (∀ r : RepL83 T n I, eL (T.JLinj I r.1.1 r.2) =
        Stage2Data83.kapL T sd s2 (smallSup83 n r.1.1 r.1.2) r.2) ∧
      (∀ x ∈ T.JLX I, eL x ∈ Set.range sd.emb) ∧ ∀ x, x ∉ T.JLX I → eL x ∈ sd.W := by
  classical
  obtain ⟨A, hA, hAW⟩ := sd.W_gap
  let ρ : RepL83 T n I → T.JL I := fun r => T.JLinj I r.1.1 r.2
  let kR : RepL83 T n I → sd.Jp := fun r =>
    Stage2Data83.kapL T sd s2 (smallSup83 n r.1.1 r.1.2) r.2
  have hle : ∀ r r', ρ r ≤ ρ r' ↔ kR r ≤ kR r' := fun r r' => infra_83_kapL_le_iff T sd s2 r r'
  let D : Set (T.JL I) := Set.range ρ
  let f : D → sd.Jp := fun z => kR (Classical.choose z.2)
  have hfz : ∀ z : D, ρ (Classical.choose z.2) = z := fun z => Classical.choose_spec z.2
  have hfr : ∀ (z : D) (r : RepL83 T n I), ρ r = z → f z = kR r := by
    intro z r hr
    have h1 : ρ (Classical.choose z.2) = ρ r := (hfz z).trans hr.symm
    exact le_antisymm ((hle _ _).1 h1.le) ((hle _ _).1 h1.ge)
  have hf : StrictMono f := by
    intro z z' hzz
    have e1 := hfr z _ (hfz z)
    have e2 := hfr z' _ (hfz z')
    have hlt : ρ (Classical.choose z.2) < ρ (Classical.choose z'.2) := by
      rw [hfz z, hfz z']; exact hzz
    rw [e1, e2]
    refine lt_of_le_of_ne ((hle _ _).1 hlt.le) fun heq => ?_
    exact absurd ((hle _ _).2 heq.ge) (not_le.2 hlt)
  have hXmem : ∀ r : RepL83 T n I, ρ r ∈ T.JLX I ↔ T.XL _ r.2 := fun r =>
    infra_83_JLX_mem T I r.1.1 r.2
  obtain ⟨g, hg, hgX, hgW⟩ := infra_83_joint_extension_abstract (κ := lam) sd.J_sat sd.emb sd.W
    sd.W_sat sd.W_convex (fun y => (sd.W_cover y).symm) A hA hAW
    (infra_83_JL_card_lt T hI hlam) (T.JLX I) (infra_83_JLW_convex T I)
    (infra_83_JLW_nonempty T I) D f hf
    (fun d hd => by
      obtain ⟨r, hr⟩ := d.2
      have : f d = kR r := hfr d r hr
      rw [this]
      have hX : T.XL _ r.2 := (hXmem r).1 (by rw [show ρ r = d.1 from hr]; exact hd)
      obtain ⟨j, hj⟩ := (Stage2Data83.kapL_X_iff T sd s2 (smallSup83 n r.1.1 r.1.2) r.2).1 hX
      exact ⟨j, hj.symm⟩)
    (fun d hd => by
      obtain ⟨r, hr⟩ := d.2
      have : f d = kR r := hfr d r hr
      rw [this]
      have hX : ¬ T.XL _ r.2 := fun h => hd ((show ρ r = d.1 from hr) ▸ (hXmem r).2 h)
      exact Stage2Data83.kapL_W T sd s2 (smallSup83 n r.1.1 r.1.2) r.2 hX)
    (fun d hd hlow => by
      obtain ⟨r, hr⟩ := d.2
      have : f d = kR r := hfr d r hr
      rw [this]
      have hmem : T.JLinj I r.1.1 r.2 ∈ T.JLX I := by
        show ρ r ∈ T.JLX I
        rw [show ρ r = d.1 from hr]; exact hd
      have hl' : ∀ w ∈ (T.JLX I)ᶜ, T.JLinj I r.1.1 r.2 < w := by
        intro w hw
        have := hlow w hw
        rw [← show ρ r = d.1 from hr] at this
        exact this
      exact (infra_83_match_cut T sd s2 A hAW r).1 hmem |>.1 hl')
    (fun d hd hup => by
      obtain ⟨r, hr⟩ := d.2
      have : f d = kR r := hfr d r hr
      rw [this]
      have hmem : T.JLinj I r.1.1 r.2 ∈ T.JLX I := by
        show ρ r ∈ T.JLX I
        rw [show ρ r = d.1 from hr]; exact hd
      have hu' : ∀ w ∈ (T.JLX I)ᶜ, w < T.JLinj I r.1.1 r.2 := by
        intro w hw
        have := hup w hw
        rw [← show ρ r = d.1 from hr] at this
        exact this
      exact (infra_83_match_cut T sd s2 A hAW r).1 hmem |>.2 hu')
  refine ⟨g, fun r => ?_, hgX, hgW⟩
  have := hg ⟨ρ r, ⟨r, rfl⟩⟩
  exact this.trans (hfr ⟨ρ r, ⟨r, rfl⟩⟩ r rfl)

/-- **(3f.15b) The `X`-piece in `L_k` through the chart embedding (proved).** `X_H = F(J_H) ⊆ L_H =
F(J_H + W_H)`: the `L`-chart image of the `L`-hull element of `η_k x` is `F(ι_k)` of the `X`-chart image
of `x`. Both sides are `τ`-embeddings `X_k → F(H^L_k)` which agree on the chart points (`hι`), and `X_k`
is generated from its chart points by labels (`Lab83.exists_label_value`, as in `Stage2Data83.match_val`),
on which the two agree by the label clause of `XLLink0` (`xFun = lLabFun` on `X`-chart tuples). -/
theorem infra_83_X_to_L_eps
    (ι : ∀ k, ↥(T.xcol.ch k).H ↪o ↥(T.lcol.ch k).H)
    (hι : ∀ k p, (T.lcol.ch k).ε (yHull83 P Pr T.hc T.hcoh T.hY k (T.η.app k (T.xPt k p))) =
      P.E.skeleton (ι k p))
    (k : ℕ) (x : (T.FX.obj k).carrier) :
    (T.lcol.ch k).ε (yHull83 P Pr T.hc T.hcoh T.hY k (T.η.app k x)) =
      P.E.map (ι k) ((T.xcol.ch k).ε x) := by
  have hXL : XLLink0 P.E Pr.n (Hull83.witB T.hc k).M := by
    obtain ⟨Z, Jy, -, -, -, -, e₀, gy, -, -, -, -, -, -, -, -, ⟨-, hXL⟩⟩ := (Hull83.witB T.hc k).mem.2
    exact hXL
  obtain ⟨m', a, p, -, hx⟩ := Lab83.exists_label_value (E := P.E) ((T.xcol.ch k).ε x)
  have hmem : ∀ i, T.η.app _ (T.xPt _ (p i)) ∈ xSortSet83 P Pr T.hc T.hcoh T.hY k :=
    fun i => (T.hηr _ _).1 ⟨_, rfl⟩
  obtain ⟨y, hyv, hyx⟩ := yPieces83_xFun_mem P Pr T.hc T.hcoh T.hY k a
    (fun i => T.η.app _ (T.xPt _ (p i))) hmem
  obtain ⟨x', rfl⟩ := (T.hηr _ _).2 hyx
  have hx' : (T.xcol.ch k).ε x' = (T.xcol.ch k).ε x := by
    rw [← hx]
    refine ((T.xcol.facts _).2.2.2 a (fun i => T.xPt _ (p i)) x' hyv).trans ?_
    congr 1
    funext i
    exact T.xPt_eps _ (p i)
  have hxx : x' = x := (T.xcol.ch _).ε.injective hx'
  subst hxx
  set ys : Fin m' → Hull83.Hull (L := LS83.pairLangM3 P.E Pr.n) (Hull83.witB T.hc k).v :=
    fun i => yHull83 P Pr T.hc T.hcoh T.hY _ (T.η.app _ (T.xPt _ (p i))) with hys
  have h1 : yHull83 P Pr T.hc T.hcoh T.hY _ (T.η.app _ x') =
      xFun P.E Pr.n (Sum.inl (Sum.inr a)) ys := by
    apply Hull83.hullVal_injective (L := LS83.pairLangM3 P.E Pr.n) (Hull83.witB T.hc k).v
    have := xFun_emb P Pr (Hull83.hullEmb (L := LS83.pairLangM3 P.E Pr.n) (Hull83.witB T.hc k).v)
      (Sum.inl (Sum.inr a)) ys
    simp only [Hull83.hullEmb_apply, hys, hullVal_yHull83] at this ⊢
    rw [this, hyv]
  have h2 : xFun P.E Pr.n (Sum.inl (Sum.inr a)) ys = lLabFun P.E Pr.n a ys := by
    apply Hull83.hullVal_injective (L := LS83.pairLangM3 P.E Pr.n) (Hull83.witB T.hc k).v
    have e1 := xFun_emb P Pr (Hull83.hullEmb (L := LS83.pairLangM3 P.E Pr.n) (Hull83.witB T.hc k).v)
      (Sum.inl (Sum.inr a)) ys
    have e2 : Hull83.hullVal (L := LS83.pairLangM3 P.E Pr.n) (Hull83.witB T.hc k).v
        (lLabFun P.E Pr.n a ys) = lLabFun P.E Pr.n a
          (fun i => Hull83.hullVal (L := LS83.pairLangM3 P.E Pr.n) (Hull83.witB T.hc k).v (ys i)) :=
      (Hull83.hullEmb (L := LS83.pairLangM3 P.E Pr.n) (Hull83.witB T.hc k).v).map_fun
        (show (LS83.pairLangM3 P.E Pr.n).Functions m' from Sum.inl (Sum.inr a)) ys
    simp only [Hull83.hullEmb_apply] at e1
    rw [e1, e2]
    exact hXL.2.2.1 a _ (fun i => by
      show chartXM P.E Pr.n (Hull83.hullVal (L := LS83.pairLangM3 P.E Pr.n)
        (Hull83.witB T.hc k).v (yHull83 P Pr T.hc T.hcoh T.hY _ (T.η.app _ (T.xPt _ (p i)))))
      rw [hullVal_yHull83]
      exact T.chartX_xPt _ (p i))
  rw [h1, h2, (T.lcol.facts k).2.2.2 a ys _ rfl]
  rw [← hx, ← Lab83.labFun_map]
  congr 1
  funext i
  rw [P.E.skeleton_natural]
  exact hι _ (p i)


/-- **Stage 3j: the joint extension with its `X`-part.** `e_L : J^L_I ↪o J⁺` (all of `J_H + W_H`),
the order embedding `ι : J_H ↪o J^L_X` of the `X`-chart orders, and `e₀ : J_H ↪o J` with
`emb ∘ e₀ = e_L ∘ ι` (the paper's "`e₀` embeds `X_H` into `X`"), matching the hull match of stage 2 on
all positions of supports of at most `n + 2` indices: for every such support `s` and every element
`x` of the `X`-piece `X'_{|s|-1}`, the hull element of `x` goes under the sample match `m_s` and `g` to
`F(emb ∘ e₀ ∘ ι_s)(ε_s x)`. Replaces `Stage3bData83` (an `e₀` extended by `J`-saturation alone need not
respect the cut of `W_H`). -/
structure Stage3jData83 (n : ℕ) {lam : Cardinal.{u}}
    (sd : SampleData83 P Pr T.c (arity83 n) lam) (I : Type u) [LinearOrder I] [Nonempty I]
    (s2 : Stage2Data83 T n sd I) where
  eL : T.JL I ↪o sd.Jp
  ιI : T.JH I ↪o T.JL I
  e0 : T.JH I ↪o sd.J
  hιX : ∀ x, ιI x ∈ T.JLX I
  hsq : ∀ x, eL (ιI x) = sd.emb (e0 x)
  hW : ∀ x, x ∉ T.JLX I → eL x ∈ sd.W
  hmatch : ∀ (s : Finset I) (hs : s.Nonempty) (hq : s.card ≤ n + 2)
      (x : (T.FX.obj s.card.pred).carrier),
    ∃ hh : Hull83.Hull (L := LS83.pairLangM3 P.E Pr.n) (Hull83.witB T.hc s.card.pred).v,
      Hull83.hullVal (L := LS83.pairLangM3 P.E Pr.n) (Hull83.witB T.hc s.card.pred).v hh =
        yPieceVal83 P Pr T.hc T.hcoh T.hY s.card.pred (T.η.app s.card.pred x) ∧
      sd.g (s2.m ⟨s, hs, hq.trans (by unfold arity83; omega)⟩ hh) =
        P.E.map (((T.JHinj I ⟨s, hs⟩).trans e0).trans sd.emb) ((T.xcol.ch s.card.pred).ε x)
  /-- `ι_I` is compatible with the chart maps: for the support `s`, the `L`-chart image of the `L`-hull element
  of `η_k x`, moved by `F(JLinj_s)`, is `F(ι_I)` of the `X`-chart image of `x` moved by `F(JHinj_s)`
  (`infra_83_X_to_L_eps` and `infra_83_X_to_L_colimit`); used for `ψY` on the `X`-part. -/
  hιε : ∀ (s : OCol83.Idx I) (x : (T.FX.obj s.1.card.pred).carrier),
    P.E.map (T.JLinj I s) ((T.lcol.ch s.1.card.pred).ε
      (yHull83 P Pr T.hc T.hcoh T.hY _ (T.η.app s.1.card.pred x))) =
    P.E.map ιI (P.E.map (T.JHinj I s) ((T.xcol.ch s.1.card.pred).ε x))
  /-- **`e_L` agrees with the `L`-match `κ^L_s` on every position of a support of at most `n + 2`
  indices** (the `hpos` clause of the joint extension): `e_L (JLinj_s p) = κ^L_s p`. -/
  hposL : ∀ r : RepL83 T n I, eL (T.JLinj I r.1.1 r.2) =
    Stage2Data83.kapL T sd s2 (smallSup83 n r.1.1 r.1.2) r.2

/-- **(3f.13) Stage 3j (proved).** From the joint extension (3f.12), the `X ⊆ L` colimit map (3f.7), the
`X`-match `κ^L_s ∘ ι = emb ∘ κ_s` (3f.4) and `Stage2Data83.match_val`: `e₀` is read off `e_L` and `ι`
(`emb` is injective and `e_L[J^L_X] ⊆ emb[J]`). Supersedes `infra_83_stage3b_X_part`. -/
theorem infra_83_stage3j_joint [Nonempty I] (s2 : Stage2Data83 T n sd I) (hI : #I ∈ P.eligible)
    (hlam : #I < lam) : Nonempty (Stage3jData83 T n sd I s2) := by
  obtain ⟨eL, hpos, hX, hW⟩ := infra_83_joint_extension T sd s2 hI hlam
  obtain ⟨ι, hι, hιh⟩ := infra_83_X_to_L_chart T
  obtain ⟨ιI, hιi, hιX⟩ := infra_83_X_to_L_colimit T ι hι hιh I
  choose e0f he0f using fun x => hX (ιI x) (hιX x)
  let e0 : T.JH I ↪o sd.J := OrderEmbedding.ofStrictMono e0f (fun a b h =>
    sd.emb.lt_iff_lt.1 (by
      rw [he0f a, he0f b]
      exact eL.lt_iff_lt.2 (ιI.lt_iff_lt.2 h)))
  have he0 : ∀ r : Rep83 T n I, e0 (T.JHinj I r.1.1 r.2) =
      Stage2Data83.kap T sd s2 (smallSup83 n r.1.1 r.1.2) r.2 := fun r => by
    apply sd.emb.injective
    show sd.emb (e0f _) = _
    rw [he0f, hιi, hpos ⟨r.1, ι _ r.2⟩]
    exact infra_83_kapL_X T sd s2 ι hι (smallSup83 n r.1.1 r.1.2) r.2
  refine ⟨⟨eL, ιI, e0, hιX, fun x => (he0f x).symm, hW, fun s hs hq x => ?_, fun s x => ?_, hpos⟩⟩
  · exact ⟨yHull83 P Pr T.hc T.hcoh T.hY _ (T.η.app _ x), hullVal_yHull83 P Pr T.hc T.hcoh T.hY _ _,
      Stage2Data83.match_val T sd s2 e0 he0 ⟨s, hs⟩ hq x⟩
  · rw [infra_83_X_to_L_eps T ι hι _ x]
    have h1 := congrArg (fun φ => φ ((T.xcol.ch s.1.card.pred).ε x)) (P.E.map_comp (ι _) (T.JLinj I s))
    have h2 := congrArg (fun φ => φ ((T.xcol.ch s.1.card.pred).ε x)) (P.E.map_comp (T.JHinj I s) ιI)
    simp only [Language.Embedding.comp_apply] at h1 h2
    rw [← h1, ← h2]
    have hs' : (ι s.1.card.pred).trans (T.JLinj I s) = (T.JHinj I s).trans ιI := by
      ext y; exact (hιi s y).symm
    rw [hs']

/-- **(3f.15a) `Y_H ⊆ L_H`: the hull map `Y_k → L_k` is a natural family of strong embeddings (proved).**
Paper: "`Y_H ≃ F(Z_H)`, `L_H = F(J_H + W_H)`", "Proposition 6.15 ... puts `Y` over `X` into `L`".
The `Y`-piece `Y_k` is the sublanguage hull of the `Y`-coordinates, the `L`-piece `L_k` the full-language
hull (`yHull83`: the `Y`-hull element read in the `L`-hull); `yHull83` is a `τ`-embedding natural in `k`
(`yHull83_map`), and strong because `Y_k` and `L_k` both embed strongly in the common
`F(J⁺)` of the `S2` witness (`hY`, `hL`, `YSampleLike`, `LSampleLike`) and `K` is coherent (this is `Hull83.subLangChain`: the sublanguage hull into the `L`-hull of the `Y`-coordinates, then
into the full `L`-hull, strong by `HullStrong`/`SubHullStrong` and natural by `subBundle_tp`). -/
theorem infra_83_YL_hom :
    ∃ ηYL : EM83.PiecesHom (yPieces83 P Pr T.hc T.hcoh T.hY) (LPieces83 P Pr T.hc T.hcoh T.hL),
      ∀ k z, ηYL.app k z = yHull83 P Pr T.hc T.hcoh T.hY k z :=
  ⟨Hull83.subLangChain (psiM P.E Pr.n)
      ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))) T.hc T.hcoh
      (fun i : Fin 2 => i.castSucc) T.hY T.hL, fun k z => rfl⟩

end Stage3F
end AEC
