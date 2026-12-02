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

/-- **(3f.1) `X_H ⊆ L_H` on the chart orders (open).** Paper: "`X_H = F(J_H)`, `L_H = F(J_H + W_H)`",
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

/-- **(3f.2) `κ^L_s` is strictly monotone (open).** The `L`-chart order of the hull is preserved by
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

/-- **(3f.3) `κ^L_s` is compatible along `s ⊆ t` (open).** From the stage-2 `compat` and the
naturality `T.lcol.hnat` of the `L`-charts. -/
theorem infra_83_kapL_compat (s2 : Stage2Data83 T n sd I)
    {s t : {s : Finset I // s.Nonempty ∧ s.card ≤ arity83 n}} (h : s.1 ⊆ t.1)
    (p : ↥(T.lcol.ch s.1.card.pred).H) :
    Stage2Data83.kapL T sd s2 t (T.lcol.h (placeSucc h s.2.1 t.2.1) p) =
      Stage2Data83.kapL T sd s2 s p := by
  apply P.E.skeleton.injective
  rw [Stage2Data83.kapL_spec, Stage2Data83.kapL_spec, Stage2Data83.valNL_compat]

/-- **(3f.4) `κ^L_s` extends the `X`-match (open).** On the image of the `X`-chart orders,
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

end Stage3F
end AEC
