module

public import AEC.Section8.Lemma83Stages12

@[expose] public section

/-!
# Lemma 8.3, stage 3, sub-stage (3b): the `X`-part `J₀, ψ, e₀`

Paper (proof of Lemma 8.3, "Bounded horizontal arity", p. 63): "The specified positions match those
representing an actual tuple `u_*` ... Extend the partial matches to embeddings of the entire orders
`J_H`, `W_H` into the respective sample orders. In a recursion of at most `λ` steps, each next
position specifies an order pattern over at most `λ` earlier positions, and sample order saturation
realizes it. The initial partial maps are order embeddings by the recorded comparisons."

This file does the `X`-part (`J_H`, the `X`-chart order of the template hull, `X_H = F(J_H)`). The
template's `X`-pieces are `F(H_k)` for the chart orders `H_k` (`XColimit83`), and `J_H = Col_I` is
their directed colimit over the supports `s ⊆ I`. The hull match of stage (2) sends the chart-`X`
points of the hull piece of every support `s` of at most `q = arity83 n` indices to chart-`X` points
of the sample, i.e. to skeleton points `skeleton (emb j)` of the base order `J ⊆ Jp`
(`SampleData83.chart_X`), preserving the chart order (`SampleData83.chart_lt`) and the `X`-labels
(`SampleData83.X_lab`). Two supports of at most `n + 2` indices have union of at most `q` indices,
so on the positions of supports `≤ n + 2` the matches glue to a strictly monotone partial map
`Col_I ⊇ D₀ → J` ("positions representing an element use a fixed finite number of indices"), which
saturation of `J` extends to `e₀ : Col_I ↪o J` (`OrderSat83.extend_strictMono_linear`; `#Col_I ≤ #I`).
-/

universe u

open Cardinal FirstOrder FirstOrder.Language

namespace AEC

variable {K : AbstractElementaryClass.{u}}

section HullEl
variable (P : SingleModelData K) (Pr : StationaryPrescription K oneVertexShape P.scheme)
  {c : (m : ℕ) → 0 < m → Hull83.TpColorB (LS83.pairLangM3 P.E Pr.n) 3 m}
  (hc : ∀ (n : ℕ) (κ : Cardinal.{u}),
    Hull83.Joint (Hull83.TpSampleB (fun N _ => pairMAdmittedS2 P.E Pr.n N) 3) n c κ)
  (hcoh : ∀ {m m' : ℕ} (hm' : 0 < m') (hm : 0 < m) (f : Fin m' ↪o Fin m),
    c m' hm' = Hull83.tpResB 3 f (c m hm))
  (hY : Hull83.SubHullStrong (psiM P.E Pr.n)
    ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K)))
    (fun N _ => pairMAdmittedS2 P.E Pr.n N))

/-- The element of the full `L₃`-hull of the bundle `k` determined by an element of the
`Y`-piece `Y_k` (the sublanguage hull of the `Y`-coordinates). -/
noncomputable def yHull83 (k : ℕ) (z : ((yPieces83 P Pr hc hcoh hY).obj k).carrier) :
    Hull83.Hull (L := LS83.pairLangM3 P.E Pr.n) (Hull83.witB hc k).v :=
  Hull83.hullMap (L := LS83.pairLangM3 P.E Pr.n) (Prod.map id (fun i : Fin 2 => i.castSucc)) rfl
    (Hull83.subToHull (psiM P.E Pr.n) ((Hull83.witB hc k).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc)) z)

theorem hullVal_yHull83 (k : ℕ) (z : ((yPieces83 P Pr hc hcoh hY).obj k).carrier) :
    Hull83.hullVal (L := LS83.pairLangM3 P.E Pr.n) (Hull83.witB hc k).v (yHull83 P Pr hc hcoh hY k z) =
      yPieceVal83 P Pr hc hcoh hY k z := by
  unfold yHull83
  rw [Hull83.hullVal_hullMap, ← Hull83.hullVal_out]
  exact Hull83.hullVal_subToHull (psiM P.E Pr.n) ((Hull83.witB hc k).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc)) z

theorem yHull83_map {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1))
    (z : ((yPieces83 P Pr hc hcoh hY).obj k).carrier) :
    Hull83.hullMapEmb (L := LS83.pairLangM3 P.E Pr.n) (Prod.map e id)
      (Hull83.tpPieceB_tp hc hcoh e) (yHull83 P Pr hc hcoh hY k z) =
    yHull83 P Pr hc hcoh hY l ((yPieces83 P Pr hc hcoh hY).map e z) := by
  obtain ⟨f, hf⟩ := yPieces83_map_emb P Pr hc hcoh hY e
  unfold yHull83
  rw [Hull83.hullMapEmb_apply]
  have hA := Hull83.subToHull_hullMap' (psiM P.E Pr.n) (L := LS83.pairLangM3 P.E Pr.n)
    (v := (Hull83.witB hc l).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc))
    (v' := (Hull83.witB hc k).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc))
    (Prod.map e id) (Hull83.subBundle_tp hc hcoh (fun i : Fin 2 => i.castSucc) e) z
  have hB : (yPieces83 P Pr hc hcoh hY).map e z = @Hull83.hullMap (LS83.pairLangM2 P.E Pr.n) _ _
      ((psiM P.E Pr.n).reduct _) ((psiM P.E Pr.n).reduct _) _ _ _ _ (Prod.map e id)
      (Hull83.tpCode_reduct' (psiM P.E Pr.n) (Hull83.subBundle_tp hc hcoh (fun i : Fin 2 => i.castSucc) e)) z := rfl
  rw [hB, hA]
  exact (Hull83.hullMap_comp (Prod.map id (fun i : Fin 2 => i.castSucc)) (Prod.map e id) rfl
      (Hull83.tpPieceB_tp hc hcoh e) (Hull83.subBundle_tp hc hcoh (fun i : Fin 2 => i.castSucc) e) _).trans
    (Hull83.hullMap_comp (Prod.map e id) (Prod.map id (fun i : Fin 2 => i.castSucc))
      (Hull83.subBundle_tp hc hcoh (fun i : Fin 2 => i.castSucc) e) rfl
      (Hull83.subBundle_tp hc hcoh (fun i : Fin 2 => i.castSucc) e) _).symm

theorem chartXM_emb {A B : Type u} [(LS83.pairLangM3 P.E Pr.n).Structure A]
    [(LS83.pairLangM3 P.E Pr.n).Structure B] (f : A ↪[LS83.pairLangM3 P.E Pr.n] B) (a : A) :
    chartXM P.E Pr.n (f a) ↔ chartXM P.E Pr.n a := by
  have h := f.map_rel (Sum.inr (Sum.inl ⟨⟨0⟩, rfl⟩) : (LS83.pairLangM3 P.E Pr.n).Relations 1) ![a]
  have h2 : (⇑f ∘ ![a]) = ![f a] := by funext i; fin_cases i; rfl
  rw [h2] at h
  exact h

theorem chartLtXM_emb {A B : Type u} [(LS83.pairLangM3 P.E Pr.n).Structure A]
    [(LS83.pairLangM3 P.E Pr.n).Structure B] (f : A ↪[LS83.pairLangM3 P.E Pr.n] B) (a b : A) :
    chartLtXM P.E Pr.n (f a) (f b) ↔ chartLtXM P.E Pr.n a b := by
  have h := f.map_rel (Sum.inr (Sum.inr ⟨⟨0⟩, rfl⟩) : (LS83.pairLangM3 P.E Pr.n).Relations 2) ![a, b]
  have h2 : (⇑f ∘ ![a, b]) = ![f a, f b] := by funext i; fin_cases i <;> rfl
  rw [h2] at h
  exact h

theorem xFun_emb {A B : Type u} [(LS83.pairLangM3 P.E Pr.n).Structure A]
    [(LS83.pairLangM3 P.E Pr.n).Structure B] (f : A ↪[LS83.pairLangM3 P.E Pr.n] B) {k : ℕ}
    (a : (LS83.pairLangR P.E).Functions k) (x : Fin k → A) :
    f (xFun P.E Pr.n a x) = xFun P.E Pr.n a (fun i => f (x i)) :=
  f.map_fun (((psiM P.E Pr.n).comp (chiM P.E Pr.n)).onFunction a) x

end HullEl

section Stage3X

variable {P : SingleModelData K} {Pr : StationaryPrescription K oneVertexShape P.scheme}
  {X Y : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
    P.scheme.Object #I hI}
  {incl : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
    SystemArrow K oneVertexShape (P.scheme.asSystem hI (X I hI)) (P.scheme.asSystem hI (Y I hI))}
  {mk : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
    Fin Pr.n → Occurrence K oneVertexShape (P.scheme.asSystem hI (Y I hI))}

variable (T : Template83Data P Pr X Y incl mk)

/-- **The type-level `X`-colimit data of the template** (sub-plan 3a): the charts, chart facts and
colimit data of the `X`-pieces `T.FX`, chosen once. -/
noncomputable def Template83Data.xcol : XColimit83 P Pr T.hc T.hcoh T.hY T.FX T.η T.dX :=
  (infra_83_XH_colimit_dataT P Pr T.hc T.hcoh T.hY T.hθ T.hρ T.FX T.η T.hηr T.dX T.hvals).some

/-- **`J_H` at the level `I`**: the directed colimit of the `X`-chart orders `H_{|s|-1}` over the
finite supports `s ⊆ I`. -/
abbrev Template83Data.JH (I : Type u) [LinearOrder I] : Type u :=
  OCol83.Col (OCol83.phiH T.xcol.h I) (OCol83.phiH_comp T.xcol.h T.xcol.hcomp I)

noncomputable instance (I : Type u) [LinearOrder I] : LinearOrder (T.JH I) :=
  OCol83.instLinearOrderCol _ (OCol83.phiH_comp T.xcol.h T.xcol.hcomp I)

/-- **The colimit injection of a support** `ι_s : H_{|s|-1} ↪o J_H`. -/
noncomputable abbrev Template83Data.JHinj (T : Template83Data P Pr X Y incl mk) (I : Type u) [LinearOrder I] (s : OCol83.Idx I) :=
  OCol83.iota (OCol83.phiH T.xcol.h I) (OCol83.phiH_comp T.xcol.h T.xcol.hcomp I)
    (OCol83.phiH_id T.xcol.h T.xcol.hid I) s

/-- The `X`-piece element whose chart image is the skeleton point `p`. -/
noncomputable def Template83Data.xPt (k : ℕ) (p : ↥(T.xcol.ch k).H) : (T.FX.obj k).carrier :=
  Function.surjInv (T.xcol.ch k).bij.2 (P.E.skeleton p)

theorem Template83Data.xPt_eps (k : ℕ) (p : ↥(T.xcol.ch k).H) :
    (T.xcol.ch k).ε (T.xPt k p) = P.E.skeleton p :=
  Function.surjInv_eq (T.xcol.ch k).bij.2 _

theorem Template83Data.chartX_xPt (k : ℕ) (p : ↥(T.xcol.ch k).H) :
    chartXM (M := (Hull83.witB T.hc k).M) P.E Pr.n
      (yPieceVal83 P Pr T.hc T.hcoh T.hY k (T.η.app k (T.xPt k p))) :=
  ((T.xcol.facts k).2.1 _).1 ⟨p, T.xPt_eps k p⟩

theorem Template83Data.xPt_map (k l : ℕ) (e : Fin (k + 1) ↪o Fin (l + 1)) (p : ↥(T.xcol.ch k).H) :
    T.xPt l (T.xcol.h e p) = T.FX.map e (T.xPt k p) := by
  apply (T.xcol.ch l).ε.injective
  rw [T.xPt_eps, T.xcol.hnat, T.xPt_eps, P.E.skeleton_natural]


variable {n : ℕ} {lam : Cardinal.{u}} (sd : SampleData83 P Pr T.c (arity83 n) lam)
  {I : Type u} [LinearOrder I]

/-- The sample point matched to the chart point `p` of the support `s`: the stage-2 hull match of
the hull element of the `Y`-piece image of `p`. -/
noncomputable def Stage2Data83.valN (s2 : Stage2Data83 T n sd I) (s : {s : Finset I // s.Nonempty ∧ s.card ≤ arity83 n})
    (p : ↥(T.xcol.ch s.1.card.pred).H) : sd.N :=
  s2.m s (yHull83 P Pr T.hc T.hcoh T.hY _ (T.η.app _ (T.xPt _ p)))

theorem Stage2Data83.valN_chart (s2 : Stage2Data83 T n sd I) (s : {s : Finset I // s.Nonempty ∧ s.card ≤ arity83 n})
    (p : ↥(T.xcol.ch s.1.card.pred).H) :
    ∃ j : sd.J, P.E.skeleton (sd.emb j) = sd.g (Stage2Data83.valN T sd s2 s p) := by
  refine (sd.chart_X _).1 ?_
  refine (chartXM_emb P Pr (s2.m s) _).2 ?_
  refine (chartXM_emb P Pr (Hull83.hullEmb (L := LS83.pairLangM3 P.E Pr.n) _) _).1 ?_
  show chartXM P.E Pr.n (Hull83.hullVal (L := LS83.pairLangM3 P.E Pr.n) _ _)
  rw [hullVal_yHull83]
  exact T.chartX_xPt _ p


/-- The sample `J`-point matched to the chart point `p` of the support `s`. -/
noncomputable def Stage2Data83.kap (s2 : Stage2Data83 T n sd I)
    (s : {s : Finset I // s.Nonempty ∧ s.card ≤ arity83 n})
    (p : ↥(T.xcol.ch s.1.card.pred).H) : sd.J :=
  (Stage2Data83.valN_chart T sd s2 s p).choose

theorem Stage2Data83.kap_spec (s2 : Stage2Data83 T n sd I)
    (s : {s : Finset I // s.Nonempty ∧ s.card ≤ arity83 n})
    (p : ↥(T.xcol.ch s.1.card.pred).H) :
    P.E.skeleton (sd.emb (Stage2Data83.kap T sd s2 s p)) = sd.g (Stage2Data83.valN T sd s2 s p) :=
  (Stage2Data83.valN_chart T sd s2 s p).choose_spec

theorem SampleData83.skel_emb_inj {c' : (m : ℕ) → 0 < m → Hull83.TpColorB (LS83.pairLangM3 P.E Pr.n) 3 m}
    {q : ℕ} {lam' : Cardinal.{u}} (sd : SampleData83 P Pr c' q lam') {j j' : sd.J}
    (h : P.E.skeleton (sd.emb j) = P.E.skeleton (sd.emb j')) : j = j' :=
  sd.emb.injective (P.E.skeleton.injective h)

theorem Stage2Data83.kap_strictMono (s2 : Stage2Data83 T n sd I)
    (s : {s : Finset I // s.Nonempty ∧ s.card ≤ arity83 n}) :
    StrictMono (Stage2Data83.kap T sd s2 s) := by
  intro p p' hpp
  have h1 := ((T.xcol.facts _).2.2.1 (T.xPt _ p) (T.xPt _ p') p p' (T.xPt_eps _ p)
    (T.xPt_eps _ p')).1 hpp
  have h2 : chartLtXM P.E Pr.n (Stage2Data83.valN T sd s2 s p)
      (Stage2Data83.valN T sd s2 s p') := by
    refine (chartLtXM_emb P Pr (s2.m s) _ _).2 ?_
    refine (chartLtXM_emb P Pr (Hull83.hullEmb (L := LS83.pairLangM3 P.E Pr.n) _) _ _).1 ?_
    show chartLtXM P.E Pr.n (Hull83.hullVal (L := LS83.pairLangM3 P.E Pr.n) _ _)
      (Hull83.hullVal (L := LS83.pairLangM3 P.E Pr.n) _ _)
    rw [hullVal_yHull83, hullVal_yHull83]
    exact h1
  obtain ⟨j, j', hjj, hj, hj'⟩ := (sd.chart_lt _ _).1 h2
  have e1 := sd.skel_emb_inj (hj.trans (Stage2Data83.kap_spec T sd s2 s p).symm)
  have e2 := sd.skel_emb_inj (hj'.trans (Stage2Data83.kap_spec T sd s2 s p').symm)
  rw [← e1, ← e2]
  exact hjj


theorem Stage2Data83.valN_compat (s2 : Stage2Data83 T n sd I)
    {s t : {s : Finset I // s.Nonempty ∧ s.card ≤ arity83 n}} (h : s.1 ⊆ t.1)
    (p : ↥(T.xcol.ch s.1.card.pred).H) :
    Stage2Data83.valN T sd s2 t (T.xcol.h (placeSucc h s.2.1 t.2.1) p) =
      Stage2Data83.valN T sd s2 s p := by
  have hc := congrArg (fun f => f (yHull83 P Pr T.hc T.hcoh T.hY _ (T.η.app _ (T.xPt _ p)))) (s2.compat h)
  simp only [Language.Embedding.comp_apply] at hc
  unfold Stage2Data83.valN
  rw [T.xPt_map, ← hc, yHull83_map]
  congr 2
  exact congrArg (fun f => f (T.xPt _ p)) (T.η.natural (placeSucc h s.2.1 t.2.1))

theorem Stage2Data83.kap_compat (s2 : Stage2Data83 T n sd I)
    {s t : {s : Finset I // s.Nonempty ∧ s.card ≤ arity83 n}} (h : s.1 ⊆ t.1)
    (p : ↥(T.xcol.ch s.1.card.pred).H) :
    Stage2Data83.kap T sd s2 t (T.xcol.h (placeSucc h s.2.1 t.2.1) p) =
      Stage2Data83.kap T sd s2 s p := by
  apply sd.skel_emb_inj
  rw [Stage2Data83.kap_spec, Stage2Data83.kap_spec, Stage2Data83.valN_compat]


/-- A support of at most `n + 2` indices, as a support of at most `arity83 n` indices. -/
abbrev smallSup83 (n : ℕ) (s : OCol83.Idx I) (hs : s.1.card ≤ n + 2) :
    {s : Finset I // s.Nonempty ∧ s.card ≤ arity83 n} :=
  ⟨s.1, s.2, hs.trans (by unfold arity83; omega)⟩

/-- Representatives of the points of `J_H` given by supports of at most `n + 2` indices. -/
abbrev Rep83 (n : ℕ) (I : Type u) [LinearOrder I] :=
  Σ s : {s : OCol83.Idx I // s.1.card ≤ n + 2}, ↥(T.xcol.ch s.1.1.card.pred).H

theorem Stage2Data83.kap_le_iff [Nonempty I] (s2 : Stage2Data83 T n sd I)
    (r r' : Rep83 T n I) :
    T.JHinj I r.1.1 r.2 ≤ T.JHinj I r'.1.1 r'.2 ↔
      Stage2Data83.kap T sd s2 (smallSup83 n r.1.1 r.1.2) r.2 ≤
        Stage2Data83.kap T sd s2 (smallSup83 n r'.1.1 r'.1.2) r'.2 := by
  obtain ⟨⟨s, hs⟩, p⟩ := r
  obtain ⟨⟨t, ht⟩, p'⟩ := r'
  let u : OCol83.Idx I := OCol83.up s t
  have hsu : s.1 ⊆ u.1 := Finset.subset_union_left
  have htu : t.1 ⊆ u.1 := Finset.subset_union_right
  have hu : u.1.card ≤ arity83 n := by
    refine (Finset.card_union_le _ _).trans ?_
    unfold arity83; omega
  let uS : {s : Finset I // s.Nonempty ∧ s.card ≤ arity83 n} := ⟨u.1, u.2, hu⟩
  have h1 := OCol83.leS_iff (OCol83.phiH T.xcol.h I) (OCol83.phiH_comp T.xcol.h T.xcol.hcomp I)
    (a := (⟨s, p⟩ : Σ s : OCol83.Idx I, ↥(T.xcol.ch s.1.card.pred).H))
    (b := (⟨t, p'⟩ : Σ s : OCol83.Idx I, ↥(T.xcol.ch s.1.card.pred).H)) (u := u) hsu htu
  have h2 := (Stage2Data83.kap_strictMono T sd s2 uS).le_iff_le (a := T.xcol.h (placeSucc hsu s.2 u.2) p)
    (b := T.xcol.h (placeSucc htu t.2 u.2) p')
  have h3 := Stage2Data83.kap_compat T sd s2 (s := smallSup83 n s hs) (t := uS) hsu p
  have h4 := Stage2Data83.kap_compat T sd s2 (s := smallSup83 n t ht) (t := uS) htu p'
  show OCol83.leS _ (⟨s, p⟩ : Σ s : OCol83.Idx I, ↥(T.xcol.ch s.1.card.pred).H) ⟨t, p'⟩ ↔ _
  rw [h1, ← h3, ← h4]
  exact h2.symm


theorem Template83Data.card_JH_lt [Nonempty I] (hI : #I ∈ P.eligible) (hlam : #I < lam) :
    #(T.JH I) < lam := by
  have h1 : #(T.JH I) ≤ #(Finset I) * ls K := T.xcol.cd.hcard I
  have hinf : Infinite I := Cardinal.infinite_iff.2 (P.aleph0_le hI)
  rw [Cardinal.mk_finset_of_infinite] at h1
  have h2 : #I * ls K ≤ #I * #I := mul_le_mul' le_rfl (P.ls_lt hI).le
  rw [Cardinal.mul_eq_self (P.aleph0_le hI)] at h2
  exact lt_of_le_of_lt (h1.trans h2) hlam

theorem Stage2Data83.exists_e0 [Nonempty I] (s2 : Stage2Data83 T n sd I)
    (hI : #I ∈ P.eligible) (hlam : #I < lam) :
    ∃ e0 : T.JH I ↪o sd.J, ∀ r : Rep83 T n I,
      e0 (T.JHinj I r.1.1 r.2) =
        Stage2Data83.kap T sd s2 (smallSup83 n r.1.1 r.1.2) r.2 := by
  classical
  let ρ : Rep83 T n I → T.JH I := fun r => T.JHinj I r.1.1 r.2
  let kR : Rep83 T n I → sd.J := fun r =>
    Stage2Data83.kap T sd s2 (smallSup83 n r.1.1 r.1.2) r.2
  have hle : ∀ r r', ρ r ≤ ρ r' ↔ kR r ≤ kR r' := fun r r' => Stage2Data83.kap_le_iff T sd s2 r r'
  let D : Set (T.JH I) := Set.range ρ
  let f : D → sd.J := fun z => kR (Classical.choose z.2)
  have hfz : ∀ z : D, ρ (Classical.choose z.2) = z := fun z => Classical.choose_spec z.2
  have hfr : ∀ (z : D) (r : Rep83 T n I), ρ r = z → f z = kR r := by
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
  obtain ⟨g, hg, hgf⟩ := OrderSat83.extend_strictMono_linear sd.J_sat
    (T.card_JH_lt hI hlam) D f hf
  refine ⟨OrderEmbedding.ofStrictMono g hg, fun r => ?_⟩
  show g (ρ r) = kR r
  have := hgf ⟨ρ r, ⟨r, rfl⟩⟩
  exact this.trans (hfr ⟨ρ r, ⟨r, rfl⟩⟩ r rfl)


theorem Stage2Data83.match_val [Nonempty I] (s2 : Stage2Data83 T n sd I) (e0 : T.JH I ↪o sd.J)
    (he0 : ∀ r : Rep83 T n I, e0 (T.JHinj I r.1.1 r.2) =
      Stage2Data83.kap T sd s2 (smallSup83 n r.1.1 r.1.2) r.2)
    (s : OCol83.Idx I) (hs : s.1.card ≤ n + 2) (x : (T.FX.obj s.1.card.pred).carrier) :
    sd.g (s2.m (smallSup83 n s hs) (yHull83 P Pr T.hc T.hcoh T.hY _ (T.η.app _ x))) =
      P.E.map (((T.JHinj I s).trans e0).trans sd.emb) ((T.xcol.ch s.1.card.pred).ε x) := by
  obtain ⟨m', a, p, -, hx⟩ := Lab83.exists_label_value (E := P.E) ((T.xcol.ch s.1.card.pred).ε x)
  have hmem : ∀ i, T.η.app _ (T.xPt _ (p i)) ∈ xSortSet83 P Pr T.hc T.hcoh T.hY s.1.card.pred :=
    fun i => (T.hηr _ _).1 ⟨_, rfl⟩
  obtain ⟨y, hyv, hyx⟩ := yPieces83_xFun_mem P Pr T.hc T.hcoh T.hY s.1.card.pred a
    (fun i => T.η.app _ (T.xPt _ (p i))) hmem
  obtain ⟨x', rfl⟩ := (T.hηr _ _).2 hyx
  have hx' : (T.xcol.ch s.1.card.pred).ε x' = (T.xcol.ch s.1.card.pred).ε x := by
    rw [← hx]
    refine ((T.xcol.facts _).2.2.2 a (fun i => T.xPt _ (p i)) x' hyv).trans ?_
    congr 1
    funext i
    exact T.xPt_eps _ (p i)
  have hxx : x' = x := (T.xcol.ch _).ε.injective hx'
  subst hxx
  have h1 : yHull83 P Pr T.hc T.hcoh T.hY _ (T.η.app _ x') =
      xFun P.E Pr.n (Sum.inl (Sum.inr a))
        (fun i => yHull83 P Pr T.hc T.hcoh T.hY _ (T.η.app _ (T.xPt _ (p i)))) := by
    apply Hull83.hullVal_injective (L := LS83.pairLangM3 P.E Pr.n) (Hull83.witB T.hc s.1.card.pred).v
    have := xFun_emb P Pr (Hull83.hullEmb (L := LS83.pairLangM3 P.E Pr.n) (Hull83.witB T.hc s.1.card.pred).v)
      (Sum.inl (Sum.inr a)) (fun i => yHull83 P Pr T.hc T.hcoh T.hY _ (T.η.app _ (T.xPt _ (p i))))
    simp only [Hull83.hullEmb_apply, hullVal_yHull83] at this ⊢
    rw [this, hyv]
  have h2 : s2.m (smallSup83 n s hs) (yHull83 P Pr T.hc T.hcoh T.hY s.1.card.pred
      (T.η.app s.1.card.pred x')) =
      xFun P.E Pr.n (Sum.inl (Sum.inr a))
        (fun i => Stage2Data83.valN T sd s2 (smallSup83 n s hs) (p i)) := by
    rw [h1]
    exact xFun_emb P Pr (s2.m (smallSup83 n s hs)) (Sum.inl (Sum.inr a)) _
  refine (congrArg sd.g h2).trans ?_
  rw [sd.X_lab _ _ (fun i => by
    rw [← Stage2Data83.kap_spec]
    exact ⟨P.E.skeleton _, P.E.skeleton_natural _ _⟩)]
  rw [← hx, ← Lab83.labFun_map]
  congr 1
  funext i
  rw [P.E.skeleton_natural]
  have h3 := he0 ⟨⟨s, hs⟩, p i⟩
  show sd.g _ = P.E.skeleton (sd.emb (e0 (T.JHinj I s (p i))))
  rw [h3]
  exact (Stage2Data83.kap_spec T sd s2 (smallSup83 n s hs) (p i)).symm


/-- **Stage 3b: the `X`-part.** The order embedding `e₀ : J_H ↪o J` of the colimit of the
template's `X`-chart orders into the sample's base order, matching the hull match of stage (2) on
all positions of supports of at most `n + 2` indices: for every such support `s` and every element
`x` of the `X`-piece `X'_{|s|-1}`, the hull element of `x` (the unique `hh` of the `Y`-language hull
with the value of `x`) goes under the sample match `m_s` and `g` to `F(emb ∘ e₀ ∘ ι_s)(ε_s x)`. -/
structure Stage3bData83 (n : ℕ) {lam : Cardinal.{u}}
    (sd : SampleData83 P Pr T.c (arity83 n) lam) (I : Type u) [LinearOrder I] [Nonempty I]
    (s2 : Stage2Data83 T n sd I) where
  e0 : T.JH I ↪o sd.J
  hmatch : ∀ (s : Finset I) (hs : s.Nonempty) (hq : s.card ≤ n + 2)
      (x : (T.FX.obj s.card.pred).carrier),
    ∃ hh : Hull83.Hull (L := LS83.pairLangM3 P.E Pr.n) (Hull83.witB T.hc s.card.pred).v,
      Hull83.hullVal (L := LS83.pairLangM3 P.E Pr.n) (Hull83.witB T.hc s.card.pred).v hh =
        yPieceVal83 P Pr T.hc T.hcoh T.hY s.card.pred (T.η.app s.card.pred x) ∧
      sd.g (s2.m ⟨s, hs, hq.trans (by unfold arity83; omega)⟩ hh) =
        P.E.map (((T.JHinj I ⟨s, hs⟩).trans e0).trans sd.emb) ((T.xcol.ch s.card.pred).ε x)

/-- **Stage 3b.** Paper: "Extend the partial matches to embeddings of the entire orders ...
The initial partial maps are order embeddings by the recorded comparisons." -/
theorem infra_83_stage3b_X_part (n : ℕ) {lam : Cardinal.{u}}
    (sd : SampleData83 P Pr T.c (arity83 n) lam) (I : Type u) [LinearOrder I] [Nonempty I]
    (hI : #I ∈ P.eligible) (hlam : #I < lam) (s2 : Stage2Data83 T n sd I) :
    Nonempty (Stage3bData83 T n sd I s2) := by
  obtain ⟨e0, he0⟩ := Stage2Data83.exists_e0 T sd s2 hI hlam
  refine ⟨⟨e0, fun s hs hq x => ⟨yHull83 P Pr T.hc T.hcoh T.hY _ (T.η.app _ x), ?_, ?_⟩⟩⟩
  · exact hullVal_yHull83 P Pr T.hc T.hcoh T.hY _ _
  · exact Stage2Data83.match_val T sd s2 e0 he0 ⟨s, hs⟩ hq x

end Stage3X
end AEC
