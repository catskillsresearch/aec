module

public import AEC.Section11.Claim1110
public import AEC.Section10.Results
public import AEC.Section10.infra_10_7_same_type
public import AEC.Section10.infra_10_7_known_product
public import AEC.Section11.infra_11_10_zero_card
public import AEC.Section11.infra_11_10_zk_fresh_indep
public import AEC.Section11.infra_11_10_zk_transport
public import AEC.Section11.infra_11_10_zk_glue

/-!
- result: Claim 11.10 (Uniqueness of finite fresh types), zero axes
- source: aec.tex:4486
- step: At zero axes this is the base-change calculation of Proposition 10.7.
- excerpt: Proof. At zero axes this is the base-change calculation of Proposition 10.7. Types in the pointed scheme over a whole pointed base are the underlying K-types: an amalgam or type identification over that base already fixes the point. All objects at the level have full P-rank by Corollary 10.10.
- reading: on zero axes a jointly fresh tuple is a list of distinct new basis elements of the
  root over `P(X_∅)`; it is independent over the whole pointed base `X_∅`, so by Proposition 10.7
  (at its sufficiently closed levels) it is a product of copies of `p^{X_∅}`; products over the
  base have one K-type. This stub states the K-type conclusion: a K-amalgam of the two roots over
  `X_∅` identifying the tuples.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Strong limits are closed under suprema of strictly increasing countable sequences. -/
theorem infra_11_10_strongLimit_sup (f : ℕ → Cardinal.{u}) (hf : ∀ n, (f n).IsStrongLimit) :
    (sSup (Set.range f)).IsStrongLimit := by
  have hle : ∀ n, f n ≤ sSup (Set.range f) := fun n =>
    le_csSup bddAbove_of_small (Set.mem_range_self n)
  refine ⟨fun h => (hf 0).ne_zero (le_antisymm ((hle 0).trans h.le) bot_le), fun x hx => ?_⟩
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (lt_csSup_iff bddAbove_of_small (Set.range_nonempty f)).1 hx
  exact ((hf n).isStrongPrelimit hn).trans_le (hle n)

/-- Claim 11.10's zero-axis levels: the strong-limit members of Proposition 10.7's class above a
threshold form an eligible subclass of the strong limits (Convention 5.3; aec.tex 4466
"at all sufficiently closed uniform levels µ"). -/
theorem infra_11_10_level_eligible {T1 : Set Cardinal.{u}} (M : Cardinal.{u})
    (hunb : ∀ κ : Cardinal.{u}, ∃ μ, κ ≤ μ ∧ μ ∈ T1 ∧ μ.IsStrongLimit)
    (hsup : CountablySupClosed T1) :
    EligibleSubclass {μ : Cardinal.{u} | μ.IsStrongLimit}
      {μ | μ ∈ T1 ∧ M < μ ∧ μ.IsStrongLimit} := by
  refine ⟨fun μ hμ => hμ.2.2, fun κ => ?_, ⟨fun f hf hs => ?_⟩⟩
  · obtain ⟨μ, hκμ, hμT, hsl⟩ := hunb (max κ (Order.succ M))
    exact ⟨μ, le_trans (le_max_left _ _) hκμ,
      hμT, lt_of_lt_of_le (Order.lt_succ _) (le_trans (le_max_right _ _) hκμ), hsl⟩
  · exact ⟨hsup.sup f (fun n => (hf n).1) hs,
      (hf 0).2.1.trans_le (le_csSup bddAbove_of_small (Set.mem_range_self 0)),
      infra_11_10_strongLimit_sup f (fun n => (hf n).2.2)⟩

theorem infra_11_10_zero_ktype (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass {μ : Cardinal.{u} | μ.IsStrongLimit} T ∧
      (∀ μ ∈ T, D.lam0 < μ) ∧
      ∀ μ ∈ T, n = 0 →
      ∀ (X Y0 Y1 : GeometricSystem K n L) (PX : X.IsPointed D) (P0 : Y0.IsPointed D)
        (P1 : Y1.IsPointed D),
        X.UniformAt μ → Y0.UniformAt μ → Y1.UniformAt μ →
        ∀ (f0 : GeometricArrow K X Y0) (f1 : GeometricArrow K X Y1),
          f0.IsPointed PX P0 → f1.IsPointed PX P1 →
          ∀ (k : ℕ) (labs : Fin k → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
            (b0 : ∀ i, (Y0.vertex (labs i)).carrier)
            (b1 : ∀ i, (Y1.vertex (labs i)).carrier),
            JointlyFreshIndexed f0 labs hlabs b0 →
            JointlyFreshIndexed f1 labs hlabs b1 →
            ∃ (N : Model K.τ) (h0 : ∀ t, Language.Embedding K.τ (Y0.vertex t).carrier N.carrier)
              (h1 : ∀ t, Language.Embedding K.τ (Y1.vertex t).carrier N.carrier),
              K.Mem N ∧ (∀ t, K.Strong (h0 t)) ∧ (∀ t, K.Strong (h1 t)) ∧
              (∀ t, (h0 t).comp (f0.onVertex t) = (h1 t).comp (f1.onVertex t)) ∧
              ∀ i, h0 (labs i) (b0 i) = h1 (labs i) (b1 i) := by
  classical
  obtain ⟨W, hW, hlev, hne, hT5, -, -, -, -, C, hPS, -⟩ := proposition_10_6 K D hD hD0
  obtain ⟨lam1, -, T1, hT1, hT1s, hst⟩ := infra_10_7_same_type K D hD hD0 hls0 W hW hlev hne C hT5
  obtain ⟨lam2, -, hkp⟩ := infra_10_7_known_product K D hD hD0 hls0 W hW hlev hne C hPS
  obtain ⟨lam3, -, hrc⟩ := infra_11_10_zero_card K D hD hD0 hls0
  refine ⟨{μ | μ ∈ T1 ∧ max lam1 (max lam2 lam3) < μ ∧ μ.IsStrongLimit},
    infra_11_10_level_eligible _ hT1.2 hT1s, ?_, ?_⟩
  · rintro μ ⟨hμT, -⟩
    exact hlev μ (hT1.1.mem hμT)
  rintro μ ⟨hμT, hΛμ, -⟩ rfl X Y0 Y1 PX P0 P1 hX hY0 hY1 f0 f1 hf0 hf1 k labs hlabs b0 b1 hfr0 hfr1
  have hμW : μ ∈ W.eligible := hT1.1.mem hμT
  have hl1 : lam1 < μ := lt_of_le_of_lt (le_max_left _ _) hΛμ
  have hl2 : lam2 < μ := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hΛμ
  have hl3 : lam3 < μ := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hΛμ
  have hcX := hrc μ hl3 X PX hX rfl ∅
  have hc0 := hrc μ hl3 Y0 P0 hY0 rfl ∅
  have hc1 := hrc μ hl3 Y1 P1 hY1 rfl ∅
  let B0 : PointedModel K D := ⟨X.vertex ∅, PX.copy ∅, PX.copy_strong ∅, PX.copy_delta ∅⟩
  obtain ⟨Xo, eX, heX⟩ := hPS.2.2.1 μ hμW B0 (X.inK ∅) hcX
  have hBL1 : C.IsLargeObject T1 lam1 (C.toPointed Xo) := ⟨μ, hμW, Xo, hμT, hl1.le, rfl⟩
  have hBL2 : C.IsLargeObject T1 lam2 (C.toPointed Xo) := ⟨μ, hμW, Xo, hμT, hl2.le, rfl⟩
  have hBm : K.Mem (C.toPointed Xo).M := (W.asSystem hμW Xo).inK PUnit.unit
  have hBc : Model.card (C.toPointed Xo).M = μ := W.vertex_card hμW Xo PUnit.unit
  obtain ⟨N₀, g₀, ys, hN₀, hg₀, hN₀c, hlen, hyr, hyp⟩ := hkp T1 (C.toPointed Xo) hBL2 hBm k
  have hsub : ∀ t : Finset (Fin 0), t ⊆ ∅ := fun t z _ => z.elim0
  have hXc : eX.symm.toEmbedding.comp (C.toPointed Xo).copy = PX.copy ∅ := by
    ext a
    show eX.symm (C.copy Xo a) = PX.copy ∅ a
    rw [← heX a]
    exact eX.symm_apply_apply _
  have side : ∀ (Y : GeometricSystem K 0 L) (PY : Y.IsPointed D) (f : GeometricArrow K X Y),
      f.IsPointed PX PY → Model.card (Y.vertex ∅) = μ →
      ∀ b : ∀ i, (Y.vertex (labs i)).carrier, JointlyFreshIndexed f labs hlabs b →
      ∃ (N' : Model K.τ) (h : Language.Embedding K.τ (Y.vertex ∅).carrier N'.carrier)
        (h₀ : Language.Embedding K.τ N₀.carrier N'.carrier),
        K.Mem N' ∧ K.Strong h ∧ K.Strong h₀ ∧
        (∀ x, h (f.onVertex ∅ x) = h₀ (g₀ (eX x))) ∧
        ∀ i : Fin k, h (Y.le (hsub (labs i)) (b i)) =
          h₀ (ys.get ⟨i, i.isLt.trans_eq hlen.symm⟩) := by
    intro Y PY f hf hcY b hfr
    obtain ⟨hpts, hind⟩ := infra_11_10_zk_fresh_indep K D hD hls0 X Y PX PY f hf k labs hlabs b hfr
    let g : Language.Embedding K.τ (C.toPointed Xo).M.carrier (Y.vertex ∅).carrier :=
      (f.onVertex ∅).comp eX.symm.toEmbedding
    have hgs : K.Strong g := K.strong_trans _ _
      (strong_of_equiv K eX.symm hBm) (f.onVertex_strong ∅)
    have hgc : g.comp (C.toPointed Xo).copy = PY.copy ∅ := by
      rw [← hf ∅, ← hXc]; rfl
    let xs := List.ofFn (fun i => Y.le (hsub (labs i)) (b i))
    obtain ⟨N', h, h₀, hN', hh, hh₀, hcomm, hmap⟩ := hst (C.toPointed Xo) (Y.vertex ∅) g hBL1 hBm
      (Y.inK ∅) hgs (hcY.trans hBc.symm) xs (by rw [hgc]; exact hpts)
      (fun F hF => by
        rw [hgc]
        have := hind (F.map eX.symm)
          (infra_11_10_zk_transport K D _ _ hBm eX.symm _ _ hXc F hF)
        have hm : ∀ l : List (C.toPointed Xo).M.carrier,
            l.map g = (l.map eX.symm).map (f.onVertex ∅) := fun l => by
          induction l with
          | nil => rfl
          | cons a l ih => exact congrArg _ ih
        rw [hm]; exact this)
      N₀ g₀ ys hN₀ hg₀ hN₀c (by simp [xs, hlen]) hyr hyp
    refine ⟨N', h, h₀, hN', hh, hh₀, fun x => ?_, fun i => ?_⟩
    · have := hcomm (eX x)
      have e : f.onVertex ∅ x = g (eX x) := by
        show _ = f.onVertex ∅ (eX.symm (eX x))
        rw [eX.symm_apply_apply]
      rw [e]; exact this
    · have h2 := congrArg (fun l => l[(i : ℕ)]?) hmap
      have hi : (i : ℕ) < ys.length := i.isLt.trans_eq hlen.symm
      simp only [xs, List.getElem?_map, List.getElem?_ofFn, List.getElem?_eq_getElem hi] at h2
      simpa [List.get_eq_getElem, eq_comm] using h2
  obtain ⟨N0', h0, h00, hN0', hh0, hh00, hx0, hb0⟩ := side Y0 P0 f0 hf0 hc0 b0 hfr0
  obtain ⟨N1', h1, h01, hN1', hh1, hh01, hx1, hb1⟩ := side Y1 P1 f1 hf1 hc1 b1 hfr1
  obtain ⟨N, m0, m1, c, hN, hm0, hm1, hg0, hg1⟩ := infra_11_10_zk_glue K μ (hPS.1 μ hμW)
    (hls0.trans (hlev μ hμW).le) N₀ (Y0.vertex ∅) (Y1.vertex ∅) N0' N1' h0 h00 h1 h01 hN₀
    (Y0.inK ∅) (Y1.inK ∅) hN0' hN1' hh0 hh00 hh1 hh01 (hN₀c.trans hBc) hc0 hc1
  refine ⟨N, fun t => m0.comp (Y0.le (hsub t)), fun t => m1.comp (Y1.le (hsub t)), hN,
    fun t => K.strong_trans _ _ (Y0.le_strong _) hm0,
    fun t => K.strong_trans _ _ (Y1.le_strong _) hm1, fun t => ?_, fun i => ?_⟩
  · ext x
    have e0 := congrArg (fun e => e x) (f0.comm (hsub t))
    have e1 := congrArg (fun e => e x) (f1.comm (hsub t))
    simp only [Language.Embedding.comp_apply] at e0 e1 ⊢
    rw [← e0, ← e1, hg0 _ _ (hx0 _), hg1 _ _ (hx1 _)]
  · simp only [Language.Embedding.comp_apply]
    rw [hg0 _ _ (hb0 i), hg1 _ _ (hb1 i)]

end
end AEC
