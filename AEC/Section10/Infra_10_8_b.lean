module

public import AEC.Section10.infra_10_8_defs
public import AEC.Section10.infra_10_6_pB_seed_lift
public import AEC.Section10.Infra_10_7_s0
public import AEC.Section10.Infra_10_6_b

@[expose] public section
/-! ### From infra_10_8_extract -/
section
/-!
- result: Lemma 10.8 (Anchoring a singleton type)
- source: source/openai-tex/build/sections/10-geometry.tex:405-408
- step: The approximation construction for Theorem 6.10 gives a list c = (c_i : i < β') of approximations in A that computes r by majority on all these tests. Freely lift the actual r to arbitrarily large eligible models containing A. Query matching over the fixed approximation list shows that these lifts compute exactly the same majority prescription.
- note: the names are a Lemma 6.9 approximation sequence (`exists_approximationSequence`) of
  `r = tp(a/M)` at query size τ = `prescriptionArity K` with `τ⁺` entries; Definition 6.8's
  exception bound is the majority prescription at `M`. For every strong map `f : M → B` into a
  model at a sufficiently closed level `≥ ‖M‖`, the mixed tied free lift of `r` along `f`
  (Theorem 6.10, `infra_78_tied_free_lift_mixed`) answers every test `Z ⊆ B` as the entries
  `f(c_i)` do, except on the exceptions of the moved test (`infra_78_move_query_mixed`).
- excerpt: The approximation construction for Theorem 6.10 gives a list $ c = (c_{i}: i < $ β') of approximations in A that computes r by majority on all these tests.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_10_8_prescription -/
section
/-!
- result: Lemma 10.8 (Anchoring a singleton type)
- source: source/openai-tex/build/sections/10-geometry.tex:384-386
- step: If A is a sufficiently closed pointed model and r is a nonalgebraic singleton type over A, a list c ⊆ A of length at most β can be named so that:
- excerpt: If A is a sufficiently closed pointed model and r is a nonalgebraic singleton type over A, a list c ⊆ A of length at most β can be named so that:
- note: (Dec 8, interpretation, NOT a repair) levels in an unbounded countably sup-closed class `T`
  ("sufficiently closed"); `r^B` is computed at `B`'s level (aec.tex 2802; 457): the uniqueness hosts
  `N1`, `N2` and the existence host have `B`'s size. The prescription is the explicit majority
  rule `MajorityPrescribed` (aec.tex: "The prescription is the value attained by all but the
  permitted number of entries in D^K(c_i, z), for each test z of arity at most τ") at the uniform
  testing arity τ = `prescriptionArity K` (the singleton comparison size). The names are a
  Lemma 6.9 approximation list of `r` (`infra_10_8_extract`); a larger matching `B` receives the
  mixed free lift of `r` along a name-preserving strong map (bounded-diagram homogeneity,
  `StabilizedTypeDiagram.exists_named_embedding`), a smaller one the restriction of `r`; nonalgebraicity
  is Lemma 10.1 through the countable fibres of the names; uniqueness is the singleton comparison
  bound (`infra_10_7_st_testing_level`) fed by query matching over the names.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_8_prescription (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (SD : StabilizedTypeDiagram K)
    {β lam : Cardinal.{u}} (hβ : aleph0 ≤ β) (hβ0 : D.lam0 ≤ β) (hlam : SD.t β ≤ lam) :
    ∃ τ : Cardinal.{u}, aleph0 ≤ τ ∧ τ < D.lam0 ∧ ∃ T : Set Cardinal.{u},
    (∀ κ : Cardinal.{u}, ∃ μ, κ ≤ μ ∧ μ ∈ T) ∧ CountablySupClosed T ∧ (∀ μ ∈ T, lam ≤ μ) ∧
    ∀ (A : PointedModel K D) (A' : Model K.τ)
      (gA : Language.Embedding K.τ A.M.carrier A'.carrier) (a : A'.carrier)
      (hA : K.Mem A.M) (hAcard : lam ≤ Model.card A.M) (hAT : Model.card A.M ∈ T),
      K.Mem A' → K.Strong gA → (∀ x, gA x ≠ a) →
      ∃ (ι : Type u) (c : ι → A.M.carrier) (hι : #(ι ⊕ D.M0.carrier) ≤ β),
        τ < #ι ∧
        -- (2) the prescription at `A` is `r = tp(a/A)`
        MajorityPrescribed K D.lam0 τ c gA a ∧
        -- (1) a unique nonalgebraic prescribed type over every matching `B`
        (∀ (B : PointedModel K D) (cB : ι → B.M.carrier) (hB : K.Mem B.M)
            (hBcard : lam ≤ Model.card B.M) (hBT : Model.card B.M ∈ T),
            SD.same hι hA hB (hlam.trans hAcard) (hlam.trans hBcard)
              (Sum.elim c A.copy) (Sum.elim cB B.copy) →
            (∃ (N : Model K.τ) (g : Language.Embedding K.τ B.M.carrier N.carrier) (b : N.carrier),
              K.Mem N ∧ Model.card N = Model.card B.M ∧ K.Strong g ∧ (∀ x, g x ≠ b) ∧
              MajorityPrescribed K D.lam0 τ cB g b) ∧
            (∀ (N : Model K.τ) (g : Language.Embedding K.τ B.M.carrier N.carrier) (b : N.carrier),
              K.Mem N → MajorityPrescribed K D.lam0 τ cB g b → ∀ x, g x ≠ b) ∧
            ∀ (N1 N2 : Model K.τ) (g1 : Language.Embedding K.τ B.M.carrier N1.carrier)
              (g2 : Language.Embedding K.τ B.M.carrier N2.carrier) (b1 : N1.carrier)
              (b2 : N2.carrier),
              K.Mem N1 → K.Mem N2 → Model.card N1 = Model.card B.M → Model.card N2 = Model.card B.M →
              K.Strong g1 → K.Strong g2 →
              MajorityPrescribed K D.lam0 τ cB g1 b1 → MajorityPrescribed K D.lam0 τ cB g2 b2 →
              ∃ (N : Model K.τ) (h1 : Language.Embedding K.τ N1.carrier N.carrier)
                (h2 : Language.Embedding K.τ N2.carrier N.carrier),
                K.Mem N ∧ K.Strong h1 ∧ K.Strong h2 ∧ Model.card N = Model.card B.M ∧
                h1 b1 = h2 b2 ∧ ∀ x, h1 (g1 x) = h2 (g2 x)) ∧
        -- (2) restriction along name-preserving arrows
        (∀ (B B' : PointedModel K D) (cB : ι → B.M.carrier) (cB' : ι → B'.M.carrier)
          (h : Language.Embedding K.τ B.M.carrier B'.M.carrier),
          Model.card B.M ∈ T → Model.card B'.M ∈ T →
          K.Strong h → h.comp B.copy = B'.copy → (∀ i, h (cB i) = cB' i) →
          ∀ (N : Model K.τ) (g : Language.Embedding K.τ B'.M.carrier N.carrier) (b : N.carrier),
            MajorityPrescribed K D.lam0 τ cB' g b → MajorityPrescribed K D.lam0 τ cB (g.comp h) b) ∧
        -- (2) free lifting: queries matching over the names get the same prescribed answers
        (∀ (B B' : PointedModel K D) (cB : ι → B.M.carrier) (cB' : ι → B'.M.carrier)
          (N N' : Model K.τ) (g : Language.Embedding K.τ B.M.carrier N.carrier)
          (g' : Language.Embedding K.τ B'.M.carrier N'.carrier) (b : N.carrier) (b' : N'.carrier),
          K.Mem B.M → K.Mem B'.M → K.Mem N → K.Mem N' →
          D.lam0 ≤ Model.card B.M → D.lam0 ≤ Model.card B'.M → K.Strong g → K.Strong g' →
          MajorityPrescribed K D.lam0 τ cB g b → MajorityPrescribed K D.lam0 τ cB' g' b' →
          ∀ (γ : Type u), #γ ≤ τ → ∀ (Z : γ → B.M.carrier) (Z' : γ → B'.M.carrier),
            (∀ i, JointAgree (singleModelData_of_categorical K).D D.lam0
              (fun _ : Fin 1 => cB i) (fun _ : Fin 1 => cB' i) Z Z') →
            JointAgree (singleModelData_of_categorical K).D D.lam0
              (fun _ : Fin 1 => b) (fun _ : Fin 1 => b') (g ∘ Z) (g' ∘ Z')) ∧
        -- (3) the named diagram recurs at arbitrarily large closed levels
        ∀ (κ : Cardinal.{u}), ∃ (B : PointedModel K D) (cB : ι → B.M.carrier)
          (hB : K.Mem B.M) (hBcard : lam ≤ Model.card B.M),
          Model.card B.M ∈ T ∧ κ ≤ Model.card B.M ∧
          SD.same hι hA hB (hlam.trans hAcard) (hlam.trans hBcard)
            (Sum.elim c A.copy) (Sum.elim cB B.copy) := by
  have infra_10_8_extract (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
      (lam0 : Cardinal.{u}) (hD0 : LamClosedLevel K lam0)
      (M : Model K.τ) (hM : K.Mem M) (μ : Cardinal.{u}) (hMc : Model.card M = μ)
      (hMl : LamClosedLevel K μ) (hlt : lam0 < μ)
      (A' : Model K.τ) (gA : Language.Embedding K.τ M.carrier A'.carrier) (a : A'.carrier)
      (hA' : K.Mem A') (hgA : K.Strong gA) :
      ∃ (ι : Type u) (c : ι → M.carrier), #ι = Order.succ (prescriptionArity K) ∧
        MajorityPrescribed K lam0 (prescriptionArity K) c gA a ∧
        ∀ (B : Model K.τ), K.Mem B → LamClosedLevel K (Model.card B) →
          Model.card M ≤ Model.card B →
          ∀ (f : Language.Embedding K.τ M.carrier B.carrier), K.Strong f →
            ∃ (N : Model K.τ) (g : Language.Embedding K.τ B.carrier N.carrier) (b : N.carrier),
              K.Mem N ∧ Model.card N = Model.card B ∧ K.Strong g ∧
              MajorityPrescribed K lam0 (prescriptionArity K) (fun i => f (c i)) g b := by
    classical
    -- the levels and the testing arity
    have hrecm : μ ∈ recursionClosedLevels (singleModelData_of_categorical K) aleph0 :=
      (hMl.2.2.1 aleph0 le_rfl hMl.1).1
    have hm : μ ∈ (singleModelData_of_categorical K).eligible := hrecm.1
    have hlsμ : lsNumber K < μ := hMl.closedLevel.ls_lt
    have hlsl : lsNumber K < lam0 := hD0.closedLevel.ls_lt
    have hσ₀inf : aleph0 ≤ prescriptionArity K := prescriptionArity_aleph0_le K
    have hσ₀l : prescriptionArity K < lam0 := hD0.prescriptionArity_lt
    have hσ₀μ : prescriptionArity K < μ := hσ₀l.trans hlt
    have hsuccμ : Order.succ (prescriptionArity K) < μ :=
      (Order.succ_le_of_lt hσ₀l).trans_lt hlt
    have hsz : ∀ {β : Type u}, #β ≤ prescriptionArity K → #(PUnit.{u + 1} ⊕ β) < lam0 := by
      intro β hβ
      rw [Cardinal.mk_sum, Cardinal.mk_punit, Cardinal.lift_one, Cardinal.lift_id]
      exact Cardinal.add_lt_of_lt hD0.1.le (Cardinal.one_lt_aleph0.trans hD0.1) (hβ.trans_lt hσ₀l)
    -- a section `NA` of `A'` of size µ containing `M` and `a`
    have hμA' : μ ≤ Model.card A' := by
      rw [← hMc]; exact Cardinal.mk_le_of_injective gA.injective
    have hbnd : #(Set.range gA ∪ {a} : Set A'.carrier) ≤ μ := by
      refine (Cardinal.mk_union_le _ _).trans ?_
      rw [Cardinal.mk_singleton]
      refine Cardinal.add_le_of_le hMl.1.le ?_ (Cardinal.one_le_aleph0.trans hMl.1.le)
      rw [← hMc]; exact Cardinal.mk_range_le
    obtain ⟨NA, s, hNA, hs, hNAc, hcov⟩ :=
      exists_strong_hull_exact_card K μ hlsμ.le hMl.1.le A' hA' hμA' _ hbnd
    have himg : ∀ x, ∃ y, s y = gA x := fun x => hcov _ (Or.inl ⟨x, rfl⟩)
    obtain ⟨a', ha'⟩ := hcov a (Or.inr rfl)
    let gN : Language.Embedding K.τ M.carrier NA.carrier := factorEmbedding gA s himg
    have hgN : K.Strong gN := strongFactorEmbedding gA s hgA hs himg
    have hsgN : ∀ x, s (gN x) = gA x := fun x =>
      DFunLike.congr_fun (factorEmbedding_comp gA s himg) x
    -- the single-model objects coding `M` and `NA`, and `r = tp(a'/M)` as a tuple over `M`
    let XA : SMObject K μ := SMObject.ofModel M hM hMc
    let eX := SMObject.ofModelEquiv M hM hMc
    let HA : SMObject K μ := SMObject.ofModel NA hNA hNAc
    let eH := SMObject.ofModelEquiv NA hNA hNAc
    have heX' : K.Strong eX.symm.toEmbedding := strong_of_equiv K eX.symm XA.mem
    have heH : K.Strong eH.toEmbedding := strong_of_equiv K eH hNA
    have heH' : K.Strong eH.symm.toEmbedding := strong_of_equiv K eH.symm HA.mem
    let inclE : Language.Embedding K.τ XA.model.carrier HA.model.carrier :=
      (eH.toEmbedding.comp gN).comp eX.symm.toEmbedding
    have hinclE : K.Strong inclE := K.strong_trans _ _ heX' (K.strong_trans _ _ hgN heH)
    let p : GaloisTypeRep K oneVertexShape (singleModelData_of_categorical K).scheme hm XA :=
      { ν := μ, hν := hm, host := HA, incl := oneVertexArrow inclE hinclE, incl_arrow := trivial,
        idx := PUnit.{u + 1}, val := fun _ => HA.occ (eH a') }
    -- Lemma 6.9: an approximation sequence of `r` at query size τ with `τ⁺` entries
    obtain ⟨seq, hτ, hκ⟩ := (singleModelData_of_categorical K).exists_approximationSequence hm XA p
      rfl aleph0 (prescriptionArity K) (Order.succ (prescriptionArity K)) le_rfl hMl.1
      Cardinal.mk_le_aleph0 hσ₀inf hσ₀μ (hσ₀inf.trans (Order.le_succ _)) hsuccμ (by
        show Order.succ (prescriptionArity K) * #PUnit.{u + 1} < μ
        rw [Cardinal.mk_punit, mul_one]; exact hsuccμ)
      (hrecm.2 _ (max_lt (max_lt hMl.1 hσ₀μ) (max_lt hlsμ hMl.1)))
    have hXAt := hD0.t_le (M := XA.model) (by rw [XA.card]; exact hlt.le)
    have hHAt := hD0.t_le (M := HA.model) (by rw [HA.card]; exact hlt.le)
    refine ⟨seq.κIndex, fun i => eX.symm (XA.val (seq.family i PUnit.unit)), hκ, ?_, ?_⟩
    · -- the prescription at `M` is `r`: Definition 6.8's exception bound
      intro β hβ Z
      let Zo : β → Occurrence K oneVertexShape
          ((singleModelData_of_categorical K).scheme.asSystem hm XA) := fun z => XA.occ (eX (Z z))
      refine le_trans (Cardinal.mk_subtype_mono ?_) (seq.few_exceptions Zo (by rw [hτ]; exact hβ))
      intro i hi hD
      apply hi
      have hd' := (SingleModelData.diagramEq_iff_sameD hm hm HA XA _ _ ((hsz hβ).trans hlt)
        ((hsz hβ).trans hlt)).mp hD
      have J1 := infra_10_6_jointAgree_of_sameD (singleModelData_of_categorical K).D lam0 hlsl
        (fun _ : Fin 1 => eH a') (fun _ : Fin 1 => XA.val (seq.family i PUnit.unit))
        (eH ∘ gN ∘ Z) (eX ∘ Z) _ _ (Sum.map (fun _ => PUnit.unit) id)
        (by
          rintro (j | z)
          · rfl
          · show eH (gN (eX.symm (eX (Z z)))) = eH (gN (Z z))
            rw [FirstOrder.Language.Equiv.symm_apply_apply])
        (by
          rintro (j | z) <;> rfl)
        (hsz hβ) hHAt hXAt hd'
      have J0 := JointAgree.of_strong (SD := (singleModelData_of_categorical K).D) lam0
        (s.comp eH.symm.toEmbedding) (K.strong_trans _ _ heH' hs)
        (fun _ : Fin 1 => eH a') (fun _ : Fin 1 => a)
        (fun _ => by
          show s (eH.symm (eH a')) = a
          rw [FirstOrder.Language.Equiv.symm_apply_apply, ha'])
        (eH ∘ gN ∘ Z) (gA ∘ Z)
        (fun z => by
          show s (eH.symm (eH (gN (Z z)))) = gA (Z z)
          rw [FirstOrder.Language.Equiv.symm_apply_apply, hsgN])
      have J2 := JointAgree.of_strong (SD := (singleModelData_of_categorical K).D) lam0
        (gA.comp eX.symm.toEmbedding) (K.strong_trans _ _ heX' hgA)
        (fun _ : Fin 1 => XA.val (seq.family i PUnit.unit))
        (fun _ : Fin 1 => gA (eX.symm (XA.val (seq.family i PUnit.unit)))) (fun _ => rfl)
        (eX ∘ Z) (gA ∘ Z)
        (fun z => by
          show gA (eX.symm (eX (Z z))) = gA (Z z)
          rw [FirstOrder.Language.Equiv.symm_apply_apply])
      exact (J2.symm.trans XA.mem hXAt J1.symm).trans HA.mem hHAt J0
    · -- the mixed tied free lift along `f` computes the same majority prescription
      intro B hB hBl hle f hf
      have hrecB : Model.card B ∈ recursionClosedLevels (singleModelData_of_categorical K) aleph0 :=
        (hBl.2.2.1 aleph0 le_rfl hBl.1).1
      have hmB : Model.card B ∈ (singleModelData_of_categorical K).eligible := hrecB.1
      have hμB : μ ≤ Model.card B := hMc ▸ hle
      let XB : SMObject K (Model.card B) := SMObject.ofModel B hB rfl
      let eB := SMObject.ofModelEquiv B hB rfl
      have heB : K.Strong eB.toEmbedding := strong_of_equiv K eB hB
      let fE : Language.Embedding K.τ XA.model.carrier XB.model.carrier :=
        (eB.toEmbedding.comp f).comp eX.symm.toEmbedding
      have hfE : K.Strong fE := K.strong_trans _ _ heX' (K.strong_trans _ _ hf heB)
      let F : SystemArrow K oneVertexShape
          ((singleModelData_of_categorical K).scheme.asSystem hm XA)
          ((singleModelData_of_categorical K).scheme.asSystem hmB XB) := oneVertexArrow fE hfE
      obtain ⟨qB, eq, hqν, -, hT⟩ := infra_78_tied_free_lift_mixed
        (singleModelData_of_categorical K) aleph0 le_rfl hm hrecm (Order.succ_le_of_lt hMl.1) hmB
        hrecB hμB F trivial p rfl Cardinal.mk_le_aleph0
      rcases qB with ⟨ν', hν', host, incl, hincl, idx, val⟩
      dsimp only at hqν
      subst hqν
      let g : Language.Embedding K.τ B.carrier host.model.carrier :=
        (incl.onVertex PUnit.unit).comp eB.toEmbedding
      have hg : K.Strong g := K.strong_trans _ _ heB (incl.onVertex_strong PUnit.unit)
      have hlB : lam0 ≤ Model.card B := hlt.le.trans hμB
      have hXBt := hD0.t_le (M := XB.model) (by rw [XB.card]; exact hlB)
      have hHt := hD0.t_le (M := host.model) (by rw [host.card]; exact hlB)
      refine ⟨host.model, g, host.val (val (eq PUnit.unit)), host.mem, host.card, hg, ?_⟩
      intro β hβ Z
      let Zs : β → Occurrence K oneVertexShape
          ((singleModelData_of_categorical K).scheme.asSystem hmB XB) :=
        fun z => ⟨PUnit.unit, eB (Z z)⟩
      have hβμ : #β < μ := hβ.trans_lt hσ₀μ
      obtain ⟨Z0, hmv⟩ := infra_78_move_query_mixed F trivial hμB seq Zs hβμ
      have hd := hT seq Zs Z0 (by
          rw [hτ, hκ, Cardinal.add_eq_left hσ₀inf hσ₀inf]; exact Order.lt_succ _)
        (by rw [hτ]; exact hβ) hβμ hmv
      refine le_trans (Cardinal.mk_subtype_mono ?_) (seq.few_exceptions Z0 (by rw [hτ]; exact hβ))
      intro i hi hgood
      apply hi
      have hszμ := (hsz hβ).trans hlt
      have hszB := (hsz hβ).trans (hlt.trans_le hμB)
      have S1 := (SingleModelData.diagramEq_iff_sameD hm hmB HA host _ _ hszμ hszB).mp hd
      have S2 := (SingleModelData.diagramEq_iff_sameD hm hm HA XA _ _ hszμ hszμ).mp hgood
      have S3 := (SingleModelData.diagramEq_iff_sameD hm hmB XA XB _ _ hszμ hszB).mp (hmv i)
      have S := S3.symm.trans (S2.symm.trans S1)
      have J1 := infra_10_6_jointAgree_of_sameD (singleModelData_of_categorical K).D lam0 hlsl
        (fun _ : Fin 1 => eB (f (eX.symm (XA.val (seq.family i PUnit.unit)))))
        (fun _ : Fin 1 => host.val (val (eq PUnit.unit))) (eB ∘ Z) (g ∘ Z) _ _
        (Sum.map (fun _ => PUnit.unit) id) (by rintro (j | z) <;> rfl) (by rintro (j | z) <;> rfl)
        (hsz hβ) hXBt hHt S
      have J2 := JointAgree.of_strong (SD := (singleModelData_of_categorical K).D) lam0
        (incl.onVertex PUnit.unit) (incl.onVertex_strong PUnit.unit)
        (fun _ : Fin 1 => eB (f (eX.symm (XA.val (seq.family i PUnit.unit)))))
        (fun _ : Fin 1 => g (f (eX.symm (XA.val (seq.family i PUnit.unit))))) (fun _ => rfl)
        (eB ∘ Z) (g ∘ Z) (fun _ => rfl)
      exact J2.symm.trans XB.mem hXBt J1
  classical
  have hσ₀inf : aleph0 ≤ prescriptionArity K := prescriptionArity_aleph0_le K
  have hσ₀l : prescriptionArity K < D.lam0 := LamClosedLevel.prescriptionArity_lt hD0
  have hβt : β < SD.t β := le_add_self.trans_lt (SD.above β hβ)
  have hl0lam : D.lam0 < lam := (hβ0.trans_lt hβt).trans_le hlam
  have hTe := (lamClosedLevel_eligible K).tail lam
  refine ⟨prescriptionArity K, hσ₀inf, hσ₀l, eligibleTail {μ | LamClosedLevel K μ} lam, hTe.2.1,
    hTe.2.2, fun μ hμ => hμ.2, ?_⟩
  intro A A' gA a hA hAcard hAT hA' hgA ha
  have hLA : LamClosedLevel K (Model.card A.M) := hAT.1
  -- the names: an approximation list of `r` at `A` (Lemma 6.9) with its free lifts (Theorem 6.10)
  obtain ⟨ι, c, hιc, hpA, hlift⟩ := infra_10_8_extract K D.lam0 hD0 A.M hA _ rfl hLA
    (hl0lam.trans_le hAcard) A' gA a hA' hgA
  have hι : #(ι ⊕ D.M0.carrier) ≤ β := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, hιc]
    refine (Cardinal.add_le_of_le hD0.1.le (Order.succ_le_of_lt hσ₀l) ?_).trans hβ0
    exact D.card_eq.le
  have hτι : prescriptionArity K < #ι := by rw [hιc]; exact Order.lt_succ _
  have hι0 : aleph0 < #ι := hσ₀inf.trans_lt hτι
  have hA'c : D.lam0 ≤ Model.card A' :=
    (hl0lam.le.trans hAcard).trans (Cardinal.mk_le_of_injective gA.injective)
  have hfibA := MajorityPrescribed.fiber_le hD0 hσ₀inf hA' hA'c hpA ha
  refine ⟨ι, c, hι, hτι, hpA, ?_, ?_, ?_, ?_⟩
  · -- (1) existence, nonalgebraicity and uniqueness over a matching `B`
    intro B cB hB hBcard hBT hsame
    have hLB : LamClosedLevel K (Model.card B.M) := hBT.1
    have hBl0 : D.lam0 ≤ Model.card B.M := hl0lam.le.trans hBcard
    have hfibB := StabilizedTypeDiagram.fiber_le_of_same SD hι hA hB _ _ c cB A.copy B.copy hsame hfibA
    have hnonalg : ∀ (N : Model K.τ) (g : Language.Embedding K.τ B.M.carrier N.carrier)
        (b : N.carrier), K.Mem N → MajorityPrescribed K D.lam0 (prescriptionArity K) cB g b →
        ∀ x, g x ≠ b := fun N g b hN hp =>
      MajorityPrescribed.nonalg hD0 hσ₀inf hι0 hN
        (hBl0.trans (Cardinal.mk_le_of_injective g.injective)) hfibB hp
    refine ⟨?_, hnonalg, ?_⟩
    · rcases le_total (Model.card B.M) (Model.card A.M) with hle | hle
      · -- `B` no larger than `A`: embed `B` into `A` respecting the names and restrict `r`
        obtain ⟨f, hf, hfn⟩ := SD.exists_named_embedding hβ hι hB hA (hlam.trans hBcard)
          (hlam.trans hAcard) hLB.closedLevel.ls_lt.le hLB.categorical hle _ _
          (SD.symm hι hA hB _ _ _ _ hsame)
        have hfc : ∀ i, f (cB i) = c i := fun i => hfn (Sum.inl i)
        have hbnd : #(Set.range (gA.comp f) ∪ {a} : Set A'.carrier) ≤ Model.card B.M := by
          refine (Cardinal.mk_union_le _ _).trans
            (Cardinal.add_le_of_le hLB.1.le Cardinal.mk_range_le ?_)
          rw [Cardinal.mk_singleton]
          exact Cardinal.one_le_aleph0.trans hLB.1.le
        obtain ⟨NB, s, hNB, hs, hNBc, hcov⟩ := exists_strong_hull_exact_card K (Model.card B.M)
          hLB.closedLevel.ls_lt.le hLB.1.le A' hA'
          (hle.trans (Cardinal.mk_le_of_injective gA.injective)) _ hbnd
        have himg : ∀ x, ∃ y, s y = (gA.comp f) x := fun x => hcov _ (Or.inl ⟨x, rfl⟩)
        obtain ⟨b, hb⟩ := hcov a (Or.inr rfl)
        have hg : K.Strong (factorEmbedding (gA.comp f) s himg) :=
          strongFactorEmbedding _ s (K.strong_trans _ _ hf hgA) hs himg
        have hsg : s.comp (factorEmbedding (gA.comp f) s himg) = gA.comp f :=
          factorEmbedding_comp _ s himg
        refine ⟨NB, factorEmbedding (gA.comp f) s himg, b, hNB, hNBc, hg, fun x hx => ha (f x) ?_,
          ?_⟩
        · rw [← hb, ← hx]
          exact (DFunLike.congr_fun hsg x).symm
        · have h1 := MajorityPrescribed.comp f hfc hpA
          rw [← hsg, ← hb] at h1
          exact (MajorityPrescribed.map_iff hD0 s hs hNB hA' (by rw [hNBc]; exact hBl0) hA'c).mp h1
      · -- `B` at least as large: embed `A` into `B` respecting the names and freely lift `r`
        obtain ⟨f, hf, hfn⟩ := SD.exists_named_embedding hβ hι hA hB (hlam.trans hAcard)
          (hlam.trans hBcard) hLA.closedLevel.ls_lt.le hLA.categorical hle _ _ hsame
        obtain ⟨N, g, b, hN, hNc, hg, hp⟩ := hlift B.M hB hLB hle f hf
        have hfc : (fun i => f (c i)) = cB := funext fun i => hfn (Sum.inl i)
        rw [hfc] at hp
        exact ⟨N, g, b, hN, hNc, hg, hnonalg N g b hN hp, hp⟩
    · -- uniqueness: the singleton comparison bound, fed by query matching over the names
      intro N1 N2 g1 g2 b1 b2 hN1 hN2 hc1 hc2 hg1 hg2 hp1 hp2
      obtain ⟨N, h, h₀, hN, hh, hh₀, hNc, hcomm, hd⟩ := infra_10_7_st_testing_level K D hD0
        (Model.card B.M) hLB.closedLevel B.M N1 N2 rfl hc1 hc2 hB g1 g2 hN1 hN2 hg1 hg2 1
        (fun _ => b1) (fun _ => b2) (fun γ hγ Z =>
          MajorityPrescribed.jointAgree hD0 hσ₀inf hτι hB hB hN1 hN2 hBl0 hBl0 hg1 hg2 hp1 hp2
            hγ Z Z (fun i => JointAgree.refl _ _ _))
      exact ⟨N, h, h₀, hN, hh, hh₀, hNc, hd 0, hcomm⟩
  · -- (2) restriction along name-preserving arrows
    intro B B' cB cB' h _ _ _ _ hc N g b hp
    exact MajorityPrescribed.comp h hc hp
  · -- (2) query matching over the names
    intro B B' cB cB' N N' g g' b b' hB hB' hN hN' hBc hB'c hg hg' hp hp' γ hγ Z Z' hJ
    exact MajorityPrescribed.jointAgree hD0 hσ₀inf hτι hB hB' hN hN' hBc hB'c hg hg' hp hp' hγ
      Z Z' hJ
  · -- (3) recurrence: push `A` along the single-model chain to a larger level of `T`
    intro κ
    obtain ⟨μ, hκμ, hμT⟩ := hTe.2.1 (max κ (Model.card A.M))
    have hLμ : LamClosedLevel K μ := hμT.1
    have hAμ : Model.card A.M ≤ μ := (le_max_right _ _).trans hκμ
    obtain ⟨e⟩ := hLA.categorical.unique_model A.M
      ((singleModelData_of_categorical K).G (Model.card A.M)) hA
      ((singleModelData_of_categorical K).mem_G _) rfl
      ((singleModelData_of_categorical K).card_G hLA.mem_eligible)
    let F : Language.Embedding K.τ A.M.carrier ((singleModelData_of_categorical K).G μ).carrier :=
      ((singleModelData_of_categorical K).lift hAμ).comp e.toEmbedding
    have hF : K.Strong F := K.strong_trans _ _ (strong_of_equiv K e hA)
      ((singleModelData_of_categorical K).lift_strong hAμ)
    have hGμ : K.Mem ((singleModelData_of_categorical K).G μ) :=
      (singleModelData_of_categorical K).mem_G μ
    have hGc : Model.card ((singleModelData_of_categorical K).G μ) = μ :=
      (singleModelData_of_categorical K).card_G hLμ.mem_eligible
    let B : PointedModel K D :=
      { M := (singleModelData_of_categorical K).G μ, copy := F.comp A.copy,
        copy_strong := K.strong_trans _ _ A.copy_strong hF,
        hasDiagram := D.Delta_strong _ _ _ F hA hGμ hF A.hasDiagram }
    have hBcard : lam ≤ Model.card B.M := by
      show lam ≤ Model.card ((singleModelData_of_categorical K).G μ)
      rw [hGc]; exact hμT.2
    refine ⟨B, fun i => F (c i), hGμ, hBcard, ?_, ?_, ?_⟩
    · show Model.card ((singleModelData_of_categorical K).G μ) ∈ _
      rw [hGc]; exact hμT
    · show κ ≤ Model.card ((singleModelData_of_categorical K).G μ)
      rw [hGc]; exact (le_max_left _ _).trans hκμ
    · exact SD.of_strong hι hA hGμ _ _ _ _ F hβ hF (by rintro (i | m) <;> rfl)

end
end AEC
end
