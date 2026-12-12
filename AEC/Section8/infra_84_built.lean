module

public import AEC.Section8.Lemma84Layout
public import AEC.Section8.infra_84_built_V
public import AEC.Section8.infra_84_built_strip
public import AEC.Section8.infra_84_built_embed
public import AEC.Section8.infra_84_built_marg
public import AEC.Section7.infra_79s_galois_trans
public import AEC.Section8.infra_84_tail
public import AEC.Section8.Lemma83GeneralChartPresentation

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: aec.tex:3407
- step: Assemble V, the strip, the embeddings, and the marginal into the layout.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The mark remains a prescribed realization after transporting it through two marked arrows. -/
theorem infra84_marked_realizes_composite
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {M N L : MarkedPair K S W P}
    (f : MarkedArrow K S W P M N) (g : MarkedArrow K S W P N L) :
    ∃ e : M.bIdx ≃ (P.assign L.hμ L.X).idx,
      SameGaloisType
        (⟨L.μ, L.hμ, L.Y, L.incl, L.incl_arrow, M.bIdx,
          fun j => (SystemArrow.comp f.onY g.onY).mapOcc (M.b j)⟩ :
            TupleOver K S W L.hμ L.X)
        (P.assign L.hμ L.X) e (Equiv.refl _) := by
  let σ := f.markMap.trans g.markMap
  have hmark (j : M.bIdx) :
      (SystemArrow.comp f.onY g.onY).mapOcc (M.b j) = L.b (σ j) := by
    calc
      _ = g.onY.mapOcc (f.onY.mapOcc (M.b j)) := rfl
      _ = g.onY.mapOcc (N.b (f.markMap j)) :=
        congrArg g.onY.mapOcc (f.preserves_mark j)
      _ = L.b (g.markMap (f.markMap j)) := g.preserves_mark (f.markMap j)
      _ = L.b (σ j) := rfl
  let t1 : TupleOver K S W L.hμ L.X :=
    ⟨L.μ, L.hμ, L.Y, L.incl, L.incl_arrow, M.bIdx,
      fun j => (SystemArrow.comp f.onY g.onY).mapOcc (M.b j)⟩
  let tbase := asTuple L.incl L.incl_arrow L.b
  obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩ := L.realizes
  let e := σ.trans L.realEq
  refine ⟨e, ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, ?_⟩⟩
  intro i
  have hi : e.symm i = σ.symm (L.realEq.symm i) := by
    simp [e]
  have htv : t1.val (σ.symm (L.realEq.symm i)) = tbase.val (L.realEq.symm i) := by
    change (SystemArrow.comp f.onY g.onY).mapOcc
        (M.b (σ.symm (L.realEq.symm i))) = L.b (L.realEq.symm i)
    simpa [σ] using hmark (σ.symm (L.realEq.symm i))
  change f1.mapOcc (t1.val (e.symm i)) = f2.mapOcc ((P.assign L.hμ L.X).val i)
  rw [hi, htv]
  exact hval i

/-- Assemble aec.tex 3407: `V ≤ C`, the Lemma 8.3 value `(A_{H'}, U_{H'}, b_{H'}) = D.val H'`,
the presentation isomorphism `(A, U, b) ≅ D.val H`, the strip arrow `D.val H → D.val H'`,
`V → A_{H'}` over `A`, and `A_{H'} → C` over `V`. The result is one `Infra84Built`, together
with the `T` and `T'` marginals. It does not compare joint types of tuples from `U`.
REPAIR OF STUB DECOMPOSITION (not of the paper): the layout is claimed on a tail contained in
the Lemma 8.3 tail (aec.tex 3399 "sufficiently closed levels where Lemma 8.3 holds") and in an
amalgamation subclass (aec.tex 2643 "At sufficiently closed levels, C has amalgamation"), the
same cut `infra_83_values_general` takes from `infra_79s_amalgam_subclass`. The concrete
`Infra84TailData` is required here rather than the provenance-erased `Lemma83Conclusion`: the
exact base triangle must be transported through the natural chart presentations of the Lemma 8.3
construction. -/
theorem infra_84_built {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W}
    (harr : Section8Arrows W DD) (hfix : DDFixedPres W DD)
    (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (hord : IsOrdinaryScheme W) (hElig : EligibleSubclass W.eligible W.eligible)
    (source : Infra84TailData W P DD) (hsub : Infra84Subobject W)
    (hstrip : Infra84Strip) (hembed : Infra84Embed W) (h67 : Infra84Cor67 W) :
    ∃ D : Lemma83Data W P, D = source.toLemma83Data hpack harr hiso ∧
      ∃ T, ∃ _hT : Tail W.eligible T, T ⊆ D.T ∧
      EligibleSubclass W.eligible T ∧ T ⊆ source.source.data.T ∧
      (∀ μ, μ ∈ T → ∀ hμ : μ ∈ W.eligible, General.AmalgamationAt W hμ) ∧
      ∀ (F : Infra84Frame W P), F.ν ∈ T → F.μ ∈ T →
        ∃ B : Infra84Built F, B.D = D ∧ Infra84Marg B ∧
          Infra84Built.HasTemplateStep B := by
  let D := source.toLemma83Data hpack harr hiso
  have hDtemplate : D.template = source.source.data.F := by rfl
  let R := source.source.data.T
  have hR : EligibleSubclass W.eligible R := source.source.data.hTEligible
  obtain ⟨R67, hR67, h67R⟩ := h67 R hR
  have hR67W : EligibleSubclass W.eligible R67 :=
    EligibleSubclass.trans hR67 hR
  let SL := source.source.samples
  let Hc := source.source.hulls
  let fs := SL.fs
  let Tpull := eligibleTail R67 (Order.succ SL.L.card)
  have hTpullW : EligibleSubclass W.eligible Tpull := hR67W.tail _
  have hTailpull : Tail W.eligible Tpull :=
    ⟨hTpullW.1, hTpullW.2.1⟩
  have hLang : ∀ μ, μ ∈ Tpull → SL.L.card < μ := by
    intro μ hμ
    exact (Order.lt_succ _).trans_le hμ.2
  let WpullBase := W.restrictEligible Tpull hTailpull.1 hTailpull.2
  let pullTemplate := Charts83G.chPullTemplate Hc
  let Wpull := WpullBase.withTemplate pullTemplate
  let pullN := chPullNaturalPresentation Hc fs SL.pres Tpull hTailpull hLang
  have hWpull : IsWorkingPackageCore Wpull :=
    WorkingScheme.isWorkingPackageCore_withTemplate WpullBase pullTemplate
      (IsWorkingPackageCore.restrictEligible hpack.core Tpull hTailpull.1 hTailpull.2)
  have hRpull : EligibleSubclass Wpull.eligible Tpull := by
    change EligibleSubclass Tpull Tpull
    exact ⟨subset_rfl, hTpullW.2.1, hTpullW.2.2⟩
  obtain ⟨TT, _⟩ := infra_72_testing_tail_of Wpull hWpull Tpull hRpull
    (Charts83G.chPullFS Hc fs) pullN.toNaturalPresentation (fun _ _ => True) trivial
  have hTeligible : EligibleSubclass W.eligible TT.T :=
    EligibleSubclass.trans TT.subclass hTpullW
  have hTail : Tail W.eligible TT.T := ⟨hTeligible.1, hTeligible.2.1⟩
  refine ⟨D, rfl, TT.T, hTail, ?_, hTeligible, ?_, ?_, ?_⟩
  · intro μ hμ
    exact hR67.1 (TT.subclass.1 hμ).1
  · intro μ hμ
    exact hR67.1 (TT.subclass.1 hμ).1
  · intro μ hμ hμW
    exact source.source.amalgamation μ
      (source.source.data.hTR (hR67.1 ((TT.subclass.1 hμ).1))) hμW
  · intro F hνT hμT
    have hνTpull : F.ν ∈ Tpull := TT.subclass.1 hνT
    have hμTpull : F.μ ∈ Tpull := TT.subclass.1 hμT
    have hνR67 : F.ν ∈ R67 := hνTpull.1
    have hμR67 : F.μ ∈ R67 := hμTpull.1
    have hνR : F.ν ∈ R := hR67.1 hνR67
    have hμR : F.μ ∈ R := hR67.1 hμR67
    have hMR : F.M.μ ∈ R := by rw [F.hM]; exact hνR
    obtain ⟨H⟩ := infra_84_built_V hsub F
    obtain ⟨I, linI, wfI, neI, hI, hcardI, presIso, presX, presY,
      wfI', hI', hcardI', step, hstepX, hstepY⟩ :=
      infra_84_built_strip D hstrip F hνR hMR
    letI := linI
    letI := wfI
    letI := neI
    let I' := stripAppend I (RetFiber F.M.μ)
    letI : WellFoundedLT I' := wfI'
    letI : Nonempty I' := stripAppend_nonempty I (RetFiber F.M.μ)
    have hlevI : (D.valOf I linI wfI neI hI).μ = F.ν :=
      ((D.values I hI).1.trans hcardI)
    have hlevI' : (D.valOf I' _ wfI' ‹Nonempty I'› hI').μ = F.ν :=
      ((D.values I' hI').1.trans hcardI')
    haveI : Fact (IsPadded I) := infra_67s_padded_of_wf I
    haveI : Fact (IsPadded I') := infra_67s_padded_of_wf I'
    have hlevIM : (D.valOf I linI wfI neI hI).μ = F.M.μ :=
      hlevI.trans F.hM.symm
    have hlevI'M : (D.valOf I' _ wfI' ‹Nonempty I'› hI').μ = F.M.μ :=
      hlevI'.trans F.hM.symm
    have hνP : F.M.μ ∈ Wpull.eligible := F.hM.symm ▸ hνTpull
    have hcardIM : #I = F.M.μ := hcardI.trans F.hM.symm
    have hcardI'M : #I' = F.M.μ := hcardI'.trans F.hM.symm
    let chartTerms := Classical.choice source.chart.baseTerms
    let G : W.Object F.M.μ F.M.hμ := TT.N.pres hνP I hcardIM
    let G' : W.Object F.M.μ F.M.hμ := TT.N.pres hνP I' hcardI'M
    let bI (v) :
        ((source.source.data.F.present I).obj (Sum.inl v)).carrier ≃[K.τ]
          ((pullTemplate.present I).obj v).carrier :=
      chartTerms.chartBaseTerm I hI v
    let bI' (v) :
        ((source.source.data.F.present I').obj (Sum.inl v)).carrier ≃[K.τ]
          ((pullTemplate.present I').obj v).carrier :=
      chartTerms.chartBaseTerm I' hI' v
    let eI_source (v) :=
      (TT.N.e hνP I hcardIM v).comp (bI v)
    let eI : ∀ v, ((D.template.present I).obj (Sum.inl v)).carrier ≃[K.τ]
        ((W.asSystem F.M.hμ G).obj v).carrier := fun v => by
      change ((source.source.data.F.present I).obj (Sum.inl v)).carrier ≃[K.τ]
        ((W.asSystem F.M.hμ G).obj v).carrier
      exact eI_source v
    have eIedge_source : ∀ i j (h : S.specified i j)
        (x : ((source.source.data.F.present I).obj (Sum.inl i)).carrier),
        (W.asSystem F.M.hμ G).edge h (eI_source i x) =
          eI_source j ((source.source.data.F.present I).edge
            (show S.doubled.specified (Sum.inl i) (Sum.inl j) from h) x) := by
      intro i j h x
      change (Wpull.asSystem hνP (TT.N.pres hνP I hcardIM)).edge h
          (eI_source i x) =
        eI_source j ((source.source.data.F.present I).edge
          (show S.doubled.specified (Sum.inl i) (Sum.inl j) from h) x)
      simp only [eI_source, Language.Equiv.comp_apply]
      have hbaseEdge :
          (pullTemplate.present I).edge h (bI i x) =
            bI j ((source.source.data.F.present I).edge
              (show S.doubled.specified (Sum.inl i) (Sum.inl j) from h) x) := by
        exact chartTerms.chartBaseTerm_edge I hI h x
      calc
        _ = TT.N.e hνP I hcardIM j
            ((pullTemplate.present I).edge h (bI i x)) :=
          TT.N.e_edge hνP I hcardIM h (bI i x)
        _ = _ := congrArg (TT.N.e hνP I hcardIM j) hbaseEdge
    have eIedge : ∀ i j (h : S.specified i j)
        (x : ((D.template.present I).obj (Sum.inl i)).carrier),
        (W.asSystem F.M.hμ G).edge h (eI i x) =
          eI j ((D.template.present I).edge
            (show S.doubled.specified (Sum.inl i) (Sum.inl j) from h) x) := by
      change ∀ i j (h : S.specified i j)
        (x : ((source.source.data.F.present I).obj (Sum.inl i)).carrier),
        (W.asSystem F.M.hμ G).edge h (eI i x) =
          eI j ((source.source.data.F.present I).edge
            (show S.doubled.specified (Sum.inl i) (Sum.inl j) from h) x)
      exact eIedge_source
    let eI' : ∀ v, ((D.template.present I').obj (Sum.inl v)).carrier ≃[K.τ]
        ((W.asSystem F.M.hμ G').obj v).carrier := fun v => by
      change ((source.source.data.F.present I').obj (Sum.inl v)).carrier ≃[K.τ]
        ((W.asSystem F.M.hμ G').obj v).carrier
      exact (TT.N.e hνP I' hcardI'M v).comp (bI' v)
    obtain ⟨isoI, hisoIbij, hisoIterm, hisoIperm⟩ :=
      infra_84_strip_iso D hord F.M.hμ I hI hlevIM G eI eIedge
    obtain ⟨isoI', hisoI'bij, hisoI'term, hisoI'perm⟩ :=
      infra_84_strip_iso D hord F.M.hμ I' hI' hlevI'M G' eI'
        (fun i j h x => by
          change (W.asSystem F.M.hμ G').edge h
              (eI' i x) =
            eI' j ((D.template.present I').edge
              (show S.doubled.specified (Sum.inl i) (Sum.inl j) from h) x)
          change (W.asSystem F.M.hμ G').edge h
              (TT.N.e hνP I' hcardI'M i
                (bI' i x)) =
            TT.N.e hνP I' hcardI'M j
              (bI' j
                ((source.source.data.F.present I').edge
                  (show S.doubled.specified (Sum.inl i) (Sum.inl j) from h) x))
          calc
            _ = TT.N.e hνP I' hcardI'M j
                ((pullTemplate.present I').edge h (bI' i x)) :=
              TT.N.e_edge hνP I' hcardI'M h (bI' i x)
            _ = _ := congrArg (TT.N.e hνP I' hcardI'M j) (by
              have hbaseEdge :
                  (pullTemplate.present I').edge h (bI' i x) =
                    bI' j ((source.source.data.F.present I').edge
                      (show S.doubled.specified (Sum.inl i) (Sum.inl j) from h) x) := by
                exact chartTerms.chartBaseTerm_edge I' hI' h x
              exact hbaseEdge)
            _ = _ := rfl)
    let stripEmb : I ↪o I' := stripInl I (RetFiber F.M.μ)
    obtain ⟨u, hu, huN⟩ := TT.N.arrow hνP hνP I I' stripEmb hcardIM hcardI'M
    obtain ⟨presInv, hpInv, hInv⟩ :=
      infra_82_inverse_arrow_general presIso.onX presX
    have hpresInvBij : ∀ v, Function.Bijective (presInv.onVertex v) := by
      intro v
      constructor
      · intro x y hxy
        calc
          x = presIso.onX.onVertex v (presInv.onVertex v x) := (hpInv v x).symm
          _ = presIso.onX.onVertex v (presInv.onVertex v y) :=
            congrArg (presIso.onX.onVertex v) hxy
          _ = y := hpInv v y
      · intro x
        exact ⟨presIso.onX.onVertex v x, hInv v x⟩
    let p := SystemArrow.comp isoI presInv
    have hp : ∀ v, Function.Bijective (p.onVertex v) := by
      intro v
      constructor
      · intro x y hxy
        have hxy' : presInv.onVertex v (isoI.onVertex v x) =
            presInv.onVertex v (isoI.onVertex v y) := by
          simpa [p, SystemArrow.comp, Language.Embedding.comp_apply] using hxy
        exact (hisoIbij v).1 ((hpresInvBij v).1 hxy')
      · intro z
        obtain ⟨y, hy⟩ := (hpresInvBij v).2 z
        obtain ⟨x, hx⟩ := (hisoIbij v).2 y
        refine ⟨x, ?_⟩
        change presInv.onVertex v (isoI.onVertex v x) = z
        rw [hx, hy]
    have hpk₀ : SystemArrow.comp p presIso.onX = isoI := by
      apply SystemArrow.ext
      intro v
      ext x
      change presIso.onX.onVertex v
          (presInv.onVertex v (isoI.onVertex v x)) = isoI.onVertex v x
      exact hpInv v (isoI.onVertex v x)
    have hpPerm : W.permitted (X := G) (Y := F.M.X) p :=
      W.coherent p isoI presIso.onX hisoIperm presIso.onX_arrow
        (fun v => congrArg (fun a : SystemArrow K S _ _ => a.onVertex v) hpk₀)
    have hstep : SystemArrow.comp isoI step.onX =
        SystemArrow.comp u isoI' := by
      apply SystemArrow.ext
      intro v
      ext x
      obtain ⟨y, hy⟩ := (eI v).surjective x
      rw [← hy]
      change step.onX.onVertex v (isoI.onVertex v (eI v y)) =
        isoI'.onVertex v (u.onVertex v (eI v y))
      calc
        _ = step.onX.onVertex v (D.eX I hI v y) :=
          congrArg (step.onX.onVertex v) (hisoIterm v y)
        _ = D.eX I' hI' v
            ((D.template.onOrder stripEmb).onVertex (Sum.inl v) y) :=
          by simpa [I', stripEmb] using hstepX v y
        _ = isoI'.onVertex v
            (eI' v ((D.template.onOrder stripEmb).onVertex (Sum.inl v) y)) :=
          (hisoI'term v _).symm
        _ = isoI'.onVertex v
            (TT.N.e hνP I' hcardI'M v
              ((pullTemplate.onOrder stripEmb).onVertex v
              (bI v y))) := by
          simp only [eI', Language.Equiv.comp_apply]
          exact congrArg
            (fun z => isoI'.onVertex v
              (TT.N.e hνP I' hcardI'M v z))
            (by
            exact chartTerms.chartBaseTerm_natural I I' stripEmb hI hI' v y)
        _ = isoI'.onVertex v (u.onVertex v (eI v y)) := by
          change isoI'.onVertex v
              (TT.N.e hνP I' hcardI'M v
                ((pullTemplate.onOrder stripEmb).onVertex v
                  (bI v y))) =
            isoI'.onVertex v
              (u.onVertex v
                (TT.N.e hνP I hcardIM v
                  (bI v y)))
          exact congrArg (isoI'.onVertex v)
            (huN v (bI v y)).symm
    have hνMT : F.M.μ ∈ Tpull := F.hM.symm ▸ hνTpull
    have hνR67M : F.M.μ ∈ R67 := F.hM.symm ▸ hνR67
    have hνMTT : F.M.μ ∈ TT.T := F.hM.symm ▸ hνT
    have hIeligible : (D.valOf I linI wfI neI hI).μ ∈ Wpull.eligible :=
      hlevIM.symm ▸ hνP
    have hI'eligible : (D.valOf I' _ wfI' ‹Nonempty I'› hI').μ ∈ Wpull.eligible :=
      hlevI'M.symm ▸ hνP
    let Mpull : Wpull.Object F.M.μ hνMT := F.M.X
    let Vpull : Wpull.Object F.M.μ hνMT := H.V
    let Apull : Wpull.Object (D.valOf I linI wfI neI hI).μ hIeligible :=
      (D.valOf I linI wfI neI hI).X
    let A'pull : Wpull.Object (D.valOf I' _ wfI' ‹Nonempty I'› hI').μ hI'eligible :=
      (D.valOf I' _ wfI' ‹Nonempty I'› hI').X
    let pPull : SystemArrow K S (Wpull.asSystem hνP G) (Wpull.asSystem hνMT Mpull) := p
    let presXpull : SystemArrow K S (Wpull.asSystem hνMT Mpull)
        (Wpull.asSystem hIeligible Apull) := presIso.onX
    let stepXpull : SystemArrow K S (Wpull.asSystem hIeligible Apull)
        (Wpull.asSystem hI'eligible A'pull) := step.onX
    let isoIpull : SystemArrow K S (Wpull.asSystem hνP G)
        (Wpull.asSystem hIeligible Apull) := isoI
    let isoI'pull : SystemArrow K S (Wpull.asSystem hνP G')
        (Wpull.asSystem hI'eligible A'pull) := isoI'
    let iAVpull : SystemArrow K S (Wpull.asSystem hνMT Mpull)
        (Wpull.asSystem hνMT Vpull) := H.iAV
    have hpPull : ∀ v, Function.Bijective (pPull.onVertex v) := by
      change ∀ v, Function.Bijective (p.onVertex v)
      exact hp
    have hpPermPull : Wpull.permitted (X := G) (Y := Mpull) pPull := by
      simpa [pPull, Mpull, Wpull, WpullBase, WorkingScheme.withTemplate,
        WorkingScheme.restrictEligible] using hpPerm
    have hpk₀Pull : SystemArrow.comp pPull presXpull = isoIpull := by
      simpa [pPull, presXpull, isoIpull, Mpull, Apull, Wpull, WpullBase,
        WorkingScheme.withTemplate, WorkingScheme.restrictEligible, Lemma83Data.valOf] using hpk₀
    have hstepPull : SystemArrow.comp isoIpull stepXpull = SystemArrow.comp u isoI'pull := by
      simpa [isoIpull, stepXpull, isoI'pull, Apull, A'pull, Wpull, WpullBase,
        WorkingScheme.withTemplate, WorkingScheme.restrictEligible, Lemma83Data.valOf] using hstep
    have hisoI'permPull : Wpull.permitted (X := G') (Y := A'pull) isoI'pull := by
      simpa [isoI'pull, A'pull, Wpull, WpullBase, WorkingScheme.withTemplate,
        WorkingScheme.restrictEligible, Lemma83Data.valOf] using hisoI'perm
    have hiAVpull : Wpull.permitted (X := Mpull) (Y := Vpull) iAVpull := by
      simpa [iAVpull, Mpull, Vpull, Wpull, WpullBase, WorkingScheme.withTemplate,
        WorkingScheme.restrictEligible] using H.hiAV
    obtain ⟨emb, hemb, htri⟩ := infra84_built_embed_aligned hWpull TT hνMTT hνMT
      I hcardIM hcardI'M Mpull Vpull
      (νA := (D.valOf I linI wfI neI hI).μ)
      (νA' := (D.valOf I' _ wfI' ‹Nonempty I'› hI').μ)
      (hA := hIeligible) (hA' := hI'eligible)
      Apull A'pull
      pPull hpPull hpPermPull presXpull
      stepXpull isoIpull isoI'pull hisoI'permPull u hu huN hpk₀Pull hstepPull
      iAVpull hiAVpull
    let valI' := D.valOf I' _ wfI' ‹Nonempty I'› hI'
    have hlevValI' : valI'.μ = F.M.μ := by
      change (D.valOf I' _ wfI' ‹Nonempty I'› hI').μ = F.M.μ
      exact hlevI'M
    let idxM : {κ : Cardinal.{u} // κ ∈ W.eligible} := ⟨F.M.μ, F.M.hμ⟩
    let idxI' : {κ : Cardinal.{u} // κ ∈ W.eligible} := ⟨valI'.μ, valI'.hμ⟩
    have hidx : idxM = idxI' := Subtype.ext hlevValI'.symm
    let objType : {κ : Cardinal.{u} // κ ∈ W.eligible} → Type u :=
      fun i => W.Object i.1 i.2
    have hobjType : objType idxM = objType idxI' := congrArg objType hidx
    let valI'XAtM : W.Object F.M.μ F.M.hμ := Eq.mp hobjType.symm valI'.X
    let objPackage : Type (u + 1) :=
      Σ i : {κ : Cardinal.{u} // κ ∈ W.eligible}, W.Object i.1 i.2
    let targetM : objPackage := ⟨idxM, valI'XAtM⟩
    let targetI' : objPackage := ⟨idxI', valI'.X⟩
    have htarget : targetM = targetI' := by
      apply Sigma.ext hidx
      change HEq (Eq.mp hobjType.symm valI'.X) valI'.X
      exact eqRec_heq (φ := fun T : Type u => T) hobjType.symm valI'.X
    let sysOf : objPackage → SystemObject K S := fun q =>
      W.asSystem q.1.2 q.2
    let embType : objPackage → Type u := fun q =>
      SystemArrow K S (W.asSystem F.M.hμ H.V) (sysOf q)
    let embPermType : objPackage → Type u := fun q =>
      { f : embType q // W.permitted (X := H.V) (Y := q.2) f }
    let baseArrowType : objPackage → Type u := fun q =>
      SystemArrow K S (W.asSystem F.M.hμ F.M.X) (sysOf q)
    let embTriangleType : objPackage → Type u := fun q =>
      { p : embPermType q × baseArrowType q //
        SystemArrow.comp H.iAV p.1.1 = p.2 ∧
          p.2 ≍ SystemArrow.comp presIso.onX step.onX }
    let embRaw : embType targetI' := emb
    have hembRaw : W.permitted (X := H.V) (Y := valI'.X) embRaw := by
      simpa [embRaw, Vpull, A'pull, valI', Wpull, WpullBase, WorkingScheme.withTemplate,
        WorkingScheme.restrictEligible] using hemb
    let embTriangleRaw : embTriangleType targetI' :=
      ⟨⟨⟨embRaw, hembRaw⟩, SystemArrow.comp presIso.onX step.onX⟩,
        (by
          convert htri using 1 <;> rfl), heq_of_eq rfl⟩
    have hEmbTriangleType : embTriangleType targetM = embTriangleType targetI' :=
      congrArg embTriangleType htarget
    let embTriangleM : embTriangleType targetM :=
      Eq.mp hEmbTriangleType.symm embTriangleRaw
    obtain ⟨jAH, hjAH, hcor⟩ :=
      h67R F.M.μ F.μ hνR67M hμR67 F.M.hμ F.hμ (F.hM.symm ▸ F.hνμ) H.V
        valI'XAtM F.C embTriangleM.1.1.1 H.jVC embTriangleM.1.1.2 H.hjVC
    let jType : objPackage → Type u := fun q =>
      SystemArrow K S (sysOf q) (W.asSystem F.hμ F.C)
    let jPermType : objPackage → Type u := fun q =>
      { j : jType q // W.permitted (X := q.2) (Y := F.C) j }
    let corBuiltType : objPackage → Type u := fun q =>
      { p : embTriangleType q × jPermType q //
        SystemArrow.comp p.1.1.1 p.2.1 = H.jVC }
    let corBuiltM : corBuiltType targetM :=
      ⟨⟨embTriangleM, ⟨jAH, hjAH⟩⟩, hcor⟩
    have hCorBuiltType : corBuiltType targetM = corBuiltType targetI' :=
      congrArg corBuiltType htarget
    let corBuiltRaw : corBuiltType targetI' := Eq.mp hCorBuiltType corBuiltM
    let embBuilt : embType targetI' := corBuiltRaw.1.1.1.1.1
    let hembBuilt : W.permitted (X := H.V) (Y := valI'.X) embBuilt :=
      corBuiltRaw.1.1.1.1.2
    have htriBuilt : SystemArrow.comp H.iAV embBuilt =
        SystemArrow.comp presIso.onX step.onX :=
      corBuiltRaw.1.1.2.1.trans (eq_of_heq corBuiltRaw.1.1.2.2)
    let jAHBuilt := corBuiltRaw.1.2.1
    let hjAHBuilt := corBuiltRaw.1.2.2
    let hcorBuilt := corBuiltRaw.2
    let idxYI' : {κ : Cardinal.{u} // κ ∈ W.eligible} := ⟨valI'.μ, valI'.hμ⟩
    let targetYI' : objPackage := ⟨idxYI', valI'.Y⟩
    let targetYM : objPackage :=
      ⟨idxM, Eq.mp hobjType.symm valI'.Y⟩
    have htargetY : targetYM = targetYI' := by
      apply Sigma.ext hidx
      change HEq (Eq.mp hobjType.symm valI'.Y) valI'.Y
      exact eqRec_heq (φ := fun T : Type u => T) hobjType.symm valI'.Y
    let sysYOf : objPackage → SystemObject K S := fun q =>
      W.asSystem q.1.2 q.2
    let layUType : objPackage → Type u := fun q =>
      { f : SystemArrow K S (W.asSystem F.M.hμ F.M.Y) (sysYOf q) //
        W.permitted (X := F.M.Y) (Y := q.2) f }
    let layAType : objPackage → Type u := fun q =>
      { f : SystemArrow K S (W.asSystem valI'.hμ valI'.X) (sysYOf q) //
        W.permitted (X := valI'.X) (Y := q.2) f }
    let layoutType : objPackage → Type u := fun q =>
      { p : layUType q × layAType q //
        (SystemArrow.comp F.M.incl p.1.1 =
          SystemArrow.comp (SystemArrow.comp presIso.onX step.onX) p.2.1) ∧
        (∃ e1 : F.M.bIdx ≃
            (P.assign valI'.hμ valI'.X).idx,
          SameGaloisType
            (⟨q.1.1, q.1.2, q.2, p.2.1, p.2.2, F.M.bIdx,
              fun j => p.1.1.mapOcc (F.M.b j)⟩ :
              TupleOver K S W valI'.hμ valI'.X)
            (P.assign valI'.hμ valI'.X) e1 (Equiv.refl _))}
    let layUraw := SystemArrow.comp presIso.onY step.onY
    let layAraw := valI'.incl
    have hlayUraw : W.permitted (X := F.M.Y) (Y := valI'.Y) layUraw :=
      W.comp presIso.onY step.onY presIso.onY_arrow step.onY_arrow
    have hlayAraw : W.permitted (X := valI'.X) (Y := valI'.Y) layAraw :=
      valI'.incl_arrow
    have hglueRaw : SystemArrow.comp F.M.incl layUraw =
        SystemArrow.comp (SystemArrow.comp presIso.onX step.onX) layAraw := by
      rw [← SystemArrow.comp_assoc, presIso.comm, SystemArrow.comp_assoc, step.comm,
        ← SystemArrow.comp_assoc]
      rfl
    have hfreeRaw := infra84_marked_realizes_composite presIso step
    let layoutRaw : layoutType targetYI' :=
      ⟨⟨⟨layUraw, hlayUraw⟩, ⟨layAraw, hlayAraw⟩⟩, hglueRaw, hfreeRaw⟩
    have hLayoutType : layoutType targetYM = layoutType targetYI' :=
      congrArg layoutType htargetY
    let layoutM : layoutType targetYM := Eq.mp hLayoutType.symm layoutRaw
    let UH := targetYM.2
    let layU := layoutM.1.1.1
    let hlayU := layoutM.1.1.2
    let layA := layoutM.1.2.1
    let hlayA := layoutM.1.2.2
    let hglue := layoutM.2.1
    let hfree := layoutM.2.2
    have hAmalgamation : General.AmalgamationAt W F.hμ :=
      source.source.amalgamation F.μ
        (source.source.data.hTR (hR67.1 hμR67)) F.hμ
    refine ⟨{
      V := H.V
      iAV := H.iAV
      hiAV := H.hiAV
      jVC := H.jVC
      hjVC := H.hjVC
      hV := H.hcomp
      hcover := H.hcover
      D := D
      H := I
      linH := linI
      wfH := wfI
      neH := neI
      hH := hI
      hcardH := hcardI
      presIso := presIso
      presX := presX
      presY := presY
      H' := I'
      linH' := inferInstance
      wfH' := wfI'
      neH' := ‹Nonempty I'›
      hH' := hI'
      hcardH' := hcardI'
      stripEmb := stripEmb
      stripDecomp := OrderIso.refl _
      stripEmb_decomp := fun _ => rfl
      stripFiber := stripInr I (RetFiber F.M.μ)
      stripFiber_decomp := fun _ => rfl
      step := step
      hlev' := hlevI'.trans F.hM.symm
      emb := embBuilt
      hemb := hembBuilt
      htri := htriBuilt
      jAH := jAHBuilt
      hjAH := hjAHBuilt
      hcor := hcorBuilt
      UH := UH
      layU := layU
      hlayU := hlayU
      layA := layA
      hlayA := hlayA
      hglue := hglue
      hfree := hfree
      hUH := eqRec_heq (φ := fun T : Type u => T) hobjType.symm valI'.Y
    }, ?_, ?_, ?_⟩
    · rfl
    · exact infra_84_built_marg hpack hTA _ hAmalgamation
    · refine ⟨?_, ?_⟩
      · intro v x
        exact hstepX v x
      · intro v x
        exact hstepY v x

end
end AEC
