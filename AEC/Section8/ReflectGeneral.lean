module

public import AEC.Section8.Lemma82PointedGeneralSupport
public import AEC.Section8.ComparisonSingle
public import AEC.Section7.RelativeIsolation
public import AEC.Section7.MixedLevel
public import AEC.Section8.TiedAlongGeneral
public import AEC.Section8.infra_82_mark_positional_general
public import AEC.Section8.infra_82_mark_type_iso_general
public import AEC.Section7.infra_79s_galois_trans

@[expose] public section

namespace AEC
section

universe u

open Cardinal Classical FirstOrder Function

/-- Arrows are injective on occurrences (any shape). -/
theorem infra_82_mapOcc_injective_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {X Y : SystemObject K S} (g : SystemArrow K S X Y)
    {a b : Occurrence K S X} (h : g.mapOcc a = g.mapOcc b) : a = b := by
  obtain ⟨v, x⟩ := a
  obtain ⟨w, y⟩ := b
  have hvw : v = w := congrArg Sigma.fst h
  subst hvw
  have hxy := eq_of_heq (Sigma.mk.inj h).2
  exact congrArg (Sigma.mk v) ((g.onVertex v).injective hxy)

/-- Bounded homogeneity between objects at equal levels (general `W`). -/
theorem infra_82_diagram_iso_cross_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    (hμν : μ = ν) (X : W.Object μ hμ) (Y : W.Object ν hν) {α : Type u}
    (xs : α → Occurrence K S (W.asSystem hμ X))
    (ys : α → Occurrence K S (W.asSystem hν Y)) (hα : #α < μ)
    (h : W.DiagramEq (X := X) (Y := Y) xs ys) :
    ∃ f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν Y),
      (∀ v, Function.Bijective (f.onVertex v)) ∧ W.permitted (X := X) (Y := Y) f ∧
      ∀ i, ys i = f.mapOcc (xs i) := by
  subst hμν
  obtain ⟨f, hf, hmap⟩ := (W.diagram_iso X Y xs ys hα).mp h
  exact ⟨f, W.isStructIso_bijective X Y f hf, W.structural_iso X Y f hf, hmap⟩

/-- Diagram equality between equal-level objects transfers equalities of entries. -/
theorem infra_82_diag_eq_transfer_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    (hμν : μ = ν) (X : W.Object μ hμ) (Y : W.Object ν hν) {α : Type u}
    {xs : α → Occurrence K S (W.asSystem hμ X)}
    {ys : α → Occurrence K S (W.asSystem hν Y)} (hα : #α < μ)
    (h : W.DiagramEq (X := X) (Y := Y) xs ys) (i j : α) (hij : xs i = xs j) :
    ys i = ys j := by
  obtain ⟨f, -, -, hmap⟩ := infra_82_diagram_iso_cross_general hμν X Y xs ys hα h
  rw [hmap i, hmap j, hij]

/-- The image of a pair's mark along a marked arrow, as a tuple over the target base. -/
def infra_82_markImage_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {M N : MarkedPair K S W P} (f : MarkedArrow K S W P M N) :
    TupleOver K S W N.hμ N.X :=
  ⟨N.μ, N.hμ, N.Y, N.incl, N.incl_arrow, M.bIdx, fun k => N.b (f.markMap k)⟩

/-- Composition of marked arrows (general `W`). -/
noncomputable def infra_82_markedComp_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {M N L : MarkedPair K S W P} (f : MarkedArrow K S W P M N)
    (g : MarkedArrow K S W P N L) : MarkedArrow K S W P M L where
  onX := SystemArrow.comp f.onX g.onX
  onY := SystemArrow.comp f.onY g.onY
  onX_arrow := W.comp f.onX g.onX f.onX_arrow g.onX_arrow
  onY_arrow := W.comp f.onY g.onY f.onY_arrow g.onY_arrow
  comm := by
    rw [← SystemArrow.comp_assoc, f.comm, SystemArrow.comp_assoc, g.comm, ← SystemArrow.comp_assoc]
  markMap := f.markMap.trans g.markMap
  preserves_mark := fun i => by
    have h1' : f.onY.mapOcc (M.b i) = N.b (f.markMap i) := f.preserves_mark i
    have h2' : g.onY.mapOcc (N.b (f.markMap i)) = L.b (g.markMap (f.markMap i)) :=
      g.preserves_mark (f.markMap i)
    exact (congrArg g.onY.mapOcc h1').trans h2'

/-- The small mark read through `σ`, as a tuple over `M₂.X`. -/
def infra_82_markVia_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {M₁ M₂ : MarkedPair K S W P} (σ : M₁.bIdx ≃ M₂.bIdx) :
    TupleOver K S W M₂.hμ M₂.X :=
  ⟨M₂.μ, M₂.hμ, M₂.Y, M₂.incl, M₂.incl_arrow, M₁.bIdx, fun k => M₂.b (σ k)⟩

theorem infra_82_mark_ext_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {M N : MarkedPair K S W P} (f : MarkedArrow K S W P M N) :
    SameGaloisType (asTuple M.incl M.incl_arrow M.b)
      ((infra_82_markImage_general f).restrict f.onX f.onX_arrow) (Equiv.refl _) (Equiv.refl _) := by
  refine ⟨N.μ, N.hμ, N.Y, f.onY, SystemArrow.refl _, f.onY_arrow,
    W.structural_iso _ _ _ (W.isStructIso_refl _), fun v => ?_, fun i => ?_⟩
  · have h := congrArg (fun g => SystemArrow.onVertex g v) f.comm
    change (f.onY.onVertex v).comp (M.incl.onVertex v) =
      (Language.Embedding.refl K.τ _).comp ((N.incl.onVertex v).comp (f.onX.onVertex v))
    rw [Language.Embedding.refl_comp]
    exact h
  · have h := f.preserves_mark i
    change (⟨(M.b i).1, f.onY.onVertex (M.b i).1 (M.b i).2⟩ :
        Occurrence K S (W.asSystem N.hμ N.Y)) =
      ⟨(N.b (f.markMap i)).1, (Language.Embedding.refl K.τ _) (N.b (f.markMap i)).2⟩
    rw [h]
    rfl

/-- Reindex a Galois equality to the common index `q.idx` (`infra_73_sgt_uncommon`, general `W`). -/
theorem infra_82_sgt_uncommon_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    {q q' : TupleOver K S W hμ A} {ι : Type u} {e : q.idx ≃ ι} {e' : q'.idx ≃ ι}
    (h : SameGaloisType q q' e e') :
    SameGaloisType q q' (e.trans e'.symm) (Equiv.refl q'.idx) := by
  rcases h with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩
  refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, ?_⟩
  intro k
  have hv := hval (e' k)
  rw [Equiv.symm_apply_apply] at hv
  exact hv

/-- If a pair isomorphism `β` matches the marks along `f₁⁻¹ ∘ σ ∘ f₂`, then `M₂`'s mark read
through `σ` is, over `M₂.X`, the restriction along `f₂` of the image of `M₁`'s mark along `β ∘ f₁`. -/
theorem infra_82_markVia_ext_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {M₁ M₂ N₁ N₂ : MarkedPair K S W P}
    (f₁ : MarkedArrow K S W P M₁ N₁) (f₂ : MarkedArrow K S W P M₂ N₂)
    (β : MarkedArrow K S W P N₁ N₂) (σ : M₁.bIdx ≃ M₂.bIdx)
    (hβσ : β.markMap = f₁.markMap.symm.trans (σ.trans f₂.markMap)) :
    SameGaloisType (infra_82_markVia_general σ)
      ((infra_82_markImage_general (infra_82_markedComp_general f₁ β)).restrict f₂.onX f₂.onX_arrow)
      (Equiv.refl _) (Equiv.refl _) := by
  refine ⟨N₂.μ, N₂.hμ, N₂.Y, f₂.onY, SystemArrow.refl _, f₂.onY_arrow,
    W.structural_iso _ _ _ (W.isStructIso_refl _), fun v => ?_, fun i => ?_⟩
  · have h := congrArg (fun g => SystemArrow.onVertex g v) f₂.comm
    change (f₂.onY.onVertex v).comp (M₂.incl.onVertex v) =
      (Language.Embedding.refl K.τ _).comp ((N₂.incl.onVertex v).comp (f₂.onX.onVertex v))
    rw [Language.Embedding.refl_comp]
    exact h
  · have h := f₂.preserves_mark (σ i)
    have hm : β.markMap (f₁.markMap i) = f₂.markMap (σ i) := by
      have h :=
        (congrArg (fun e => e (f₁.markMap i)) hβσ.symm).symm
      suffices σ (f₁.markMap.symm (f₁.markMap i)) = σ i from congrArg f₂.markMap this ▸ h
      exact congrArg σ (Equiv.symm_apply_apply (f₁.markMap) i)
    change (⟨(M₂.b (σ i)).1, f₂.onY.onVertex (M₂.b (σ i)).1 (M₂.b (σ i)).2⟩ :
        Occurrence K S (W.asSystem N₂.hμ N₂.Y)) =
      ⟨(N₂.b (β.markMap (f₁.markMap i))).1,
        (Language.Embedding.refl K.τ _) (N₂.b (β.markMap (f₁.markMap i))).2⟩
    rw [h, hm]
    rfl

/-- Galois transitivity at one base level when every host sits at the amalgamation level `μ`. -/
theorem infra_82_sgt_trans_amalg_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    (hpack : IsWorkingPackage W) (hap : General.AmalgamationAt W hμ) {A : W.Object μ hμ}
    {t1 t2 t3 : TupleOver K S W hμ A} {e12 : t1.idx ≃ t2.idx} {e32 : t3.idx ≃ t2.idx}
    (hν1 : t1.ν = μ) (hν2 : t2.ν = μ) (hν3 : t3.ν = μ)
    (h12 : SameGaloisType t1 t2 e12 (Equiv.refl t2.idx))
    (h32 : SameGaloisType t2 t3 (Equiv.refl t2.idx) e32) :
    SameGaloisType t1 t3 e12 e32 :=
  General.isolation_trans hpack hap hν1 hν2 hν3 h12 h32

/-- Pull a Galois equality of a carried mark back along a marked arrow: the carried mark of `N`
read over `M.X` along `f.onX` and the mark of `M` have the same type over `M.X` (the witness is
`f.onY` followed by the old witness). -/
theorem infra_82_sgt_pull_mark_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {M N : MarkedPair K S W P} (f : MarkedArrow K S W P M N) {ι κ : Type u} (τ : ι → M.bIdx)
    {t : TupleOver K S W M.hμ M.X} {a : ι ≃ κ} {c : t.idx ≃ κ}
    (h : SameGaloisType ((asTuple N.incl N.incl_arrow (fun k => N.b (f.markMap (τ k)))).restrict
      f.onX f.onX_arrow) t a c) :
    SameGaloisType (asTuple M.incl M.incl_arrow (fun k => M.b (τ k))) t a c := by
  rcases h with ⟨ρ, hρ, top, g1, g2, hg1, hg2, hc, hv⟩
  refine ⟨ρ, hρ, top, SystemArrow.comp f.onY g1, g2, W.comp _ _ f.onY_arrow hg1, hg2,
    fun v => ?_, fun i => ?_⟩
  · have h : (f.onY.onVertex v).comp (M.incl.onVertex v) =
        (N.incl.onVertex v).comp (f.onX.onVertex v) :=
      congrArg (fun φ => SystemArrow.onVertex φ v) f.comm
    rw [← hc v]
    ext x
    exact congrArg (fun y => g1.onVertex v y) (DFunLike.congr_fun h x)
  · have h' : f.onY.mapOcc (M.b (τ (a.symm i))) = N.b (f.markMap (τ (a.symm i))) :=
      f.preserves_mark (τ (a.symm i))
    exact (congrArg g1.mapOcc h').trans (hv i)

/-- Collapse the two matchings of a Galois equality into one matching `φ`. -/
theorem infra_82_sgt_collapse_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    {κ : Type u} {t1 t2 : TupleOver K S W hμ A} {e1 : t1.idx ≃ κ} {e2 : t2.idx ≃ κ}
    (h : SameGaloisType t1 t2 e1 e2) (φ : t1.idx ≃ t2.idx)
    (heq : ∀ j, e2.symm (e1 j) = φ j) :
    SameGaloisType t1 t2 φ (Equiv.refl _) := by
  rcases h with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, hv⟩
  refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, fun i => ?_⟩
  have h := hv (e1 (φ.symm i))
  have ht : e2.symm (e1 (φ.symm i)) = i := by rw [heq, Equiv.apply_symm_apply]
  rw [Equiv.symm_apply_apply, ht] at h
  exact h

/-- Bookkeeping of positional matchings for `infra_82_mark_reflect_general`. -/
theorem infra_82_reflect_pointwise_general {B1 A1 A2 B2 BN AN : Type u} {F : Type*}
    (r1 : B1 ≃ A1) (a1 : A1 ≃ F) (a2 : A2 ≃ F) (r2 : B2 ≃ A2) (rN : BN ≃ AN) (aN : AN ≃ F)
    (j : B1) :
    r1.symm (a1.symm (aN (rN (rN.symm (aN.symm (a2 (r2 (r2.symm (a2.symm (a1 (r1 j))))))))))) =
      j := by
  simp

/-- **Marks reflect from a larger level (general `W`; mark marginal of mixed reflection).**
Lemma 8.2 (aec.tex 3323): "Moreover, comparisons of bounded pair tuples are preserved and
reflected when two pairs at one common small level are mapped to two pairs at a common larger
eligible level. All tuple lengths and the bounds needed for the comparison are strictly below the
smaller level." Marked arrows `f₁ : M₁ → N₁`, `f₂ : M₂ → N₂` and a marked arrow `β : N₁ → N₂`
matching the marks along `f₁⁻¹ ∘ σ ∘ f₂`: every structural isomorphism `e : M₁.X ≅ M₂.X` carries
`tp(b₁/M₁.X)` to the type of `M₂`'s mark read through `σ`.
REPAIR OF STUB DECOMPOSITION (Dec 8; not of the paper): the stub had the threshold shape (`∃ θ`,
levels in `R` above `θ`), which cannot absorb the closure refinements the proof uses: uniqueness of
free lifts (Theorem 6.10 "at a sufficiently closed level", 2710, `infra_610s_unique`) and
amalgamation (Theorem 6.6 "At sufficiently closed levels, C has amalgamation", 2643,
`infra_79s_amalgam_subclass`). It now returns an eligible subclass `T` of `R` (as
`infra_82_mixed_preserve_lift_list`, 96ab7a5) and takes `[CategoricalUnbounded K]` (as
`lemma_8_2`). Nothing in Lean called the old form. Proof: port of `infra_82_mark_reflect_single`;
its positional step is `infra_82_mark_positional_general` (uniqueness plus
`infra_82_mark_tied_general`), its Galois transitivities are `General.isolation_trans` at the
amalgamation levels `N₂.μ` and `M₁.μ`, and the iso step is `infra_82_mark_type_iso_general`. -/
theorem infra_82_mark_reflect_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K]
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} (hpack : IsWorkingPackage W)
    (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ _hT : EligibleSubclass R T, ∀ {M₁ M₂ N₁ N₂ : MarkedPair K S W P}
    (f₁ : MarkedArrow K S W P M₁ N₁) (f₂ : MarkedArrow K S W P M₂ N₂)
    (β : MarkedArrow K S W P N₁ N₂) (σ : M₁.bIdx ≃ M₂.bIdx)
    (hβσ : β.markMap = f₁.markMap.symm.trans (σ.trans f₂.markMap))
    (hM : M₁.μ = M₂.μ) (hN : N₁.μ = N₂.μ) (hlev : M₁.μ ≤ N₁.μ)
    (hMT : M₁.μ ∈ T) (hNT : N₁.μ ∈ T)
    (e : SystemArrow K S (W.asSystem M₁.hμ M₁.X) (W.asSystem M₂.hμ M₂.X))
    (he : W.permitted (X := M₁.X) (Y := M₂.X) e)
    (hbij : ∀ v, Function.Bijective (e.onVertex v)),
    SameGaloisType (asTuple M₁.incl M₁.incl_arrow M₁.b)
      ((infra_82_markVia_general σ).restrict e he) (Equiv.refl _) (Equiv.refl _) := by
  classical
  obtain ⟨T1, hT1, Hpos⟩ := infra_82_mark_positional_general W P hpack hTA R hR
  have hT1W : EligibleSubclass W.eligible T1 := ⟨fun _ h => hR.1 (hT1.1 h), hT1.2⟩
  obtain ⟨T, hT, Ham⟩ := infra_79s_amalgam_subclass W hpack T1 hT1W
  refine ⟨T, ⟨fun _ h => hT1.1 (hT.1 h), hT.2⟩, ?_⟩
  intro M₁ M₂ N₁ N₂ f₁ f₂ β σ hβσ hM hN hlev hMT hNT e he hbij
  have hM2T : M₂.μ ∈ T := hM ▸ hMT
  have hN2T : N₂.μ ∈ T := hN ▸ hNT
  have hlevg : M₁.μ ≤ N₂.μ := hN ▸ hlev
  have hlev₂ : M₂.μ ≤ N₂.μ := hM ▸ hN ▸ hlev
  let g := infra_82_markedComp_general f₁ β
  -- positional step at `N₂` for `β ∘ f₁` and for `f₂`
  have PQ := Hpos M₁ N₂ g (hT.1 hMT) (hT.1 hN2T) hlevg
  have Pf := Hpos M₂ N₂ f₂ (hT.1 hM2T) (hT.1 hN2T) hlev₂
  -- Galois transitivity at the amalgamation level `N₂.μ`
  have PQ' := infra_82_sgt_uncommon_general PQ
  have Pf' := SameGaloisType.symm (infra_82_sgt_uncommon_general Pf)
  have H := General.isolation_trans hpack (Ham _ hN2T N₂.hμ) rfl rfl rfl PQ' Pf'
  -- `β ∘ f₁` carries the small mark to `N₂`'s mark through `σ` and `f₂`
  have hg : (fun k => N₂.b (g.markMap k)) = fun k => N₂.b (f₂.markMap (σ k)) := by
    funext k
    change N₂.b (β.markMap (f₁.markMap k)) = _
    rw [hβσ]
    simp
  rw [hg] at H
  -- restrict along `f₂.onX` and pull both sides back along `f₂.onY`
  have Hr := infra_82_sameGalois_restrict_general f₂.onX f₂.onX_arrow H
  have H1 := infra_82_sgt_pull_mark_general f₂ σ Hr
  have H2 := infra_82_sgt_pull_mark_general f₂ (fun k => k) (SameGaloisType.symm H1)
  have D := infra_82_sameGalois_restrict_general e he (SameGaloisType.symm H2)
  -- the iso step at the amalgamation level `M₁.μ`
  have I := infra_82_mark_type_iso_general hpack P hiso M₁ M₂ hM (Ham _ hMT M₁.hμ) e he hbij
  have D' := SameGaloisType.swap_refl (infra_82_sgt_uncommon_general (SameGaloisType.symm D))
  have F := General.isolation_trans hpack (Ham _ hMT M₁.hμ) rfl hM.symm hM.symm I D'
  refine infra_82_sgt_collapse_general F (Equiv.refl _) (fun j => ?_)
  exact infra_82_reflect_pointwise_general M₁.realEq (P.arity M₁.hμ M₁.X) (P.arity M₂.hμ M₂.X)
    M₂.realEq N₂.realEq (P.arity N₂.hμ N₂.X) j

/-- Single-model specialization (re-export). -/
theorem infra_82_mark_reflect_general_single {K : AbstractElementaryClass.{u}}
    (P : SingleModelData K) {Pr : StationaryPrescription K oneVertexShape P.scheme}
    (hiso : Pr.CommutesWithIso) (hTA : Pr.TiedAlong)
    {M₁ M₂ N₁ N₂ : MarkedPair K oneVertexShape P.scheme Pr}
    (f₁ : MarkedArrow K oneVertexShape P.scheme Pr M₁ N₁)
    (f₂ : MarkedArrow K oneVertexShape P.scheme Pr M₂ N₂)
    (β : MarkedArrow K oneVertexShape P.scheme Pr N₁ N₂) (σ : M₁.bIdx ≃ M₂.bIdx)
    (hβσ : β.markMap = f₁.markMap.symm.trans (σ.trans f₂.markMap))
    (hM : M₁.μ = M₂.μ) (hN : N₁.μ = N₂.μ) (hlev : M₁.μ ≤ N₁.μ)
    (hMrec : M₁.μ ∈ recursionClosedLevels P ℵ₀)
    (e : SystemArrow K oneVertexShape (P.scheme.asSystem M₁.hμ M₁.X)
      (P.scheme.asSystem M₂.hμ M₂.X))
    (hbij : ∀ v, Function.Bijective (e.onVertex v)) :
    SameGaloisType (asTuple M₁.incl M₁.incl_arrow M₁.b)
      ((infra_82_markVia σ).restrict e trivial) (Equiv.refl _) (Equiv.refl _) :=
  infra_82_mark_reflect_single hiso hTA f₁ f₂ β σ hβσ hM hN hlev hMrec e hbij

end
end AEC