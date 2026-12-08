module

public import AEC.Section8.Lemma82PointedGeneralSupport
public import AEC.Section8.ComparisonSingle
public import AEC.Section7.RelativeIsolation
public import AEC.Section7.MixedLevel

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

/-- Marks reflect from a larger level (general `W`; mark marginal of mixed reflection). -/
theorem infra_82_mark_reflect_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} (_hpack : IsWorkingPackage W)
    (hiso : P.CommutesWithIso) {M₁ M₂ N₁ N₂ : MarkedPair K S W P}
    (f₁ : MarkedArrow K S W P M₁ N₁) (f₂ : MarkedArrow K S W P M₂ N₂)
    (β : MarkedArrow K S W P N₁ N₂) (σ : M₁.bIdx ≃ M₂.bIdx)
    (hβσ : β.markMap = f₁.markMap.symm.trans (σ.trans f₂.markMap))
    (hM : M₁.μ = M₂.μ) (hN : N₁.μ = N₂.μ) (hlev : M₁.μ ≤ N₁.μ)
    (e : SystemArrow K S (W.asSystem M₁.hμ M₁.X) (W.asSystem M₂.hμ M₂.X))
    (he : W.permitted (X := M₁.X) (Y := M₂.X) e)
    (hbij : ∀ v, Function.Bijective (e.onVertex v)) :
    SameGaloisType (asTuple M₁.incl M₁.incl_arrow M₁.b)
      ((infra_82_markVia_general σ).restrict e he) (Equiv.refl _) (Equiv.refl _) := by
  sorry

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