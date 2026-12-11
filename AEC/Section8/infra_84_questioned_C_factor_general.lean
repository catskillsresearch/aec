module

public import AEC.Section8.infra_84_layout_type_general
public import AEC.Section8.infra_84_local_real_general
public import AEC.Section8.infra_84_local_sat_general

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: aec.tex:3407–3411
- step: The questioned C-parameters factor through A_{H'}.

The paper first puts the questioned `C`-tuple inside `V`, then embeds `V` into
`A_{H'}` over `A`, and finally maps `A_{H'}` into `C`. This helper records that
factorization at the occurrence level for the assembled layout.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_84_questioned_C_factor_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {F : Infra84Frame W P} (B : Infra84Built F) :
    ∃ z : F.questC → Occurrence K S (W.asSystem B.base.hμ B.AH),
      ∀ i, F.ZC i = B.jAH.mapOcc (z i) := by
  choose y hy using B.hcover
  refine ⟨fun i => B.emb.mapOcc (y i), fun i => ?_⟩
  calc
    F.ZC i = B.jVC.mapOcc (y i) := hy i
    _ = (SystemArrow.comp B.emb B.jAH).mapOcc (y i) := by rw [B.hcor]
    _ = B.jAH.mapOcc (B.emb.mapOcc (y i)) := rfl

/-- The tested `U,C`-tuple, with the `C`-part lifted into `A_{H'}`, has the same
bounded diagram in `T` and `T'` as its reading in `U_{H'}`. This packages the paper's
layout comparison (aec.tex 3411–3413) together with its factorization step
(aec.tex 3407–3411), before the separate placement argument shrinks the test. -/
theorem infra_84_questioned_layout_comparison_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalUnbounded K] {W : WorkingScheme K S}
    {P : StationaryPrescription K S W} {DD : DistinguishedData W}
    {source : Infra84TailData W P DD} (layout : Infra84LayoutTail W P source)
    (F : Infra84Frame W P) (hνlayout : F.ν ∈ layout.T) (hμlayout : F.μ ∈ layout.T) :
    ∃ B : Infra84Built F,
      ∃ z : F.questC → Occurrence K S (W.asSystem B.base.hμ B.AH),
        (∀ i, F.ZC i = B.jAH.mapOcc (z i)) ∧
        W.DiagramEq (X := F.Tt) (Y := B.UH)
          (B.jointT F.ZU z).val (B.jointUH F.ZU z).val ∧
        W.DiagramEq (X := F.Tt') (Y := B.UH)
          (B.jointT' F.ZU z).val (B.jointUH F.ZU z).val := by
  obtain ⟨B, _hD, _hstep, hcomparison⟩ := layout.built F hνlayout hμlayout
  obtain ⟨z, hz⟩ := infra_84_questioned_C_factor_general B
  let ιU := F.questU
  let ιC := F.questC
  have hq : Cardinal.mk ιU + Cardinal.mk ιC < F.ν := F.hquest
  have hquestU : Cardinal.mk ιU < F.ν :=
    (self_le_add_right (Cardinal.mk ιU) (Cardinal.mk ιC)).trans_lt hq
  have hquestC : Cardinal.mk ιC < F.ν :=
    (self_le_add_left (Cardinal.mk ιC) (Cardinal.mk ιU)).trans_lt hq
  have hbounded := hcomparison F.ZU hquestU z hquestC
  exact ⟨B, z, hz, hbounded.2.2.1, hbounded.2.2.2⟩

/-- The two candidate tuples have local realizations over the common layout. The
layout parameters are retained as one concatenated tuple, so overlaps between the two
parts are preserved. -/
structure Infra84QuestionedLocalRealizations {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    (F : Infra84Frame W P) (B : Infra84Built F)
    (z : F.questC → Occurrence K S (W.asSystem B.base.hμ B.AH))
    {α : Type u}
    (v : α → Occurrence K S (W.asSystem F.hμ F.Tt))
    (v' : α → Occurrence K S (W.asSystem F.hμ F.Tt')) where
  leftHost : W.Object F.M.μ F.M.hμ
  leftArrow : SystemArrow K S (W.asSystem F.M.hμ B.UH) (W.asSystem F.M.hμ leftHost)
  leftTuple : ((F.questU ⊕ F.M.bIdx) ⊕ F.questC) ⊕ α →
    Occurrence K S (W.asSystem F.M.hμ leftHost)
  leftPermitted : W.permitted (X := B.UH) (Y := leftHost) leftArrow
  leftLayout : ∀ i, leftTuple (Sum.inl i) = leftArrow.mapOcc ((B.jointUH F.ZU z).val i)
  leftRealizes : W.DiagramEq (X := leftHost) (Y := F.Tt) leftTuple
    (Sum.elim (B.jointT F.ZU z).val v)
  rightHost : W.Object F.M.μ F.M.hμ
  rightArrow : SystemArrow K S (W.asSystem F.M.hμ B.UH) (W.asSystem F.M.hμ rightHost)
  rightTuple : ((F.questU ⊕ F.M.bIdx) ⊕ F.questC) ⊕ α →
    Occurrence K S (W.asSystem F.M.hμ rightHost)
  rightPermitted : W.permitted (X := B.UH) (Y := rightHost) rightArrow
  rightLayout : ∀ i, rightTuple (Sum.inl i) = rightArrow.mapOcc ((B.jointUH F.ZU z).val i)
  rightRealizes : W.DiagramEq (X := rightHost) (Y := F.Tt') rightTuple
    (Sum.elim (B.jointT' F.ZU z).val v')

/-- Localize both questioned candidates over `U_{H'}` using mixed saturation
(aec.tex:3373, corresponding to the first sentence at aec.tex:3414 in the aligned
proof step). This is the lower-level diagram realization needed before applying
Lemma 6.4 and the Proposition 6.3 testing bound. -/
theorem infra_84_questioned_local_realizations_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalUnbounded K] (W : WorkingScheme K S)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W}
    {P : StationaryPrescription K S W} {source : Infra84TailData W P DD}
    (layout : Infra84LayoutTail W P source) (F : Infra84Frame W P)
    (hνlayout : F.ν ∈ layout.T) (hμlayout : F.μ ∈ layout.T)
    {σ : Cardinal.{u}} (hσ : σ < F.ν) {α : Type u}
    (v : α → Occurrence K S (W.asSystem F.hμ F.Tt))
    (v' : α → Occurrence K S (W.asSystem F.hμ F.Tt')) (hα : #α ≤ σ) :
    ∃ B : Infra84Built F,
      ∃ z : F.questC → Occurrence K S (W.asSystem B.base.hμ B.AH),
        (∀ i, F.ZC i = B.jAH.mapOcc (z i)) ∧
        Nonempty (Infra84QuestionedLocalRealizations F B z v v') := by
  obtain ⟨B, z, hz, hcomparisonT, hcomparisonT'⟩ :=
    infra_84_questioned_layout_comparison_general layout F hνlayout hμlayout
  let ιU := F.questU
  let ιC := F.questC
  let I := ((ιU ⊕ F.M.bIdx) ⊕ ιC)
  have hq : Cardinal.mk ιU + Cardinal.mk ιC < F.ν := F.hquest
  have hquestU : Cardinal.mk ιU < F.ν :=
    (self_le_add_right (Cardinal.mk ιU) (Cardinal.mk ιC)).trans_lt hq
  have hquestC : Cardinal.mk ιC < F.ν :=
    (self_le_add_left (Cardinal.mk ιC) (Cardinal.mk ιU)).trans_lt hq
  have hinf : ℵ₀ ≤ F.ν := W.eligible_infinite F.ν F.hν
  haveI : Finite F.M.bIdx :=
    Finite.of_equiv (Fin P.n) (F.M.realEq.trans (P.arity F.M.hμ F.M.X)).symm
  have hb : Cardinal.mk F.M.bIdx < ℵ₀ := Cardinal.lt_aleph0_of_finite _
  have hIb : #(ιU ⊕ F.M.bIdx) < F.ν := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hinf hquestU (hb.trans_le hinf)
  have hI : #I < F.ν := by
    change #((ιU ⊕ F.M.bIdx) ⊕ ιC) < F.ν
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hinf hIb hquestC
  have hIμ : #I < F.M.μ := by
    rw [F.hM]
    exact hI
  have hαlt : #α < F.ν := hα.trans_lt hσ
  have hαltμ : #α < F.M.μ := by
    rw [F.hM]
    exact hαlt
  let xs := (B.jointUH F.ZU z).val
  let baseT := (B.jointT F.ZU z).val
  let baseT' := (B.jointT' F.ZU z).val
  have hdiagT : W.DiagramEq (X := B.UH) (Y := F.Tt) xs baseT :=
    W.diagram_symm F.Tt B.UH baseT xs hcomparisonT
  have hdiagT' : W.DiagramEq (X := B.UH) (Y := F.Tt') xs baseT' :=
    W.diagram_symm F.Tt' B.UH baseT' xs hcomparisonT'
  obtain ⟨leftHost, leftArrow, leftTuple, leftPermitted, leftLayout, leftRealizes⟩ :=
    infra_84_local_real_general W (infra_84_local_sat_general W hpack) B.UH F.Tt
      xs baseT (Sum.elim baseT v) hIμ hαltμ (fun _ => rfl) hdiagT
  obtain ⟨rightHost, rightArrow, rightTuple, rightPermitted, rightLayout, rightRealizes⟩ :=
    infra_84_local_real_general W (infra_84_local_sat_general W hpack) B.UH F.Tt'
      xs baseT' (Sum.elim baseT' v') hIμ hαltμ (fun _ => rfl) hdiagT'
  refine ⟨B, z, hz, ⟨⟨leftHost, leftArrow, leftTuple, leftPermitted, leftLayout, leftRealizes,
    rightHost, rightArrow, rightTuple, rightPermitted, rightLayout, rightRealizes⟩⟩⟩

end
end AEC
