module

public import AEC.Section8.Lemma84Layout
public import AEC.Section8.infra_84_layout_type_general
public import AEC.Section8.infra_84_local_real_general
public import AEC.Section8.infra_84_placed_general
public import AEC.Section8.infra_84_layout_bound_general
public import AEC.Section7.infra_72_testing_tail
public import AEC.Section8.infra_84_questioned_C_factor_general
public import AEC.Section8.infra_84_questioned_bounded_separation_general

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: aec.tex:3416
- step: Disagreement on the questioned test yields a small joint test from U and C.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.4 proof, aec.tex 3416): "If the two candidates disagree on the
questioned test, their placed comparisons disagree and yield a witness within that
bound. Its second-part parameters lie in A_{H'}, already embedded into C; its
first-part parameters lie in the original U. This is the required small witness."

The witness is one joint test from `U` and `C` of size at most `g(max(σ, ℵ₀))`, the
Proposition 6.3 bound of `TT`, on which `v` and `v'` disagree. The `C`-part factors
through `A_{H'} → C`. Tests in `U'` are read by the specified map. This is not
`Lemma84Conclusion`. The frame's levels are also required to lie in the retained
Lemma 8.3 source tail, so its presentations are available at these exact levels.

Fidelity note (Dec 11 audit): the paper's `k(σ)` is the Proposition 6.3 function for the fixed
two-segment layout (8) with designated term parts ("Close ν under the testing and placement
costs for this fixed layout"; Proposition 6.3 is stated per fixed natural layout, and designated
parts are covered by its ordinal-vector argument). Here the bound is `TT.g (max σ ℵ₀)`, the
whole-model testing function of `Infra72TestingTail` (`infra_84_layout_bound_general` identifies
the two). That identification is an interpretation, not in the paper, and may be stronger than
the paper's claim; a faithful form would carry its own layout-testing function with closure of
`ν` under it. The `AH`, `jAH` witnesses are also existential, which is weaker than "A_{H'},
already embedded into C".
-/
theorem infra_84_small_witness_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD)
    (_hfix : DDFixedPres W DD) (_hiso : P.CommutesWithIso) (_hTA : P.TiedAlongGeneral)
    (_hord : IsOrdinaryScheme W) (_hElig : EligibleSubclass W.eligible W.eligible)
    (_hsub : Infra84Subobject W) (_hstrip : Infra84Strip)
    (_hembed : Infra84Embed W) (_h67 : Infra84Cor67 W) (_hbound : Infra84Bound W)
    (source : Infra84TailData W P DD)
    (layout : Infra84LayoutTail W P source)
    (TT : Infra72TestingTail W W.eligible) (F : Infra84Frame W P)
    (hνlayout : F.ν ∈ layout.T) (hμlayout : F.μ ∈ layout.T)
    (hνsource : F.ν ∈ source.source.data.T)
    (hμsource : F.μ ∈ source.source.data.T)
    (hνT : F.ν ∈ TT.T) (σ : Cardinal.{u}) (hσ : σ < F.ν)
    {α : Type u} (v : α → Occurrence K S (W.asSystem F.hμ F.Tt))
    (v' : α → Occurrence K S (W.asSystem F.hμ F.Tt')) (hα : #α ≤ σ)
    (hdis : ¬ W.DiagramEq (X := F.Tt) (Y := F.Tt')
      (F.candT v F.ZU F.ZC) (F.candT' v' F.ZU F.ZC)) :
    ∃ (ιU' ιC' : Type u)
      (ZU' : ιU' → Occurrence K S (W.asSystem F.M.hμ F.M.Y))
      (ZC' : ιC' → Occurrence K S (W.asSystem F.hμ F.C))
      (AH : W.Object F.M.μ F.M.hμ)
      (jAH : SystemArrow K S (W.asSystem F.M.hμ AH) (W.asSystem F.hμ F.C)),
      W.permitted (X := AH) (Y := F.C) jAH ∧
      #ιU' + #ιC' ≤ TT.g (max σ ℵ₀) ∧
      (∃ z : ιC' → Occurrence K S (W.asSystem F.M.hμ AH), ∀ i, ZC' i = jAH.mapOcc (z i)) ∧
      ¬ W.DiagramEq (X := F.Tt) (Y := F.Tt')
        (F.candT v ZU' ZC') (F.candT' v' ZU' ZC') := by
  obtain ⟨B, zC, hzC, ⟨localRealizations⟩⟩ :=
    infra_84_questioned_local_realizations_general W hpack layout F hνlayout hμlayout
      hσ v v' hα
  exact infra_84_questioned_bounded_separation_general W TT F hνT σ hσ v v' hα
    B zC hzC localRealizations hdis

end
end AEC
