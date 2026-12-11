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

The bound is the paper's `k(σ) < ν` (aec.tex 3417 "Close ν under the testing and placement
costs for this fixed layout"): it is chosen on a tail before the frame, the layout and the
candidates, so it is uniform in the objects. The witness is one joint test from `U` and `C`
of size at most `k ν σ` on which `v` and `v'` disagree; its `C`-part factors through the built
`A_{H'} → C`. Tests in `U'` are read by the specified map. This is not `Lemma84Conclusion`
(it concerns one questioned test of a frame, on a tail where the layout is built). -/
theorem infra_84_small_witness_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W}
    (source : Infra84TailData W P DD)
    (layout : Infra84LayoutTail W P source) :
    ∃ T : Set Cardinal.{u}, ∃ _hT : Tail W.eligible T, T ⊆ layout.T ∧
      ∃ k : Cardinal.{u} → Cardinal.{u} → Cardinal.{u},
        ∀ ν, ν ∈ T → ∀ σ, σ < ν → k ν σ < ν ∧
          ∀ (F : Infra84Frame W P), F.ν = ν → F.μ ∈ T →
            ∀ {α : Type u} (v : α → Occurrence K S (W.asSystem F.hμ F.Tt))
              (v' : α → Occurrence K S (W.asSystem F.hμ F.Tt')), #α ≤ σ →
              ¬ W.DiagramEq (X := F.Tt) (Y := F.Tt')
                (F.candT v F.ZU F.ZC) (F.candT' v' F.ZU F.ZC) →
              ∃ (B : Infra84Built F) (ιU' ιC' : Type u)
                (ZU' : ιU' → Occurrence K S (W.asSystem F.M.hμ F.M.Y))
                (ZC' : ιC' → Occurrence K S (W.asSystem F.hμ F.C)),
                #ιU' + #ιC' ≤ k ν σ ∧
                (∃ z : ιC' → Occurrence K S (W.asSystem B.base.hμ B.AH),
                  ∀ i, ZC' i = B.jAH.mapOcc (z i)) ∧
                ¬ W.DiagramEq (X := F.Tt) (Y := F.Tt')
                  (F.candT v ZU' ZC') (F.candT' v' ZU' ZC') := by
  obtain ⟨T, hT, hTsub, k, hk⟩ := infra_84_questioned_small_test_general W layout
  refine ⟨T, hT, hTsub, k, fun ν hν σ hσ => ⟨(hk ν hν σ hσ).1, ?_⟩⟩
  intro F hFν hFμ α v v' hα hdis
  obtain ⟨B, zC, hzC, ⟨loc⟩⟩ :=
    infra_84_questioned_local_realizations_general W hpack layout F
      (hFν ▸ hTsub hν) (hTsub hFμ) (σ := σ) (hFν ▸ hσ) v v' hα
  obtain ⟨test⟩ := (hk ν hν σ hσ).2 F hFν hFμ v v' hα B zC hzC loc hdis
  obtain ⟨ιU', ιC', ZU', ZC', hle, hfac, hdis'⟩ :=
    infra_84_questioned_bounded_separation_general test
  exact ⟨B, ιU', ιC', ZU', ZC', hle, hfac, hdis'⟩

end
end AEC
