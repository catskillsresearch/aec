module

public import AEC.Section8.Lemma84Layout
public import AEC.Section8.infra_84_tail
public import AEC.Section8.infra_84_small_witness_general
public import AEC.Section8.infra_84_layout_bound_general
public import AEC.Section8.infra_84_thin_scheme_general

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: aec.tex:3405
- step: Agreement on tests of size at most k(σ) determines every joint test of size < ν.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.4, aec.tex 3399–3405): for each `σ < ν` there is a bound `k(σ) < ν`,
uniform in the objects, such that comparisons of `v, v'` on joint tests from `U` and `C`
of size at most `k(σ)` determine their comparisons on all such tests of size `< ν`.

Assembly of aec.tex 3415–3416. `k` is the Proposition 6.3 function of
`infra_84_layout_bound_general`, which does not depend on `H`, `H'`, or `V`. For one
questioned test, the contrapositive of `infra_84_small_witness_general` supplies a
disagreeing test of size at most `k(σ)`; `infra_84_thin_scheme_general` records that this
witness still has size `< ν`.

Fidelity note (Dec 11 audit): the paper's `k(σ)` is the Proposition 6.3 function for the fixed
two-segment layout (8) with designated term parts ("Close ν under the testing and placement
costs for this fixed layout"; Proposition 6.3 is stated per fixed natural layout, and designated
parts are covered by its ordinal-vector argument). Here `k ν σ := TT.g (max σ ℵ₀)`, the
whole-model testing function of `Infra72TestingTail` (`infra_84_layout_bound_general` identifies
the two). That identification is an interpretation, not in the paper, and may be stronger than
the paper's claim; a faithful form would carry its own layout-testing function with closure of
`ν` under it. The `AH`, `jAH` witnesses are also existential, which is weaker than "A_{H'},
already embedded into C".
-/
theorem infra_84_determine_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD)
    (_hfix : DDFixedPres W DD) (_hiso : P.CommutesWithIso) (_hTA : P.TiedAlongGeneral)
    (_hord : IsOrdinaryScheme W) (_hElig : EligibleSubclass W.eligible W.eligible)
    (hsub : Infra84Subobject W) (hstrip : Infra84Strip)
    (hembed : Infra84Embed W) (h67 : Infra84Cor67 W) (hbound : Infra84Bound W) :
    Lemma84Conclusion W P := by
  obtain ⟨tail⟩ :=
    infra_84_tail W _hpack _harr _hfix _hiso _hTA _hord _hElig
  obtain ⟨layout⟩ :=
    infra_84_layout_type_general W P _hpack _harr _hfix _hiso _hTA _hord _hElig
      tail hsub hstrip hembed h67
  have hready := tail.ready
  obtain ⟨TT, _⟩ := hready.hembed
  let common := layout.T ∩ TT.T
  have hcommonEligible : EligibleSubclass W.eligible common :=
    EligibleSubclass.inter layout.eligible TT.subclass
  have hcommonTail : Tail W.eligible common :=
    ⟨hcommonEligible.1, hcommonEligible.2.1⟩
  have hcommonSource : common ⊆ tail.source.data.T := fun _ hμ =>
    layout.source_subset hμ.1
  have hreadyCommon := hready.restrict hcommonSource
  let k : Cardinal.{u} → Cardinal.{u} → Cardinal.{u} := fun _ σ => TT.g (max σ ℵ₀)
  refine ⟨common, hcommonTail, k, ?_⟩
  intro ν hν σ hσ
  have hlt : TT.g (max σ ℵ₀) < ν := by
    have hνTT : ν ∈ TT.T := hν.2
    have hν0 : ℵ₀ < ν := (TT.mem hνTT).2.1
    exact (TT.mem hνTT).2.2 (max σ ℵ₀) (le_max_right _ _) (max_lt hσ hν0)
  refine ⟨hlt, ?_⟩
  intro μ hμ hνμ M M' hM hM' iso isoX isoY C Tt Tt' aC aC' cT cT' uT uT'
    haC haC' hcT hcT' huT huT' hfix hsq hsq' hb hb' htypes α v v' hα hAgree
    ιU ιC ZU ZC hbig
  by_contra hdis
  let F : Infra84Frame W P := {
    ν := ν, μ := μ, hν := Tail.mem hcommonTail hν, hμ := Tail.mem hcommonTail hμ, hνμ := hνμ
    M := M, M' := M', hM := hM, hM' := hM'
    iso := iso, isoX := isoX, isoY := isoY
    C := C, Tt := Tt, Tt' := Tt'
    aC := aC, aC' := aC', cT := cT, cT' := cT', uT := uT, uT' := uT'
    haC := haC, haC' := haC', hcT := hcT, hcT' := hcT', huT := huT, huT' := huT'
    hfix := hfix, hsq := hsq, hsq' := hsq'
    hb := hb, hb' := hb', htypes := htypes
    questU := ιU, questC := ιC, ZU := ZU, ZC := ZC, hquest := hbig
    T := common, hνT := hν, hμT := hμ, ready := hreadyCommon
  }
  obtain ⟨ιU', ιC', ZU', ZC', _AH, _jAH, -, hle, -, hdis'⟩ :=
    infra_84_small_witness_general W P _hpack _harr _hfix _hiso _hTA _hord _hElig
      hsub hstrip hembed h67 hbound tail layout TT F hν.1 hμ.1
      (layout.source_subset hν.1) (layout.source_subset hμ.1) hν.2 σ hσ v v' hα hdis
  have hclose : #ιU' + #ιC' ≤ k ν σ ∧ #ιU' + #ιC' < ν :=
    ⟨hle, infra_84_thin_scheme_general hle hlt⟩
  exact hdis' (hAgree ZU' ZC' hclose.1)

end
end AEC
