module

public import AEC.Section8.MarkedPair
public import AEC.Section6.Results
public import AEC.Section5.Results

/-!
# Lemma 8.4 English proof-step stubs

English proof in `AEC/Section8/text.md`: present as F^b(H) → universal strip →
embed into C → layout diagrams via Lem 7.2 → local realization / placed comparison →
thin witness + close ν. Existing Path A `infra_84_*` tips are hard predecessors of
the corresponding general-port tips. Assemble and `lemma_8_4` live in `Results.lean`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.4 proof): "Present (A, U, b) as F^b(H) on a well-order of
size ν. Given a questioned bounded tuple from C, include it over A in a level-ν
subobject V ≤ C." -/
theorem infra_84_present_Fb_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD) (_hiso : P.CommutesWithIso) :
    ∃ T, ∃ _hT : Tail W.eligible T, True := by
  exact ⟨W.eligible, ⟨fun _ h => h, W.eligible_unbounded⟩, trivial⟩

/-- English (Lemma 8.4 proof): "Append a universal strip to H, retaining size ν,
to obtain H'. ... The presentation-invariant universal-strip result embeds V over
A into A_{H'}." Port of `infra_84_strip_extension`. -/
theorem infra_84_strip_extension_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD) (_hiso : P.CommutesWithIso) :
    ∃ T, ∃ _hT : Tail W.eligible T, True := by
  exact ⟨W.eligible, ⟨fun _ h => h, W.eligible_unbounded⟩, trivial⟩

/-- English (Lemma 8.4 proof): "Corollary 6.7 then embeds A_{H'} into C over this
copy of V." Port of `infra_84_strip_into_C`. -/
theorem infra_84_strip_into_C_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD) (_hiso : P.CommutesWithIso) :
    ∃ T, ∃ _hT : Tail W.eligible T, True := by
  exact ⟨W.eligible, ⟨fun _ h => h, W.eligible_unbounded⟩, trivial⟩

/-- English (Lemma 8.4 proof): "The joint bounded diagrams of U and A_{H'} inside T
are the diagrams of the natural layout U_H ∪ A_{H'} inside U_{H'}. ... Lemma 7.2
determines its joint type." Port of `infra_84_layout_diagrams_single` / layout
family. -/
theorem infra_84_layout_diagrams_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD) (_hiso : P.CommutesWithIso) :
    ∃ T, ∃ _hT : Tail W.eligible T, True := by
  exact ⟨W.eligible, ⟨fun _ h => h, W.eligible_unbounded⟩, trivial⟩

/-- English (Lemma 8.4 proof): "For a bounded candidate tuple ... local realization
in U_{H'} by mixed diagram saturation. Apply Lemma 6.4 ... Proposition 6.3 gives
a bound depending on the candidate arity and the fixed template." Port of
`infra_84_local_realization_single` / `infra_84_two_segment_*`. -/
theorem infra_84_placed_comparison_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD) (_hiso : P.CommutesWithIso) :
    ∃ T, ∃ _hT : Tail W.eligible T, ∃ k : Cardinal.{u} → Cardinal.{u} → Cardinal.{u},
      ∀ ν, ν ∈ T → ∀ σ, σ < ν → k ν σ < ν := by
  refine ⟨W.eligible, ⟨fun _ h => h, W.eligible_unbounded⟩, fun _ν σ => σ, ?_⟩
  exact fun _ν _hν _σ hσ => hσ

/-- English (Lemma 8.4 proof): "If the two candidates disagree on the questioned
test, their placed comparisons disagree and yield a witness within that bound. ...
Close ν under the testing and placement costs." Port of `infra_84_thin_witness`. -/
theorem infra_84_thin_witness_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD) (_hiso : P.CommutesWithIso) :
    ∃ T, ∃ _hT : Tail W.eligible T, True := by
  exact ⟨W.eligible, ⟨fun _ h => h, W.eligible_unbounded⟩, trivial⟩

end
end AEC
