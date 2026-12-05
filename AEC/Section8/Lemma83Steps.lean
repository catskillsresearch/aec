module

public import AEC.Section8.MarkedPair
public import AEC.Section5.TermTemplate
public import AEC.Section6.Results
public import AEC.Section5.Results

/-!
# Lemma 8.3 English proof-step stubs

Sentence/paragraph-level infra tips matching the English proof in
`AEC/Section8/text.md` (samples & language → homogeneous hulls → evaluate on H →
bounded-arity isolation → remove arity / all-domination → pre-closure properties).
Path A `infra_83_*` tips are hard predecessors of these general-port tips on the board.
Assemble and `lemma_8_3` live in `Results.lean` so this module does not import Results.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof): "The samples and their language. Let F be the
template of C. ... Expand a sample by sorts for the orders and charts... This is
one fixed set-sized finitary expansion." General-`W` port of the Path A sample /
language package (`infra_83_samples`, `infra_83_pair_language`, …). -/
theorem infra_83_samples_language_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) (_harr : Section8Arrows W) (_hiso : P.CommutesWithIso) :
    ∃ F₀ : TermTemplate K S, ∃ _expanded : TermTemplate K S.doubled, True := by
  sorry

/-- English (Lemma 8.3 proof): "Homogeneous finite hulls. ... The finite-arity
extraction used in Theorem 2.6 chooses compatible colors... Thus a single next
color retains unbounded demands." -/
theorem infra_83_homogeneous_hulls_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) (_harr : Section8Arrows W) (_hiso : P.CommutesWithIso) :
    ∃ _paletteBound : Cardinal.{u}, True := by
  sorry

/-- English (Lemma 8.3 proof): "Let H be a well-order of a sufficiently closed
input size λ, and evaluate the extracted term data on H. ... The evaluation and
representation functions give both directions of generation." Port of
`infra_83_template_presents_pair` / `infra_83_value_pair`. -/
theorem infra_83_evaluate_on_H_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) (_harr : Section8Arrows W) (_hiso : P.CommutesWithIso) :
    ∃ F : TermTemplate K S.doubled, ∃ T, ∃ _hT : Tail W.eligible T,
      ∃ val : (I : Type u) → [LinearOrder I] → [WellFoundedLT I] → [Nonempty I] →
          #I ∈ T → MarkedPair K S W P,
        ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T),
          (val I hI).μ = #I := by
  sorry

/-- English (Lemma 8.3 proof): "Bounded horizontal arity. ... Thus this image list
computes the actual type over X with the majority estimate of Lemma 6.11. ...
Apply Lemma 7.6 to (7)." Isolation for entries with finite horizontal support. -/
theorem infra_83_bounded_arity_isolation_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) (_harr : Section8Arrows W) (_hiso : P.CommutesWithIso) :
    ∃ T, ∃ _hT : Tail W.eligible T, True := by
  sorry

/-- English (Lemma 8.3 proof): "Removing the arity restriction. ... Consequently
every bounded tuple of Y_H, with no arity restriction, has this property. Thus
Y_H is all-dominated." -/
theorem infra_83_remove_arity_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) (_harr : Section8Arrows W) (_hiso : P.CommutesWithIso) :
    ∃ T, ∃ _hT : Tail W.eligible T, True := by
  sorry

/-- English (Lemma 8.3 proof): "The remaining pre-closure properties. ... Mixed
reflection makes these comparisons independent of the eligible level. ... An
exhaustive diagram match is ... a pair arrow." Port of
`infra_83_order_arrows_mixed` / `infra_83_single_parts`. -/
theorem infra_83_preclosure_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) (_harr : Section8Arrows W) (_hiso : P.CommutesWithIso) :
    ∃ T, ∃ _hT : Tail W.eligible T,
      (∀ (I J : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
          [LinearOrder J] [WellFoundedLT J] [Nonempty J],
        #I ∈ T → #J ∈ T → True) := by
  sorry

end
end AEC
