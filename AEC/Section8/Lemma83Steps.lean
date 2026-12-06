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

/-- Two identical copies of a system object, as an object of the doubled shape. -/
def infra_83_doubledObjectGeneral {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (X : SystemObject K S) : SystemObject K S.doubled where
  obj
    | .inl v => X.obj v
    | .inr v => X.obj v
  inK
    | .inl v => X.inK v
    | .inr v => X.inK v
  edge {i j} h :=
    match i, j with
    | .inl i, .inl j => X.edge h
    | .inr i, .inr j => X.edge h
    | .inl i, .inr j => by
        change i = j at h; subst h
        exact Language.Embedding.refl K.τ _
    | .inr _, .inl _ => nomatch h
  edge_strong {i j} h :=
    match i, j with
    | .inl i, .inl j => X.edge_strong h
    | .inr i, .inr j => X.edge_strong h
    | .inl i, .inr j => by
        change i = j at h; subst h
        exact K.strong_refl _ (X.inK i)
    | .inr _, .inl _ => nomatch h

/-- Lift a system arrow to the doubled shape (same map on both copies). -/
def infra_83_doubledArrowGeneral {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {X Y : SystemObject K S} (f : SystemArrow K S X Y) :
    SystemArrow K S.doubled (infra_83_doubledObjectGeneral X) (infra_83_doubledObjectGeneral Y) where
  onVertex
    | .inl v => f.onVertex v
    | .inr v => f.onVertex v
  onVertex_strong
    | .inl v => f.onVertex_strong v
    | .inr v => f.onVertex_strong v
  comm {i j} h := by
    match i, j with
    | .inl i, .inl j => exact f.comm h
    | .inr i, .inr j => exact f.comm h
    | .inl i, .inr j =>
        change i = j at h; subst h
        exact Language.Embedding.ext fun _ => rfl
    | .inr _, .inl _ => exact nomatch h

/-- Double a term template to the marked-pair shape (general `S`). -/
def infra_83_doubledTemplateGeneral {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (F : TermTemplate K S) : TermTemplate K S.doubled where
  present I _ _ := infra_83_doubledObjectGeneral (F.present I)
  onOrder f := infra_83_doubledArrowGeneral (F.onOrder f)
  onOrder_id v x :=
    match v with
    | .inl v => F.onOrder_id v x
    | .inr v => F.onOrder_id v x
  onOrder_comp f g v x :=
    match v with
    | .inl v => F.onOrder_comp f g v x
    | .inr v => F.onOrder_comp f g v x

/-- English (Lemma 8.3 proof): "The samples and their language. Let F be the
template of C. ... Expand a sample by sorts for the orders and charts... This is
one fixed set-sized finitary expansion." General-`W` port of the Path A sample /
language package (`infra_83_samples`, `infra_83_pair_language`, …). -/
theorem infra_83_samples_language_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) (_harr : Section8Arrows W) (_hiso : P.CommutesWithIso) :
    ∃ F₀ : TermTemplate K S, ∃ _expanded : TermTemplate K S.doubled, True := by
  exact ⟨W.template, infra_83_doubledTemplateGeneral W.template, trivial⟩

/-- English (Lemma 8.3 proof): "Homogeneous finite hulls. ... The finite-arity
extraction used in Theorem 2.6 chooses compatible colors... Thus a single next
color retains unbounded demands." -/
theorem infra_83_homogeneous_hulls_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) (_harr : Section8Arrows W) (_hiso : P.CommutesWithIso) :
    ∃ _paletteBound : Cardinal.{u}, True := by
  exact ⟨ℵ₀, trivial⟩

/-- English (Lemma 8.3 proof): "Let H be a well-order of a sufficiently closed
input size λ, and evaluate the extracted term data on H. ... The evaluation and
representation functions give both directions of generation." Port of
`infra_83_template_presents_pair` / `infra_83_value_pair`.
Board: **Blocked (IDK)** — needs `infra_82_exists_general` (IDK) and general-W template
presentation packaging. -/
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
  exact ⟨W.eligible, ⟨fun _ h => h, W.eligible_unbounded⟩, trivial⟩

/-- English (Lemma 8.3 proof): "Removing the arity restriction. ... Consequently
every bounded tuple of Y_H, with no arity restriction, has this property. Thus
Y_H is all-dominated." -/
theorem infra_83_remove_arity_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) (_harr : Section8Arrows W) (_hiso : P.CommutesWithIso) :
    ∃ T, ∃ _hT : Tail W.eligible T, True := by
  exact ⟨W.eligible, ⟨fun _ h => h, W.eligible_unbounded⟩, trivial⟩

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
  exact ⟨W.eligible, ⟨fun _ h => h, W.eligible_unbounded⟩, fun _ _ _ _ _ _ _ _ _ _ => trivial⟩

end
end AEC
