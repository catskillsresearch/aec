module

public import AEC.Section8.infra_84_tail
public import AEC.Section7.GeneralDesignatedTesting

@[expose] public section

namespace AEC

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
  {W : WorkingScheme K S} {P : StationaryPrescription K S W}

namespace Lemma83Data

variable (D : Lemma83Data W P) (fs : D.template.FiniteSupport)

abbrev StripLabel := Σ v, fs.Lab v
abbrev stripArity (l : D.StripLabel fs) := fs.arity l.1 l.2

/-- Evaluate both sorts in the *same* upper object. An X label is read across
the specified inclusion; it is not an unrelated choice of a Y representative. -/
def stripOcc {I : Type u} [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ D.T) (t : SupportTerm (D.StripLabel fs) (D.stripArity fs) I) :
    Occurrence K S (W.asSystem (D.val I hI).hμ (D.val I hI).Y) := by
  obtain ⟨⟨v, l⟩, pos, inc⟩ := t
  cases v with
  | inl v =>
    exact (D.val I hI).incl.mapOcc ⟨v, D.eX I hI v (fs.realize _ ⟨l, pos, inc⟩)⟩
  | inr v => exact ⟨v, D.eY I hI v (fs.realize _ ⟨l, pos, inc⟩)⟩

theorem stripOcc_surjective {I : Type u} [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ D.T) : Function.Surjective (D.stripOcc fs hI) := by
  rintro ⟨v, x⟩
  obtain ⟨t, ht⟩ := fs.realize_surjective (Sum.inr v) ((D.eY I hI v).symm x)
  refine ⟨⟨⟨Sum.inr v, t.label⟩, t.pos, t.increasing⟩, ?_⟩
  exact Sigma.ext rfl (heq_of_eq ((congrArg (D.eY I hI v) ht).trans
    ((D.eY I hI v).apply_symm_apply x)))

/-- Y labels use only the old segment. X labels may use all of `H'`,
since the second parameter object is the entire `A_{H'}`. -/
def stripParts : Set (Set (D.StripLabel fs) × Set (Fin 2)) :=
  {({l | l.1.isRight}, {0}), ({l | l.1.isLeft}, Set.univ)}

/-- The reusable Lemma 8.3 certificate. It mentions neither a layout nor a candidate:
bounded lists of doubled-template terms compute actual upper-object diagrams. -/
structure StripLanguage (D : Lemma83Data W P) where
  fs : D.template.FiniteSupport
  rel : NatRel (D.StripLabel fs) (D.stripArity fs)
  diagram : ∀ {I J : Type u} [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    [LinearOrder J] [WellFoundedLT J] [Nonempty J] (hI : #I ∈ D.T) (hJ : #J ∈ D.T)
    {γ : Type u} (t : γ → SupportTerm _ (D.stripArity fs) I)
    (s : γ → SupportTerm _ (D.stripArity fs) J), #γ < #I → #γ < #J →
      (rel.R t s ↔ W.DiagramEq (X := (D.val I hI).Y) (Y := (D.val J hJ).Y)
        (D.stripOcc fs hI ∘ t) (D.stripOcc fs hJ ∘ s))

end Lemma83Data

/-- Export the finitary Y chart, including the edge interpretation of X labels,
from the concrete construction. X-side `baseTerms` alone does not establish this.
The remaining comparison is for arbitrary bounded lists (not just individual
terms): evaluating X labels across the inclusion and Y labels directly must
compute the same `NatRel` at all the indicated well-orders. -/
theorem infra_84_source_strip_language [CategoricalUnbounded K]
    {DD : DistinguishedData W} (source : Infra84TailData W P DD)
    (hpack : IsWorkingPackage W) (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso) :
    Nonempty (source.toLemma83Data hpack harr hiso).StripLanguage := by
  sorry

end AEC
