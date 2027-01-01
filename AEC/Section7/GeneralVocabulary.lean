module

public import AEC.Section7.RelativeIsolationTransfer
public import AEC.Section7.IsolationBound
public import AEC.Section7.Primness
public import AEC.Section7.AllDominated
public import AEC.Section7.PrescribedMatch
public import AEC.Section7.ProductIndependent
public import AEC.Section7.ListChain
public import AEC.Section7.Lemma711Induction
public import AEC.Section7.Lemma711Successor
public import AEC.Section7.Lemma712Existence
public import AEC.Section7.Lemma712Recursion
public import AEC.Section7.Lemma712Products
public import AEC.Section7.Lemma712Uniqueness
public import AEC.Section7.ProductFreeLevel
public import AEC.Section7.GeneralLevel
public import AEC.Section7.Theorem79
public import AEC.Section7.Theorem79Existence
public import AEC.Section7.RetractionPair
public import AEC.Section7.MixedDescent
public import AEC.Section6.Results
public import AEC.Section7.TiedLocalCharacter
public import AEC.Section6.FreeExtension
public import AEC.Section7.Theorem713Products
public import AEC.Section7.MixedLevel
public import AEC.Section7.TiedListChain

@[expose] public section

/-!
# General vocabulary for Sections 6.15-7.13 (`fid_67_general_package`, cycle 102)

The Lean statements of Sections 6.15-7.13 use tied-freeness / product / list-chain vocabulary
that is stated only for `SingleModelData` (`P.scheme`, `oneVertexShape`). The paper states these
notions for an arbitrary working scheme. This file is the mechanical port of that vocabulary to
`WorkingScheme K S` (the definition bodies are unchanged; only `P.scheme ↦ W`, `oneVertexShape ↦ S`,
`P.eligible ↦ W.eligible`), plus the level-closure abstraction `LevelClosure W`.
Everything lives in `AEC.General` so that the `SingleModelData` originals keep their names.
-/

universe u

open Cardinal FirstOrder

namespace AEC.General

noncomputable section

variable {K : AbstractElementaryClass.{u}}

/-- **The closure tail.** Members of the eligible subclass `T` (Convention 5.3) closed at every
infinite `σ` below them (`infra_73_tailSet P σ`: profile-recursion closed at `σ` and above `h(σ)`),
and limits of members of `T`: the refined subclass of the second paragraph of Convention 5.3
(abstraction of `infra_78_closedTail P`). -/
def closureTail (P : SingleModelData K) (T : Set Cardinal.{u}) : Set Cardinal.{u} :=
  {μ | μ ∈ T ∧ (∀ σ, ℵ₀ ≤ σ → σ < μ → μ ∈ infra_73_tailSet P σ) ∧
    ∀ θ, θ < μ → ∃ ℓ, ℓ ∈ T ∧ θ < ℓ ∧ ℓ < μ}

/-- **Level-closure abstraction.** The paper's "sufficiently closed eligible level" is relative to the
stable-diagram function `D` of Proposition 4.2, the placed-testing bound `g` of Proposition 4.8 and the
order presentation of Theorem 2.6 (properties of `K`; in the single-model package they are the fields
of `SingleModelData`, used here only through those fields). Given the eligible subclass `T` of
Convention 5.3, a level closure is such data `P` together with the unboundedness of the refined
subclass `closureTail P T` inside `T`. -/
structure LevelClosure {S : SystemShape.{u}} (W : WorkingScheme K S) (T : Set Cardinal.{u}) where
  P : SingleModelData K
  tail_unbounded : ∀ κ : Cardinal.{u}, ∃ μ, κ ≤ μ ∧ μ ∈ closureTail P T

/-- The closure tail of a level closure. -/
def LevelClosure.tail {S : SystemShape.{u}} {W : WorkingScheme K S} {T : Set Cardinal.{u}}
    (C : LevelClosure W T) : Set Cardinal.{u} :=
  closureTail C.P T

abbrev infra_612_anchored := @AEC.infra_612_anchored
abbrev infra_73_isMove := @AEC.infra_73_isMove
abbrev IsTiedFree := @AEC.IsTiedFree

abbrev infra_78_isMoveMixed := @AEC.infra_78_isMoveMixed
abbrev IsTiedFreeMixed := @AEC.IsTiedFreeMixed

def pushParams {S : SystemShape.{u}} {W : WorkingScheme K S} {μ ν : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {A : W.Object μ hμ} {H : W.Object ν hν}
    (incl : SystemArrow K S (W.asSystem hμ A) (W.asSystem hν H))
    {ι : Type u} (Z : ι → Occurrence K S (W.asSystem hμ A)) :
    ι → Occurrence K S (W.asSystem hν H)
  | j => ⟨(Z j).1, incl.onVertex (Z j).1 (Z j).2⟩

/-- Competitors over `B` that match the pushed fragment have the same restriction Galois
type as the free lift (English uniqueness through restrictions). -/
def IsRestrictIsolatingFragment
    {S : SystemShape.{u}} {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {A B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f)
    (qB : GaloisTypeRep K S W hμ B) {uIdx cIdx ι : Type u}
    (e : qB.idx ≃ uIdx ⊕ cIdx)
    (Z : ι → Occurrence K S (W.asSystem hμ B)) : Prop :=
  #ι < μ ∧
    ∀ (qB' : GaloisTypeRep K S W hμ B) (e' : qB'.idx ≃ uIdx ⊕ cIdx),
      qB'.ν = μ →
      SameGaloisType (qB.marginal e) (qB'.marginal e') (Equiv.refl uIdx) (Equiv.refl uIdx) →
      W.DiagramEq (X := qB.host) (Y := qB'.host)
        (alignJoint e (typeJoint (p := qB) Z)) (alignJoint e' (typeJoint (p := qB') Z)) →
      SameGaloisType (qB.restrict f hf) (qB'.restrict f hf) e e'

abbrev IsProductTied := @AEC.IsProductTied
abbrev IsFiniteProductTied := @AEC.IsFiniteProductTied

/-- The marks `b ⊆ Y`, read as a tuple over `X` hosted with `x`. -/
def infra_75_markOver {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X Y : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (hf : W.permitted (X := X) (Y := Y) f)
    (x : GaloisTypeRep K S W hμ Y) {bIdx : Type u}
    (b : bIdx → Occurrence K S (W.asSystem hμ Y)) :
    GaloisTypeRep K S W hμ X where
  ν := x.ν
  hν := x.hν
  host := x.host
  incl := SystemArrow.comp f x.incl
  incl_arrow := W.comp f x.incl hf x.incl_arrow
  idx := bIdx
  val := fun k => x.incl.mapOcc (b k)

/-- The joint `(x, b)` over `X`. -/
def infra_75_jointOver {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X Y : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (hf : W.permitted (X := X) (Y := Y) f)
    (x : GaloisTypeRep K S W hμ Y) {bIdx : Type u}
    (b : bIdx → Occurrence K S (W.asSystem hμ Y)) :
    GaloisTypeRep K S W hμ X where
  ν := x.ν
  hν := x.hν
  host := x.host
  incl := SystemArrow.comp f x.incl
  incl_arrow := W.comp f x.incl hf x.incl_arrow
  idx := x.idx ⊕ bIdx
  val := fun
    | Sum.inl k => x.val k
    | Sum.inr k => x.incl.mapOcc (b k)

abbrev LevelKChain := @AEC.LevelKChain

/-- **Definition 7.7 at one level.** The continuity clause of Definition 7.7 at the eligible
level `μ'` (aec.tex 2928): along a same-level chain at `μ'` starting over `A`, stage-wise tied
freeness of a lift `b` of `p` gives tied freeness of `b` over the union. -/
@[reducible] def ContinuityTiedAt {S : SystemShape.{u}} {W : WorkingScheme K S}
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    (p : GaloisTypeRep K S W hμ A) {μ' : Cardinal.{u}} (hμ' : μ' ∈ W.eligible) : Prop :=
  ∀ (C' : LevelKChain W hμ')
    (g : SystemArrow K S (W.asSystem hμ A)
      (W.asSystem hμ' (C'.obj 0 C'.hlim.1)))
    (_hg : W.permitted (X := A) (Y := C'.obj 0 C'.hlim.1) g)
    (b : GaloisTypeRep K S W hμ' C'.unionObj) (e : p.idx ≃ b.idx),
    b.ν = μ' →
    IsTiedFreeMixed g p (b.restrict (C'.toUnion 0 C'.hlim.1) (C'.toUnion_arrow 0 C'.hlim.1)) e →
    (∀ (i : Ordinal.{u}) (hi : i < C'.δ),
      IsTiedFree (C'.le C'.hlim.1 hi (bot_le : (0 : Ordinal.{u}) ≤ i))
        (b.restrict (C'.toUnion 0 C'.hlim.1) (C'.toUnion_arrow 0 C'.hlim.1))
        (b.restrict (C'.toUnion i hi) (C'.toUnion_arrow i hi)) (Equiv.refl _)) →
    IsTiedFree (C'.toUnion 0 C'.hlim.1)
      (b.restrict (C'.toUnion 0 C'.hlim.1) (C'.toUnion_arrow 0 C'.hlim.1)) b (Equiv.refl _)

/-- **Definition 7.7 (continuity, tied), general scheme.** The clause `ContinuityTiedAt` holds
"at every sufficiently closed eligible level" (aec.tex 2928): on a refined eligible subclass `T`
of `T5` (Convention 5.3, 2130), inside the closure tail of `C`. -/
def SatisfiesContinuityTied {S : SystemShape.{u}} {W : WorkingScheme K S} {T5 : Set Cardinal.{u}} (C : LevelClosure W T5)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    (p : GaloisTypeRep K S W hμ A) : Prop :=
  ∃ T, ∃ hT : Tail W.eligible T, EligibleSubclass T5 T ∧ T ⊆ C.tail ∧
    ∀ μ' (hμ' : μ' ∈ T), μ ≤ μ' → ContinuityTiedAt p (Tail.mem hT hμ')

section chain

variable {S : SystemShape.{u}} {W : WorkingScheme K S}
  {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}

abbrev TiedListPreChain := @AEC.TiedListPreChain
abbrev TiedListWitnessingChain := @AEC.TiedListWitnessingChain

abbrev ProductIndependentTied := @AEC.ProductIndependentTied

end chain

end

end AEC.General
