module

public import Mathlib.Basic.Finite.Sum
public import AEC.Section8.StationaryPrescription
public import AEC.Section7.AllDominated
public import AEC.Section5.NamedWorkingScheme

@[expose] public section

namespace AEC
section

universe u

/-- The shape of the marked increment `C^b` (Section 8): two copies of `S` (base `X` and
extension `Y`), with the specified maps of each copy and the inclusion `X_v → Y_v`. -/
def SystemShape.doubled (S : SystemShape.{u}) : SystemShape.{u} where
  Vertex := S.Vertex ⊕ S.Vertex
  vertexFinite := by have := S.vertexFinite; infer_instance
  specified
    | Sum.inl i, Sum.inl j => S.specified i j
    | Sum.inr i, Sum.inr j => S.specified i j
    | Sum.inl i, Sum.inr j => i = j
    | Sum.inr _, Sum.inl _ => False

/-- **Standing convention of Section 8.** English: "Throughout this Section, C is a
working scheme whose arrows are precisely the componentwise strong embeddings preserving its
specified maps and distinguished data. In particular, there is no additional condition on
intersections or on bases." (`SystemArrow` already preserves the specified maps.) A hypothesis,
not a `WorkingScheme` field. -/
def Section8Arrows {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) : Prop :=
  ∀ {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    (X : W.Object μ hμ) (Y : W.Object ν hν)
    (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν Y)),
    W.permitted (X := X) (Y := Y) f ↔ ∀ v, K.Strong (f.onVertex v)

/-- **Definition 8.1.** An object of the marked scheme `C_b` at level `μ` is a triple `(X, Y, b)`
with `b` realizing the prescribed type and `Y` all-dominated over `X + b`. -/
structure MarkedPair (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (P : StationaryPrescription K S W) where
  μ : Cardinal.{u}
  hμ : μ ∈ W.eligible
  X : W.Object μ hμ
  Y : W.Object μ hμ
  incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y)
  incl_arrow : W.permitted (X := X) (Y := Y) incl
  bIdx : Type u
  b : bIdx → Occurrence K S (W.asSystem hμ Y)
  /-- The realizing identification of the mark's list positions with the prescribed tuple's
  coordinates, kept as data (cycle 97 ruling) so that marks of different pairs can be matched by
  position. -/
  realEq : bIdx ≃ (P.assign hμ X).idx
  realizes : SameGaloisType (asTuple incl incl_arrow b) (P.assign hμ X) realEq (Equiv.refl _)
  dominated : AllDominated incl incl_arrow bIdx b

/-- An arrow of marked pairs is a commuting pair of arrows carrying the mark to the mark.
English (Definition 8.1): "An arrow is a commuting pair of componentwise strong embeddings taking
the mark to the mark." The mark is a tuple, so the arrow carries it entrywise: `markMap` matches
the list positions (cycle 95; it was setwise `∀ i, ∃ j`, which is weaker than the English when
mark values repeat). -/
structure MarkedArrow (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (M N : MarkedPair K S W P) where
  onX : SystemArrow K S (W.asSystem M.hμ M.X) (W.asSystem N.hμ N.X)
  onY : SystemArrow K S (W.asSystem M.hμ M.Y) (W.asSystem N.hμ N.Y)
  onX_arrow : W.permitted (X := M.X) (Y := N.X) onX
  onY_arrow : W.permitted (X := M.Y) (Y := N.Y) onY
  comm : SystemArrow.comp M.incl onY = SystemArrow.comp onX N.incl
  markMap : M.bIdx ≃ N.bIdx
  preserves_mark : ∀ i,
    (⟨(M.b i).1, onY.onVertex (M.b i).1 (M.b i).2⟩ :
      Occurrence K S (W.asSystem N.hμ N.Y)) = N.b (markMap i)

/-- The joint tuple `(t, b)` of a bounded tuple `t` of `N.Y` with the mark, viewed over `M.X`
along `e : M.X → N.X` (the mark indexed through `σ : M.bIdx ≃ N.bIdx`). -/
def markedJointOver {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} (M N : MarkedPair K S W P)
    (e : SystemArrow K S (W.asSystem M.hμ M.X) (W.asSystem N.hμ N.X))
    (he : W.permitted (X := M.X) (Y := N.X) e) (σ : M.bIdx ≃ N.bIdx) {ι : Type u}
    (t : ι → Occurrence K S (W.asSystem N.hμ N.Y)) : TupleOver K S W M.hμ M.X :=
  ⟨N.μ, N.hμ, N.Y, SystemArrow.comp e N.incl, W.comp e N.incl he N.incl_arrow, ι ⊕ M.bIdx,
    Sum.elim t (fun j => N.b (σ j))⟩

/-- Bounded pair tuples `t` of `M` and `t′` of `N` are in the same pair orbit (comparison of
pair tuples) with the marks matched along `σ`: some isomorphism of marked pairs (vertexwise
bijective marked arrow) taking the mark to the mark along `σ` takes `t` to `t′`. English (Lemma 8.2
proof and §8.1): pair orbits are "pair isomorphism orbits"; an isomorphism of pairs takes the mark
to the mark as a tuple, so for `M = N` the matching is `σ = refl` (cycle 95; previously the mark
matching was unconstrained). -/
def PairOrbitEq {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} (M N : MarkedPair K S W P)
    (σ : M.bIdx ≃ N.bIdx)
    {ι : Type u} (t : ι → Occurrence K S (W.asSystem M.hμ M.Y))
    (t' : ι → Occurrence K S (W.asSystem N.hμ N.Y)) : Prop :=
  ∃ arr : MarkedArrow K S W P M N, arr.markMap = σ ∧
    (∀ v, Function.Bijective (arr.onX.onVertex v)) ∧
    (∀ v, Function.Bijective (arr.onY.onVertex v)) ∧ ∀ i, arr.onY.mapOcc (t i) = t' i

end
end AEC
