module

public import AEC.Section9.FaceFamily
public import AEC.Section5.SystemArrow

@[expose] public section

namespace AEC
section

universe u

open FirstOrder

/-- A face is proper when it is not the full set of axes. For `n = 0` the only face is empty,
so the boundary is empty. -/
def IsProper {n : ℕ} (s : Set (Fin n)) : Prop :=
  s ≠ Set.univ

/-- The finite poset shape indexing all proper faces of an `n`-cube. -/
noncomputable def boundaryShape (n : ℕ) : SystemShape where
  Vertex := ULift.{u} {s : Set (Fin n) // IsProper s}
  vertexFinite := inferInstance
  specified s t := s.down.1 ⊆ t.down.1

/-- Regard the proper faces and their specified inclusions as a system. -/
def FaceFamily.boundarySystem {K : AbstractElementaryClass.{u}} {n : ℕ}
    (F : FaceFamily K n) : SystemObject K (boundaryShape n) where
  obj s := F.obj s.down.1
  inK s := F.inK s.down.1
  edge h := F.incl h
  edge_strong h := F.incl_strong h

/-- **Definition 9.4.** The boundary `∂J` is the family of proper-axis projections, together with
their specified inclusions. A boundary map is a compatible family of arrows on those faces. -/
structure BoundaryMap (K : AbstractElementaryClass.{u}) {n : ℕ}
    (J Kf : FaceFamily K n) where
  onFace : ∀ {s : Set (Fin n)}, IsProper s →
    Language.Embedding K.τ (J.obj s).carrier (Kf.obj s).carrier
  onFace_strong : ∀ {s : Set (Fin n)} (hs : IsProper s), K.Strong (onFace hs)
  compat : ∀ {s t : Set (Fin n)} (hs : IsProper s) (ht : IsProper t) (hst : s ⊆ t),
    (onFace ht).comp (J.incl hst) = (Kf.incl hst).comp (onFace hs)

/-- A boundary map is a strong system arrow on the diagram of proper faces.

This packages compatibility only; it does not assert that the arrow is permitted by any
particular working scheme or that it preserves distinguished data. -/
def BoundaryMap.toSystemArrow {K : AbstractElementaryClass.{u}} {n : ℕ}
    {J Kf : FaceFamily K n} (h : BoundaryMap K J Kf) :
    SystemArrow K (boundaryShape n) J.boundarySystem Kf.boundarySystem where
  onVertex s := h.onFace s.down.2
  onVertex_strong s := h.onFace_strong s.down.2
  comm := by
    intro s t hst
    exact h.compat s.down.2 t.down.2 hst

/-- A boundary isomorphism is a boundary map whose face maps are bijective. -/
def IsBoundaryIso {K : AbstractElementaryClass.{u}} {n : ℕ} {J Kf : FaceFamily K n}
    (h : BoundaryMap K J Kf) : Prop :=
  ∀ {s : Set (Fin n)} (hs : IsProper s), Function.Bijective (h.onFace hs)

end
end AEC
