module

public import AEC.Section8.Results
public import AEC.Section9.CubeScheme
public import AEC.Section9.Projection

@[expose] public section

namespace AEC

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}}

/-- The new prescription lives in the retained sorts and projects, in the prescribed order, to
the old prescription. Using a common retained representative avoids identifying different hosts
of a Galois type. In particular iterating this condition lifts the *given* root prescription. -/
def SchemeProjection.LiftsPrescription {S S' : SystemShape.{u}}
    {W : WorkingScheme K S} {W' : WorkingScheme K S'} (π : SchemeProjection W W')
    (p : StationaryPrescription K S W) (r : StationaryPrescription K S' W') : Prop :=
  ∃ h : p.n = r.n, ∀ μ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ),
    ∃ (t : π.RetainedOver hμ X) (e : t.idx ≃ Fin p.n),
      SameGaloisType t.toFull (p.assign hμ X) (e.trans (p.arity hμ X).symm) (Equiv.refl _) ∧
      SameGaloisType t.toProj (r.assign (π.levels hμ) (π.obj X))
        ((e.trans (finCongr h)).trans (r.arity _ _).symm) (Equiv.refl _)

namespace CubeScheme

variable {n : ℕ} {C : CubeScheme K n} {D : CubeScheme K (n + 1)}

/-- The two copies of a face in the doubled shape of Theorem 8.6, written in subset coordinates.
The new axis is the last one. -/
def layerFace (upper : Bool) (s : Set (Fin n)) : Set (Fin (n + 1)) :=
  if upper then insert (Fin.last n) (Fin.castSucc '' s) else Fin.castSucc '' s

private theorem layerFace_mono (upper : Bool) : Monotone (layerFace (n := n) upper) := by
  intro s t h
  cases upper
  · exact Set.image_mono h
  · exact Set.insert_subset_insert (Set.image_mono h)

/-- Reindex the vertices of the actual doubled shape of Theorem 8.6. Removing the last
axis recovers the old face; testing its membership recovers the layer. The full cube also
specifies the composite inclusions, which are determined by `CubeScheme.edge_trans`. -/
noncomputable def doubledFaceEquiv (n : ℕ) :
    (cubeShape.{u} n).doubled.Vertex ≃ (cubeShape.{u} (n + 1)).Vertex := by
  classical
  refine ⟨Sum.elim (fun s => ⟨layerFace false s.down⟩) (fun s => ⟨layerFace true s.down⟩),
    fun t => if Fin.last n ∈ t.down then Sum.inr ⟨Fin.castSucc ⁻¹' t.down⟩
      else Sum.inl ⟨Fin.castSucc ⁻¹' t.down⟩, ?_, ?_⟩
  · intro v
    rcases v with ⟨⟨s⟩⟩ | ⟨⟨s⟩⟩ <;>
      simp [Sum.elim, layerFace, Set.mem_image, Fin.castSucc_ne_last] <;>
      congr 2 <;> ext i <;> simp [Set.mem_image, Fin.castSucc_ne_last]
  · rintro ⟨t⟩
    by_cases h : Fin.last n ∈ t <;> simp only [h, ite_true, ite_false, Sum.elim] <;>
      apply ULift.ext <;> ext i <;> induction i using Fin.lastCases <;>
      simp_all [layerFace, Set.mem_image, Fin.castSucc_ne_last]

/-- Projection to a particular layer of the successor cube. The comparison isomorphisms
identify not just the models at its vertices but their specified inclusions. -/
structure Layer (D : CubeScheme K (n + 1)) (C : CubeScheme K n) (upper : Bool)
    extends SchemeProjection D.W C.W where
  face : ∀ s : Set (Fin n), (vmap ⟨s⟩).down = layerFace upper s
  edge : ∀ {μ} {hμ : μ ∈ D.W.eligible} (A : D.W.Object μ hμ)
    {s t : Set (Fin n)} (h : s ⊆ t) (x),
    iso A ⟨t⟩ ((D.faces hμ A).incl (show (vmap ⟨s⟩).down ⊆ (vmap ⟨t⟩).down by
      rw [face, face]; exact layerFace_mono upper h) x) =
      (C.faces (levels hμ) (obj A)).incl h (iso A ⟨s⟩ x)

/-- Definition 8.1 on the two actual layers of `A`: the vertical edge is a permitted
inclusion, the mark realizes `p`, and the upper layer is all-dominated over the lower layer
together with the mark. -/
structure AxisMark (L : Layer D C false) (U : Layer D C true)
    (p : StationaryPrescription K _ C.W) {μ} {hμ : μ ∈ D.W.eligible} (A : D.W.Object μ hμ) where
  incl : SystemArrow K _ (C.W.asSystem (L.levels hμ) (L.obj A))
    (C.W.asSystem (U.levels hμ) (U.obj A))
  permitted : C.W.permitted (X := L.obj A) (Y := U.obj A) incl
  vertical : ∀ (s : Set (Fin n)) (x),
    U.iso A ⟨s⟩ ((D.faces hμ A).incl (show (L.vmap ⟨s⟩).down ⊆ (U.vmap ⟨s⟩).down by
      rw [L.face, U.face]; exact Set.subset_insert ..) x) = incl.onVertex ⟨s⟩ (L.iso A ⟨s⟩ x)
  mark : (p.assign (L.levels hμ) (L.obj A)).idx →
    Occurrence K _ (C.W.asSystem (U.levels hμ) (U.obj A))
  realizes : SameGaloisType (asTuple incl permitted mark) (p.assign (L.levels hμ) (L.obj A))
    (Equiv.refl _) (Equiv.refl _)
  dominated : AllDominated incl permitted _ mark

/-- Read the two layers, the vertical inclusion, and the prescribed mark as a Section 8 object.
Index the tuple by the prescription's positions, not by an arbitrary permutation. -/
def AxisMark.pair {L : Layer D C false} {U : Layer D C true}
    {p : StationaryPrescription K _ C.W} {μ} {hμ : μ ∈ D.W.eligible} {A : D.W.Object μ hμ}
    (m : AxisMark L U p A) : MarkedPair K _ C.W p where
  μ := μ
  hμ := L.levels hμ
  X := L.obj A
  Y := U.obj A
  incl := m.incl
  incl_arrow := m.permitted
  bIdx := (p.assign (L.levels hμ) (L.obj A)).idx
  b := m.mark
  realEq := Equiv.refl _
  realizes := m.realizes
  dominated := m.dominated

/-- A presentation of `D = C^b` (Theorem 8.6), using the two subset-indexed layers instead
of the two summands of `SystemShape.doubled`. Every marked pair at a retained level occurs up
to marked isomorphism. The permitted arrows, even between distinct levels, are exactly the
componentwise strong arrows inducing position-preserving `MarkedArrow`s on those same pairs. -/
structure Increment (C : CubeScheme K n) (D : CubeScheme K (n + 1))
    (p : StationaryPrescription K _ C.W) where
  levels : EligibleSubclass C.W.eligible D.W.eligible
  lower : Layer D C false
  upper : Layer D C true
  lower_comparison : lower.toSchemeProjection.Comparison
  axis : ∀ {μ} {hμ : μ ∈ D.W.eligible} (A : D.W.Object μ hμ), AxisMark lower upper p A
  covers : ∀ (M : MarkedPair K _ C.W p) (h : M.μ ∈ D.W.eligible),
    ∃ (A : D.W.Object M.μ h) (a : MarkedArrow K _ C.W p M (axis A).pair),
      a.markMap = (M.realEq.trans (p.arity M.hμ M.X)).trans (p.arity _ (lower.obj A)).symm ∧
      (∀ v, Function.Bijective (a.onX.onVertex v)) ∧ ∀ v, Function.Bijective (a.onY.onVertex v)
  arrows : ∀ {μ ν} {hμ : μ ∈ D.W.eligible} {hν : ν ∈ D.W.eligible}
    (A : D.W.Object μ hμ) (B : D.W.Object ν hν)
    (f : SystemArrow K _ (D.W.asSystem hμ A) (D.W.asSystem hν B)),
    D.W.permitted (X := A) (Y := B) f ↔
      ∃ a : MarkedArrow K _ C.W p (axis A).pair (axis B).pair,
        a.markMap = (p.arity _ (lower.obj A)).trans (p.arity _ (lower.obj B)).symm ∧
        (∀ v x, a.onX.onVertex v (lower.iso A v x) = lower.iso B v (f.onVertex (lower.vmap v) x)) ∧
        (∀ v x, a.onY.onVertex v (upper.iso A v x) = upper.iso B v (f.onVertex (upper.vmap v) x))

/-- A zero-cube is the original one-vertex scheme in subset coordinates. On its levels the
projection identifies the objects, arrows and bounded diagrams; the sole face is `∅`. -/
structure AtZero (C : CubeScheme K 0) (W : WorkingScheme K oneVertexShape)
    extends SchemeProjection C.W W where
  eligible : C.W.eligible = W.eligible
  objects : ∀ μ (hμ : μ ∈ C.W.eligible), Function.Bijective (obj (hμ := hμ))
  comparison : toSchemeProjection.Comparison
  full : ∀ {μ ν} {hμ : μ ∈ C.W.eligible} {hν : ν ∈ C.W.eligible}
    (A : C.W.Object μ hμ) (B : C.W.Object ν hν)
    (a : SystemArrow K _ (W.asSystem (levels hμ) (obj A)) (W.asSystem (levels hν) (obj B))),
    W.permitted (X := obj A) (Y := obj B) a →
    ∃ (f : SystemArrow K _ (C.W.asSystem hμ A) (C.W.asSystem hν B))
      (hf : C.W.permitted (X := A) (Y := B) f), arr A B f hf = a

/-- The finite iteration, indexed by its *actual output* and the stationary prescription
lying over the original `r`. `zero` reindexes the single model; `succ` applies Definition 8.1
to the preceding working cube and lifts its prescription along the lower projection for the
next step. This is a specification by witnesses, not a choice function for Theorem 8.6. -/
inductive IteratedIncrement (W : WorkingScheme K oneVertexShape)
    (r : StationaryPrescription K _ W) :
    (n : ℕ) → (C : CubeScheme K n) → StationaryPrescription K _ C.W → Prop where
  | zero {C p} (root : AtZero C W) (lift : root.toSchemeProjection.LiftsPrescription p r)
      (iso : p.CommutesWithIso) :
      IteratedIncrement W r 0 C p
  | succ {n C p D q} (prev : IteratedIncrement W r n C p) (working : C.IsMarked)
      (step : Increment C D p) (lift : step.lower.toSchemeProjection.LiftsPrescription q p)
      (iso : q.CommutesWithIso) :
      IteratedIncrement W r (n + 1) D q

end CubeScheme

/-- Some entry of the prescribed tuple lies outside the base, at every object. Definition 8.1
also permits algebraic or empty tuples, for which strict inclusions need not be proper. -/
def StationaryPrescription.AddsNewEntry {S : SystemShape.{u}} {W : WorkingScheme K S}
    (r : StationaryPrescription K S W) : Prop :=
  ∀ μ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ),
    let t := r.assign hμ X
    ∃ i, t.val i ∉ Set.range t.incl.mapOcc

end AEC
