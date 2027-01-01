module

public import AEC.Section5.WorkingScheme

@[expose] public section

namespace AEC
section

universe u

open FirstOrder

/-- A **Galois (orbital) type representative** over a base object in a working scheme:
a tuple in a `K`-extension of `base`, representing `ga-tp(v/base; ext)` prior to quotienting
by orbital equivalence `SameGaloisType` (Grossberg–VanDieren, Baldwin Ch. 8).
(The source preprint calls this an *actual type* or *tuple over* a base.) -/
structure GaloisTypeRep (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible)
    (base : W.Object μ hμ) where
  ν : Cardinal.{u}
  hν : ν ∈ W.eligible
  host : W.Object ν hν
  incl : SystemArrow K S (W.asSystem hμ base) (W.asSystem hν host)
  incl_arrow : W.permitted (X := base) (Y := host) incl
  idx : Type u
  val : idx → Occurrence K S (W.asSystem hν host)

/-- **Theorem 6.6.** Two equally indexed tuples over the same base have the same Galois type
when some pair of arrows into a common object identifies them and commutes with the inclusions
of the base. -/
def SameGaloisType {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {base : W.Object μ hμ} {idx : Type u}
    (t1 t2 : GaloisTypeRep K S W hμ base) (e1 : t1.idx ≃ idx) (e2 : t2.idx ≃ idx) : Prop :=
  ∃ (ρ : Cardinal.{u}) (hρ : ρ ∈ W.eligible) (top : W.Object ρ hρ)
    (f1 : SystemArrow K S (W.asSystem t1.hν t1.host) (W.asSystem hρ top))
    (f2 : SystemArrow K S (W.asSystem t2.hν t2.host) (W.asSystem hρ top)),
    W.permitted (X := t1.host) (Y := top) f1 ∧
    W.permitted (X := t2.host) (Y := top) f2 ∧
    (∀ v, (f1.onVertex v).comp (t1.incl.onVertex v) =
      (f2.onVertex v).comp (t2.incl.onVertex v)) ∧
    ∀ i : idx,
      (⟨(t1.val (e1.symm i)).1,
          f1.onVertex (t1.val (e1.symm i)).1 (t1.val (e1.symm i)).2⟩ :
        Occurrence K S (W.asSystem hρ top)) =
      ⟨(t2.val (e2.symm i)).1,
          f2.onVertex (t2.val (e2.symm i)).1 (t2.val (e2.symm i)).2⟩

/-- An increasing chain of objects at one eligible level, indexed by a nonzero limit
ordinal, together with a cocone whose legs jointly cover the union. -/
structure LevelKChain {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) where
  δ : Ordinal.{u}
  hlim : (0 : Ordinal.{u}) < δ ∧ Order.IsSuccLimit δ
  obj : (i : Ordinal.{u}) → i < δ → W.Object μ hμ
  le : ∀ {i j : Ordinal.{u}} (hi : i < δ) (hj : j < δ), i ≤ j →
    SystemArrow K S (W.asSystem hμ (obj i hi)) (W.asSystem hμ (obj j hj))
  le_arrow : ∀ {i j : Ordinal.{u}} (hi : i < δ) (hj : j < δ) (hij : i ≤ j),
    W.permitted (X := obj i hi) (Y := obj j hj) (le hi hj hij)
  le_comp : ∀ {i j k : Ordinal.{u}} (hi : i < δ) (hj : j < δ) (hk : k < δ)
    (hij : i ≤ j) (hjk : j ≤ k),
    SystemArrow.comp (le hi hj hij) (le hj hk hjk) = le hi hk (hij.trans hjk)
  unionObj : W.Object μ hμ
  toUnion : ∀ (i : Ordinal.{u}) (hi : i < δ),
    SystemArrow K S (W.asSystem hμ (obj i hi)) (W.asSystem hμ unionObj)
  toUnion_arrow : ∀ i (hi : i < δ),
    W.permitted (X := obj i hi) (Y := unionObj) (toUnion i hi)
  toUnion_comp : ∀ {i j : Ordinal.{u}} (hi : i < δ) (hj : j < δ) (hij : i ≤ j),
    SystemArrow.comp (le hi hj hij) (toUnion j hj) = toUnion i hi
  joint : ∀ x : Occurrence K S (W.asSystem hμ unionObj),
    ∃ i : Ordinal.{u}, ∃ hi : i < δ,
      ∃ y : Occurrence K S (W.asSystem hμ (obj i hi)),
        (⟨y.1, (toUnion i hi).onVertex y.1 y.2⟩ : Occurrence K S (W.asSystem hμ unionObj)) = x

end
end AEC
