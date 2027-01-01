module

public import AEC.Section6.ProductType

@[expose] public section

namespace AEC
section

universe u

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}
  {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}

/-- A list of tuples in one extension of `A` (finite entries: `TupleList.FiniteEach`; bounded
entries, Lemma 7.12(2): `#(indexAt i) < μ`). -/
structure TupleList (W : WorkingScheme K S) {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible)
    (A : W.Object μ hμ) where
  δ : Type u
  host : W.Object μ hμ
  incl : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ host)
  incl_arrow : W.permitted (X := A) (Y := host) incl
  indexAt : δ → Type u
  val : (i : δ) → indexAt i → Occurrence K S (W.asSystem hμ host)

/-- A list of *finite* tuples (the default of Section 7). -/
class TupleList.FiniteEach (L : TupleList W hμ A) : Prop where
  finite_each : ∀ i, Finite (L.indexAt i)

theorem TupleList.finite_each (L : TupleList W hμ A) [L.FiniteEach] (i : L.δ) :
    Finite (L.indexAt i) :=
  TupleList.FiniteEach.finite_each i

/-- The type over `A` of one entry of a tuple list. -/
def TupleList.one (L : TupleList W hμ A) (i : L.δ) : GaloisTypeRep K S W hμ A where
  ν := μ
  hν := hμ
  host := L.host
  incl := L.incl
  incl_arrow := L.incl_arrow
  idx := L.indexAt i
  val := L.val i

/-- The joint type over `A` of a finite sublist. -/
def TupleList.subConcat (L : TupleList W hμ A) (n : ℕ) (ix : Fin n → L.δ) :
    GaloisTypeRep K S W hμ A where
  ν := μ
  hν := hμ
  host := L.host
  incl := L.incl
  incl_arrow := L.incl_arrow
  idx := Σ i : Fin n, L.indexAt (ix i)
  val := fun p => L.val (ix p.1) p.2

end
end AEC
