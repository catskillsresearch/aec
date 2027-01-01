module

public import AEC.Section7.ProductIndependent

@[expose] public section

namespace AEC
section

universe u

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}
  {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}

/-- The whole tuple of a list, indexed by `Σ i, L.indexAt i`. -/
def TupleList.whole (L : TupleList W hμ A) : GaloisTypeRep K S W hμ A where
  ν := μ
  hν := hμ
  host := L.host
  incl := L.incl
  incl_arrow := L.incl_arrow
  idx := Σ i, L.indexAt i
  val := fun p => L.val p.1 p.2

end
end AEC
