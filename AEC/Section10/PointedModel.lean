module

public import AEC.Section10.MinimalTypeData

@[expose] public section

namespace AEC
section

universe u

open FirstOrder

/-- A model with a distinguished strong copy of `M₀` and the legacy `D.Delta` invariant.
Membership in Proposition 10.6's fixed-diagram scheme additionally requires
`PointedCopies.RealizesDiagram`, defined in `ResultsSupport`. -/
structure PointedModel (K : AbstractElementaryClass.{u}) (D : MinimalTypeData K) where
  M : Model K.τ
  copy : Language.Embedding K.τ D.M0.carrier M.carrier
  copy_strong : K.Strong copy
  hasDiagram : D.Delta M copy

end
end AEC
