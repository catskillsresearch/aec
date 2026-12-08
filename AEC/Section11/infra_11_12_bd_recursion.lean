module

public import AEC.Section11.Claim1112Bounded

/-!
- result: Claim 11.12, second assertion, in `G_L`: the transfinite recursion
- source: aec.tex 4536
- step: "For a bounded list of cardinality τ, include its entries successively by this finite
  construction, with the preceding subextension as base, and take unions at limit stages. There are
  finitely many labels. At most τ finite increments therefore add at most κ = max(τ, ℵ₀) < µ
  coordinates in total."
- Recursion along a well-order of the entries: before each entry take the union of the earlier
  stages (`BoundedLimitStep`), then add the entry (`BoundedSuccStep`); the final stage is the union
  of all stages. Each piece stays of size at most κ, and there are finitely many labels.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The bounded assertion from the successor and limit steps. -/
theorem infra_11_12_bd_recursion (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (T : Set Cardinal.{u}) (hT : Tail W.eligible T)
    (hsucc : BoundedSuccStep K S W Gd T hT) (hlim : BoundedLimitStep K S W Gd T hT) :
    BoundedRankCost K S W Gd T hT := by
  sorry

end
end AEC
