module

public import AEC.Section11.Claim1112Bounded

/-!
- result: Claim 11.12, second assertion, in `G_L`: the successor step
- source: aec.tex 4536
- step: "include its entries successively by this finite construction, with the preceding
  subextension as base"
- The finite assertion (`FiniteRankCost`) applied to the arrow `U → Y` of the current stage and the
  next entry; the two subextensions compose.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The successor step of the bounded construction, from the finite assertion. -/
theorem infra_11_12_bd_succ (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (T : Set Cardinal.{u}) (hT : Tail W.eligible T)
    (hfin : FiniteRankCost K S W Gd T hT) : BoundedSuccStep K S W Gd T hT := by
  sorry

end
end AEC
