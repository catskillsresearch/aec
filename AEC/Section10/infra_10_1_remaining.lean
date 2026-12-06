module

public import AEC.Section10.ResultsSupport

/-!
# Hole tip `infra_10_1_remaining`

Single open tip: this module ends with the hole theorem.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Remaining hole extracted from `infra_10_1_assemble`: tip-only `sorry` upstream of assemble. -/
theorem infra_10_1_remaining {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {A : W.Object μ hμ} {B : W.Object ν hν}
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hν B))
    (hf : W.permitted (X := A) (Y := B) f)
    (p : TupleOver K S W hμ A) (q : TupleOver K S W hν B) (e : p.idx ≃ q.idx)
    (hsingle : Nonempty (p.idx ≃ PUnit.{u + 1}))
    (hp : ∀ i (x : ((W.asSystem hμ A).obj (p.val i).1).carrier),
      p.incl.onVertex (p.val i).1 x ≠ (p.val i).2)
    (hlift : IsFreeLift p q f hf e) :
    ∀ j (y : ((W.asSystem hν B).obj (q.val j).1).carrier),
      q.incl.onVertex (q.val j).1 y ≠ (q.val j).2 := by
  sorry

end
end AEC
