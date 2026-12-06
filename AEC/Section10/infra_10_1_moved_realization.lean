module

public import AEC.Section10.ResultsSupport

/-!
# Hole tip `infra_10_1_moved_realization`

Lemma 10.1: the free-extension construction moves a realization of the lift from `B` into `A`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- If the free lift `q` is realized in `B`, Theorem 6.10's evaluation moves that realization
into `A` along the approximation sequence for `p`. Equality with the image is then a realized
test over `A`. -/
theorem infra_10_1_moved_realization {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {A : W.Object μ hμ} {B : W.Object ν hν}
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hν B))
    (hf : W.permitted (X := A) (Y := B) f)
    (p : TupleOver K S W hμ A) (q : TupleOver K S W hν B) (e : p.idx ≃ q.idx)
    (hsingle : Nonempty (p.idx ≃ PUnit.{u + 1}))
    (hlift : IsFreeLift p q f hf e)
    (j : q.idx) (y : ((W.asSystem hν B).obj (q.val j).1).carrier)
    (hy : q.incl.onVertex (q.val j).1 y = (q.val j).2) :
    ∃ i, ∃ x : ((W.asSystem hμ A).obj (p.val i).1).carrier,
      p.incl.onVertex (p.val i).1 x = (p.val i).2 := by
  sorry

end
end AEC
