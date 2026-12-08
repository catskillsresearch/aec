module

public import AEC.Section10.ResultsSupport
public import AEC.Section10.infra_10_1_diag_eq_transfer
public import AEC.Section10.infra_10_1_move_query

/-!
- result: Lemma 10.1 (Preservation of nonalgebraicity)
- source: aec.tex 3988
- step: "Suppose that the free lift were realized by c ∈ B. Include equality with c among its
  tests. To evaluate that test, the free-extension construction moves c into A, over enough of the
  chosen approximations for p. Its value is then the value of equality with an element of A."
- The free lift is the tied free lift of Theorem 6.10 (2710 "it is computed by transporting
  sufficiently long approximations in A"; `General.IsTiedFreeMixed`), evaluated on the one-point
  query `c` (`infra_10_1_move_query`); equality with `c` is read off the diagram
  (`infra_10_1_diag_eq_transfer`).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- If the free lift `qB` is realized in `B`, Theorem 6.10's evaluation moves that realization
into `A` along the approximation sequence for `p`: `p` is then realized in `A`. -/
theorem infra_10_1_moved_realization {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f) (hνμ : ν ≤ μ)
    (p : TupleOver K S W hν A) (qB : TupleOver K S W hμ B) (e : p.idx ≃ qB.idx)
    (seq : ApproximationSequence p) (hlong : seq.τ + ℵ₀ < #seq.κIndex) (hτ : 1 ≤ seq.τ)
    (hfree : General.IsTiedFreeMixed f p qB e)
    (j : qB.idx) (y : ((W.asSystem hμ B).obj (qB.val j).1).carrier)
    (hy : qB.incl.onVertex (qB.val j).1 y = (qB.val j).2) :
    ∃ i, ∃ x : ((W.asSystem hν A).obj (p.val i).1).carrier,
      p.incl.onVertex (p.val i).1 x = (p.val i).2 := by
  sorry

end
end AEC
