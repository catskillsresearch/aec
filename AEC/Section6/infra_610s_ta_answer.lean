module

public import AEC.Section6.infra_610s_move_mixed
public import AEC.Section7.infra_72_testing_tail

/-!
- result: Theorem 6.10 (stationary free extension), arbitrary working scheme, mixed levels
- step: the majority answer on a query of B does not depend on the chosen move into A
- excerpt: eventual.pdf p. 45 "Define the answer on Z to be the majority of D(v_i, Z), equivalently the answer p↾Z0. Equation (3) preserves every entry of the sequence, so this definition is independent of the chosen Z0 and retains the same exception estimate."
- note: piece of `infra_610s_tied_at`. Not an interpretation, not a repair.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Independence of the move (Theorem 6.10 proof).** Two moves into `A` of one query of `B`
of size at most `τ` give the same answer `p↾Z0`. -/
theorem infra_610s_ta_answer {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S}
    {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    {p : TupleOver K S W hν A} (seq : ApproximationSequence p)
    (hlong : seq.τ + ℵ₀ < #seq.κIndex) {ι : Type u}
    (Z : ι → Occurrence K S (W.asSystem hμ B)) (hι : #ι ≤ seq.τ)
    (Z0 Z0' : ι → Occurrence K S (W.asSystem hν A))
    (h : General.infra_78_isMoveMixed f seq Z Z0) (h' : General.infra_78_isMoveMixed f seq Z Z0') :
    W.DiagramEq (X := p.host) (Y := p.host) (typeJoint (p := p) Z0) (typeJoint (p := p) Z0') := by
  sorry

end
end AEC
