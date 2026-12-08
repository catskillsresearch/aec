module

public import AEC.Section6.infra_610s_move_mixed
public import AEC.Section7.infra_72_testing_tail

/-!
- result: Theorem 6.10 (stationary free extension), arbitrary working scheme
- step: a long approximation sequence has a good row on every query of size at most τ
- excerpt: eventual.pdf p. 45 "For each single query these are realized by some v_i ∈ A ⊆ B, since fewer than κ indices are exceptional."
- note: piece of `infra_610s_tied_at`. Not an interpretation, not a repair.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **A good row (Theorem 6.10 proof).** -/
theorem infra_610s_ta_good {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {ν : Cardinal.{u}} {hν : ν ∈ W.eligible} {A : W.Object ν hν}
    {p : TupleOver K S W hν A} (seq : ApproximationSequence p)
    (hlong : seq.τ + ℵ₀ < #seq.κIndex) {ι : Type u}
    (Z0 : ι → Occurrence K S (W.asSystem hν A)) (hι : #ι ≤ seq.τ) :
    ∃ j : seq.κIndex, W.DiagramEq (X := p.host) (Y := A)
      (typeJoint (p := p) Z0) (seqJoint (seq.family j) Z0) := by
  sorry

end
end AEC
