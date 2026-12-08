module

public import AEC.Section6.ApproximationSequence

/-!
- result: Lemma 7.6 (descent of isolation), mixed levels, arbitrary working scheme
- step: an approximation sequence can be cut down to length the successor of its query size
- excerpt: aec.tex 2916 "Choose a sufficiently long bounded approximation list (w_i)_{i<τ} for this type inside A, where τ < ν."
- note: piece of `infra_79s_m76_approx`; Definition 6.8 passes to any subfamily of the indices (the exception sets only shrink). Not a repair.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Shortening an approximation sequence.** A long approximation sequence has a subfamily of
length exactly `(τ + ℵ₀)⁺`, still an approximation sequence at the same query size. -/
theorem infra_79s_seq_shrink {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    {p : TupleOver K S W hμ A} (seq : ApproximationSequence p)
    (hlong : seq.τ + ℵ₀ < #seq.κIndex) :
    ∃ s : ApproximationSequence p, s.τ = seq.τ ∧ s.τ + ℵ₀ < #s.κIndex ∧
      #s.κIndex = Order.succ (seq.τ + ℵ₀) := by
  sorry

end
end AEC
