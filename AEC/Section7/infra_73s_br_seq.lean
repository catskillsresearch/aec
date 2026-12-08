module

public import AEC.Section6.ApproximationSequence

/-!
- result: Proposition 7.3 (isolation dichotomy), arbitrary working scheme
- step: an approximation list of bounded length
- excerpt: aec.tex 2866 "Choose an infinite χ large enough ... for the approximation lists for q and its
  marginal p ... These choices are uniform in σ. Increasing χ if necessary, all the supports in the chosen
  approximation lists have cardinality at most χ."; aec.tex 2868 "Let J_0 consist of the supports of the
  approximation lists ... Its size has a bound depending only on σ."
- note: piece of `infra_73s_br_core`. Definition 6.8 bounds the exceptional indices of every query
  (`few_exceptions`), so any subfamily of an approximation list with the same τ is again one; keeping
  (τ + ℵ₀)⁺ of its rows makes the list size a function of τ, as "a bound depending only on σ" requires.
  Not an interpretation, not a repair.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Prop 7.3, block restriction: a sublist of length (τ + ℵ₀)⁺ is an approximation list (any scheme).** -/
theorem infra_73s_br_seq {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {base : W.Object μ hμ}
    {p : TupleOver K S W hμ base} (seq : ApproximationSequence p)
    (hlong : seq.τ + ℵ₀ < #seq.κIndex) :
    ∃ seq' : ApproximationSequence p, seq'.τ = seq.τ ∧
      #seq'.κIndex = Order.succ (seq.τ + ℵ₀) ∧
      ∀ k, ∃ k', seq'.family k = seq.family k' := by
  sorry

end
end AEC
