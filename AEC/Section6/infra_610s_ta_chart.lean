module

public import AEC.Section7.infra_72_testing_tail

/-!
- result: Theorem 6.10 (stationary free extension), arbitrary working scheme
- step: B has a well-ordered chart
- excerpt: eventual.pdf p. 45 "In a well-ordered chart of B prescribe the majority answers on every query of size at most τ"; p. 44 "The presentation is an object of the current scheme; categoricity in the package gives an isomorphism with A."
- note: piece of `infra_610s_tied_at`. The chart is the padded well-order `RetWell μ` of the natural presentation (Definition 5.2(3) homogeneity on the empty list gives the structural isomorphism). Not an interpretation, not a repair.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **A well-ordered chart (Theorem 6.10 proof).** -/
theorem infra_610s_ta_chart {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {R : Set Cardinal.{u}} (tail : Infra72TestingTail W R)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (B : W.Object μ hμ) :
    ∃ (I : Type u) (_ : LinearOrder I) (_ : Nonempty I) (_ : Fact (IsPadded I))
      (_ : WellFoundedLT I) (hI : #I = μ)
      (ψ : SystemArrow K S (W.asSystem hμ B) (W.asSystem hμ ((tail.N.atLevel hμ).pres I hI))),
      W.IsStructIso (X := B) (Y := (tail.N.atLevel hμ).pres I hI) ψ := by
  sorry

end
end AEC
