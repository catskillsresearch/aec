module

public import AEC.Section10.ResultsSupport

/-!
- result: Proposition 10.6 (Pointed working levels)
- source: AEC/Section10/text.md:82
- step: At all sufficiently closed levels µ above the bounds for $ |m̄_{0} | = λ_{0}, $ models with a distinguished strong copy of $ M_{0} $ whose enumeration has diagram ∆ form a categorical working scheme.
- excerpt: At all sufficiently closed levels µ above the bounds for $ |m̄_{0} | = λ_{0}, $ models with a distinguished strong copy of $ M_{0} $ whose enumeration has diagram ∆ form a categorical working scheme. Arrows preserve the indicated copy pointwise. For a pointed model B at such a level, $ p_{0} $ has a unique nonalgebraic extension $ p^{B} $ over B; it is its free lift.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_6_scheme (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) :
    ∃ W : WorkingScheme K oneVertexShape.{u}, IsWorkingPackage W ∧
      (∀ μ ∈ W.eligible, D.lam0 < μ) ∧
      (∀ μ (hμ : μ ∈ W.eligible), Nonempty (W.Object μ hμ)) ∧
      -- Convention 5.3 (aec.tex 2130): the sufficiently closed levels contain an eligible subclass
      (∃ T5 : Set Cardinal.{u}, EligibleSubclass W.eligible T5) ∧
      (∀ μ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ),
        ∃ P : PointedModel K D, P.M = (W.asSystem hμ X).obj PUnit.unit) ∧
      (∃ C : PointedCopies D W, C.IsPointedScheme) ∧
      (∀ μ (hμ : μ ∈ W.eligible) (P : PointedModel K D), Model.card P.M = μ →
        ∃ (X : W.Object μ hμ) (Q : PointedModel K D)
          (hQ : Q.M = (W.asSystem hμ X).obj PUnit.unit) (e : P.M.carrier ≃[K.τ] Q.M.carrier),
          ∀ a, e (P.copy a) = Q.copy a) ∧
      (∀ μ (hμ : μ ∈ W.eligible) (X Y : W.Object μ hμ),
        ∃ f : SystemArrow K oneVertexShape (W.asSystem hμ X) (W.asSystem hμ Y),
          W.IsStructIso (X := X) (Y := Y) f) := by
  /- Proof notes for a later attempt:
     * Categoricity can identify pointed models once the scheme exists, but
       `IsWorkingPackage` also requires a term presentation, chain unions,
       mixed downward closure, saturation, and exhaustion. A class of pointed
       models with copy-preserving embeddings is not by itself a package.
     * The presentation must encode the distinguished `M₀` copy as fixed
       initial data and show that substitutions preserve it. This is also what
       is needed to construct `C : PointedCopies D W` with `C.IsPointedScheme`.
     * The later `infra_10_6_pB_*` results assume this `W` and `C`; they cannot
       supply the missing construction. Build the pointed term template and
       prove the package clauses before reusing those results.
  -/
  sorry

end
end AEC
