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
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) :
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
     * Re-assessed (Dec 11): the statement now carries the standing hypothesis `hD0 : D.LamClosed`
       (restated to match `proposition_10_6`); with it
       (as for `infra_11_6_template`) `D.M0` itself has size `lam0` in the eligible levels, so
       `SMObject.ofModel D.M0` is an eligible seed object whose copy is the identity, and its
       enumeration gives the fixed named list for Proposition 5.7 (`namedWorkingScheme`). So the
       first step of the notes below is now available. The remaining work (identifying the names with `PointedModel.copy`,
       `C.IsPointedScheme`, representability of every pointed model, structural isomorphisms
       between objects) is still a large construction.
     * Proposition 5.7 already supplies the named working scheme and its
       presentation/package transfer (`namedWorkingScheme`,
       `isWorkingPackage_namedWorkingScheme`). A bespoke pointed term template
       is not needed once a seed object and its names have been constructed.
     * The unresolved first step is to find an eligible single-model scheme
       object `X0` with a strong embedding of `D.M0` whose copy has diagram
       `D.Delta`, then use its enumeration as the fixed named list. The target
       does not assume `D.LamClosed`, so `D.M0` itself is not known to be an
       eligible seed.
     * After naming, one still has to identify the resulting names with
       `PointedModel.copy`, prove `C.IsPointedScheme`, and show every pointed
       model at an eligible level is represented. The later
       `infra_10_6_pB_*` results assume these outputs and do not provide them.
  -/
  sorry

end
end AEC
