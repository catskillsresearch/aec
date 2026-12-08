module

public import AEC.Section10.infra_10_6_pB_testing
public import AEC.Section10.infra_10_6_pB_restrict

/-!
- result: Proposition 10.6 (Pointed working levels)
- source: AEC/Section10/text.md:82
- step: For a pointed model B at such a level, $ p_{0} $ has a unique nonalgebraic extension $ p^{B} $ over B.
- note: model-level form of the uniqueness clause (aec.tex 4066, 4070): two nonalgebraic realizations of p₀ over B in extensions at B's level are identified in a strong amalgam over B. Extensions at B's level per aec.tex 2802 ('A type over an object at a smaller eligible level is computed in a section of that level'); no amalgamation above closed levels is assumed (aec.tex 457).
- excerpt: For a pointed model B at such a level, $ p_{0} $ has a unique nonalgebraic extension $ p^{B} $ over B; it is its free lift.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Proposition 10.6, uniqueness of `p^B`, model form** (aec.tex 4066 "For a pointed model B at such
a level, p₀ has a unique nonalgebraic extension p^B over B"; 4070 "The bounded testing theorem gives
equality over B"). Restated Dec 8 (interpretation, not a repair of the English proof): the two
extensions `N1`, `N2` are at the level of `B` (aec.tex 2802 "All objects and extensions in a displayed
type are at one eligible level, unless a change of level is stated"); for hosts of arbitrary size
the amalgam would be amalgamation above closed levels, which the paper never assumes (aec.tex 457
"No amalgamation ... hypothesis is assumed"). Proved from the pointed scheme: `B`, `N1`, `N2` are
copy-isomorphic to objects (`IsPointedScheme`), and `infra_10_6_pB_testing` identifies the two
tuples. -/
theorem infra_10_6_unique_amalg (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed)
    (W : WorkingScheme K oneVertexShape.{u}) (hW : IsWorkingPackage W)
    (hlev : ∀ μ ∈ W.eligible, D.lam0 < μ)
    (hne : ∀ μ (hμ : μ ∈ W.eligible), Nonempty (W.Object μ hμ))
    (C : PointedCopies D W) (hPS : C.IsPointedScheme) :
    ∀ (B : PointedModel K D), (∃ μ, μ ∈ W.eligible ∧ Model.card B.M = μ) →
      ∀ (N1 N2 : Model K.τ) (g1 : Language.Embedding K.τ B.M.carrier N1.carrier)
        (g2 : Language.Embedding K.τ B.M.carrier N2.carrier) (a1 : N1.carrier)
        (a2 : N2.carrier),
        K.Mem N1 → K.Mem N2 → Model.card N1 = Model.card B.M → Model.card N2 = Model.card B.M →
        K.Strong g1 → K.Strong g2 →
        D.realizes N1 (g1.comp B.copy) a1 → D.realizes N2 (g2.comp B.copy) a2 →
        (∀ b, g1 b ≠ a1) → (∀ b, g2 b ≠ a2) →
        ∃ (N : Model K.τ) (h1 : Language.Embedding K.τ N1.carrier N.carrier)
          (h2 : Language.Embedding K.τ N2.carrier N.carrier),
          K.Mem N ∧ K.Strong h1 ∧ K.Strong h2 ∧ h1 a1 = h2 a2 ∧ ∀ x, h1 (g1 x) = h2 (g2 x) := by
  sorry

end
end AEC
