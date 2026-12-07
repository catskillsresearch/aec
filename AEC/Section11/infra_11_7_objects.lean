module

public import AEC.Section11.ResultsSupport

/-!
- result: Proposition 11.7 (Conditional working package)
- source: AEC/Section11/text.md:114
- step: Proposition 11.6 supplies term presentations and mixed presentation arrows before categoricity.
- excerpt: Proof. The structural conditions are Lemma 11.5. Proposition 11.6 supplies term presentations and mixed presentation arrows before categoricity. By the assumed categoricity, every object at an input level is isomorphic to its presentation.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_7_objects (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L)
    (S : SystemShape.{u}) (V : S.Vertex ≃ Finset (Fin n)) (E T : Set Cardinal.{u})
    (hT : EligibleSubclass E T) (hcat : ∀ μ ∈ T, GLCategoricalAt D n L μ) :
    ∃ W : WorkingScheme K S, IsWorkingPackage W ∧ EligibleSubclass T W.eligible ∧
      (∀ μ (hμ : μ ∈ W.eligible), Nonempty (W.Object μ hμ)) ∧
      (∀ μ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ),
        ∃ (G : GeometricSystem K n L) (PG : G.IsPointed D) (F : SchemeFace W hμ X G),
          G.UniformAt μ ∧ F.vertex = V) ∧
      (∀ μ (hμ : μ ∈ W.eligible) (G : GeometricSystem K n L), G.IsPointed D → G.UniformAt μ →
        ∃ (X : W.Object μ hμ) (F : SchemeFace W hμ X G), F.vertex = V) := by
  sorry

end
end AEC
