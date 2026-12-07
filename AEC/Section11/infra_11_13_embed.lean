module

public import AEC.Section11.ResultsSupport

/-!
- result: Claim 11.13 (Primeness over bounded complementary pieces)
- source: AEC/Section11/text.md:228
- step: A prescribed matching of b into another extension gives the same whole type over X, by Claim 11.11.
- excerpt: A prescribed matching of b into another extension gives the same whole type over X, by Claim 11.11. Primeness of the all-dominated object therefore gives the desired arrow fixing X and realizing that matching.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_13_embed (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ θ : Cardinal.{u}, ∀ μ (hμ : μ ∈ W.eligible), θ ≤ μ → GLCategoricalAt D n L μ →
      ∀ (Xg Ug : GeometricSystem K n L) (PX : Xg.IsPointed D) (PU : Ug.IsPointed D)
        (f : GeometricArrow K Xg Ug), f.IsPointed PX PU →
        ∀ {ι : Type u} (label : ι → Finset (Fin n)) (active : ∀ i, label i ∈ L)
        (b : ∀ i, (Ug.vertex (label i)).carrier),
        Xg.UniformAt μ → Ug.UniformAt μ → #ι < μ →
        EnumeratesComplements f label active b →
        ∀ (Yg : GeometricSystem K n L) (PY : Yg.IsPointed D) (g : GeometricArrow K Xg Yg)
          (c : ∀ i, (Yg.vertex (label i)).carrier),
          g.IsPointed PX PY → Yg.UniformAt μ →
          JointlyFreshIndexed g label active c →
          ∃ h : GeometricArrow K Ug Yg, h.IsPointed PU PY ∧
            FactorsThrough g f h ∧ ∀ i, h.onVertex (label i) (b i) = c i := by
  sorry

end
end AEC
