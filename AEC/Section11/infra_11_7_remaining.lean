module

public import AEC.Section11.ResultsSupport
public import AEC.Section11.infra_11_7_objects
public import AEC.Section11.infra_11_7_arrows

/-!
# Proposition 11.7

Objects come from the tiled presentations and categoricity. Arrows are the pointed geometric
arrows of Definition 11.1.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Remaining hole extracted from `infra_11_7_assemble`. -/
theorem infra_11_7_remaining (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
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
        ∃ (X : W.Object μ hμ) (F : SchemeFace W hμ X G), F.vertex = V) ∧
      (∀ μ ν (hμ : μ ∈ W.eligible) (hν : ν ∈ W.eligible) (X : W.Object μ hμ) (Y : W.Object ν hν)
        (GX GY : GeometricSystem K n L) (PX : GX.IsPointed D) (PY : GY.IsPointed D)
        (FX : SchemeFace W hμ X GX) (FY : SchemeFace W hν Y GY)
        (sf : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν Y)),
        W.permitted (X := X) (Y := Y) sf ↔
          ∃ f : GeometricArrow K GX GY, f.IsPointed PX PY ∧ SchemeFacesAgree f sf FX FY) := by
  obtain ⟨W, hW, hsub, hne, hto, hfrom⟩ :=
    infra_11_7_objects K D hD hL S V E T hT hcat
  exact ⟨W, hW, hsub, hne, hto, hfrom, infra_11_7_arrows K D hD hL S V W hW⟩

end
end AEC
