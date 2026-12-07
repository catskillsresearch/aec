module

public import AEC.Section11.ResultsSupport

/-!
- result: Claim 11.13 (Primeness over bounded complementary pieces)
- source: AEC/Section11/text.md:226
- step: The list b is product-independent by Claim 11.11.
- excerpt: Proof. The list b is product-independent by Claim 11.11. Take an all-dominated object over X + b and embed it into U over these data. Its image V contains in each vertex the old P-set and all the complementary coordinates with labels below that vertex. Relative closedness and the span identity imply $ P (V_{t}) = P (U_{t}) $ for every t. The no-proper-pair conclusion then gives $ V_{t} = U_{t} $ for every vertex. Thus V = U, proving the domination assertion.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_13_dominated (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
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
        ∀ (Xs Us : W.Object μ hμ)
          (sf : SystemArrow K S (W.asSystem _ Xs) (W.asSystem _ Us))
          (hsf : W.permitted (X := Xs) (Y := Us) sf)
          (FX : SchemeFace W hμ Xs Xg)
          (FU : SchemeFace W hμ Us Ug),
          SchemeFacesAgree f sf FX FU →
          AllDominated sf hsf ι (fun i =>
            FU.toOccurrence (⟨label i, active i, b i⟩ : Coordinate Ug)) := by
  sorry

end
end AEC
