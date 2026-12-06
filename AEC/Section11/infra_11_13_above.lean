module

public import AEC.Section11.ResultsSupport

/-!
# Hole tip `infra_11_13_above`

Claim 11.13 above one eligible threshold: a bounded complementary list makes the extension
all-dominated, and it embeds over the base into any extension with the same coordinates.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_13_above (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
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
        (∀ (Xs Us : W.Object μ hμ)
          (sf : SystemArrow K S (W.asSystem _ Xs) (W.asSystem _ Us))
          (hsf : W.permitted (X := Xs) (Y := Us) sf)
          (FX : SchemeFace W hμ Xs Xg)
          (FU : SchemeFace W hμ Us Ug),
          SchemeFacesAgree f sf FX FU →
          AllDominated sf hsf ι (fun i =>
            FU.toOccurrence (⟨label i, active i, b i⟩ : Coordinate Ug))) ∧
        ∀ (Yg : GeometricSystem K n L) (PY : Yg.IsPointed D) (g : GeometricArrow K Xg Yg)
          (c : ∀ i, (Yg.vertex (label i)).carrier),
          g.IsPointed PX PY → Yg.UniformAt μ →
          JointlyFreshIndexed g label active c →
          ∃ h : GeometricArrow K Ug Yg, h.IsPointed PU PY ∧
            FactorsThrough g f h ∧ ∀ i, h.onVertex (label i) (b i) = c i := by
  sorry

end
end AEC
