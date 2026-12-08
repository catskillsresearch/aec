module

public import AEC.Section10.infra_10_7_st_defs

/-!
- result: Proposition 10.7 (Change of base for the geometry), converse
- source: aec.tex:4084
- step: In particular D^K(x_j, Z) is determined by p₀ and tp(Z/M₀).
- note (Dec 8, interpretation): joint diagrams compared at every test size below λ₀ (aec.tex 4078 "the comparisons and local-character bounds used here fit below it"), not below μ.
- excerpt: The base-change identity in Proposition 6.12 therefore says that $ x_{j}$ has product with Z over $ M_{0}.$ In particular $ D^{K} (x_{j},$ Z) is determined by $ p_{0}$ and $ tp(Z/M_{0}).$
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Uniqueness of products (Proposition 6.12): two equally long lists of copies of `p₀`, each
having product with the same test `Z ⊆ B` over `M₀`, have the same joint diagram with `Z`. -/
theorem infra_10_7_st_uniq (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) :
    ∀ (μ : Cardinal.{u}), ClosedLevel K (singleModelData_of_categorical K).E (singleModelData_of_categorical K).D (singleModelData_of_categorical K).g μ →
    ∀ (B : PointedModel K D), Model.card B.M = μ → K.Mem B.M →
    ∀ (N N₀ : Model K.τ) (g : Language.Embedding K.τ B.M.carrier N.carrier)
      (g₀ : Language.Embedding K.τ B.M.carrier N₀.carrier),
      K.Mem N → K.Mem N₀ → K.Strong g → K.Strong g₀ →
      ∀ (u : List N.carrier) (v : List N₀.carrier) (n : ℕ) (hu : u.length = n)
        (hv : v.length = n) (β : Type u) (Z : β → B.M.carrier),
        HasProductWithOverM0 D B g u Z → HasProductWithOverM0 D B g₀ v Z →
        JointAgree (singleModelData_of_categorical K).D D.lam0 (u.get ∘ Fin.cast hu.symm)
          (v.get ∘ Fin.cast hv.symm) (g ∘ Z) (g₀ ∘ Z) := by
  sorry

end
end AEC
