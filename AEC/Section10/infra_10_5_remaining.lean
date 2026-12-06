module

public import AEC.Section10.ResultsSupport

/-!
# Hole tip `infra_10_5_remaining`

Single open tip: this module ends with the hole theorem.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Remaining hole extracted from `infra_10_5_assemble`: tip-only `sorry` upstream of assemble. -/
theorem infra_10_5_remaining (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M) :
    let P := {x | InPointSet D M incl x}
    let cl := pointClosure D M incl
    -- pregeometry on `P(M)`
    (∀ F : Set M.carrier, F ⊆ P → F ⊆ cl F) ∧
    (∀ F G : Set M.carrier, F ⊆ G → cl F ⊆ cl G) ∧
    (∀ F : Set M.carrier, F ⊆ P → cl (cl F) ⊆ cl F) ∧
    (∀ (F : Set M.carrier) (x y : M.carrier), F ⊆ P →
      x ∈ cl (insert y F) → x ∉ cl F → y ∈ cl (insert x F)) ∧
    -- (1) finite closure is forcing
    (∀ F : Set M.carrier, F.Finite → F ⊆ P → ∀ x, x ∈ P → (x ∈ cl F ↔ Forces D M incl F x)) ∧
    -- (2) strong embeddings over `M₀` preserve and reflect finite closure
    (∀ (M' : Model K.τ) (incl' : Language.Embedding K.τ D.M0.carrier M'.carrier)
        (f : Language.Embedding K.τ M.carrier M'.carrier),
        K.Mem M' → K.Strong incl' → K.Strong f → f.comp incl = incl' →
        ∀ F : Set M.carrier, F.Finite → F ⊆ P → ∀ x, x ∈ P →
          (x ∈ cl F ↔ f x ∈ pointClosure D M' incl' (f '' F))) ∧
    -- (2) relative closedness of `P(A)`
    (∀ (A : Model K.τ) (fA : Language.Embedding K.τ D.M0.carrier A.carrier)
        (g : Language.Embedding K.τ A.carrier M.carrier),
        K.Mem A → K.Strong fA → K.Strong g → g.comp fA = incl → D.lam0 ≤ Model.card A →
        ∀ x, x ∈ cl (g '' {a | InPointSet D A fA a}) → ∃ a, InPointSet D A fA a ∧ g a = x) ∧
    -- (3) cardinality bounds
    (∀ F : Set M.carrier, F.Finite → F ⊆ P → #(cl F) ≤ D.lam0) ∧
    (∀ F : Set M.carrier, F ⊆ P → #(cl F) ≤ #F + D.lam0) := by
  sorry

end
end AEC
