module

public import AEC.Section10.ResultsSupport
public import AEC.Section10.infra_10_5_forces

/-!
Strong embeddings over `M₀` preserve and reflect finite closure.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_5_pres (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M) :
    ∀ (M' : Model K.τ) (incl' : Language.Embedding K.τ D.M0.carrier M'.carrier)
        (f : Language.Embedding K.τ M.carrier M'.carrier),
        K.Mem M' → K.Strong incl' → K.Strong f → f.comp incl = incl' →
        ∀ F : Set M.carrier, F.Finite → F ⊆ {x | InPointSet D M incl x} →
          ∀ x, x ∈ {x | InPointSet D M incl x} →
            (x ∈ pointClosure D M incl F ↔ f x ∈ pointClosure D M' incl' (f '' F)) := by
  sorry

end
end AEC
