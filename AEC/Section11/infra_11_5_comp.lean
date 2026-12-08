module

public import AEC.Section11.Lemma115

/-!
- result: Lemma 11.5 (Structural properties and the last-axis description), composition of arrows
- excerpt: aec.tex 4362 "Arrows compose"; 4366 "Composition follows from the relative independence criterion."
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_5_comp (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ θ : Cardinal.{u}, ∀ μ, θ ≤ μ → Lemma115Comp D n L μ := by
  sorry

end
end AEC
