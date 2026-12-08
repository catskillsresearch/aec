module

public import AEC.Section11.Lemma115

/-!
- result: Lemma 11.5 (Structural properties and the last-axis description), coherence of arrows
- excerpt: aec.tex 4362 "and satisfy coherence"; 4366 "For coherence, suppose X ⊆ Y, and both embed by arrows in Z. Independence over D_t(X) implies independence over D_t(Z), and hence over its subset D_t(Y). Componentwise coherence is the AEC coherence axiom."
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_5_coherence (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ θ : Cardinal.{u}, ∀ μ, θ ≤ μ → Lemma115Coherence D n L μ := by
  sorry

end
end AEC
