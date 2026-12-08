module

public import AEC.Section11.Lemma115

/-!
- result: Lemma 11.5 (Structural properties and the last-axis description), last-axis description, system to arrow
- excerpt: aec.tex 4364 "splitting off the last axis identifies a system of shape L' with an arrow X → Y in G_L such that the complementary piece at s has size µ for s ∈ Q and is empty for s ∉ Q"; 4372 "put X_s = Z_s and Y_s = Z_{s∪{k}}. A partition for Y is obtained by combining H_s with H_{s∪{k}} when s ∈ Q, and using H_s alone otherwise."
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_5_split (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ θ : Cardinal.{u}, ∀ μ, θ ≤ μ → ∀ (Q : Set (Finset (Fin n))) (hQ : Q ⊆ L),
      UpwardClosed L Q → Lemma115Split D hL hQ μ := by
  sorry

end
end AEC
