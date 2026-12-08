module

public import AEC.Section11.Lemma115

/-!
- result: Lemma 11.5 (Structural properties and the last-axis description), last-axis description on maps
- excerpt: aec.tex 4480 "This produces the desired isomorphism of the two-layer systems by Lemma 11.5."
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_5_maps (K : AbstractElementaryClass.{u}) {n : ℕ} {L Q : Set (Finset (Fin n))}
    (hL : Admissible n L) (hQ : Q ⊆ L) : Lemma115Maps (K := K) hL hQ := by
  sorry

end
end AEC
