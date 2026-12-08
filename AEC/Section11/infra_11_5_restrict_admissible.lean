module

public import AEC.Section11.Lemma115

/-!
- result: Lemma 11.2 (Combinatorics of shapes), restriction clause, used by Lemma 11.5's restriction
- excerpt: aec.tex 4344 "Its restriction to any subset of the axes is admissible, with the inherited
  order."; proof 4348 "Restriction to a set of axes replaces L and Q, at every retained step, by
  their restrictions. The restricted Q is upward closed in the restricted L. Steps on discarded axes
  make no contribution."
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_5_restrict_admissible {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L)
    {m : ℕ} (ι : Fin m ↪o Fin n) : Admissible m (restrictFamily ι L) := by
  sorry

end
end AEC
