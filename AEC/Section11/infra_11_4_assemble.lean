module

public import AEC.Section11.Lemma114

/-!
- result: Lemma 11.4 (Replacement and extension of relative bases), first assertion
- excerpt: aec.tex 4356 "For each active s, choose any basis B_s of P(X_s) over D_s(X). Then the B_s form a witnessing partition for X."; 4360 "Applying this replacement at the finitely many active labels gives the first assertion and Equation (12) for the new partition."
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_4_assemble (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} :
    Lemma114Replace D n L := by
  sorry

end
end AEC
