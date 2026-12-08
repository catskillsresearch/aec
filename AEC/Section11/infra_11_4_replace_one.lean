module

public import AEC.Section11.Lemma114

/-!
- result: Lemma 11.4 (Replacement and extension of relative bases), replacing one piece
- excerpt: aec.tex 4360 "Replacing H_s by any basis of the same flat over its lower span preserves both independence and the span of the union. Explicitly, let C be the current pieces below s. Then cl(C ∪ B_s) = cl(C ∪ H_s) = P(X_s), and C ∪ B_s is independent. The remaining current pieces were independent over cl(C ∪ H_s), since the full current partition was independent. They remain independent over the equal flat cl(C ∪ B_s). Thus the new full partition is independent and has the same span."
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_4_replace_one (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (X : GeometricSystem K n L) (PX : X.IsPointed D)
    (hX : X.LargeVertices D) (R : ∀ s, s ∈ L → Set (X.vertex s).carrier)
    (hR : X.IsWitnessingPartition R) (s : Finset (Fin n)) (hs : s ∈ L)
    (B : Set (X.vertex s).carrier) (hB : X.IsRelBasis s B) :
    X.IsWitnessingPartition (X.replacePiece R s B) := by
  sorry

end
end AEC
