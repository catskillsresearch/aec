module

public import AEC.Section11.Lemma114

/-!
- result: Lemma 11.4 (Replacement and extension of relative bases), pieces of a witnessing partition are relative bases
- excerpt: aec.tex 4358 "D_s(X) = cl(⋃_{u∈L, u⊊s} H_u)"; with Equation (12) at s and independence of the whole partition, H_s is a basis of P(X_s) over D_s(X) (used at 4364 "Preservation implies that B_s is independent over D_s(Y)").
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_4_piece_relbasis (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (X : GeometricSystem K n L) (PX : X.IsPointed D)
    (hX : X.LargeVertices D) (R : ∀ s, s ∈ L → Set (X.vertex s).carrier)
    (hR : X.IsWitnessingPartition R) (s : Finset (Fin n)) (hs : s ∈ L) :
    X.IsRelBasis s (R s hs) := by
  sorry

end
end AEC
