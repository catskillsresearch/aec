module

public import AEC.Section11.Lemma114

/-!
- result: Lemma 11.4 (Replacement and extension of relative bases), extending to a relative basis
- excerpt: aec.tex 4364 "Extend it to a relative basis B_s ∪ C_s of P(Y_s) over D_s(Y)."
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_4_extend_relbasis (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (X : GeometricSystem K n L) (PX : X.IsPointed D)
    (hX : X.LargeVertices D) (t : Finset (Fin n)) (F : Set (X.vertex t).carrier)
    (hF : X.IndepOver t F) :
    ∃ B, F ⊆ B ∧ X.IsRelBasis t B := by
  sorry

end
end AEC
