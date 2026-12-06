module

public import AEC.Section14.ResultsSupport

/-!
# Hole tip `infra_14_2_partitions`

Witnessing global basis partitions of the two systems, matched by the prescribed face
isomorphisms. Relative bases are chosen on the minus side, transported by each proper face
map, assembled by Lemma 11.4, and completed by a relative basis at the active top.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_2_partitions (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ}
    {L : Set (Finset (Fin n))} (γ κ : Cardinal.{u})
    (A : CardinalAssignment n L γ)
    (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
    (h : PrescribedBoundaryIso K X Y) (hpt : h.IsPointed PX PY)
    (hassign : ∀ s (hs : s ∈ L),
      X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s)
    (htop : Finset.univ ∈ L)
    (hmax : ∀ s, s ∈ L → A.kappa s ≤ κ) (hreach : ∃ s, s ∈ L ∧ A.kappa s = κ) :
    ∃ (HX : ∀ s, s ∈ L → Set (X.vertex s).carrier)
      (HY : ∀ s, s ∈ L → Set (Y.vertex s).carrier),
      (∀ s (hs : s ∈ L), #(HX s hs) = A.kappa s ∧ #(HY s hs) = A.kappa s) ∧
      (∀ t, X.inP t = PointClosureOf (X.indep t)
        {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HX s hs ∧ X.le hst z = y}) ∧
      (∀ t, Y.inP t = PointClosureOf (Y.indep t)
        {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HY s hs ∧ Y.le hst z = y}) ∧
      ∀ s (hs : s ∈ L) (ht : s ≠ Finset.univ),
        (h.onFace s ht).toEmbedding '' HX s hs = HY s hs := by
  sorry

end
end AEC
