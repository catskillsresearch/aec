module

public import AEC.Section14.ResultsSupport

/-!
- result: Lemma 14.2 (Choosing subcubes with prescribed supports)
- source: AEC/Section14/text.md:38
- step: For each proper active s, the isomorphism $ h_{s} $ takes its lower span onto the corresponding lower span on the plus side, since it agrees with the prescribed maps on every lower vertex.
- excerpt: Proof. Choose the pieces on the minus side. For each proper active s, the isomorphism $ h_{s} $ takes its lower span onto the corresponding lower span on the plus side, since it agrees with the prescribed maps on every lower vertex. Thus $ h_{s} [H_{s^{−}}] $ is a relative basis at s. By Lemma 11.4, these relative bases assemble in the plus system. Complete them by a relative basis at its top. Their cardinalities have the required values because relative rank is invariant under isomorphism. This gives the claimed partitions.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_2_plus (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ}
    {L : Set (Finset (Fin n))} (γ κ : Cardinal.{u})
    (A : CardinalAssignment n L γ)
    (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
    (h : PrescribedBoundaryIso K X Y) (hpt : h.IsPointed PX PY)
    (hassign : ∀ s (hs : s ∈ L),
      X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s)
    (htop : Finset.univ ∈ L)
    (hmax : ∀ s, s ∈ L → A.kappa s ≤ κ) (hreach : ∃ s, s ∈ L ∧ A.kappa s = κ)
    (HX : ∀ s, s ∈ L → Set (X.vertex s).carrier)
    (hcardX : ∀ s (hs : s ∈ L), #(HX s hs) = A.kappa s)
    (hspanX : ∀ t, X.inP t = PointClosureOf (X.indep t)
      {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HX s hs ∧ X.le hst z = y}) :
    ∃ HY : ∀ s, s ∈ L → Set (Y.vertex s).carrier,
      (∀ s (hs : s ∈ L), #(HY s hs) = A.kappa s) ∧
      (∀ t, Y.inP t = PointClosureOf (Y.indep t)
        {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HY s hs ∧ Y.le hst z = y}) ∧
      ∀ s (hs : s ∈ L) (ht : s ≠ Finset.univ),
        (h.onFace s ht).toEmbedding '' HX s hs = HY s hs := by
  sorry

end
end AEC
