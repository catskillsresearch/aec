module

public import AEC.Section11.Lemma114Support

/-!
- result: Claim 11.12, final assertion: the new pieces are independent
- source: aec.tex 4542
- step: "These sets are independent, together with the pieces of X, because they are subsets of the
  target partition."
- A family of sets `P` of a pointed system `U` whose images under an arrow `h : U → Y` of `G_L`
  lie in a witnessing partition `Q` of `Y` is disjoint and independent in the top of `U`: the top
  vertex map preserves and reflects point independence (Theorem 10.5, aec.tex 4012 "Strong
  embeddings over M₀ preserve and reflect both membership in P and finite independence").
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_12_cu_indep {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} {U Y : GeometricSystem K n L} {PU : U.IsPointed D}
    {PY : Y.IsPointed D} (h : PointedSystemMap PU PY) (hU : U.LargeVertices D)
    (Q : ∀ s, s ∈ L → Set (Y.vertex s).carrier) (hQ : Y.IsWitnessingPartition Q)
    (P : ∀ s, s ∈ L → Set (U.vertex s).carrier)
    (hPQ : ∀ s hs, h.onVertex s '' P s hs ⊆ Q s hs) :
    (∀ s (hs : s ∈ L) t (ht : t ∈ L), s ≠ t →
      Disjoint (U.le (Finset.subset_univ s) '' P s hs) (U.le (Finset.subset_univ t) '' P t ht)) ∧
    (∀ F : Set (U.vertex Finset.univ).carrier, F.Finite →
      F ⊆ {y | ∃ s, ∃ hs : s ∈ L, ∃ z, z ∈ P s hs ∧ U.le (Finset.subset_univ s) z = y} →
      U.indep Finset.univ F) := by
  sorry

end
end AEC
