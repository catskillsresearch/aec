module

public import AEC.Section11.Lemma114

/-!
- result: Lemma 11.4 (Replacement and extension of relative bases), the lower span of a vertex
- excerpt: aec.tex 4358 "Fix a witnessing partition (H_s: s ∈ L) ... For active s, D_s(X) = cl(⋃_{u∈L, u⊊s} H_u)."
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_4_lower_span (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (X : GeometricSystem K n L) (PX : X.IsPointed D)
    (hX : X.LargeVertices D) (R : ∀ s, s ∈ L → Set (X.vertex s).carrier)
    (hR : X.IsWitnessingPartition R) (t : Finset (Fin n)) :
    RelativeSpan K X t = PointClosureOf (X.indep t)
      {y | ∃ u, ∃ hu : u ∈ L, ∃ hut : u ⊂ t, ∃ z, z ∈ R u hu ∧ X.le (le_of_lt hut) z = y} := by
  sorry

end
end AEC
