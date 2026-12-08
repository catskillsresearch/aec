module

public import AEC.Section11.Lemma114Support

/-!
- result: Claim 11.12, final assertion: spans reflect along the union map
- source: aec.tex 4542; Theorem 10.5 (4012)
- step: "They span every union vertex over its old pieces: an element occurs at a stage, is spanned
  there by the gained pieces and the old pieces, and the finite target supports of those gained
  pieces were requested at the next stage." The span is computed in `Y` (the target supports) and
  read back in the union vertex: aec.tex 4012 "Strong embeddings over M₀ preserve and reflect both
  membership in P and finite independence"; 4340 "All closures and independence assertions are
  computed in a common containing pointed model."
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_12_cu_reflect {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} {U Y : GeometricSystem K n L} {PU : U.IsPointed D}
    {PY : Y.IsPointed D} (h : PointedSystemMap PU PY) (hU : U.LargeVertices D)
    (hY : Y.LargeVertices D) (t : Finset (Fin n)) {B : Set (U.vertex t).carrier}
    (hB : B ⊆ U.inP t) {z : (U.vertex t).carrier}
    (hz : h.onVertex t z ∈ PointClosureOf (Y.indep t) (h.onVertex t '' B)) :
    z ∈ PointClosureOf (U.indep t) B := by
  sorry

end
end AEC
