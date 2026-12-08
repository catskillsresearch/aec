module

public import AEC.Section11.Lemma114Support

/-!
- result: Claim 11.12, final assertion: the span identities in both directions
- source: aec.tex 4542
- step: "They span every union vertex over its old pieces ... Conversely the closed P-set of each
  union vertex contains all the indicated coordinates below its label. Thus the span identities hold
  in both directions."
- If new pieces `P` of a pointed system lie in the point sets, and every element of the named pieces
  at `s` is in the closure of the new pieces below `s`, then every `P(U_t)` is the closure of the
  new pieces below `t` (closures in the vertex pregeometry, Theorem 10.5, as matroids, Lemma 11.4).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_12_cu_span {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} {U : GeometricSystem K n L} (PU : U.IsPointed D)
    (hU : U.LargeVertices D) (P : ∀ s, s ∈ L → Set (U.vertex s).carrier)
    (hP : ∀ s hs, P s hs ⊆ U.inP s)
    (hcl : ∀ s (hs : s ∈ L) z, z ∈ U.piece s hs → z ∈ PointClosureOf (U.indep s)
      {y | ∃ r, ∃ hr : r ∈ L, ∃ hrs : r ⊆ s, ∃ w, w ∈ P r hr ∧ U.le hrs w = y}) :
    ∀ t, U.inP t = PointClosureOf (U.indep t)
      {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ P s hs ∧ U.le hst z = y} := by
  sorry

end
end AEC
