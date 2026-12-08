module

public import AEC.Section11.Lemma114

/-!
- result: Lemma 11.4 (Replacement and extension of relative bases), arrows preserve relative independence
- excerpt: aec.tex 4362 "If pieces extend along an embedding, any finite independence calculation in a vertex over its lower span is the same calculation using the corresponding pieces in the larger independent set. Relative independence is therefore preserved."
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_4_criterion_fwd (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (X Y : GeometricSystem K n L) (PX : X.IsPointed D)
    (PY : Y.IsPointed D) (hX : X.LargeVertices D) (hY : Y.LargeVertices D)
    (f : PointedSystemEmb PX PY) (hf : f.IsArrow) : f.PreservesRelIndep := by
  sorry

end
end AEC
