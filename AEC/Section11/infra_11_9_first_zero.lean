module

public import AEC.Section11.Theorem119

/-!
- result: Theorem 11.9 (Classification with prescribed basis maps), first assertion, no axes
- excerpt: aec.tex 4549 "On no axes, the first assertion is exactly the assertion that a prescribed
  isomorphism of the root models is an isomorphism of the systems."
- route: the only vertex is `∅`; `e_∅` is the map, the image of the root piece is a witnessing
  basis of `Y_∅` (`pointIndep_map_iff`, `PointClosureOf.image`, above `lam0`: aec.tex 4316 "All
  model sizes exceed the threshold of Corollary 10.10").
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_9_first_zero (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, ClassifyExtend D 0 ({∅} : Set (Finset (Fin 0))) μ := by
  sorry

end
end AEC
