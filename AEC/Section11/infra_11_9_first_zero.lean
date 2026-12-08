module

public import AEC.Section11.Theorem119

/-!
- result: Theorem 11.9 (Classification with prescribed basis maps), first assertion, no axes
- excerpt: aec.tex 4549 "On no axes, the first assertion is exactly the assertion that a prescribed
  isomorphism of the root models is an isomorphism of the systems."
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_9_first_zero (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, ClassifyExtend D 0 ({∅} : Set (Finset (Fin 0))) μ := by
  sorry

end
end AEC
