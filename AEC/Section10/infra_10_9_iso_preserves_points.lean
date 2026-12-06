module

public import AEC.Section10.ResultsSupport

/-!
# Hole tip `infra_10_9_iso_preserves_points`

An isomorphism of pointed models over the copy of `M₀` preserves the cardinality of `P`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_9_iso_preserves_points (K : AbstractElementaryClass.{u})
    (D : MinimalData K) (N M : PointedModel K D)
    (e : N.M.carrier ≃[K.τ] M.M.carrier)
    (hS : K.Strong e.toEmbedding) (hcopy : e.toEmbedding.comp N.copy = M.copy) :
    #{x | InPointSet D N.M N.copy x} = #{x | InPointSet D M.M M.copy x} := by
  sorry

end
end AEC
