module

public import AEC.Section10.ResultsSupport

/-!
# Hole tip `infra_10_5_maximal_extend`

Theorem 10.5(1), the remaining case: `F` forces `x`, and `S` is a nonempty
maximal independent subset of `F`, so `x` does not extend `S`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- If `F` forces `x` and `S` is a nonempty maximal independent subset of `F`,
then `x` does not independently extend `S`. The omitting model of `S` supplied
by Lemma 10.4 retains every point of `F` and still omits `x`. -/
theorem infra_10_5_maximal_extend (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (F : Set M.carrier) (hFin : F.Finite) (hFP : F ⊆ {x | InPointSet D M incl x})
    (x : M.carrier) (hx : InPointSet D M incl x) (hFor : Forces D M incl F x)
    (S : Set M.carrier) (hmax : MaximallyIndependent (pointIndep D M incl) F S)
    (hxF : x ∉ F) (hS : S ≠ ∅) :
    ¬ IndependentlyExtends (pointIndep D M incl) x S := by
  sorry

end
end AEC
