module

public import AEC.Section10.ResultsSupport

/-!
Choose a maximal independent subset S of a finite F. Every y ∈ F \ S fails to independently extend S, so Lemma 10.4 says that every model containing S in the actual configuration must contain all of F. If x independently extends S, the avoiding dominated model from Lemma 10.4 can be adjoined while retaining F, x.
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
