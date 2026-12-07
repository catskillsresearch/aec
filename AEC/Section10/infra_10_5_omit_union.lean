module

public import AEC.Section10.ResultsSupport

/-!
- result: Theorem 10.5 (The geometry of the minimal type)
- source: AEC/Section10/text.md:56
- step: If x independently extends S, the avoiding dominated model from Lemma 10.4 can be adjoined while retaining F, x.
- excerpt: Proof. Choose a maximal independent subset S of a finite F. Every y ∈ F \S fails to independently extend S, so Lemma 10.4 says that every model containing S in the actual configuration must contain all of F. A point that fails to independently extend S is therefore forced by F. If x independently extends S, the avoiding dominated model from Lemma 10.4 can be adjoined while retaining F, x. It contains F by the preceding observation and omits x. Thus F does not force x. This proves the first assertion and its independence of the choice of S.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_5_omit_union (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (xs : List M.carrier) (x : M.carrier) (hI : FiniteIndependent D M incl xs)
    (hx : InPointSet D M incl x)
    (hindep : IndependentlyExtends (pointIndep D M incl) x {y | y ∈ xs})
    (G : Set M.carrier) (hG : G.Finite) (hGP : G ⊆ {z | InPointSet D M incl z})
    (hxG : x ∉ G) (hfor : ∀ y ∈ G, Forces D M incl {y | y ∈ xs} y) :
    ¬ Forces D M incl (G ∪ {y | y ∈ xs}) x := by
  sorry

end
end AEC
