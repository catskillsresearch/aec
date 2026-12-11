module

public import AEC.Section10.ResultsSupport
public import AEC.Section10.ProductAxioms

/-!
- result: Proposition 10.7 helper (the placed hull), model level, for the pointed
  single-model data of Section 10
- excerpt: aec.tex 4082 (Proposition 10.7): "One may keep the chain inside N: at each step primeness embeds the required all-dominated increment into N..."
- uses: Theorem 7.13(3) primeness, aec.tex 3071 "There is an all-dominated object over X + b, and it
  embeds over these data into an actual ambient containing the given list."
- step: aec.tex 4082 (Proposition 10.7): "One may keep the chain inside N: at each step
  primeness embeds the required all-dominated increment into N over its already placed base and
  the specified next list."
- note: the all-dominated hull of `A` plus finitely many points, placed inside the λ₀-section `N`
  by primeness, omits every point of `N` independent over `P(A)` and those points: a point
  dominated by `A` + the list is in the closure of `P(A)` and the list. Piece of
  `infra_10_7_prime_avoid`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Proposition 10.7 helper: placed hull (uses Theorem 7.13(3) primeness).** The all-dominated object over `A` plus the points
`ys` embeds into the λ₀-model `N` over these data; every point of its image lies in the closure
of `P(A)` and `ys` (an all-dominated point is dominated by `A + ys`). -/
theorem infra_10_7_prime_hull (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    (N : Model K.τ) (hN : K.Mem N) (hNc : Model.card N = D.lam0)
    (A : Model K.τ) (fa : Language.Embedding K.τ D.M0.carrier A.carrier)
    (a : Language.Embedding K.τ A.carrier N.carrier)
    (hA : K.Mem A) (hfa : K.Strong fa) (ha : K.Strong a) (hAc : Model.card A = D.lam0)
    (ys : List N.carrier) (hys : ∀ z ∈ ys, InPointSet D N (a.comp fa) z)
 :
    ∃ (M' : Model K.τ) (k : Language.Embedding K.τ M'.carrier N.carrier)
      (b : Language.Embedding K.τ A.carrier M'.carrier),
      K.Mem M' ∧ K.Strong k ∧ K.Strong b ∧ Model.card M' = D.lam0 ∧
      (∀ x, k (b x) = a x) ∧ (∀ z ∈ ys, ∃ w, k w = z) ∧
      ∀ w, InPointSet D N (a.comp fa) (k w) → InClosure (pointIndep D N (a.comp fa))
        ({z | z ∈ Set.range a ∧ InPointSet D N (a.comp fa) z} ∪ {z | z ∈ ys}) (k w) := by
  /- Proof notes for a later attempt:
     * The same-level primeness clause in Theorem 7.9 embeds an already
       constructed all-dominated witness into `N`; it does not construct that
       witness.
     * The existing all-dominated existence theorem supplies witnesses on a
       sufficiently closed tail `T`. The current API has no lemma showing that
       the distinguished level `D.lam0`, from `D.LamClosed`, belongs to this
       particular `T`.
     * Applying the tail theorem at a larger level gives the wrong cardinal for
       `M'`; shrinking the resulting model has not been shown to preserve the
       required prime embedding into this same-level ambient.
     * A viable route needs either an all-dominated existence result directly
       at `lam0` from `ProductAxioms`, or a verified implication
       `D.LamClosed → D.lam0 ∈ T` for the Theorem 7.9 tail.
  -/
  sorry

end
end AEC
