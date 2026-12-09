module

public import AEC.Section10.ResultsSupport
public import AEC.Section10.ProductAxioms
public import AEC.Section10.infra_10_7_prime_hull

/-!
- result: Proposition 10.7 helper (avoiding form), model level, for the pointed
  single-model data of Section 10
- excerpt: aec.tex 4082 (Proposition 10.7): "One may keep the chain inside N: at each step primeness embeds the required all-dominated increment into N..."
- uses: Theorem 7.13(3) primeness, aec.tex 3071 "There is an all-dominated object over X + b, and it
  embeds over these data into an actual ambient containing the given list."
- step: aec.tex 4082 (Proposition 10.7): "One may keep the chain inside N: at each step
  primeness embeds the required all-dominated increment into N over its already placed base and
  the specified next list."
- note: the all-dominated hull of `A` plus finitely many points, placed inside the λ₀-section `N`
  by primeness, omits every point of `N` independent over `P(A)` and those points: a point
  dominated by `A` + the list is in the closure of `P(A)` and the list. Cited by
  `infra_10_7_st_chain` (the clause of `IsProductOverModel`).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Proposition 10.7 helper: avoiding form (uses Theorem 7.13(3) primeness).** Inside a λ₀-model `N`, let `A ≤ N` be a λ₀-model
containing the copy of `M₀`, `ys` finitely many points of `N`, and `y` a point of `N` outside the
closure of `P(A)` and `ys`. Then some λ₀-model `M' ≤ N` contains `A` and `ys` but not `y`. -/
theorem infra_10_7_prime_avoid (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    (N : Model K.τ) (hN : K.Mem N) (hNc : Model.card N = D.lam0)
    (A : Model K.τ) (fa : Language.Embedding K.τ D.M0.carrier A.carrier)
    (a : Language.Embedding K.τ A.carrier N.carrier)
    (hA : K.Mem A) (hfa : K.Strong fa) (ha : K.Strong a) (hAc : Model.card A = D.lam0)
    (ys : List N.carrier) (hys : ∀ z ∈ ys, InPointSet D N (a.comp fa) z)
    (y : N.carrier) (hy : InPointSet D N (a.comp fa) y)
    (hfree : ¬ InClosure (pointIndep D N (a.comp fa))
      ({z | z ∈ Set.range a ∧ InPointSet D N (a.comp fa) z} ∪ {z | z ∈ ys}) y) :
    ∃ (M' : Model K.τ) (k : Language.Embedding K.τ M'.carrier N.carrier)
      (b : Language.Embedding K.τ A.carrier M'.carrier),
      K.Mem M' ∧ K.Strong k ∧ K.Strong b ∧ Model.card M' = D.lam0 ∧
      (∀ x, k (b x) = a x) ∧ (∀ z ∈ ys, ∃ w, k w = z) ∧ ∀ w, k w ≠ y := by
  obtain ⟨M', k, b, hM', hk, hb, hc, hkb, hys', hcl⟩ :=
    infra_10_7_prime_hull K D hD hD0 hls0 N hN hNc A fa a hA hfa ha hAc ys hys
  refine ⟨M', k, b, hM', hk, hb, hc, hkb, hys', fun w hw => ?_⟩
  subst hw
  exact hfree (hcl w hy)

end
end AEC
