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
- note: with `ys ++ [y]` a product over the pointed base `B`, the all-dominated hull of `B` plus
  `ys` placed inside the λ₀-section `N` by primeness (`infra_10_7_prime_hull`) omits `y`. Cited by
  `infra_10_7_st_chain` (the clause of `IsProductOverModel`). The earlier hypothesis "`y` outside the
  closure of `P(A)` and `ys`" is not in the paper and was replaced by the product hypothesis.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Proposition 10.7 helper: avoiding form (primeness, Proposition 7.5(3), Lemma 10.1).**
Paper-faithful form of aec.tex 4082: the next entry of a product is free over the placed base.
Inside a λ₀-model `N`, let `B` be a pointed λ₀-model strong in `N` and let `ys ++ [y]` have the
product type of copies of `p^B` over `B` (`IsProductOverBase`). Then some λ₀-model `M'` strong in
`N` contains `B` and `ys` but not `y`: the all-dominated increment over `B + ys` embeds into `N`
by primeness (`infra_10_7_prime_hull`), `y` is free over its image by Proposition 7.5(3), and
Lemma 10.1 puts `y` outside it. -/
theorem infra_10_7_prime_avoid (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    (N : Model K.τ) (hN : K.Mem N) (hNc : Model.card N = D.lam0)
    (B : PointedModel K D) (a : Language.Embedding K.τ B.M.carrier N.carrier)
    (hB : K.Mem B.M) (ha : K.Strong a) (hBc : Model.card B.M = D.lam0)
    (ys : List N.carrier) (y : N.carrier)
    (hprod : IsProductOverBase D B N a (ys ++ [y])) :
    ∃ (M' : Model K.τ) (k : Language.Embedding K.τ M'.carrier N.carrier)
      (b : Language.Embedding K.τ B.M.carrier M'.carrier),
      K.Mem M' ∧ K.Strong k ∧ K.Strong b ∧ Model.card M' = D.lam0 ∧
      (∀ x, k (b x) = a x) ∧ (∀ z ∈ ys, ∃ w, k w = z) ∧ ∀ w, k w ≠ y := by
  /- Proof notes for a later attempt:
     * Apply `infra_10_7_prime_hull` to `X = ofModel B`, `H = ofModel N`, `incl` the transport of
       `a`, and the list `ys`; this gives the all-dominated `(Y, f, bs)` and the embedding `j`
       of `Y` into `N` over `B + ys`. The model `M'` is the underlying model of `Y`, with
       `k = j` and `b = f`; the `B` and `ys` clauses follow from `hjcomm` and `hjval`.
     * The remaining semantic gap is `∀ w, j w ≠ y`: Proposition 7.5(3) makes the Galois type of
       `y` over the image of `Y` free (product) over `Y`, and Lemma 10.1 then puts `y` outside.
       This needs a bridge from the abstract `IsProductOverBase` data (`realizes`,
       `productCopies`, in an extension `N'`) to the single-model Galois types of the scheme at
       `lam0`; no such bridge exists in the repository yet.
  -/
  sorry

end
end AEC
