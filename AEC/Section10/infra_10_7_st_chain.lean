module

public import AEC.Section10.infra_10_7_st_defs

/-!
- result: Proposition 10.7 (Change of base for the geometry), converse
- source: aec.tex:4082
- step: Theorem 7.13 gives a continuous witness chain (A_i : i ≤ θ) inside a λ₀-section N.
- excerpt: Take a strong section $N \leq_K B $ of size \(λ_{0}\) containing $ M_{0},$ Z, and all the copies. Their finite sublists have product type over $ M_{0}.$ The independent-list and finite-domination conclusions of Theorem 7.13 give a continuous witness chain $ (A_{i}: i ≤$ θ) inside N, starting at $ M_{0},$ in which $ x_{i}$ is free over $ A_{i}$ from $ M_{0}$ and is included in $ A_{i+1}.$ One may keep the chain inside N: at each step primeness embeds the required all-dominated increment into N over its already placed base and the specified next list. At limits finite domination keeps the next finite list free, and unions remain strong in N.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The Theorem 7.13 witness chain inside a λ₀-section `Ns ≤ B` containing `M₀`, `Z` and the
copies: a continuous increasing chain of λ₀-models `A_i ≤ Ns` (`i < θ`) with top `A_θ` their union,
starting at `M₀`, each copy `x_i` a product of copies of `p₀` over `A_i` (free over `A_i` from
`M₀`) and included in every later `A_j`. -/
theorem infra_10_7_st_chain (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    (B : PointedModel K D) (hB : K.Mem B.M) (hcard : D.lam0 < Model.card B.M)
    (β : Type u) (Z : β → B.M.carrier) (θ : Cardinal.{u}) (hθ : θ.IsRegular) (hZ : #β < θ)
    (hθ0 : θ < D.lam0) (x : θ.ord.ToType → List B.M.carrier)
    (hind : ∀ l : List θ.ord.ToType, l.Nodup → FiniteIndependent D B.M B.copy (l.flatMap x)) :
    ∃ (Ns : Model K.τ) (s : Language.Embedding K.τ Ns.carrier B.M.carrier)
      (fs : Language.Embedding K.τ D.M0.carrier Ns.carrier)
      (xN : θ.ord.ToType → List Ns.carrier)
      (A : θ.ord.ToType → Model K.τ) (a : ∀ i, Language.Embedding K.τ (A i).carrier Ns.carrier)
      (fa : ∀ i, Language.Embedding K.τ D.M0.carrier (A i).carrier)
      (Aθ : Model K.τ) (aθ : Language.Embedding K.τ Aθ.carrier Ns.carrier),
      K.Mem Ns ∧ K.Strong s ∧ K.Strong fs ∧ Model.card Ns = D.lam0 ∧
      (∀ m, s (fs m) = B.copy m) ∧ (∀ z, ∃ y, s y = Z z) ∧
      (∀ z, ∃ y, s (aθ y) = Z z) ∧ (∀ i, (xN i).map s = x i) ∧
      (∀ i, K.Mem (A i) ∧ K.Strong (a i) ∧ K.Strong (fa i) ∧ Model.card (A i) = D.lam0) ∧
      (∀ i m, a i (fa i m) = fs m) ∧
      (∀ i, (∀ j, i ≤ j) → Set.range (a i) = Set.range fs) ∧
      (∀ i j, i ≤ j → Set.range (a i) ⊆ Set.range (a j)) ∧
      (∀ j, (∃ i, i < j) → (∀ i, i < j → ∃ k, i < k ∧ k < j) →
        Set.range (a j) = {y | ∃ i, i < j ∧ y ∈ Set.range (a i)}) ∧
      K.Mem Aθ ∧ K.Strong aθ ∧ Set.range aθ = {y | ∃ i, y ∈ Set.range (a i)} ∧
      (∀ i j, i < j → ∀ y ∈ xN i, y ∈ Set.range (a j)) ∧
      (∀ i, IsProductOverModel D (fa i) (a i) (xN i)) := by
  /- Proof notes for a later attempt:
     * Fidelity concern (Dec 11, from a statement audit, not yet acted on): the paper
       builds the chain `A_i ≤ N` from `M₀` with `x_i` free over `A_i` and only
       `M₀`, `Z` and the copies lie in `N`; it does not place `Z` inside `A_θ`. The
       conjunct `∀ z, ∃ y, s (aθ y) = Z z` therefore looks stronger than the paper
       (with `Z ⊆ A_j`, freeness of `x_j` over `A_j` already says the conclusion
       being proved). Dropping it means `infra_10_7_st_local` (which uses it as
       `hZin`) must be replaced by the paper's local-character argument for
       `tp(Z/A_θ)`, which needs a new local-character input.
     * Update (after `infra_10_7_prime_hull` / `infra_10_7_prime_avoid` were proved): both are
       now stated and proved at the level of the single-model scheme (objects `SMObject`,
       `IsProductTied` hypotheses), not for the abstract `MinimalData` predicates. This chain
       needs them at model level: each stage `A_i` must satisfy `IsProductOverModel D (fa i) (a i)
       (xN i)`, i.e. omitting models `M' ≤ Ns` for `D.realizes`/`productCopies`, and the stages
       must be built from `FiniteIndependent`/`IsProductOverBase` hypotheses. No bridge from the
       abstract `realizes`/`productCopies` (via `unique_ext`, `exists_ext`, `tower`) to
       `IsProductTied` of the scheme at `lam0` exists, so the successor step cannot be started.
     * The limit steps additionally need finite domination inside `Ns` and the union `Aθ` to
       contain the lifted `Z` parameters (see the next note).
     * The λ₀-sized section must contain `M₀`, `Z`, and all copies `x_i`;
       the cardinal bounds make this possible by downward Löwenheim–Skolem.
     * The union `Aθ` must also contain the lifted `Z`-parameters. The current
       `hsZ` only places them in `Ns`; without their membership in the chain
       union, the local-character step for `tp(Z/Aθ)` cannot be applied.
     * At each successor, Theorem 7.13 supplies an all-dominated increment
       with the required product type, but the result must be embedded into
       `Ns` over the already placed base and the specified next copy. The
       embeddings must then be made coherent with the earlier chain maps.
     * At limits, finite domination must preserve freeness of each later
       finite list, and the union ranges must be a strong submodel of `Ns`.
       The statement currently has no helper for this primeness-and-coherence
       construction.
     * `infra_10_7_st_copies` gives the independent copies, while
       `infra_10_7_prime_avoid` handles one avoiding submodel. Neither assembles
       the stage-by-stage product witnesses into this continuous chain.
  -/
  sorry

end
end AEC
