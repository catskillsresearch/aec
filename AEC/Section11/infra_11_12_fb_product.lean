module

public import AEC.Section11.Claim1112

/-!
- result: Claim 11.12 (Bounded rank cost and chosen coordinates), in `G_L`
- source: aec.tex 4528–4534
- step: "The witnessing-chain assertion of Theorem 7.13 retains this configuration in a chain
  X = V_0 → V_1 → ⋯ → V_ω, where a_i is free over V_i from X and belongs to V_{i+1}. We may construct
  this chain inside the actual U. ... The tuple d is finite, so Proposition 6.13 at the limit of
  cofinality ω makes the actual type tp(d/V_ω; U) free from some V_n. Hence d and a_n have product
  over V_n. The base-change rule of Proposition 6.12, together with the freeness of a_n over V_n
  from X, gives that a_n and d have product over X."
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Some `a_k` and `d` have (tied) product over `X`. -/
theorem infra_11_12_fb_product (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (T : Set Cardinal.{u}) (hTe : EligibleSubclass W.eligible T) (hT : Tail W.eligible T) :
    ∃ T', EligibleSubclass T T' ∧ ∃ hT' : Tail W.eligible T',
      FreshSequenceProduct K S W Gd T' hT' := by
  /- Proof notes for a later attempt (aec.tex 4530-4534):
     * Available pieces in the general scheme: `infra_11_11_fresh_pi` (a bounded jointly fresh
       list is product-independent, so `a` over `X` satisfies the hypotheses of Theorem 7.13);
       `general_theorem_7_13_scheme` (uniqueness, lift, continuity, all-dominated hull) with the
       tail `T13`; `infra_613s_local` / `infra_613s_upto` (local character, Proposition 6.13);
       `general_proposition_6_12_scheme` (base change, Proposition 6.12); the witnessing-chain
       infrastructure of Section 7 (`WitnessingChain`, `TiedListChain`, `infra_713s_wu_*`).
     * Plan: (1) from `hset` (the `FreshSequenceSetting`) get the product-independent ω-list
       `a` over `X` hosted in `U`; (2) build the witnessing chain `X = V_0 → V_1 → ⋯ → V_ω`
       inside `U` (a_i free over `V_i` from `X`, a_i ∈ `V_{i+1}`); (3) `d` is finite, so
       Proposition 6.13 at the limit of cofinality ω makes `tp(d/V_ω; U)` free from some `V_n`,
       hence `d` and `a_n` have product over `V_n`; (4) base change (6.12) with freeness of `a_n`
       over `V_n` from `X` gives the product of `a_n` and `d` over `X`, stated as
       `General.IsProductTied (singleOver ..) (asTuple sg hsg dU) (asTuple .. (Sum.elim ..))`.
     * What is not yet in the repo: the scheme-level witnessing chain for an ω-list *inside a
       given object `U`* (Theorem 7.13's chain clause is available for single-model schemes
       only, `infra_713s_*` is stated for tied lists, not for the `FreshSequenceSetting`), the
       identification of the stages `V_i` with objects whose geometric faces keep `a_i` in the
       complementary pieces, and the matching of the limit-of-cofinality-ω hypotheses of
       `infra_613s_local` with the chain.
  -/
  sorry

end
end AEC
