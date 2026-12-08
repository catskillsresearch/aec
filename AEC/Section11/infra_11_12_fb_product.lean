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
  sorry

end
end AEC
