module

public import AEC.Section11.Claim1111

/-!
- result: Claim 11.11 (Free lifts preserve freshness)
- source: AEC/Section11/text.md:188
- step: Let a realize the free lift in an extension Y of V.
- excerpt: Proof. Let a realize the free lift in an extension Y of V. If a is not fresh, finite character gives a finite tuple $ c ⊆ P (V_{s}) $ with a ∈ cl $ c ∪ D_{s} $ (Y).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_11_free_lift (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) :
    ∃ T, EligibleSubclass W.eligible T ∧ ∃ hT : Tail W.eligible T, FreeLiftFresh K S W Gd T hT := by
  /- Proof notes for a later attempt:
     * Re-assessed (Dec 11): a massive project. It needs the Claim 6.9 support-copy/majority
       argument for an arbitrary tied free lift in `G_L` with the diagram and freshness
       transport, then the rank contradiction. `infra_11_12_fb_product` and
       `infra_11_10_tb_build` face the same missing packaging of approximation sequences with
       pointed geometric comparisons; a reusable lemma 'approximation tuple with prescribed joint
       diagram with `c`, independent over `D_s(X)`' would serve all three.
     * The rank contradiction in the English proof only applies after producing,
       for every finite dependence witness `c`, an approximation tuple in `V`
       with the required joint diagram with `c`.
     * That tuple must be independent over `D_s(X)` and retain its free-lift
       marginal. The coordinatewise majority bounds need one common
       approximation index outside the finite union of exceptional sets.
     * The resulting diagram equality must be upgraded by `hpack` to a system
       isomorphism fixing `c`; only then can dependence be transported into
       `D_s(V)` and contradict the larger relative rank.
     * `Gd.fresh μ` only gives uniqueness after both tuples are already shown
       jointly fresh. It cannot provide the missing fresh comparison tuple or
       transfer the assumed dependence of `q` by itself.
     * `infra_11_11_fresh_pi` and `infra_11_11_product` consume
       `FreeLiftFresh`; they do not supply this first clause. The missing
       construction is the Claim 6.9 support-copy/majority argument for this
       arbitrary tied free lift, with its diagram and freshness transport made
       explicit.
     * The generalized 6.9/6.10 helpers provide approximation sequences and
       majority answers for a fixed tuple, but there is no packaged step that
       turns the coordinatewise answers with `c` into a pointed geometric
       comparison fixing `c` while preserving `JointlyFreshIndexed`.
  -/
  sorry

end
end AEC
