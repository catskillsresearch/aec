module

public import AEC.Section11.Claim1110Pos
public import AEC.Section11.Theorem119
public import AEC.Section11.GLComplementaryRank

/-!
- result: Claim 11.10 (Uniqueness of finite fresh types)
- source: aec.tex 4500
- step: the root isomorphism W_∅ ≃ U_∅ over X_∅ from the second assertion for zero axes.
- excerpt: aec.tex 4500 "For a leaf W, its root marked coordinates and those in U are independent over P(X_∅). Both full root complements have size µ, and the prescribed match uses fewer than µ coordinates. Extend that match to a bijection of root complements. The already proved second assertion for zero axes gives an isomorphism W_∅ ≃ U_∅ over X_∅ carrying all root marked coordinates correctly."
- note: pre-decomposition of `infra_11_10_tb_leaf_iso` (Dec 8). The zero-axis systems are the restrictions of X, W, U to the empty set of axes (Lemma 11.5, 4364 "Restriction to any subset of axes preserves systems and arrows"); `hamal0` is the second assertion for zero axes (4549-4557). Interpretation, not a repair: the restriction is pointed under the standing Section 11 threshold `ls K ≤ λ₀` (4316 "All model sizes exceed the threshold of Corollary 10.10"; the hypothesis of Lemmas 11.4 and 11.5 and of `claim_11_10`), threaded through `infra_11_10_tb_leaf_iso`, `infra_11_10_tree_leaves`, `infra_11_10_tree` from `infra_11_10_remaining`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Root isomorphism of two root-rich leaves over `X_∅`, carrying the root marked coordinates
(aec.tex 4500). -/
theorem infra_11_10_li_root (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {S : SystemShape.{u}} (W : WorkingScheme K S) (hpack : IsWorkingPackage W)
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))}
    (hL : Admissible n L) (Gb : GLSchemeBase W D n L) {μ : Cardinal.{u}}
    (hμ : μ ∈ W.eligible) (hamal0 : ClassifyAmalgam D 0 ({∅} : Set (Finset (Fin 0))) μ)
    (X V U : W.Object μ hμ) (gV : GeometricArrow K (Gb.G X) (Gb.G V))
    (gU : GeometricArrow K (Gb.G X) (Gb.G U))
    (hpV : gV.IsPointed (Gb.P X) (Gb.P V)) (hpU : gU.IsPointed (Gb.P X) (Gb.P U))
    (hrV : gV.RootRich μ) (hrU : gU.RootRich μ)
    {ι : Type u} (hι : #ι < μ) (lab : ι → Finset (Fin n)) (hlab : ∀ i, lab i ∈ L)
    (mV : ∀ i, ((Gb.G V).vertex (lab i)).carrier) (mU : ∀ i, ((Gb.G U).vertex (lab i)).carrier)
    (hfV : JointlyFreshIndexed gV lab hlab mV) (hfU : JointlyFreshIndexed gU lab hlab mU) :
    ∃ e0 : ((Gb.G V).vertex ∅).carrier ≃[K.τ] ((Gb.G U).vertex ∅).carrier,
      (∀ a, e0 ((Gb.P V).copy ∅ a) = (Gb.P U).copy ∅ a) ∧
      (∀ x, e0 (gV.onVertex ∅ x) = gU.onVertex ∅ x) ∧
      ∀ i (h : lab i = ∅), e0 (castCarrier h (mV i)) = castCarrier h (mU i) := by
  sorry

end
end AEC
