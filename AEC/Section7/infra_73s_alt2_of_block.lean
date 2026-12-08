module

public import AEC.Section7.infra_73s_restrict_fixed
public import AEC.Section7.infra_73s_tied_of_fixed

/-!
- result: Proposition 7.3 (isolation dichotomy), arbitrary working scheme
- step: the second alternative from the block restriction
- excerpt: aec.tex 2878 "Transport the inclusion A_* ≤ A along f, viewing its larger object as an
  extension B of the original base A. Transport q^1 as well. Its restriction is q because the two
  restrictions to A_* agree. Its marginal is the free lift of p. Its joint type is not free, since the
  unique free lift before transport was q^0, distinct from q^1. This is the second alternative."
- note: piece of `infra_73s_alt2_exists`; port of `infra_73_alt2_tied` (AltTwoTied.lean). The block
  restriction is the arrow g: A → A (A_* ≤ A composed with f: A_* ≃ A); B := A, f := g, q_B := q^1.
  Uses `infra_73s_restrict_fixed`, `infra_73s_tied_of_fixed` (for q and for its marginal p), Galois
  transitivity (`infra_79s_galois_trans`), the congruence `infra_79s_tiedFreeMixed_right_congr` and the
  uniqueness half of Theorem 6.10 (`infra_610s_unique`). Not a repair.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Prop 7.3, the second alternative from a block arrow (any scheme).** -/
theorem infra_73s_alt2_of_block {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ c : Cardinal.{u} → Cardinal.{u}, ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) {A : W.Object μ hμ} (q : TupleOver K S W hμ A)
        {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx),
        q.ν = μ → #q.idx < μ →
        ∀ (seq : ApproximationSequence q), c (#q.idx + ℵ₀) ≤ seq.τ → seq.τ < μ →
          seq.τ + ℵ₀ < #(seq.κIndex) →
        ∀ (q' : TupleOver K S W hμ A) (e' : q'.idx ≃ uIdx ⊕ cIdx), q'.ν = μ →
          SameGaloisType (q.marginal e) (q'.marginal e') (Equiv.refl uIdx) (Equiv.refl uIdx) →
          ¬ SameGaloisType q q' e e' →
        ∀ (g : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ A))
          (hg : W.permitted (X := A) (Y := A) g),
          (∀ i j, (⟨(seq.family i j).1, g.onVertex _ (seq.family i j).2⟩ :
              Occurrence K S (W.asSystem hμ A)) = seq.family i j) →
          SameGaloisType (q.restrict g hg) (q'.restrict g hg) e e' →
        (∃ (B : W.Object μ hμ) (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
          (hf : W.permitted (X := A) (Y := B) f) (qB : TupleOver K S W hμ B)
          (eB : q.idx ≃ qB.idx),
          qB.ν = μ ∧ SameGaloisType q (qB.restrict f hf) eB (Equiv.refl qB.idx) ∧
          General.IsTiedFreeMixed f (q.marginal e) (qB.marginal (eB.symm.trans e))
            (Equiv.refl uIdx) ∧
          ¬ General.IsTiedFreeMixed f q qB eB) := by
  sorry

end
end AEC
