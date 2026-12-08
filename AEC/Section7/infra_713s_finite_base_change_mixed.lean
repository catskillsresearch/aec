module

public import AEC.Section7.infra_713s_finite_base_change

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: base change of level finite products across levels: tied free lifts from level `ν` to a larger level `μ` of the factors and of a level finite product form a level finite product over the receiving base
- excerpt: aec.tex 2733 "(p ⊗ q)^B = p_B ⊗ q^B"; aec.tex 3075 "Applying witnessed uniqueness at the receiving base proves the first assertion, including its mixed-level interpretation."
- proof: the binary case is `infra_612s_base_change` (Proposition 6.12, already stated across levels `ν ≤ μ`) as in `infra_713s_product_base_change`; the finite case by induction on the number of factors, the partial product lifted by Theorem 6.10 (`infra_610s_exist`, across levels).
- note: interpretation (not a repair): the mixed-level form of `infra_713s_finite_base_change`, piece of `infra_713s_lift_proj_mixed`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Base change of level finite products across levels `ν ≤ μ` (any scheme).** -/
theorem infra_713s_finite_base_change_mixed {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν μ, ν ∈ T → μ ∈ T → ∀ (hν : ν ∈ W.eligible) (hμ : μ ∈ W.eligible), ν ≤ μ →
      ∀ {X : W.Object ν hν} {B : W.Object μ hμ}
        (f : SystemArrow K S (W.asSystem hν X) (W.asSystem hμ B))
        (hf : W.permitted (X := X) (Y := B) f)
        (n : ℕ) (b : Fin n → TupleOver K S W hν X), (∀ i, (b i).ν = ν ∧ Finite (b i).idx) →
        ∀ (j : TupleOver K S W hν X) (E : (Σ i, (b i).idx) ≃ j.idx),
        j.ν = ν → General.IsFiniteProductTiedLevel n b j E →
        ∀ (bB : Fin n → TupleOver K S W hμ B) (eB : ∀ i, (b i).idx ≃ (bB i).idx),
          (∀ i, (bB i).ν = μ) → (∀ i, General.IsTiedFreeMixed f (b i) (bB i) (eB i)) →
          ∀ (jB : TupleOver K S W hμ B) (eJ : j.idx ≃ jB.idx),
          jB.ν = μ → General.IsTiedFreeMixed f j jB eJ →
          General.IsFiniteProductTiedLevel n bB jB
            ((Equiv.sigmaCongrRight eB).symm.trans (E.trans eJ)) := by
  sorry

end
end AEC
