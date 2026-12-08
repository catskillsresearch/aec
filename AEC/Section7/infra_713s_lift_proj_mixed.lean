module

public import AEC.Section7.infra_713s_lift_proj
public import AEC.Section7.infra_713s_cf_project_mixed
public import AEC.Section7.infra_713s_finite_base_change_mixed

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: the mixed-level reading of the first assertion's products: the finite projections of a tied free lift from level `μ` to a larger level `μ'` are tied finite products of the projections of the factors
- excerpt: aec.tex 3075 "The finite projections of a free lift are the free lifts of the finite projections, by Proposition 6.12. They are therefore the required products of the lifted marginal types. Applying witnessed uniqueness at the receiving base proves the first assertion, including its mixed-level interpretation."
- proof: as `infra_713s_lift_proj`: the projections are tied free lifts (`infra_713s_cf_project_mixed`); the product of product independence, read on a level copy at `μ` (`infra_713s_finite_to_level`), base-changes to the receiving base at `μ'` (`infra_713s_finite_base_change_mixed`, aec.tex 2733 "(p ⊗ q)^B = p_B ⊗ q^B").
- note: interpretation (not a repair): the mixed-level form of `infra_713s_lift_proj`, piece of `infra_713s_cont_whole`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **The finite projections of a tied free lift across levels are tied finite products.** -/
theorem infra_713s_lift_proj_mixed {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ μ', μ ∈ T → μ' ∈ T → ∀ (hμ : μ ∈ W.eligible) (hμ' : μ' ∈ W.eligible), μ ≤ μ' →
      ∀ (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ],
        General.ProductIndependentTied L → #(Σ i, L.indexAt i) < μ →
        ∀ (B : W.Object μ' hμ')
            (f : SystemArrow K S (W.asSystem _ X) (W.asSystem _ B))
            (hf : W.permitted (X := X) (Y := B) f)
            (q : TupleOver K S W hμ' B) (eq : L.whole.idx ≃ q.idx),
          General.IsTiedFreeMixed f L.whole q eq → q.ν = μ' →
          (∀ (n : ℕ) (ix : Fin n → L.δ), Function.Injective ix →
            ∃ (joint : TupleOver K S W hμ' B)
              (E : (Σ s, ((q.reindex (fun a : L.indexAt (ix s) => eq ⟨ix s, a⟩))).idx) ≃
                joint.idx),
              General.IsFiniteProductTied n
                (fun s => q.reindex (fun a : L.indexAt (ix s) => eq ⟨ix s, a⟩)) joint E ∧
              SameGaloisType
                (q.reindex (fun p : Σ s : Fin n, L.indexAt (ix s) => eq ⟨ix p.1, p.2⟩)) joint E
                (Equiv.refl _)) := by
  sorry

end
end AEC
