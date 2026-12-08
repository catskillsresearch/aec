module

public import AEC.Section6.ProductTiedScheme
public import AEC.Section6.infra_612s_base_change

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: base change of level finite products at one level: tied free lifts of the factors and of
  the joint form a level finite product over the receiving base
- excerpt: aec.tex 3075 "The finite projections of a free lift are the free lifts of the finite
  projections, by Proposition 6.12. They are therefore the required products of the lifted marginal
  types."; aec.tex 2733 "Furthermore (p ⊗ q)^B = p_B ⊗ q^B."
- note: piece of `infra_713s_lift_proj`; any-scheme port of `infra_713_finite_base_change` /
  `infra_713_productTied_base_change` (`AEC/Section7/Theorem713Products.lean`): induction on the
  number of factors, Theorem 6.10 (`infra_610s_exist`) for the lifts of the partial products and of
  the last factor over the lifted partial product, Proposition 6.12 base change
  (`infra_612s_base_change`) for the binary step. Label: interpretation (not a REPAIR OF ENGLISH PROOF, not a REPAIR OF STUB DECOMPOSITION).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Rewrite both identifications of a Galois equality. -/
theorem infra_713s_sg_congr {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    {t1 t2 : TupleOver K S W hμ A} {ι : Type u} {f f' : t1.idx ≃ ι} {g g' : t2.idx ≃ ι}
    (h : SameGaloisType t1 t2 f g) (hf : f = f') (hg : g = g') : SameGaloisType t1 t2 f' g' := by
  subst hf hg; exact h

/-- **Base change of level finite products at one level (any scheme).** -/
theorem infra_713s_finite_base_change {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) {X B : W.Object μ hμ}
        (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ B))
        (hf : W.permitted (X := X) (Y := B) f)
        (n : ℕ) (b : Fin n → TupleOver K S W hμ X), (∀ i, (b i).ν = μ ∧ Finite (b i).idx) →
        ∀ (j : TupleOver K S W hμ X) (E : (Σ i, (b i).idx) ≃ j.idx),
        j.ν = μ → General.IsFiniteProductTiedLevel n b j E →
        ∀ (bB : Fin n → TupleOver K S W hμ B) (eB : ∀ i, (b i).idx ≃ (bB i).idx),
          (∀ i, (bB i).ν = μ) → (∀ i, General.IsTiedFree f (b i) (bB i) (eB i)) →
          ∀ (jB : TupleOver K S W hμ B) (eJ : j.idx ≃ jB.idx),
          jB.ν = μ → General.IsTiedFree f j jB eJ →
          General.IsFiniteProductTiedLevel n bB jB
            ((Equiv.sigmaCongrRight eB).symm.trans (E.trans eJ)) := by
  sorry

end
end AEC
