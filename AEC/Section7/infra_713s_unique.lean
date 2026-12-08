module

public import AEC.Section7.infra_713s_witness
public import AEC.Section7.infra_713s_witness_unique

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- source: aec.tex:3075 ("Lemma 7.12 supplies witnesses for any actual list with the specified finite products and identifies their whole types.")
- step: Lemma 7.12 supplies witnesses for any actual list with the specified finite products and identifies their whole types.
- note: general-scheme version of `infra_713_unique` (single-model, used by `general_theorem_7_13`).
  "Sufficiently closed" is read as an eligible subclass of the Convention 5.3 class `T5`
  (aec.tex 2132).
- excerpt: Lemma 7.12 supplies witnesses for any actual list with the specified finite products and identifies their whole types.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Theorem 7.13 (1), uniqueness (arbitrary scheme).** The whole type of a bounded
product-independent list of finite tuples is determined by the product data on finite sublists. -/
theorem infra_713s_unique {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ],
        General.ProductIndependentTied L → #(Σ i, L.indexAt i) < μ →
        ∀ (L' : TupleList W hμ X) [L'.FiniteEach] (e : L.δ ≃ L'.δ)
            (ei : ∀ i, L.indexAt i ≃ L'.indexAt (e i)),
          General.ProductIndependentTied L' →
          (∀ i, SameGaloisType (L.one i) (L'.one (e i)) (ei i) (Equiv.refl _)) →
          SameGaloisType L.whole L'.whole (Equiv.sigmaCongr e ei) (Equiv.refl _) := by
  sorry

end
end AEC
