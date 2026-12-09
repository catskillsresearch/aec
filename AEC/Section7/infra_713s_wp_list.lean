module

public import AEC.Section7.infra_713s_wf_defs

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: products in the list: each entry has the tied product with every finite selection of earlier entries
- excerpt: aec.tex 3053 "A list (b_i)_{i < δ} of finite tuples is product-independent over A if each finite sublist has the product of its marginal types over A." ; 3062 "its products with finite selections of previous marks are still the original ones"
- note: piece of `infra_713s_wf_products`; general-scheme counterpart of `infra_712_products_L` (Definition 7.10 regrouped as `bᵢ ⊗ (selection)`: level copies `infra_712_finiteProduct_toLevel`, Proposition 6.12 associativity/permutation). Stub (Dec 8).
-/

@[expose] public section

namespace AEC
noncomputable section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- The joint `bᵢ ⌢ (b_{ix 0}, …)` of a list entry and a selection, in the list's ambient (any
scheme; the single-model `TupleList.consJoint` is its `oneVertexShape` instance). -/
def General.consJoint {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {A : W.Object μ hμ} (L : TupleList W hμ A) (i : L.δ) (n : ℕ) (ix : Fin n → L.δ) :
    TupleOver K S W hμ A where
  ν := μ
  hν := hμ
  host := L.host
  incl := L.incl
  incl_arrow := L.incl_arrow
  idx := L.indexAt i ⊕ Σ s : Fin n, L.indexAt (ix s)
  val := fun
    | Sum.inl k => L.val i k
    | Sum.inr p => L.val (ix p.1) p.2

/-- **7.12(1) products in the list (scheme).** -/
theorem infra_713s_wp_list (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ],
        General.ProductIndependentTied L →
        ∀ (i : L.δ) (n : ℕ) (ix : Fin n → L.δ), Function.Injective ix → (∀ s, ix s < i) →
          General.IsProductTied (L.one i) (L.subConcat n ix) (General.consJoint L i n ix)
            (Equiv.refl _) := by
  sorry

end
end AEC
