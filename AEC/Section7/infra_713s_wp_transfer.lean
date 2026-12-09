module

public import AEC.Section7.infra_713s_wf_defs

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: tied products are invariant under Galois-type changes of the factors and the joint at the level of A
- excerpt: aec.tex 3062 "its products with finite selections of previous marks are still the original ones, since arrows preserve types."
- note: piece of `infra_713s_wf_products`; general-scheme counterpart of `infra_712_productTied_transfer` (Galois transitivity through middles at the level, `infra_79s_tiedFreeMixed_left_congr`). Stub (Dec 8).
-/

@[expose] public section

namespace AEC
noncomputable section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **Transfer of tied products along Galois identifications (scheme).** -/
theorem infra_713s_wp_transfer (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    [CategoricalUnbounded K] (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) {A : W.Object μ hμ}
        {p q J p' q' J' : TupleOver K S W hμ A} {e : p.idx ⊕ q.idx ≃ J.idx}
        (e' : p'.idx ⊕ q'.idx ≃ J'.idx) (ep : p'.idx ≃ p.idx) (eq : q'.idx ≃ q.idx)
        (g : J'.idx ≃ J.idx),
        (∀ s, g (e' s) = e (Sum.map ep eq s)) →
        SameGaloisType p' p ep (Equiv.refl _) → SameGaloisType q' q eq (Equiv.refl _) →
        SameGaloisType J' J g (Equiv.refl _) →
        p.ν = μ → p'.ν = μ → q.ν = μ → q'.ν = μ → J.ν = μ → J'.ν = μ →
        Finite p'.idx → Finite q.idx → Finite J'.idx →
        General.IsProductTied p q J e → General.IsProductTied p' q' J' e' := by
  sorry

end
end AEC
