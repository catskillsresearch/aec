module

public import AEC.Section7.GeneralPackage

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: Lemma 7.12, existence of witnessing chains
- excerpt: aec.tex 3075 "Lemma 7.12 supplies witnesses for any actual list with the specified finite products and identifies their whole types."
- note: piece of `infra_713s_unique`; general-scheme form of `general_lemma_7_12` (one-vertex).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Lemma 7.12 (existence, arbitrary scheme): a bounded product-independent list has a
witnessing chain. -/
theorem infra_713s_witness {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ],
        General.ProductIndependentTied L → #(Σ i, L.indexAt i) < μ →
        Nonempty (General.TiedListWitnessingChain L) := by
  sorry

end
end AEC
