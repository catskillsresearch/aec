module

public import AEC.Section7.GeneralPackage

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: A tied-free lift of the whole type is determined by its finite projections (witnessed uniqueness at the receiving base).
- excerpt: aec.tex 3075 "Applying witnessed uniqueness at the receiving base proves the first assertion"
- note: piece of `infra_713s_lift`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- A tied-free lift of the whole type is determined by its finite projections (witnessed uniqueness at the receiving base). -/
theorem infra_713s_lift_det {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ],
        General.ProductIndependentTied L → #(Σ i, L.indexAt i) < μ →
        ∀ (B : W.Object μ hμ)
            (f : SystemArrow K S (W.asSystem _ X) (W.asSystem _ B))
            (hf : W.permitted (X := X) (Y := B) f)
            (q : TupleOver K S W hμ B) (eq : L.whole.idx ≃ q.idx),
          General.IsTiedFree f L.whole q eq → q.ν = μ →
          ∀ (q' : TupleOver K S W hμ B) (eq' : q.idx ≃ q'.idx),
            q'.ν = μ →
            (∀ (ι : Type u) [Finite ι] (ix : ι → q.idx), Function.Injective ix →
              SameGaloisType (q.reindex ix) (q'.reindex (fun s => eq' (ix s)))
                (Equiv.refl _) (Equiv.refl _)) →
            SameGaloisType q q' eq' (Equiv.refl _) := by
  sorry

end
end AEC
