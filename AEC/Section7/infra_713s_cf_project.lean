module

public import AEC.Section7.GeneralPackage

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: the actual free evaluations of a finite sublist: a selection of coordinates of a tied free lift is the tied free lift of the selected coordinates
- excerpt: aec.tex 3075 "The finite projections of a free lift are the free lifts of the finite projections, by Proposition 6.12."; aec.tex 3077 "Each finite sublist of the fixed mark is a finite tuple. Its actual free evaluations at the proper stages persist at the union by local character and transitivity."
- note: any-scheme port of `infra_713_tiedFree_reindex` (single model, `AEC/Section7/TiedFreeProject.lean`), at one level. Piece of `infra_713s_cont_finite` (the stage hypotheses of Definition 7.7, read on a finite sublist).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Finite projections of tied free lifts (any scheme, one level).** -/
theorem infra_713s_cf_project {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) {A B : W.Object μ hμ}
        (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
        (hf : W.permitted (X := A) (Y := B) f)
        (p : TupleOver K S W hμ A) (qB : TupleOver K S W hμ B) (eB : p.idx ≃ qB.idx),
        p.ν = μ → #p.idx < μ → qB.ν = μ →
        General.IsTiedFree f p qB eB →
        ∀ {ι : Type u} (ρ : ι → p.idx), Function.Injective ρ →
          General.IsTiedFree f (p.reindex ρ) (qB.reindex (fun j => eB (ρ j)))
            (Equiv.refl ι) := by
  sorry

end
end AEC
