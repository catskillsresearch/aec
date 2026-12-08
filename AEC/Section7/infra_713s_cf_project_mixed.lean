module

public import AEC.Section7.infra_713s_cf_project

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: the mixed-level reading of the finite projections: a selection of coordinates of a tied free lift from level `ν` to a larger level `μ` is the tied free lift of the selected coordinates
- excerpt: aec.tex 3075 "The finite projections of a free lift are the free lifts of the finite projections, by Proposition 6.12. They are therefore the required products of the lifted marginal types. Applying witnessed uniqueness at the receiving base proves the first assertion, including its mixed-level interpretation."
- proof: as `infra_713s_cf_project`, with the bounded test taken at the receiving level `μ` (`infra_72_differing_test`), its size below the base level `ν` (closure of `ν`), and the move of the test into the base taken across levels (`infra_610s_ta_move`, `ν ≤ μ`).
- note: interpretation (not a repair): the mixed-level form of `infra_713s_cf_project`, used by `infra_713s_cont_whole` (Definition 7.7 lifts a type at `μ` to a chain at a larger level `μ'`).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

set_option maxHeartbeats 1600000 in
/-- **Finite projections of tied free lifts (any scheme, mixed levels `ν ≤ μ`).** -/
theorem infra_713s_cf_project_mixed {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν μ, ν ∈ T → μ ∈ T → ∀ (hν : ν ∈ W.eligible) (hμ : μ ∈ W.eligible), ν ≤ μ →
      ∀ {A : W.Object ν hν} {B : W.Object μ hμ}
        (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
        (hf : W.permitted (X := A) (Y := B) f)
        (p : TupleOver K S W hν A) (qB : TupleOver K S W hμ B) (eB : p.idx ≃ qB.idx),
        p.ν = ν → #p.idx < ν → qB.ν = μ →
        General.IsTiedFreeMixed f p qB eB →
        ∀ {ι : Type u} (ρ : ι → p.idx), Function.Injective ρ →
          General.IsTiedFreeMixed f (p.reindex ρ) (qB.reindex (fun j => eB (ρ j)))
            (Equiv.refl ι) := by
  sorry

end
end AEC
