module

public import AEC.Section7.GeneralPackage

/-!
- result: Proposition 7.5 (3), arbitrary working scheme
- step: testing theorem for tied freeness: agreement with the tied free lifts on bounded tests gives tied freeness
- excerpt: aec.tex 2904 "The testing theorem identifies tp(x/Y) with the free lift of tp(x/X)."
- note: piece of `general_proposition_7_5_scheme_product_free`; general form of `infra_75_tiedFree_of_tests` (Theorem 6.6 testing, aec.tex 2643, and the existence of the tied free lift, Theorem 6.10, aec.tex 2710). Interpretation, not a repair.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Testing theorem for tied freeness (any scheme).** At the levels of an eligible subclass,
for each bounded arity `σ < μ` there is a bounded test size `τ0 < μ`: a tuple `q` over `B` that
answers every bounded test of size `≤ τ0` as every tied free lift of `q ↾ A` does is tied free
from `A`. -/
theorem infra_75s_pf_tests {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (σ : Cardinal.{u}), σ < μ → ∃ τ0, τ0 < μ ∧
      ∀ {A B : W.Object μ hμ} (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
        (hf : W.permitted (X := A) (Y := B) f) (q : TupleOver K S W hμ B),
        q.ν = μ → #q.idx ≤ σ →
        (∀ (qB : TupleOver K S W hμ B) (eB : (q.restrict f hf).idx ≃ qB.idx), qB.ν = μ →
          General.IsTiedFreeMixed f (q.restrict f hf) qB eB →
          ∀ {β : Type u} (Z : β → Occurrence K S (W.asSystem hμ B)), #β ≤ τ0 →
            W.DiagramEq (X := qB.host) (Y := q.host)
              (General.infra_612_anchored eB qB.incl qB.val Z)
              (General.infra_612_anchored (Equiv.refl q.idx) q.incl q.val Z)) →
        General.IsTiedFreeMixed f (q.restrict f hf) q (Equiv.refl _) := by
  sorry

end
end AEC
