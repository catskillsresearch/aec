module

public import AEC.Section7.infra_72_tied_of_isolated_scheme

/-!
- result: Lemma 7.2 (second assertion, mixed-level form), arbitrary working scheme
- source: aec.tex 2823-2830
- step: "The second assertion also holds when A is at a smaller eligible level than B, provided
  (u, c) and the required uniform bounds are below the level of A."
- excerpt: "Suppose A ≤ B, q = tp(u, c/A) is isolated relative to u, and an actual coupling over B
  satisfies tp(u/B) = tp(u/A)_{B^fr}. Then tp(u, c/B) = q_{B^fr}."
- note: same-level any-scheme form is `infra_72_tied_of_isolated_scheme` (proved); single-model
  mixed form is `infra_72_tied_of_isolated_mixed` (proved). Needed by Lemma 8.2 (aec.tex 3329
  "Their joint types with the marks lift freely by the mixed-level form of Lemma 7.2").
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Lemma 7.2(2), mixed-level form, any working scheme** (aec.tex 2830). Same shape as
`infra_72_tied_of_isolated_scheme` with `ν ≤ μ` in place of `ν = μ`; both levels sufficiently
closed, the tuple below the smaller level ("provided (u, c) and the required uniform bounds are
below the level of A"). -/
theorem infra_72s_tied_of_isolated_mixed {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalUnbounded K]
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ _hT : EligibleSubclass R T,
      ∀ {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
        (A : W.Object ν hν) (B : W.Object μ hμ)
        (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
        (hf : W.permitted (X := A) (Y := B) f)
        (q : TupleOver K S W hν A) (qB : TupleOver K S W hμ B)
        (eB : q.idx ≃ qB.idx) {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx),
        ν ≤ μ → ν ∈ T → μ ∈ T →
        #q.idx < ν → q.ν = ν → qB.ν = μ →
        IsRelativelyIsolated q e →
        SameGaloisType q (qB.restrict f hf) eB (Equiv.refl qB.idx) →
        AEC.General.IsTiedFreeMixed f (q.marginal e)
          (qB.marginal (eB.symm.trans e)) (Equiv.refl uIdx) →
        AEC.General.IsTiedFreeMixed f q qB eB := by
  sorry

end
end AEC
