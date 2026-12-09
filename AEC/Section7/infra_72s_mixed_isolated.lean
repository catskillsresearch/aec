module

public import AEC.Section7.infra_72s_tied_of_isolated_mixed

/-!
- result: Lemma 7.2 (second assertion, "Moreover" clause, mixed-level form), arbitrary working
  scheme
- source: aec.tex 2823-2830
- step: "Moreover this type is isolated relative to u, using the same isolating fragment as q.
  The second assertion also holds when A is at a smaller eligible level than B, provided (u, c)
  and the required uniform bounds are below the level of A."
- note: single-model form is the second conjunct of `infra_72_mixed_level` (proved,
  AEC/Section7/Lemma72Mixed.lean); the first conjunct's any-scheme form is
  `infra_72s_tied_of_isolated_mixed` (proved). Hypotheses are exactly those of
  `infra_72s_tied_of_isolated_mixed`, with the isolating fragment `Z` named. Needed by Lemma 8.2
  (aec.tex 3329 "Those lists compute the transported types").
- plan (port of `infra_72_mixed_level`, steps (a)-(e)): a competitor `q''` over `B` with the
  mark marginal and the diagram over `f Z` is read over `A` (marginal over `A` from the tied
  marginal; diagram over `Z` from `hExt`), realized at level `ν`, identified with `q` by the
  isolation of `q`; then `q''` is also the tied free lift (`infra_72s_tied_of_isolated_mixed`)
  and Theorem 6.10 uniqueness (`infra_610s_unique`) identifies `q''` with `qB`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_72s_mixed_isolated {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalUnbounded K]
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ _hT : EligibleSubclass R T,
      ∀ {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
        (A : W.Object ν hν) (B : W.Object μ hμ)
        (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
        (hf : W.permitted (X := A) (Y := B) f)
        (q : TupleOver K S W hν A) (qB : TupleOver K S W hμ B)
        (eB : q.idx ≃ qB.idx) {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx)
        {wι : Type u} (Z : wι → Occurrence K S (W.asSystem hν A)),
        ν ≤ μ → ν ∈ T → μ ∈ T →
        #q.idx < ν → q.ν = ν → qB.ν = μ →
        IsIsolatingFragment q e Z →
        SameGaloisType q (qB.restrict f hf) eB (Equiv.refl qB.idx) →
        AEC.General.IsTiedFreeMixed f (q.marginal e)
          (qB.marginal (eB.symm.trans e)) (Equiv.refl uIdx) →
        IsIsolatingFragment qB (eB.symm.trans e) (General.pushParams f Z) := by
  sorry

end
end AEC
