module

public import AEC.Section7.infra_72s_tied_of_isolated_mixed

/-!
- result: Lemma 7.2 (second assertion, "Moreover" clause, mixed-level form), arbitrary working
  scheme: the competitor read over `A`
- source: aec.tex 2812, 2827-2830
- step: a competitor `q''` over `B` with the prescribed marginal on `u` (`tp(u/B)`) and the same
  diagram over the pushed fragment `f Z` is, read over `A`, the type `q` (2812 "tp(u'/A) = p and
  D(u', c', Z) = D(u, c, Z) ⇒ q' = q", applied over `A`).
- plan (steps (a)-(c) of the single-model `infra_72_mixed_level`): (a) the marginal over `A`:
  restrict the marginal identity over `B` along `f` and chain with `hExt` (cross-level
  transitivity `infra_79s_galois_trans`); (b) the diagram over `Z`: `hExt` and the hypothesis on
  `f Z`; (c) a level-`ν` copy of the read competitor (`infra_713s_level_copy`) is identified with
  `q` by the isolation of `q`, and the identification is carried to the read competitor by the
  testing theorem across levels (`infra_79s_id_testing`).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_72s_mi_over_A {K : AbstractElementaryClass.{u}}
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
        ∀ (q'' : TupleOver K S W hμ B) (e'' : q''.idx ≃ uIdx ⊕ cIdx), q''.ν = μ →
          SameGaloisType (qB.marginal (eB.symm.trans e)) (q''.marginal e'')
            (Equiv.refl uIdx) (Equiv.refl uIdx) →
          W.DiagramEq (X := qB.host) (Y := q''.host)
            (alignJoint (eB.symm.trans e) (typeJoint (p := qB) (General.pushParams f Z)))
            (alignJoint e'' (typeJoint (p := q'') (General.pushParams f Z))) →
          SameGaloisType q (q''.restrict f hf) (e.trans e''.symm) (Equiv.refl _) := by
  sorry

end
end AEC
