module

public import AEC.Section9.ResultsSupport

/-!
- result: Proposition 9.1 (Type correspondence under projection)
- source: AEC/Section9/text.md:14-18
- step: At sufficiently closed levels, restriction induces a bijection on types of bounded tuples in any fixed list of retained sorts, given by
- excerpt: At sufficiently closed levels, restriction induces a bijection on types of bounded tuples in any fixed list of retained sorts, given by $ tp_{C} $ (v/X) $\mapsto$$ tp_{D} $ (v/P X). The parameters on the left are all of X, including its forgotten components. The bijection commutes with restriction and isomorphisms, and with free lifting along arrows, including mixed arrows when the tuple arities and the required testing bounds lie below the smaller level. It also takes witnessed free products to their projected witnessed free products.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_9_1_above {K : AbstractElementaryClass.{u}} {S S' : SystemShape.{u}}
    (C : WorkingScheme K S) (D : WorkingScheme K S')
    (hC : IsWorkingPackage C) (hD : IsWorkingPackage D)
    (P : SchemeProjection C D) (hP : P.Comparison) :
    ∃ θ : Cardinal.{u},
      (∀ μ (hμ : μ ∈ C.eligible), θ ≤ μ →
        ∀ (X : C.Object μ hμ)
          (p q : P.RetainedOver hμ X) (e : p.idx ≃ q.idx), #q.idx < μ →
          (SameGaloisType p.toFull q.toFull e (Equiv.refl _) ↔
            SameGaloisType p.toProj q.toProj e (Equiv.refl _))) ∧
      (∀ μ (hμ : μ ∈ C.eligible), θ ≤ μ →
        ∀ (X : C.Object μ hμ)
          (q : TupleOver K S' D (P.levels hμ) (P.obj X)), #q.idx < μ →
          ∃ (p : P.RetainedOver hμ X) (e : p.idx ≃ q.idx),
            SameGaloisType p.toProj q e (Equiv.refl _)) ∧
      (∀ μ (hμ : μ ∈ C.eligible), θ ≤ μ →
        ∀ ν (hν : ν ∈ C.eligible), θ ≤ ν →
          ∀ (X : C.Object μ hμ) (Y : C.Object ν hν)
            (f : SystemArrow K S (C.asSystem _ X) (C.asSystem _ Y))
            (hf : C.permitted (X := X) (Y := Y) f)
            (p : P.RetainedOver hμ X) (q : P.RetainedOver hν Y)
            (e : p.idx ≃ q.idx), #q.idx < min μ ν →
            (IsFreeLift p.toFull q.toFull f hf e ↔
              IsFreeLift p.toProj q.toProj (P.arr X Y f hf) (P.arr_permitted X Y f hf) e)) ∧
      ∀ μ (hμ : μ ∈ C.eligible), θ ≤ μ →
        ∀ (X : C.Object μ hμ)
          (p q joint : P.RetainedOver hμ X)
          (e : p.idx ⊕ q.idx ≃ joint.idx), #p.idx < μ → #q.idx < μ →
          (IsProduct p.toFull q.toFull joint.toFull e ↔
            IsProduct p.toProj q.toProj joint.toProj e) := by
  /- Proof notes for a later attempt:
     * Re-assessed (Dec 11): the statement may be false or under-hypothesized for an arbitrary
       `SchemeProjection` (the reverse implication of the first clause cannot be derived from
       `P.Comparison` alone because forgotten vertices of the base are uncontrolled). Check
       against the paper (Proposition 9.1 is for the specific projection of the cube schemes,
       Theorem 9.3) before attempting; a faithful restatement over `CubeScheme.IteratedIncrement`
       is probably needed, which ties it to the open Theorem 9.3 chain (`infra_9_3_succ`).
     * `P.Comparison` compares diagrams only for tuples in the retained
       vertices (`SchemeProjection.Retained`). The first goal compares types
       over the entire `C`-base, including its forgotten vertices.
     * A common amalgam witnessing equality after projection need not visibly
       lift to a common `C`-amalgam fixing those forgotten base components.
       `SchemeProjection` currently has no lift/fullness or generation field
       that supplies such an extension.
     * Concretely, `RetainedOver.toFull` uses the full `C`-base `X`, but
       `SchemeProjection.Comparison` only compares `P.full` tuples whose
       entries already lie in vertices in the image of `vmap`. It gives no
       control over how a retained tuple interacts with forgotten vertices of
       `X`; the reverse implication cannot be obtained by applying comparison
       to an amalgam in `D`.
     * Before proving the equivalence, either derive this lifting property
       from the two working packages, or identify the needed extra hypothesis
       (for example, that the forgotten base data are determined by the
       retained part). The free-lift and product clauses depend on this type
       correspondence and do not bypass it.
  -/
  sorry

end
end AEC
