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

theorem infra_9_1_above {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K] {S S' : SystemShape.{u}}
    (C : WorkingScheme K S) (D : WorkingScheme K S')
    (hC : IsWorkingPackage C) (hD : IsWorkingPackage D)
    (P : SchemeProjection C D) (hP : P.Comparison)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass C.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧ ∃ hT : Tail C.eligible T,
      (∀ μ (hμ : μ ∈ T) (X : C.Object μ (Tail.mem hT hμ))
        (p q : P.RetainedOver (Tail.mem hT hμ) X) (e : p.idx ≃ q.idx), #q.idx < μ →
        SameGaloisType p.toProj q.toProj e (Equiv.refl _) →
          SameGaloisType p.toFull q.toFull e (Equiv.refl _)) ∧
      (∀ μ (hμ : μ ∈ T) (X : C.Object μ (Tail.mem hT hμ))
        (q : TupleOver K S' D (P.levels (Tail.mem hT hμ)) (P.obj X)), #q.idx < μ →
        ∃ (p : P.RetainedOver (Tail.mem hT hμ) X) (e : p.idx ≃ q.idx),
          SameGaloisType p.toProj q e (Equiv.refl _)) ∧
      (∀ μ (hμ : μ ∈ T) ν (hν : ν ∈ T), μ ≤ ν →
        ∀ (X : C.Object μ (Tail.mem hT hμ)) (Y : C.Object ν (Tail.mem hT hν))
          (f : SystemArrow K S (C.asSystem _ X) (C.asSystem _ Y))
          (hf : C.permitted (X := X) (Y := Y) f)
          (p : P.RetainedOver (Tail.mem hT hμ) X) (q : P.RetainedOver (Tail.mem hT hν) Y)
          (e : p.idx ≃ q.idx), p.ν = μ → q.ν = ν → #p.idx < μ →
          (General.IsTiedFreeMixed f p.toFull q.toFull e ↔
            General.IsTiedFreeMixed (P.arr X Y f hf) p.toProj q.toProj e)) ∧
      (∀ μ (hμ : μ ∈ T) (X : C.Object μ (Tail.mem hT hμ))
        (p q joint : P.RetainedOver (Tail.mem hT hμ) X)
        (e : p.idx ⊕ q.idx ≃ joint.idx), p.ν = μ → q.ν = μ → joint.ν = μ →
        #p.idx < μ → #q.idx < μ →
        (General.IsProductTied p.toFull q.toFull joint.toFull e ↔
          General.IsProductTied p.toProj q.toProj joint.toProj e)) := by
  /- Proof notes for a later attempt:
     * Clause (1) forward (`tp_C ↦ tp_D` is well defined) is proved at every level and arity in
       `infra_9_1_forward` (`AEC/Section9/infra_9_1_forward.lean`): the `C`-amalgam is pushed
       through `P`; `vmap` is injective by `SchemeProjection.vmap_injective` (comparison of a
       one-element list plus `D.diagram_iso`). This hole keeps only the reverse implication.
     * Reverse of (1) (injectivity) has no lifting shortcut: `P.Comparison` controls only lists
       in retained vertices, while `toFull` types are over all of `X`, forgotten vertices
       included, and `SchemeProjection` has no fullness/generation field. The paper's route
       (text.md:32-46) is orbit counting: a witness `f` from `X` separating `q₀ ≠ q₁`, `χ` with
       `χ^(|f|+ℵ₀) = χ` and `2^χ < μ`, for each `η ∈ 2^χ` a witnessed free sequence with
       marginals `q_{η(i)}`, Lemma 7.12 to make all projected sequences one type, comparison to
       make their `C`-diagrams equal, homogeneity onto one object, then `2^χ` diagrams of `f`
       against the `χ` bound of Lemma 6.1 (`general_lemma_6_1_scheme`). Missing in Lean: a
       general-scheme Lemma 7.12 (`general_lemma_7_12` is only for one-vertex schemes with
       `W = Cl.P.scheme`) and a general-scheme witnessed free sequence construction.
     * (2) surjectivity (text.md:24-30) reruns Lemma 6.4 with *projected* requests: present
       `X = F(I)`, realize each bounded projected request in `P X` by `D`-saturation, compare
       continuations with no new event via `P.Comparison`. `general_lemma_6_4` places full
       `C`-diagram requests only; a projected-request variant is needed.
     * The restriction clause follows from (1): restrict the `RetainedOver` tuple along `f`,
       use `RetainedOver.toFull_restrict` / `toProj_restrict`, and apply the equivalence in (1).
     * The tied free-lift conjunct (Proposition 9.1 clause (3)) is not the degenerate untied
       `IsFreeLift`. Its forward direction is the new core: project C-approximation sequences to
       D. D-sequences need not lift to C. A C-sequence must first be made retained-valued (remove
       the countably many possible exceptions to its empty-query test); then `P.Comparison`
       transfers its tests and moves. Compare against D's 6.10 lift using a one-sequence form of
       `infra_610s_unique`, then use `infra_79s_tiedFreeMixed_right_congr`. The reverse direction
       uses the C lift from 6.10, a retained copy, clause (1), and D uniqueness.
     * The tied-product conjunct (Proposition 9.1 clause (4)) uses the canonical witness from
       `infra_612s_exist`, uniqueness/independence in C and D, the tied-lift result, clause (1),
       and `SchemeProjection.arr_comp`.
     * The Convention 5.3 input `T5` is required by the tied 6.10/6.12 schemes. Preserve the
       resulting `EligibleSubclass T5 T` alongside `Tail C.eligible T` so refinements can be
       intersected before forming the common tail.
     * Keep one common tail: `Tail` only asks for unboundedness, so intersections of tails need
       not be tails, and the clauses cannot be proved on separate tails and then combined.
  -/
  sorry

end
end AEC
