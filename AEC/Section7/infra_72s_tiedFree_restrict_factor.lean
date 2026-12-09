module

public import AEC.Section7.GeneralVocabulary

/-!
- result: Lemma 7.2 (mixed-level form)
- source: aec.tex:3119
- step: A mixed tied-free extension restricts along an intermediate base.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- General port of `infra_72_tiedFree_restrict_factor`. If `f : A → B` factors as
`A → A' → B` with levels `ν ≤ ν' ≤ μ`, a mixed tied-free extension over `B` read back
over `A'` is a mixed tied-free extension along `A → A'`. Not a paper statement: the
single-model lemma is an internal step, with `ν' = ν`. -/
theorem infra_72s_tiedFree_restrict_factor {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} {W : WorkingScheme K S}
    {ν ν' μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hν' : ν' ∈ W.eligible}
    {hμ : μ ∈ W.eligible} (hνν' : ν ≤ ν') (hν'μ : ν' ≤ μ)
    {A : W.Object ν hν} {A' : W.Object ν' hν'} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (_hf : W.permitted (X := A) (Y := B) f)
    (f₀ : SystemArrow K S (W.asSystem hν A) (W.asSystem hν' A'))
    (_hf₀ : W.permitted (X := A) (Y := A') f₀)
    (j : SystemArrow K S (W.asSystem hν' A') (W.asSystem hμ B))
    (hj : W.permitted (X := A') (Y := B) j)
    (hcomp : SystemArrow.comp f₀ j = f)
    (q : TupleOver K S W hν A) (qB : TupleOver K S W hμ B)
    (eB : q.idx ≃ qB.idx) (hidx : #q.idx < ν)
    (hT : General.IsTiedFreeMixed f q qB eB) :
    General.IsTiedFreeMixed f₀ q (qB.restrict j hj) eB := by
  sorry

end
end AEC
