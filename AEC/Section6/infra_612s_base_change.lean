module

public import AEC.Section6.ProductTiedScheme

/-!
- result: Proposition 6.12 (products of bounded types), arbitrary working scheme
- step: base change `(p ⊗ q)^B = p_B ⊗ q^B`, across eligible levels
- excerpt: aec.tex 2733 "Furthermore (p ⊗ q)^B = p_B ⊗ q^B. These assertions hold across eligible levels when all originating arities and uniform testing costs are bounded at the smallest level."
- note: any-scheme port of the single-model `infra_612_tied_base_change_copies` (`AEC/Section6/ProductTied.lean`, clause of `proposition_6_12`); arities `< μ` (bounded at the smallest level, 2733), as in `general_theorem_6_10_scheme`. Piece of `general_proposition_6_12_scheme`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Proposition 6.12 (any scheme): base change `(p ⊗ q)^B = p_B ⊗ q^B`, across eligible levels.** -/
theorem infra_612s_base_change {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (A : W.Object μ hμ)
        (p q : TupleOver K S W hμ A), p.ν = μ → q.ν = μ → #p.idx < μ → #q.idx < μ →
        (∀ μ', μ' ∈ T → ∀ (hμ' : μ' ∈ W.eligible), μ ≤ μ' →
          ∀ (B : W.Object μ' hμ')
            (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ' B))
            (_hf : W.permitted (X := A) (Y := B) f)
            (joint : TupleOver K S W hμ A) (e : p.idx ⊕ q.idx ≃ joint.idx)
            (pB qB jB jB' : TupleOver K S W hμ' B)
            (eP : p.idx ≃ pB.idx) (eQ : q.idx ≃ qB.idx) (eJ : joint.idx ≃ jB.idx)
            (e' : pB.idx ⊕ qB.idx ≃ jB'.idx),
            General.IsProductTied p q joint e →
            General.IsTiedFreeMixed f p pB eP → General.IsTiedFreeMixed f q qB eQ →
            General.IsTiedFreeMixed f joint jB eJ →
            General.IsProductTied pB qB jB' e' →
            joint.ν = μ → pB.ν = μ' → qB.ν = μ' →
            ∀ (jC jC' : TupleOver K S W hμ' B)
              (rC : jC.idx ≃ jB.idx) (rC' : jC'.idx ≃ jB'.idx),
            SameGaloisType jB jC (Equiv.refl jB.idx) rC →
            SameGaloisType jB' jC' (Equiv.refl jB'.idx) rC' → jC.ν = μ' → jC'.ν = μ' →
            SameGaloisType jC jC' ((rC.trans eJ.symm).trans e.symm)
              ((rC'.trans e'.symm).trans (Equiv.sumCongr eP.symm eQ.symm))) := by
  sorry

end
end AEC
