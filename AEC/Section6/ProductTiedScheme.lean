module

public import AEC.Section7.GeneralVocabulary

/-!
# Proposition 6.12, arbitrary working scheme: vocabulary

`General.IsFiniteProductTiedLevel`: finite tied products with every partial product at the level of `A`
(the body of the single-model `IsFiniteProductTiedLevel`, `AEC/Section6/ProductTied.lean`, with
`P.scheme ↦ W`). Reading (interpretation, as in the single-model port): the partial products of a finite
product are types over `A`, i.e. actual `μ`-types (aec.tex 2664, Cor 6.7: "Types of tuples of length less
than ν over A obtained in a larger object are actual ν-types").
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

namespace General

/-- Finite tied products with every partial product at the level of `A`. -/
def IsFiniteProductTiedLevel {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ} :
    (n : ℕ) → (b : Fin n → TupleOver K S W hμ A) →
    (joint : TupleOver K S W hμ A) →
    ((Σ i, (b i).idx) ≃ joint.idx) → Prop
  | 0, _, joint, _ => IsEmpty joint.idx
  | n + 1, b, joint, E =>
      ∃ (left : TupleOver K S W hμ A)
        (El : (Σ i : Fin n, (b i.castSucc).idx) ≃ left.idx),
        left.ν = μ ∧
        IsFiniteProductTiedLevel n (fun i => b i.castSucc) left El ∧
        ∃ e : left.idx ⊕ (b (Fin.last n)).idx ≃ joint.idx,
          IsProductTied left (b (Fin.last n)) joint e ∧
          (∀ (i : Fin n) (k : (b i.castSucc).idx), E ⟨i.castSucc, k⟩ = e (Sum.inl (El ⟨i, k⟩))) ∧
          (∀ k : (b (Fin.last n)).idx, E ⟨Fin.last n, k⟩ = e (Sum.inr k))

theorem IsFiniteProductTiedLevel.toPlain {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ} :
    ∀ (n : ℕ) (b : Fin n → TupleOver K S W hμ A)
      (joint : TupleOver K S W hμ A) (E : (Σ i, (b i).idx) ≃ joint.idx),
      IsFiniteProductTiedLevel n b joint E → IsFiniteProductTied n b joint E
  | 0, _, _, _, h => h
  | n + 1, b, joint, E, h => by
    obtain ⟨left, El, -, hL, e, hP, h1, h2⟩ := h
    exact ⟨left, El, IsFiniteProductTiedLevel.toPlain n _ left El hL, e, hP, h1, h2⟩

end General

end
end AEC
