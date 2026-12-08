module

public import AEC.Section10.MinimalTypeDefs

/-!
- result: Proposition 10.2 (A minimal type)
- source: aec.tex:4004
- step: At a limit take the unions of the common bases and, separately on each branch, of its coherent witness models.
- excerpt: Along each branch retain a witness model and the same distinguished realization. ... At a limit take the unions of the common bases and, separately on each branch, of its coherent witness models. The realization is outside every base stage, so it is outside the union base. All these unions have size \(λ_{0}\) because the construction has length at most \(λ_{0}.\)
- note: the limit of a countable chain of bases, and for every coherent sequence of witnessed types
  along it, the union of the witness models with the image of the realization.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The union of a countable chain of λ₀-models, and the union type of every branch of witnessed
extensions along it. -/
theorem infra_10_2_union (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {lam0 : Cardinal.{u}} (hL : LamClosedLevel K lam0) (A : ℕ → Model K.τ)
    (hA : ∀ n, K.Mem (A n)) (hAc : ∀ n, Model.card (A n) = lam0)
    (e : ∀ n, Language.Embedding K.τ (A n).carrier (A (n + 1)).carrier) (he : ∀ n, K.Strong (e n)) :
    ∃ (Aw : Model K.τ) (a : ∀ n, Language.Embedding K.τ (A n).carrier Aw.carrier),
      K.Mem Aw ∧ Model.card Aw = lam0 ∧ (∀ n, K.Strong (a n)) ∧ (∀ n x, a (n + 1) (e n x) = a n x) ∧
      ∀ (r : ∀ n, LamType K lam0 (A n)), (∀ n, LamType.WExt (e n) (r n) (r (n + 1))) →
        ∃ rw : LamType K lam0 Aw, ∀ n, LamType.WExt (a n) (r n) rw := by
  sorry

end
end AEC
