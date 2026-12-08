module

public import AEC.Section10.infra_10_2_chain
public import AEC.Section10.infra_10_2_free_ext

/-!
- result: Proposition 10.2 (A minimal type)
- source: aec.tex:4002
- step: At a successor step, split every current p_η over a model extending A_i.
- excerpt: At a successor step, split every current $ p_{η}$ over a model extending $ A_{i}.$ There are at most \(λ_{0}\) such models. Successive amalgamation over $ A_{i},$ followed by unions, puts all of them into one next base $ A_{i+1}$ of size \(λ_{0}.\) Freely extend each of the two split types to that base. Their restrictions to the splitting model are different, so they remain different, and Lemma 10.1 keeps them nonalgebraic.
- note: since λ₀ has countable cofinality the tree is taken of height ω with λ₀-fold branching
  (λ₀^ℵ₀ > λ₀ branches, the same count as 2^ϵ > λ₀): each node is split λ₀ times along one
  continuous chain of length λ₀ (`infra_10_2_chain`), every successor stage splitting the current
  spine of one node over a model extending the current base (no type is minimal), the other spines
  freely extended (`infra_10_2_free_ext`); the λ₀ split-off types of a node are pairwise different,
  being different from the spine at their first splitting stage.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Successor level of the splitting tree: over one strong λ₀-extension of the base, every node
gets λ₀ pairwise different nonalgebraic extensions, each witnessed from the node. -/
theorem infra_10_2_level (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {lam0 : Cardinal.{u}} (hL : LamClosedLevel K lam0)
    (hno : ∀ (A' : Model K.τ) (p' : LamType K lam0 A'), K.Mem A' → Model.card A' = lam0 →
      ¬ p'.Minimal)
    {A : Model K.τ} (hA : K.Mem A) (hAc : Model.card A = lam0) {Λ : Type u} [Nonempty Λ]
    (hΛ : #Λ ≤ lam0) (p : Λ → LamType K lam0 A) :
    ∃ (B : Model K.τ) (e : Language.Embedding K.τ A.carrier B.carrier)
      (q : Λ → TCar lam0 → LamType K lam0 B),
      K.Mem B ∧ K.Strong e ∧ Model.card B = lam0 ∧ (∀ η t, LamType.WExt e (p η) (q η t)) ∧
      ∀ η t t', t ≠ t' → ¬ (q η t).Same (q η t') := by
  sorry

end
end AEC
