module

public import AEC.Section7.GeneralPackage
public import AEC.Section7.general_lemma_7_2_mixed

/-!
- result: Lemma 7.2 (same-level and mixed), at every bound below the level
- source: aec.tex:3401
- step: One tail on which Lemma 7.2 applies for every infinite σ below the level.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Same-level Lemma 7.2 at one level `μ`, for tuples of size at most `σ`
(aec.tex 3103, the free-lift clause). The index split is `u ⊕ c`, the shape used for
`tp(b, u)`. -/
def Lemma72SameLevel {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (σ μ : Cardinal.{u}) : Prop :=
  ∀ (hμ : μ ∈ W.eligible) (A : W.Object μ hμ)
    (q : TupleOver K S W hμ A) {uIdx cIdx : Type u}
    (e : q.idx ≃ uIdx ⊕ cIdx),
    q.ν = μ → #q.idx ≤ σ → #q.idx < μ →
    IsRelativelyIsolated q e →
    ∀ (B : W.Object μ hμ)
      (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
      (hf : W.permitted (X := A) (Y := B) f)
      (qB : TupleOver K S W hμ B) (eB : q.idx ≃ qB.idx),
      qB.ν = μ →
      SameGaloisType q (qB.restrict f hf) eB (Equiv.refl qB.idx) →
      IsFreeLift (q.marginal e) (qB.marginal (eB.symm.trans e)) f hf (Equiv.refl uIdx) →
      IsFreeLift q qB f hf eB

/-- Mixed Lemma 7.2 for bases at `ν ≤ μ`, tuples of size at most `σ` below `ν`
(aec.tex 3119). -/
def Lemma72Mixed {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (σ ν μ : Cardinal.{u}) : Prop :=
  ∀ (hν : ν ∈ W.eligible) (hμ : μ ∈ W.eligible)
    (A : W.Object ν hν) (B : W.Object μ hμ)
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f)
    (q : TupleOver K S W hν A) (qB : TupleOver K S W hμ B)
    (eB : q.idx ≃ qB.idx) {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx)
    {wι : Type u} (Z : wι → Occurrence K S (W.asSystem hν A)),
    ν ≤ μ → #q.idx ≤ σ → #q.idx < ν → q.ν = ν → qB.ν = μ →
    IsIsolatingFragment q e Z →
    SameGaloisType q (qB.restrict f hf) eB (Equiv.refl qB.idx) →
    General.IsTiedFreeMixed f (q.marginal e) (qB.marginal (eB.symm.trans e))
      (Equiv.refl uIdx) →
    General.IsTiedFreeMixed f q qB eB

/-- interpretation (aec.tex 3401 "Let ν < µ be sufficiently closed levels where Lemma 8.3
holds"; aec.tex 3420 "Close ν under the testing and placement costs for this fixed layout";
aec.tex 3103 and 3119). `Lemma84Conclusion` chooses the tail before `σ`, and the Lemma 7.2
tuple `(b, u)` is bounded only by `#ι < ν`. `general_lemma_7_2` and `general_lemma_7_2_mixed`
each take one `σ` and return a tail. `infra_84_diagonal_tail` closes `recursionClosedLevels`
for a single model, and `general_tail_closed_under` closes one bound function. Neither puts a
level on the Lemma 7.2 tail at every `σ` below it. This is that diagonal. -/
theorem infra_72s_diagonal {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, ∃ _hE : EligibleSubclass W.eligible T, T ⊆ T5 ∧
      (∀ σ, ℵ₀ ≤ σ → ∀ μ, μ ∈ T → σ < μ → Lemma72SameLevel W σ μ) ∧
      (∀ σ, ℵ₀ ≤ σ → ∀ ν μ, ν ∈ T → μ ∈ T → σ < ν → ν ≤ μ →
        Lemma72Mixed W σ ν μ) := by
  sorry

end
end AEC
