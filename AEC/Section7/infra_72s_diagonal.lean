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
(aec.tex 3103, the free-lift clause, and aec.tex 3119, the same isolating fragment).
The index split is `u ⊕ c`, the shape used for `tp(b, u)`.
REPAIR OF STUB DECOMPOSITION (not of the paper): the conclusion is the pair
`isolation_free` and `isolation_restrict` from `general_lemma_7_2`
(`GeneralPackage.lean`). `isolation_free` does not use `#q.idx ≤ σ`. -/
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
      IsFreeLift q qB f hf eB ∧
        ∃ (wι : Type u) (Z : wι → Occurrence K S (W.asSystem hμ A)),
          IsIsolatingFragment q e Z ∧
            General.IsRestrictIsolatingFragment f hf qB (eB.symm.trans e)
              (General.pushParams f Z)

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

/-- REPAIR OF STUB DECOMPOSITION (not of the paper). interpretation of aec.tex 3401
"Let ν < µ be sufficiently closed levels where Lemma 8.3 holds" and aec.tex 3417
"Close ν under the testing and placement costs for this fixed layout", with aec.tex 3103
and aec.tex 3119. `Lemma84Conclusion` chooses the tail before `σ`, and `(b, u)` is bounded
only by `#ι < ν`. `General.isolation_free` needs `succ σ < μ` and `#p.idx < μ`, not
`#p.idx ≤ σ`. One call at `σ := ℵ₀` on `retAmalgamationTail` of
`eligibleTail T5 (succ (succ ℵ₀))` therefore gives same-level Lemma 7.2 at every
`μ` of that tail, for every tuple of size `< μ`, and for every infinite `σ < μ`.
The retraction tail stays a `Tail`. The mixed clause is `infra_72s_tied_of_isolated_mixed`:
every pair `ν ≤ μ` in the tail, for tuples of size `< ν`. -/
theorem infra_72s_diagonal {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, ∃ _hT : Tail W.eligible T, T ⊆ T5 ∧
      (∀ μ, μ ∈ T → ∀ σ, ℵ₀ ≤ σ → σ < μ → Lemma72SameLevel W σ μ) ∧
      (∀ ν μ, ν ∈ T → μ ∈ T → ν ≤ μ →
        ∀ σ, ℵ₀ ≤ σ → Lemma72Mixed W σ ν μ) := by
  sorry

end
end AEC
