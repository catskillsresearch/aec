module

public import AEC.Section7.infra_78s_matrix

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: engine instantiation — the levels ρ, κ, the seed and the recursion producing the matrix
- excerpt: aec.tex 2938-2981 "Choose a much larger eligible level κ and a cardinal ρ such that
  λ < ρ = ρ^λ, ρ^+ < κ. ... Extend X by a presentation arrow to a level-κ object X_0, and choose
  Y_0 ≥ X_0 containing a realization b of the free lift of p. We construct continuous pairs
  X_i ≤ Y_i (i ≤ ρ^+) at level κ ... At successor stages, process all at-most-λ lists in the
  current parameter sets ... At any such stage, if some list d of length at most λ from S_i makes
  tp(b, d/X_i) nonisolated relative to b, apply Proposition 7.3 ... At limits use the working
  scheme's unions; Definition 7.7 preserves the marginal invariant."
- note: piece of `infra_78s_pair`; general-scheme counterpart of the single-model
  `infra_78_pairMatrix` / `infra_78_matrix_operators` / `infra_78_rc_*` (MatrixEngine,
  MatrixOperators, RnextClosure, RecursionOutputs). κ is chosen in the given eligible subclass T'
  (Section 7 preamble, aec.tex 2802: "every larger auxiliary sufficiently closed level below is
  chosen in its unbounded refined subclass").
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Engine instantiation.** The matrix exists, with closure requirements 1, 2 and the successor
dichotomy at every stage of cofinality `> λ`. -/
theorem infra_78s_engine {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ T' : Set Cardinal.{u}, EligibleSubclass T5 T' →
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ) (p : TupleOver K S W hμ X)
        (θ : Cardinal.{u}), ℵ₀ ≤ θ → θ < μ →
        (Finite p.idx ∨ (#p.idx ≤ θ ∧ General.SatisfiesContinuityTied Cl p)) →
        ∀ seq : ApproximationSequence p,
        ∃ (ρ κ : Cardinal.{u}) (hκ : κ ∈ W.eligible), κ ∈ T' ∧ μ < ρ ∧ ρ ^ μ = ρ ∧
          Order.succ ρ < κ ∧
          ∃ M : General.Matrix78 W hμ hκ X p seq ρ,
            ∀ i, μ < General.stageCof78 i → M.Req1 i ∧ M.Req2 i ∧ M.Dich i := by
  sorry

end
end AEC
