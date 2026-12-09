module

public import AEC.Section7.infra_78s_eb_engine

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the successor bookkeeping closure — enlarge the bookkeeping sets of a successor stage so that they serve all at-most-λ requests of the preceding stage (level-λ pairs and Lemma 6.9 copies), keeping the pair, the arrows and size ≤ ρ
- excerpt: aec.tex 2969 "At successor stages, process all at-most-λ lists in the current parameter sets. There are at most ρ^λ = ρ of them. Mixed Löwenheim--Skolem supplies the requested level-λ pairs. Lemma 6.9 supplies copies of each top list in the current base, at the test sizes below λ and with the displayed exception estimate. Their total number of coordinates is at most ρ."
- note: piece of `infra_78s_eb_succ`; general-scheme counterpart of the single-model RnextClosure / Bookkeeping (successor part). Enlarging the bookkeeping sets does not change the pair, so the dichotomy of the step is kept. Stub (Dec 8).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
  {W : WorkingScheme K S} {μ κ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
  {hκ : κ ∈ W.eligible} {X : W.Object μ hμ} {p : TupleOver K S W hμ X}
  {seq : ApproximationSequence p} {ρ : Cardinal.{u}}

/-- **The successor bookkeeping closure.** -/
theorem infra_78s_sc_close (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ κ ρ, μ ∈ T → κ ∈ T → ∀ (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible),
        μ < ρ → ρ ^ μ = ρ → Order.succ ρ < κ →
        ∀ (X : W.Object μ hμ) (p : TupleOver K S W hμ X) (θ : Cardinal.{u}), ℵ₀ ≤ θ → θ < μ →
        (Finite p.idx ∨ (#p.idx ≤ θ ∧ General.SatisfiesContinuityTied Cl p)) → p.ν = μ →
        ∀ (seq : ApproximationSequence p) (s : General.Stage78 W hμ hκ X p seq ρ),
          ∀ (t : General.Stage78 W hμ hκ X p seq ρ) (f : General.StageArr78 s t),
          ∃ t', ∃ f' : General.StageArr78 s t',
            General.BkS1_78 s t' f' ∧ General.BkS2_78 s t' f' ∧
              (General.DichS78 s t f → General.DichS78 s t' f') := by
  sorry

end
end AEC
