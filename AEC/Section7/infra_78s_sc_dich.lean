module

public import AEC.Section7.infra_78s_eb_engine

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the successor extension — if some list d of length ≤ λ from S_i makes tp(b, d/X_i) nonisolated relative to b, a new base where this joint type has a nonfree extension while the b-marginal stays free, and Y_{i+1} by type-identifying amalgamation; otherwise a compatible extension
- excerpt: aec.tex 2969-2973 "At any such stage, if some list d of length at most λ from S_i makes tp(b, d/X_i) nonisolated relative to b, apply Proposition 7.3. It gives a same-level extension of X_i in which this joint type has a nonfree extension while the b-marginal remains free. By type-identifying amalgamation, extend Y_i into a common Y_{i+1}, identifying the old (b, d) with that realization. The new base is the extension just chosen. Transitivity preserves (5). At other stages use compatible extensions"
- note: piece of `infra_78s_eb_succ`; general-scheme counterpart of the single-model SuccessorStep. Stub (Dec 8).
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

/-- **The successor extension and the dichotomy.** -/
theorem infra_78s_sc_dich (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ κ ρ, μ ∈ T → κ ∈ T → ∀ (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible),
        μ < ρ → ρ ^ μ = ρ → Order.succ ρ < κ →
        ∀ (X : W.Object μ hμ) (p : TupleOver K S W hμ X) (θ : Cardinal.{u}), ℵ₀ ≤ θ → θ < μ →
        (Finite p.idx ∨ (#p.idx ≤ θ ∧ General.SatisfiesContinuityTied Cl p)) → p.ν = μ →
        ∀ (seq : ApproximationSequence p) (s : General.Stage78 W hμ hκ X p seq ρ),
          ∃ t, ∃ f : General.StageArr78 s t, General.DichS78 s t f := by
  sorry

end
end AEC
