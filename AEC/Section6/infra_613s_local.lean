module

public import AEC.Section7.GeneralPackage

/-!
- result: Proposition 6.13 (local character and continuity), arbitrary working scheme
- step: first clause: a type over the union of a same-level chain with `|v| < cf δ` is free from some stage
- excerpt: aec.tex 2746 "Proposition 6.13 (Local character and continuity). Let (A_i : i < δ) be an increasing chain of objects at one eligible level µ, whose union A has size µ, and let δ be a nonzero limit ordinal. If p = tp(v/A) and either v is finite or |v| < cf(δ), then p is free from some A_i."
- note: "free from A_i" is tied freeness `General.IsTiedFree (A_i → A) (p ↾ A_i) p` (Theorem 6.10's free lift, as in the single-model `proposition_6_13`); `|v| < µ` is the bounded arity of Section 6 ("|v| ≤ σ"); the finite case is included since `cf δ ≥ ℵ₀`. Any-scheme port of `infra_78_tied_local` (single model, `AEC/Section7/TiedLocalCharacter.lean`). The levels are an eligible subclass of `T5` (Convention 5.3). Piece of `infra_713s_cont_finite`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Proposition 6.13, local character (any scheme).** -/
theorem infra_613s_local {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (C : General.SameLevelChain W hμ)
        (p : TupleOver K S W hμ C.unionObj),
        p.ν = μ → #p.idx < μ → #p.idx < C.δ.cof →
        ∃ (i : Ordinal.{u}) (hi : i < C.δ),
          General.IsTiedFree (C.toUnion i hi)
            (p.restrict (C.toUnion i hi) (C.toUnion_arrow i hi)) p (Equiv.refl _) := by
  sorry

end
end AEC
