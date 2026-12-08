module

public import AEC.Section7.GeneralPackage
public import AEC.Section6.TiedFreeUpToScheme

/-!
- result: Proposition 6.13 (local character and continuity), arbitrary working scheme
- step: local character at a bounded query size: some stage is free on all queries of size at most τ₀
- excerpt: aec.tex 2746 "If p = tp(v/A) and either v is finite or |v| < cf(δ), then p is free from some A_i."
- note: any-scheme port of `infra_78_tied_local_bounded` (`AEC/Section7/TiedLocalCharacter.lean`): a Lemma 6.9 sequence at size `τ₀` with a regular length on one side of `cf δ` (`infra_69s_exists_seq`, shortened), trapped in a stage (`infra_613s_trap`); any sequence of `p ↾ A_i` with a move is compared with the trapped one through a common saturation move. Piece of `infra_613s_local`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Proposition 6.13, local character at a bounded query size (any scheme).** -/
theorem infra_613s_bounded {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (C : General.SameLevelChain W hμ)
        (p : TupleOver K S W hμ C.unionObj),
        p.ν = μ → #p.idx < μ → #p.idx < C.δ.cof →
        ∀ τ₀ : Cardinal.{u}, ℵ₀ ≤ τ₀ → τ₀ < μ →
        ∃ (i : Ordinal.{u}) (hi : i < C.δ),
          General.IsTiedFreeUpTo (C.toUnion i hi)
            (p.restrict (C.toUnion i hi) (C.toUnion_arrow i hi)) p (Equiv.refl _) τ₀ := by
  sorry

end
end AEC
