module

public import AEC.Section7.GeneralPackage

/-!
- result: Corollary 6.7 (realization into a larger level), arbitrary working scheme, placement step
- step: at sufficiently closed levels `ν < μ`, `A → B` (level `ν`) and `A → N` (level `μ`) have an amalgam at level `μ` over `A`
- excerpt: eventual.pdf p.43 (proof of Corollary 6.7) "Use the countable exhaustion in the preceding proof, with all source lists and testing thresholds below ν. Perform the compact placement in a chart of N. ... For component strongness, first place the source object at level µ by a presentation arrow."
- note: Interpretation (proof route), not a repair: the proof of Corollary 6.7 is split at "Saturation at µ therefore realizes their whole joint diagram back in the actual N"; this stub is the part before it (the countable exhaustion of Theorem 6.6 with compact placement in a chart of `N`), whose output is a level-`µ` object `Z` holding `B` and `N` compatibly over `A`; `infra_67s_realize_back` returns to `N`. The statement is equivalent to Corollary 6.7's first assertion (take `Z = N`). The levels are an eligible subclass of `T5` (Convention 5.3).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Corollary 6.7, placement step (any scheme).** At sufficiently closed eligible levels
`ν < μ`, arrows `f : A → B` of level-`ν` objects and `i : A → N` into a level-`μ` object have an
amalgam `Z` at level `μ`: permitted `k : B → Z`, `c : N → Z` with `f ≫ k = i ≫ c`. -/
theorem infra_67s_amalgam_at_mu {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν μ, ν ∈ T → μ ∈ T → ∀ (hν : ν ∈ W.eligible) (hμ : μ ∈ W.eligible), ν < μ →
      ∀ (A B : W.Object ν hν) (N : W.Object μ hμ)
        (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hν B))
        (i : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ N)),
        W.permitted (X := A) (Y := B) f → W.permitted (X := A) (Y := N) i →
        ∃ (Z : W.Object μ hμ) (k : SystemArrow K S (W.asSystem hν B) (W.asSystem hμ Z))
          (c : SystemArrow K S (W.asSystem hμ N) (W.asSystem hμ Z)),
          W.permitted (X := B) (Y := Z) k ∧ W.permitted (X := N) (Y := Z) c ∧
          f.comp k = i.comp c := by
  sorry

end
end AEC
