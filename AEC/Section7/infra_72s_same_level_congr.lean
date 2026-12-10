module

public import AEC.Section7.infra_72s_diagonal

/-!
- result: Lemma 7.2, internal lemma
- source: aec.tex:3118
- step: Same-level Lemma 7.2 at a cardinal is the same statement at an equal cardinal.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- INTERPRETATION (Lean bookkeeping only). aec.tex:3118: "Moreover this type is isolated
relative to u, using the same isolating fragment as q." The level is the cardinal.
`Lemma72SameLevel` is the same-level predicate (`F.ready.same`); a second membership
proof of an equal cardinal is the same hypothesis, so `subst` identifies the two
statements and the membership proofs agree by proof irrelevance. -/
theorem infra_72s_same_level_congr
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {σ ν μ : Cardinal.{u}}
    (h : ν = μ) {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible} :
    Lemma72SameLevel W σ μ → Lemma72SameLevel W σ ν := by
  subst h
  exact id

end
end AEC
