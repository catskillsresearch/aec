module

public import AEC.Section10.MinimalTypeDefs
public import AEC.Section10.infra_10_2_seed_at
public import AEC.Section10.infra_10_2_testing_at

/-!
- result: Proposition 10.2 (A minimal type)
- source: aec.tex:3996 and 4002 (Lemma 10.1, aec.tex 3986; Theorem 6.10)
- step: A nonalgebraic type always has a nonalgebraic free extension by Lemma 10.1.
- excerpt: Suppose that no nonalgebraic singleton type at this level is minimal in the stated sense. A nonalgebraic type always has a nonalgebraic free extension by Lemma 10.1. ... Freely extend each of the two split types to that base. Their restrictions to the splitting model are different, so they remain different, and Lemma 10.1 keeps them nonalgebraic.
- note: the free extension of `p` to `B` is taken at a larger sufficiently closed level µ (mixed
  free extension, `infra_10_2_seed_at`, realized outside `B`), cut to a λ₀-section, and identified
  with `p` over `A` by bounded testing at the closed level λ₀ (`infra_10_2_testing_at`).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Every nonalgebraic λ₀-type over `A` has a nonalgebraic extension over any strong λ₀-extension
`B` of `A`, witnessed by a map of realizing models. -/
theorem infra_10_2_free_ext (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {lam0 : Cardinal.{u}} (hL : LamClosedLevel K lam0) {A B : Model K.τ} (hA : K.Mem A)
    (hB : K.Mem B) (hAc : Model.card A = lam0) (hBc : Model.card B = lam0)
    (e : Language.Embedding K.τ A.carrier B.carrier) (he : K.Strong e) (p : LamType K lam0 A) :
    ∃ q : LamType K lam0 B, LamType.WExt e p q := by
  sorry

end
end AEC
