module

public import AEC.Section11.Claim1113
public import AEC.Section11.infra_11_13_enum_fresh
public import AEC.Section7.GeneralTheorem79Scheme

/-!
- result: Claim 11.13 (Primeness over bounded complementary pieces), second clause
- step: `U` embeds over `X` into any extension realizing a prescribed matching of `b`.
- excerpt: aec.tex 4548 "A prescribed matching of b into another extension gives the same whole
  type over X, by Claim 11.11. Primeness of the all-dominated object therefore gives the desired
  arrow fixing X and realizing that matching."
- reading: the whole type is Claim 11.11's bounded clause (both lists jointly fresh with the same
  labels); primeness is Theorem 7.9's embedding of an all-dominated realization, applied to `U`,
  all-dominated by the first clause.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_13_embed (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (T : Set Cardinal.{u}) (hTe : EligibleSubclass W.eligible T) (hT : Tail W.eligible T)
    (hhull : BoundedFreshHull K S W Gd T hT) (hdom : ComplementsAllDominated K S W Gd T hT) :
    ∃ T', EligibleSubclass T T' ∧ ∃ hT' : Tail W.eligible T',
      ComplementsEmbed K S W Gd T' hT' := by
  sorry

end
end AEC
