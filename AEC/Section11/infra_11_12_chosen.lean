module

public import AEC.Section11.Claim1112

/-!
- result: Claim 11.12, third assertion, in `G_L`
- source: aec.tex 4538–4542
- step: "For the final assertion fix the target partition ... Starting with a bounded-rank
  subextension containing d, repeat the following construction countably many times. ... The C_s are
  precisely complementary pieces of the union, have total size at most κ, and are subsets of the
  prescribed C_{s^Y}."
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Claim 11.12, third assertion, from the second. -/
theorem infra_11_12_chosen (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (T : Set Cardinal.{u}) (hTe : EligibleSubclass W.eligible T) (hT : Tail W.eligible T)
    (hbd : BoundedRankCost K S W Gd T hT) :
    ∃ T', EligibleSubclass T T' ∧ ∃ hT' : Tail W.eligible T',
      ChosenRankCost K S W Gd T' hT' := by
  sorry

end
end AEC
