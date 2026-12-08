module

public import AEC.Section11.Claim1112Bounded

/-!
- result: Claim 11.12, second assertion, in `G_L`: the limit step
- source: aec.tex 4536; Lemma 11.5 (4362, 4368, 4370)
- step: "and take unions at limit stages" (4536); "Same-level chains of total size the level have
  unions in G_L, with the common-upperbound clause also for arrows into a larger eligible level"
  (4362); "For a continuous chain, extend witnessing pieces successively using Lemma 11.4, and take
  their unions at limit stages ... so all pieces still have size µ" (4368); "If each stage maps by
  an arrow into Z ... the union map is an arrow" (4370).
- The union of the chain of stages, with the union of their pieces as pieces, mapped into `Y` by
  the common-upper-bound clause.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Unions of chains of stages (at the levels where Lemma 11.5's union clause holds). -/
theorem infra_11_12_bd_limit (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (T : Set Cardinal.{u}) (hTe : EligibleSubclass W.eligible T) (hT : Tail W.eligible T) :
    ∃ T', EligibleSubclass T T' ∧ ∃ hT' : Tail W.eligible T',
      BoundedLimitStep K S W Gd T' hT' := by
  sorry

end
end AEC
