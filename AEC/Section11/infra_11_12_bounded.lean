module

public import AEC.Section11.Claim1112

/-!
- result: Claim 11.12, second assertion, in `G_L`
- source: aec.tex 4536
- step: "For a bounded list of cardinality τ, include its entries successively by this finite
  construction, with the preceding subextension as base, and take unions at limit stages. There are
  finitely many labels. At most τ finite increments therefore add at most κ = max(τ, ℵ₀) < µ
  coordinates in total. All objects continue to have size µ, and their unions have total size µ."
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Claim 11.12, second assertion, from the first. -/
theorem infra_11_12_bounded (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (T : Set Cardinal.{u}) (hTe : EligibleSubclass W.eligible T) (hT : Tail W.eligible T)
    (hfin : FiniteRankCost K S W Gd T hT) :
    ∃ T', EligibleSubclass T T' ∧ ∃ hT' : Tail W.eligible T',
      BoundedRankCost K S W Gd T' hT' := by
  sorry

end
end AEC
