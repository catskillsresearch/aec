module

public import AEC.Section11.Claim1111

/-!
- result: Claim 11.11 (Free lifts preserve freshness)
- source: AEC/Section11/text.md:188
- step: Let a realize the free lift in an extension Y of V.
- excerpt: Proof. Let a realize the free lift in an extension Y of V. If a is not fresh, finite character gives a finite tuple $ c ⊆ P (V_{s}) $ with a ∈ cl $ c ∪ D_{s} $ (Y).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_11_free_lift (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L) :
    ∃ T, EligibleSubclass W.eligible T ∧ ∃ hT : Tail W.eligible T, FreeLiftFresh K S W Gd T hT := by
  sorry

end
end AEC
