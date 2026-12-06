module

public import AEC.Section8.Lemma82StepsSupport

/-!
# Hole tip `infra_82_orbit_same_level_general`

Single open tip: this module ends with the hole theorem.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.2 proof): "Suppose first that a pair maps to another pair at the
same level. ... Lemma 7.2 therefore says that its joint type with the mark in the
second base is the free extension of its old joint type." Same-level orbit
preservation via Lem 7.2 + homogeneity. Port of
`infra_82_orbit_preservation_single`.

Audit: Path A uses tied freeness (`TiedAlong`) + `infra_72_over_B_isolation` + base
homogeneity + pointed test. General `StationaryPrescription.along` is only untied
`IsFreeLift`; tied general port and Lem 7.2 packaging on this tip's hyps are still open
(`general_lemma_7_2` needs `CategoricalUnbounded` + eligible subclass). -/
theorem infra_82_orbit_same_level_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) (_harr : Section8Arrows W) (_hiso : P.CommutesWithIso)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ hE : EligibleSubclass R T,
      ∀ (M N : MarkedPair K S W P) (f : MarkedArrow K S W P M N), M.μ ∈ T → M.μ = N.μ →
        ∀ {ι : Type u} (t₁ t₂ : ι → Occurrence K S (W.asSystem M.hμ M.Y)), #ι < M.μ →
          (PairOrbitEq M M (Equiv.refl _) t₁ t₂ →
            PairOrbitEq N N (Equiv.refl _) (fun i => f.onY.mapOcc (t₁ i))
              (fun i => f.onY.mapOcc (t₂ i))) := by
  sorry

end
end AEC
