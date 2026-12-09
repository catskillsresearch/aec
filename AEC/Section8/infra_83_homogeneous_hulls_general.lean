module

public import AEC.Section8.Lemma83GeneralStages
public import AEC.Section8.HullColorsFormula83
public import AEC.Section8.TiedAlongGeneral

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: AEC/Section8/text.md:42
- step: Homogeneous finite hulls.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, "Homogeneous finite hulls", 3360): "The finite-arity extraction used
in Theorem 2.6 chooses compatible colors at all finite arities while retaining arbitrarily large
homogeneous samples." REPAIR OF STUB DECOMPOSITION (Dec 8 night; not of the paper): restated from a trivially true support stub to a stage of the general `Template83G` (`Lemma83GeneralStages`). -/
theorem infra_83_homogeneous_hulls_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalUnbounded K] (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hiso : P.CommutesWithIso)
    (hTA : P.TiedAlongGeneral) (hord : IsOrdinaryScheme W)
    (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R)
    (SL : SampleLang83G W P R) : Nonempty (Hulls83G SL) := by
  -- the model-independent colour extraction (`Hull83.tpB_coherent_colors_demand`), applied to
  -- the arbitrarily large admissible samples under the joint size/saturation demand
  -- REPAIR OF STUB DECOMPOSITION (Dec 9): with the chart-slot formulas, by the formula form
  -- `Hull83.tpB_coherent_colors_formula2_demand` (ordinal-indexed samples)
  obtain ⟨c, hcW, hJ, hcoh, hθ, hρ⟩ :=
    Hull83.tpB_coherent_colors_formula2_demand SL.sat SL.slotθ SL.slotρ SL.large
  exact ⟨⟨c, fun n κ => (hcW n κ).imp fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩, hcoh, hcW, hJ, hθ, hρ⟩⟩

end
end AEC
