module

public import AEC.Section8.Lemma83GeneralStages
public import AEC.Section8.TiedAlongGeneral

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: AEC/Section8/text.md:42
- step: The samples and their language (the expansion).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **The fixed expansion of the samples, any scheme** (proof of Lemma 8.3, aec.tex 3346-3358):
"Expand a sample by sorts for the orders and charts, chart evaluation maps, the inclusions, and the
mark. ... Include a sort of retraction indices and an evaluation function for a family r_i: Y → X
from Corollary 6.16. ... Finally include finitary LS witness functions for the underlying
K-vertices. ... This is one fixed set-sized finitary expansion." From high samples (the output of
`infra_83_samples_high_general`) to the language bundle `SampleLang83G`.
REPAIR OF STUB DECOMPOSITION (Dec 8 night; not of the paper): the expansion half of
`infra_83_samples_language_general`. -/
theorem infra_83_sample_expansion_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalUnbounded K] (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hiso : P.CommutesWithIso)
    (hTA : P.TiedAlongGeneral) (hord : IsOrdinaryScheme W)
    (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R)
    (hS : ∀ κ θ : Cardinal.{u}, ℵ₀ ≤ κ → ∃ μ ∈ R, θ ≤ μ ∧ κ < μ ∧ ∃ Sm : Sample83G W P μ,
      OrderSat83.OrderSaturated κ Sm.J.α ∧ OrderSat83.OrderSaturated κ Sm.Z.α ∧
      OrderSat83.OrderSaturated κ Sm.Wo.α ∧
      Nonempty (ApproximateRetraction K S W Sm.M.hμ Sm.M.X Sm.M.Y Sm.M.incl)) :
    Nonempty (SampleLang83G W P R) := by
  sorry

end
end AEC
