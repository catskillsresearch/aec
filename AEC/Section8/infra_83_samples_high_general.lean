module

public import AEC.Section8.Lemma83GeneralStages
public import AEC.Section8.TiedAlongGeneral

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: AEC/Section8/text.md:42
- step: The samples and their language (the samples).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **High samples, any scheme** (proof of Lemma 8.3, aec.tex 3341-3344): "At arbitrarily high
closed input levels choose a pair X = F(J) ≤ Y, Y ≃ F(Z), with Y all-dominated over X + b. Choose
the presentations sufficiently rich for any prescribed set-sized order-saturation bound. We may take
J, Z, and a further order W, to be padded dense orders. ... In addition, W has many disjoint convex
substrips, each of the level size. Proposition 6.15, in its presentation-invariant form, puts Y
over X into L = F(J + W). All these choices concern the already working scheme C." Together with
the Corollary 6.16 family `r_i : Y → X` of 3348 at the sample level.
REPAIR OF STUB DECOMPOSITION (Dec 8 night; not of the paper): the sample half of
`infra_83_samples_language_general`; the expansion half is `infra_83_sample_expansion_general`. -/
theorem infra_83_samples_high_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalUnbounded K] (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hiso : P.CommutesWithIso)
    (hTA : P.TiedAlongGeneral) (hord : IsOrdinaryScheme W)
    (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∀ κ θ : Cardinal.{u}, ℵ₀ ≤ κ → ∃ μ ∈ R, θ ≤ μ ∧ κ < μ ∧ ∃ Sm : Sample83G W P μ,
      OrderSat83.OrderSaturated κ Sm.J.α ∧ OrderSat83.OrderSaturated κ Sm.Z.α ∧
      OrderSat83.OrderSaturated κ Sm.Wo.α ∧
      Nonempty (ApproximateRetraction K S W Sm.M.hμ Sm.M.X Sm.M.Y Sm.M.incl) := by
  sorry

end
end AEC
