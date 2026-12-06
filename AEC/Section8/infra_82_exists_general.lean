module

public import AEC.Section8.Lemma82StepsSupport

/-!
# Hole tip `infra_82_exists_general`

Single open tip: this module ends with the hole theorem.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.2 proof): "Existence is Theorem 7.9 applied to the finite
prescription." General-`W` port of `infra_82_marked_pair_exists` / `theorem_7_9`.
`infra_82_exists_general_of_finite_realization` reduces the tip, but arbitrary-`W`
Prop 7.8 / retraction / descent are unported. Partial reductions in
`AEC/Section8/MarkedPairExistsGeneral.lean`. -/
theorem infra_82_exists_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) (_harr : Section8Arrows W) (_hiso : P.CommutesWithIso) :
    ∃ T, ∃ hT : Tail W.eligible T,
      ∀ μ (hμ : μ ∈ T) (X : W.Object μ (Tail.mem hT hμ)),
        ∃ M : MarkedPair K S W P, M.μ = μ ∧
          ∃ e : SystemArrow K S (W.asSystem _ X) (W.asSystem _ M.X),
            W.permitted (X := X) (Y := M.X) e ∧ ∀ v, Function.Bijective (e.onVertex v) := by
  sorry

end
end AEC
