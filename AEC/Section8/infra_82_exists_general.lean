module

public import AEC.Section8.Lemma82StepsSupport
public import AEC.Section8.infra_82_finite_realization

/-!
# Lemma 8.2, existence

Existence is the finite clause of Theorem 7.9, fed to the proved reduction
`infra_82_exists_general_of_finite_realization`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_82_exists_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) (harr : Section8Arrows W) (hiso : P.CommutesWithIso) :
    ∃ T, ∃ hT : Tail W.eligible T,
      ∀ μ (hμ : μ ∈ T) (X : W.Object μ (Tail.mem hT hμ)),
        ∃ M : MarkedPair K S W P, M.μ = μ ∧
          ∃ e : SystemArrow K S (W.asSystem _ X) (W.asSystem _ M.X),
            W.permitted (X := X) (Y := M.X) e ∧ ∀ v, Function.Bijective (e.onVertex v) :=
  infra_82_exists_general_of_finite_realization W P
    (infra_82_finite_realization W P hpack harr hiso)

end
end AEC
