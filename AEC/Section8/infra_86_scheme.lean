module

public import AEC.Section8.ResultsSupport
public import AEC.Section8.infra_86_presentation

/-!
- result: Theorem 8.6 (The marked-increment working package)
- source: AEC/Section8/text.md:214
- step: Let C be a working scheme with componentwise arrows and a stationary finite prescription as in Definition 8.1.
- excerpt: Let C be a working scheme with componentwise arrows and a stationary finite prescription as in Definition 8.1. Assume the eligible-subclass hypothesis of Convention 5.3. On an unbounded further class of sufficiently closed eligible levels, $ C^{b} $ is again a working scheme, with componentwise arrows, fixed template $ F^{b}, $ and mixed arrows between these levels.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_86_scheme {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K] {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (_hne : ∀ μ (hμ : μ ∈ W.eligible), Nonempty (W.Object μ hμ))
    (P : StationaryPrescription K S W)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R)
    (hfix : DDFixedPres W DD) (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (hord : IsOrdinaryScheme W) (hElig : EligibleSubclass W.eligible W.eligible) :
    ∃ W' : MarkedPairScheme W P,
      IsWorkingPackage W'.scheme ∧ EligibleSubclass R W'.scheme.eligible ∧
      ∀ μ (hμ : μ ∈ W'.scheme.eligible), Nonempty (W'.scheme.Object μ hμ) := by
  obtain ⟨source, T, ready⟩ :=
    infra_86_ready W P hW harr hfix hiso hTA hord hElig R hR
  refine ⟨ready.markedScheme hR hW harr hiso, ?_, ready.subclass, ?_⟩
  · exact ⟨ready.hasChainUnions hR hW harr hiso, ready.hasMixedDownward hR hW harr hiso,
      ready.isSaturated hR hW harr hiso, ready.satisfiesExhaustion hR hW harr hiso,
      ready.hasTermPresentations hR hW harr hiso⟩
  · intro μ hμ
    exact ⟨PUnit.unit⟩

end
end AEC
