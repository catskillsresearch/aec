module

public import AEC.Section8.infra_86_scheme

/-!
Every marked pair is an object of the doubled scheme, with matching carriers on each component.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_86_correspond_pair {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    {R : Set Cardinal.{u}}
    (W' : WorkingScheme K S.doubled) (_hpack : IsWorkingPackage W')
    (_hsub : EligibleSubclass R W'.eligible) (_harr : Section8Arrows W')
    (_hne : ∀ μ (hμ : μ ∈ W'.eligible), Nonempty (W'.Object μ hμ)) :
    ∀ M : MarkedPair K S W P, ∀ hμ' : M.μ ∈ W'.eligible,
      ∃ X' : W'.Object M.μ hμ',
        (∀ v, Nonempty (((W'.asSystem hμ' X').obj (Sum.inl v)).carrier ≃[K.τ]
          ((W.asSystem M.hμ M.X).obj v).carrier)) ∧
        (∀ v, Nonempty (((W'.asSystem hμ' X').obj (Sum.inr v)).carrier ≃[K.τ]
          ((W.asSystem M.hμ M.Y).obj v).carrier)) := by
  sorry

end
end AEC
