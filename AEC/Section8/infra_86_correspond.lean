module

public import AEC.Section8.infra_86_correspond_obj
public import AEC.Section8.infra_86_correspond_pair
public import AEC.Section8.infra_86_correspond_arrow

/-!
On an unbounded further class of sufficiently closed eligible levels, Cᵇ is again a working scheme, with componentwise arrows, fixed template Fᵇ, and mixed arrows between these levels.

Objects, marked pairs, and permitted arrows are separate tips.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_86_correspond {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    {R : Set Cardinal.{u}}
    (W' : WorkingScheme K S.doubled) (_hpack : IsWorkingPackage W')
    (_hsub : EligibleSubclass R W'.eligible) (_harr : Section8Arrows W')
    (_hne : ∀ μ (hμ : μ ∈ W'.eligible), Nonempty (W'.Object μ hμ)) :
    (∀ μ (hμ : μ ∈ W'.eligible) (X' : W'.Object μ hμ),
      ∃ M : MarkedPair K S W P, M.μ = μ ∧
        (∀ v, Nonempty (((W'.asSystem hμ X').obj (Sum.inl v)).carrier ≃[K.τ]
          ((W.asSystem M.hμ M.X).obj v).carrier)) ∧
        (∀ v, Nonempty (((W'.asSystem hμ X').obj (Sum.inr v)).carrier ≃[K.τ]
          ((W.asSystem M.hμ M.Y).obj v).carrier))) ∧
    (∀ M : MarkedPair K S W P, ∀ hμ' : M.μ ∈ W'.eligible,
      ∃ X' : W'.Object M.μ hμ',
        (∀ v, Nonempty (((W'.asSystem hμ' X').obj (Sum.inl v)).carrier ≃[K.τ]
          ((W.asSystem M.hμ M.X).obj v).carrier)) ∧
        (∀ v, Nonempty (((W'.asSystem hμ' X').obj (Sum.inr v)).carrier ≃[K.τ]
          ((W.asSystem M.hμ M.Y).obj v).carrier))) ∧
    (∀ μ ν (hμ : μ ∈ W'.eligible) (hν : ν ∈ W'.eligible)
      (X' : W'.Object μ hμ) (Y' : W'.Object ν hν)
      (f : SystemArrow K S.doubled (W'.asSystem hμ X') (W'.asSystem hν Y')),
      W'.permitted (X := X') (Y := Y') f →
      ∃ (M N : MarkedPair K S W P) (arr : MarkedArrow K S W P M N),
        M.μ = μ ∧ N.μ = ν ∧
        (∀ v, Nonempty (((W'.asSystem hμ X').obj (Sum.inl v)).carrier ≃[K.τ]
          ((W.asSystem M.hμ M.X).obj v).carrier)) ∧
        (∀ v, Nonempty (((W'.asSystem hμ X').obj (Sum.inr v)).carrier ≃[K.τ]
          ((W.asSystem M.hμ M.Y).obj v).carrier)) ∧
        (∀ v, Nonempty (((W'.asSystem hν Y').obj (Sum.inl v)).carrier ≃[K.τ]
          ((W.asSystem N.hμ N.X).obj v).carrier)) ∧
        (∀ v, Nonempty (((W'.asSystem hν Y').obj (Sum.inr v)).carrier ≃[K.τ]
          ((W.asSystem N.hμ N.Y).obj v).carrier))) := by
  exact ⟨infra_86_correspond_obj W P (R := R) W' _hpack _hsub _harr _hne,
    infra_86_correspond_pair W P (R := R) W' _hpack _hsub _harr _hne,
    infra_86_correspond_arrow W P (R := R) W' _hpack _hsub _harr _hne⟩

end
end AEC
