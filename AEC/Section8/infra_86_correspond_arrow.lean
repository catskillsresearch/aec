module

public import AEC.Section8.infra_86_scheme

/-!
- result: Definition 8.1 (A stationary prescription and its marked pairs)
- source: AEC/Section8/text.md:12
- step: An arrow is a commuting pair of componentwise strong embeddings taking the mark to the mark.
- excerpt: The inclusions and the mark are part of the structure. An arrow is a commuting pair of componentwise strong embeddings taking the mark to the mark. The notation X ≤ Y records an actual inclusion; arbitrary arrows are put into this form by replacing the codomain with an isomorphic copy.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_86_correspond_arrow {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    {R : Set Cardinal.{u}}
    (W' : WorkingScheme K S.doubled) (_hpack : IsWorkingPackage W')
    (_hsub : EligibleSubclass R W'.eligible) (_harr : Section8Arrows W')
    (_hne : ∀ μ (hμ : μ ∈ W'.eligible), Nonempty (W'.Object μ hμ)) :
    ∀ μ ν (hμ : μ ∈ W'.eligible) (hν : ν ∈ W'.eligible)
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
          ((W.asSystem N.hμ N.Y).obj v).carrier)) := by
  sorry

end
end AEC
