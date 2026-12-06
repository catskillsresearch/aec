module

public import AEC.Section8.Lemma82StepsSupport

/-!
Choose bounded approximation lists in the old base computing this joint type and its mark marginal at the needed testing arities, and include the base entries of t. An isomorphism of the two bases matching these lists exists by bounded diagram homogeneity in C.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_82_orbit_same_level_lists {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) (_harr : Section8Arrows W) (_hiso : P.CommutesWithIso)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ θ : Cardinal.{u},
      ∀ (M N : MarkedPair K S W P) (f : MarkedArrow K S W P M N),
        M.μ ∈ R → θ ≤ M.μ → M.μ = N.μ →
        ∀ {ι : Type u} (t₁ : ι → Occurrence K S (W.asSystem M.hμ M.Y)), #ι < M.μ →
          ∀ {γ : Type u} (Z : γ → Occurrence K S (W.asSystem M.hμ M.X)),
            IsIsolatingFragment
              (asTuple M.incl M.incl_arrow (seqJoint M.b t₁))
              (Equiv.refl (M.bIdx ⊕ ι)) Z →
            ∃ e : SystemArrow K S (W.asSystem M.hμ M.X) (W.asSystem N.hμ N.X),
              W.permitted (X := M.X) (Y := N.X) e ∧
              (∀ v, Function.Bijective (e.onVertex v)) ∧
              ∀ j, e.mapOcc (Z j) = f.onX.mapOcc (Z j) := by
  sorry

end
end AEC
