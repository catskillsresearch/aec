module

public import AEC.Section8.Lemma82StepsSupport
public import AEC.Section8.ReflectGeneral

/-!
- result: Lemma 8.2 (The pair isomorphism test)
- source: aec.tex 3327-3329
- step: "The prescribed type of the mark in the second base is the free extension of its type in
  the first base" (3327), used in the mixed-level case (3329): the image of `M₁`'s mark in `N₁`
  along `f₁`, and its image in `N₂` along `f₂ ∘ α` read back along a base isomorphism
  `e : N₁.X ≅ N₂.X`, have the same type over `N₁.X`, position by position.
- note: any-scheme port of `infra_82_mark_transport_cross_single` (ComparisonSingle.lean); uses
  Definition 8.1 (aec.tex 3303 "The assignment commutes with isomorphisms, and, for every arrow
  X → X', including an arrow between eligible levels, p_X' is the free extension of p_X"):
  `infra_82_mark_positional_general` (positional form), `infra_82_mark_type_iso_general`
  (isomorphism invariance) and `infra_79s_galois_trans` (transitivity at one level).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_82_mixed_compute_marg {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalUnbounded K]
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ _hT : EligibleSubclass R T,
      ∀ (M₁ M₂ N₁ N₂ : MarkedPair K S W P) (f₁ : MarkedArrow K S W P M₁ N₁)
          (f₂ : MarkedArrow K S W P M₂ N₂) (α : MarkedArrow K S W P M₁ M₂),
        M₁.μ ∈ T → M₁.μ = M₂.μ → N₁.μ ∈ T → N₁.μ = N₂.μ → M₁.μ ≤ N₁.μ →
        ∀ (e : SystemArrow K S (W.asSystem N₁.hμ N₁.X) (W.asSystem N₂.hμ N₂.X))
          (he : W.permitted (X := N₁.X) (Y := N₂.X) e),
          (∀ v, Function.Bijective (e.onVertex v)) →
          SameGaloisType
            (⟨N₁.μ, N₁.hμ, N₁.Y, N₁.incl, N₁.incl_arrow, M₁.bIdx,
              fun k => N₁.b (f₁.markMap k)⟩ : TupleOver K S W N₁.hμ N₁.X)
            (⟨N₂.μ, N₂.hμ, N₂.Y, SystemArrow.comp e N₂.incl,
              W.comp e N₂.incl he N₂.incl_arrow, M₁.bIdx,
              fun k => N₂.b (f₂.markMap (α.markMap k))⟩ : TupleOver K S W N₁.hμ N₁.X)
            (Equiv.refl _) (Equiv.refl _) := by
  sorry

end
end AEC
