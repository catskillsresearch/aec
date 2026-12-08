module

public import AEC.Section8.Lemma82StepsSupport
public import AEC.Section8.ReflectGeneral

/-!
- result: Lemma 8.2 (The pair isomorphism test)
- source: AEC/Section8/text.md:36
- step: To check that the small isomorphism transports the types, test a parameter tuple of the size required by the uniform testing bound.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Lemma 8.2 proof, reflection (aec.tex 3333): "To check that the small isomorphism transports the
types, test a parameter tuple of the size required by the uniform testing bound. Match that test
upstairs over both approximation lists. Each list computes the free extension of its small type
there, and the large pair isomorphism identifies the answers. Transport back to the small bases. The
answers agree on all tests up to the bound, and Theorem 6.6 identifies the whole types. Apply the
small pair isomorphism test."
REPAIR OF STUB DECOMPOSITION (Dec 8; not of the paper): the stub took an arbitrary base isomorphism
`e` and only the orbit hypothesis, so its conclusion was the whole reflection claim and `e` could not
be used. "The small isomorphism" of the English is the one built in the previous paragraph (3331
"Small-level homogeneity extends this match to an isomorphism of the small bases"): it carries the
first small approximation list `Z` (an isolating fragment of the joint `(b₁, t₁)`, Definition 7.4
all-domination) to its realized copy `Wcopy` in the second small base, whose diagram matches the
transported list in `N₂.X` (3331 "realize a copy of this list over the second small approximation
list"). Those are now hypotheses, with the large pair isomorphism `β` of the orbit hypothesis given
by its components (`PairOrbitEq`), exactly as the caller `infra_82_mixed_reflect_above` has them.
The levels are those of an eligible subclass `T` of `R` (the free extensions use the mixed-level
Lemma 7.2, "at sufficiently closed eligible levels", 2816, and the mark marginal uses
`infra_82_mark_reflect_general`, which returns such a class); `[CategoricalUnbounded K]` and the
Definition 8.1 hypothesis `hTA` (3303) are threaded as in `infra_82_mixed_preserve_lift_list`. -/
theorem infra_82_mixed_reflect_types {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalUnbounded K] (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD)
    (_hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ _hT : EligibleSubclass R T,
      ∀ (M₁ M₂ N₁ N₂ : MarkedPair K S W P) (f₁ : MarkedArrow K S W P M₁ N₁)
          (f₂ : MarkedArrow K S W P M₂ N₂),
        M₁.μ ∈ T → M₁.μ = M₂.μ → N₁.μ ∈ T → N₁.μ = N₂.μ → M₁.μ < N₁.μ →
        ∀ {ι : Type u} (t₁ : ι → Occurrence K S (W.asSystem M₁.hμ M₁.Y))
          (t₂ : ι → Occurrence K S (W.asSystem M₂.hμ M₂.Y)), #ι < M₁.μ →
          ∀ (σ : M₁.bIdx ≃ M₂.bIdx) (β : MarkedArrow K S W P N₁ N₂),
            β.markMap = f₁.markMap.symm.trans (σ.trans f₂.markMap) →
            (∀ v, Function.Bijective (β.onX.onVertex v)) →
            (∀ v, Function.Bijective (β.onY.onVertex v)) →
            (∀ i, β.onY.mapOcc (f₁.onY.mapOcc (t₁ i)) = f₂.onY.mapOcc (t₂ i)) →
          ∀ {γ : Type u} (Z : γ → Occurrence K S (W.asSystem M₁.hμ M₁.X)),
            IsIsolatingFragment
              (asTuple M₁.incl M₁.incl_arrow (seqJoint M₁.b t₁))
              (Equiv.refl (M₁.bIdx ⊕ ι)) Z →
          ∀ (Wcopy : γ → Occurrence K S (W.asSystem M₂.hμ M₂.X)),
            W.DiagramEq (X := M₂.X) (Y := N₂.X) Wcopy
              (fun j => β.onX.mapOcc (f₁.onX.mapOcc (Z j))) →
          ∀ (e : SystemArrow K S (W.asSystem M₁.hμ M₁.X) (W.asSystem M₂.hμ M₂.X)),
            W.permitted (X := M₁.X) (Y := M₂.X) e →
            (∀ v, Function.Bijective (e.onVertex v)) →
            (∀ j, e.mapOcc (Z j) = Wcopy j) →
            PairOrbitEq M₁ M₂ σ t₁ t₂ := by
  sorry

end
end AEC