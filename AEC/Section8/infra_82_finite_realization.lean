module

public import AEC.Section8.Lemma82StepsSupport

/-!
- result: Lemma 8.2 (The pair isomorphism test)
- source: AEC/Section8/text.md:28
- step: Existence is Theorem 7.9 applied to the finite prescription.
- excerpt: Proof. Existence is Theorem 7.9 applied to the finite prescription. The pointed existence and uniqueness assertions follow from Proposition 7.5: its back-and-forth form retains prescribed bounded tuples with the same type together with the mark. Necessity of the displayed type condition follows from invariance.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_82_finite_realization {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD) (_hiso : P.CommutesWithIso)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ hE : EligibleSubclass R T,
      ∀ μ (hμ : μ ∈ T)
        (X : W.Object μ ((EligibleSubclass.trans hE hR).1 hμ))
        (p : TupleOver K S W ((EligibleSubclass.trans hE hR).1 hμ) X), Finite p.idx →
        ∃ (Y : W.Object μ ((EligibleSubclass.trans hE hR).1 hμ))
          (f : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
          (hf : W.permitted (X := X) (Y := Y) f)
          (b : p.idx → Occurrence K S (W.asSystem _ Y)),
          AllDominated f hf p.idx b ∧
          SameGaloisType p (asTuple f hf b) (Equiv.refl _) (Equiv.refl _) := by
  sorry

end
end AEC
