module

public import AEC.Section7.Results
public import AEC.Section5.Results
public import AEC.Section6.ApproximationSequence

/-!
# Hole tip `infra_75_iso_arbitrary`

Proposition 7.5(2) for an arbitrary working scheme. Section 8 packaging
(`StationaryPrescription`, `Section8Arrows`) is not part of this statement.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Proposition 7.5(2)** for an arbitrary working scheme.

Let `Y` be all-dominated over `X + b` at a sufficiently closed eligible level `μ`.
Two all-dominated objects over the same data are isomorphic over those data, and the
isomorphism may retain a prescribed bounded tuple match.

Hypotheses are Definition 5.2 only (`IsWorkingPackage`, `IsOrdinaryScheme`). The first
conjunct retains the mark. The second is the prescribed extra match (`seqJoint`). -/
theorem infra_75_iso_arbitrary {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (_hW : IsWorkingPackage W) (_hord : IsOrdinaryScheme W)
    (hElig : EligibleSubclass W.eligible W.eligible) :
    ∃ T, ∃ hT : EligibleSubclass W.eligible T,
      ∀ μ (hμT : μ ∈ T) {X Y : W.Object μ (EligibleSubclass.mem_source hT hμT)}
        (incl : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
        (hincl : W.permitted (X := X) (Y := Y) incl) {bIdx : Type u}
        (b : bIdx → Occurrence K S (W.asSystem _ Y)),
        #bIdx < μ → AllDominated incl hincl bIdx b →
        (∀ (Y₂ : W.Object μ (EligibleSubclass.mem_source hT hμT))
          (incl₂ : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y₂))
          (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
          (b₂ : bIdx → Occurrence K S (W.asSystem _ Y₂)),
          AllDominated incl₂ hincl₂ bIdx b₂ →
          SameGaloisType (asTuple incl hincl b) (asTuple incl₂ hincl₂ b₂)
            (Equiv.refl bIdx) (Equiv.refl bIdx) →
          ∃ φ : SystemArrow K S (W.asSystem _ Y) (W.asSystem _ Y₂),
            W.IsStructIso (X := Y) (Y := Y₂) φ ∧
            SystemArrow.comp incl φ = incl₂ ∧
            ∀ i, φ.mapOcc (b i) = b₂ i) ∧
        (∀ {xIdx : Type u} (x : xIdx → Occurrence K S (W.asSystem _ Y)),
          #xIdx < μ →
          ∀ (Y₂ : W.Object μ (EligibleSubclass.mem_source hT hμT))
            (incl₂ : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y₂))
            (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
            (b₂ : bIdx → Occurrence K S (W.asSystem _ Y₂))
            (x₂ : xIdx → Occurrence K S (W.asSystem _ Y₂)),
            AllDominated incl₂ hincl₂ bIdx b₂ →
            SameGaloisType (asTuple incl hincl (seqJoint b x))
              (asTuple incl₂ hincl₂ (seqJoint b₂ x₂))
              (Equiv.refl _) (Equiv.refl _) →
            ∃ φ : SystemArrow K S (W.asSystem _ Y) (W.asSystem _ Y₂),
              W.IsStructIso (X := Y) (Y := Y₂) φ ∧
              SystemArrow.comp incl φ = incl₂ ∧
              (∀ i, φ.mapOcc (b i) = b₂ i) ∧
              ∀ j, φ.mapOcc (x j) = x₂ j) := by
  sorry

end
end AEC
