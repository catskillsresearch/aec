module

public import AEC.Section8.Lemma82PointedGeneralSupport

/-!
# Hole tip `infra_82_prop75_baf_arbitrary`

Projects the Prop 7.5(2) leaf `infra_75_iso_arbitrary` onto a `Tail`.
The `sorry` is that leaf. This theorem checks, so it is provisional and stays off the board.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Tail projection of the Prop 7.5(2) leaf `infra_75_iso_arbitrary`. -/
theorem infra_82_prop75_baf_arbitrary {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) (hord : IsOrdinaryScheme W)
    (hElig : EligibleSubclass W.eligible W.eligible) :
    ∃ T, ∃ hT : Tail W.eligible T,
      ∀ μ (hμT : μ ∈ T) {X Y : W.Object μ (Tail.mem hT hμT)}
        (incl : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
        (hincl : W.permitted (X := X) (Y := Y) incl) {bIdx : Type u}
        (b : bIdx → Occurrence K S (W.asSystem _ Y)),
        #bIdx < μ → AllDominated incl hincl bIdx b →
        (∀ (Y₂ : W.Object μ (Tail.mem hT hμT))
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
          ∀ (Y₂ : W.Object μ (Tail.mem hT hμT))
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
  obtain ⟨T, hT, H⟩ := infra_75_iso_arbitrary W hW hord hElig
  exact ⟨T, ⟨hT.1, hT.2.1⟩, H⟩

end
end AEC
