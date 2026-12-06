module

public import AEC.Section7.Infra75Match

/-!
# Hole tip `infra_75_baf_union`

At a level of countable cofinality, alternating the forth and back steps exhausts both
objects. The union is a structural isomorphism over the base fixing the bounded data.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_75_baf_union {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (_hW : IsWorkingPackage W) (_hord : IsOrdinaryScheme W)
    (T : Set Cardinal.{u}) (hT : EligibleSubclass W.eligible T)
    (hcof : ∀ μ, μ ∈ T → Ordinal.cof μ.ord = ℵ₀)
    (hforth : ForthStep W T hT) (hback : BackStep W T hT) :
    ∀ μ (hμT : μ ∈ T) {X Y : W.Object μ (EligibleSubclass.mem_source hT hμT)}
      (incl : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
      (hincl : W.permitted (X := X) (Y := Y) incl) {bIdx : Type u}
      (b : bIdx → Occurrence K S (W.asSystem _ Y)),
      #bIdx < μ → AllDominated incl hincl bIdx b →
      ∀ (Y₂ : W.Object μ (EligibleSubclass.mem_source hT hμT))
        (incl₂ : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y₂))
        (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
        (b₂ : bIdx → Occurrence K S (W.asSystem _ Y₂)),
        AllDominated incl₂ hincl₂ bIdx b₂ →
        SameGaloisType (asTuple incl hincl b) (asTuple incl₂ hincl₂ b₂)
          (Equiv.refl bIdx) (Equiv.refl bIdx) →
        ∃ φ : SystemArrow K S (W.asSystem _ Y) (W.asSystem _ Y₂),
          W.IsStructIso (X := Y) (Y := Y₂) φ ∧
          SystemArrow.comp incl φ = incl₂ ∧
          ∀ i, φ.mapOcc (b i) = b₂ i := by
  sorry

end
end AEC
