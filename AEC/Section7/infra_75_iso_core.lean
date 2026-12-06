module

public import AEC.Section7.Results
public import AEC.Section5.Results

/-!
# Hole tip `infra_75_iso_core`

The back-and-forth of Proposition 7.5(2): two all-dominated objects over the same bounded
data are isomorphic over that data. The prescribed-match clause is this statement applied
to the joint tuple.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_75_iso_core {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (_hW : IsWorkingPackage W) (_hord : IsOrdinaryScheme W)
    (hElig : EligibleSubclass W.eligible W.eligible) :
    ∃ T, ∃ hT : EligibleSubclass W.eligible T,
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
