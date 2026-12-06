module

public import AEC.Section7.Infra75Match

/-!
# Hole tip `infra_75_match_chain`

Alternating the forth and back steps along countable exhaustions of every vertex produces
one increasing chain of partial matches covering both objects, the base arrow, and the
bounded data.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_75_match_chain {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (_hW : IsWorkingPackage W)
    (T : Set Cardinal.{u}) (hT : EligibleSubclass W.eligible T)
    (hcof : ∀ μ, μ ∈ T → Ordinal.cof μ.ord = ℵ₀)
    (hforth : ForthStep W T hT) (hback : BackStep W T hT)
    {μ : Cardinal.{u}} (hμT : μ ∈ T)
    {X Y Y₂ : W.Object μ (EligibleSubclass.mem_source hT hμT)}
    (incl : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (hincl : W.permitted (X := X) (Y := Y) incl)
    (incl₂ : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y₂))
    (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
    {bIdx : Type u}
    (b : bIdx → Occurrence K S (W.asSystem _ Y))
    (b₂ : bIdx → Occurrence K S (W.asSystem _ Y₂))
    (_hb : #bIdx < μ)
    (hAll : AllDominated incl hincl bIdx b)
    (hAll₂ : AllDominated incl₂ hincl₂ bIdx b₂)
    (_hGal : SameGaloisType (asTuple incl hincl b) (asTuple incl₂ hincl₂ b₂)
      (Equiv.refl bIdx) (Equiv.refl bIdx)) :
    Nonempty (CoveredChain W (hμ := EligibleSubclass.mem_source hT hμT) incl incl₂ b b₂) := by
  sorry

end
end AEC
