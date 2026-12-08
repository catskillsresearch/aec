module

public import AEC.Section7.AllDominated

/-!
- result: Definition 7.4 (all-dominated objects)
- step: all-domination over `X + b` depends only on the list `b`, not on how it is indexed.
- excerpt: "Y is all-dominated over X + b when, for every bounded tuple c from Y, tp(b, c/X) is
  isolated relative to b" (Definition 7.4). Renaming the coordinates of `b` along a bijection
  changes neither the tuple nor its types.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- All-domination is invariant under reindexing the dominating list along a bijection. -/
theorem infra_74_alldom_reindex {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X Y : W.Object μ hμ}
    (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (hincl : W.permitted (X := X) (Y := Y) incl) {bIdx ι : Type u}
    (b : bIdx → Occurrence K S (W.asSystem hμ Y)) (σ : ι ≃ bIdx)
    (h : AllDominated incl hincl bIdx b) :
    AllDominated incl hincl ι (fun i => b (σ i)) := by
  sorry

end
end AEC
