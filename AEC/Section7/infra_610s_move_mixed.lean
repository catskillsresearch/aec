module

public import AEC.Section7.GeneralPackage

/-!
- result: Theorem 6.10 (stationary free extension), arbitrary working scheme, mixed levels
- step: a bounded query from `B` is moved into `A` over any bounded list of `A`
- excerpt: aec.tex 2710 "At every desired query size whose approximation and testing costs are bounded at the originating level, it is computed by transporting sufficiently long approximations in A."
- note: piece of `infra_610s_exist`; the transport of a query is a move into `A` (Definition 5.2(3) saturation, aec.tex 2389, and the one-level diagram criterion of Definition 5.2(3)); single-model source `infra_78_move_mixed`. Interpretation, not a repair.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Mixed move (any scheme).** For an arrow `f : A → B` from level `ν` to level `μ ≥ ν`, a list
`xs` in `A` and a query `Z` in `B`, both bounded below `ν`, there is `Z0` in `A` with the joint
diagram of `(xs, Z0)` equal to that of `(f xs, Z)`. -/
theorem infra_610s_move_mixed {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W)
    {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f) (hνμ : ν ≤ μ)
    {α ι : Type u}
    (xs : α → Occurrence K S (W.asSystem hν A))
    (Z : ι → Occurrence K S (W.asSystem hμ B))
    (hα : #α < ν) (hι : #ι < ν) :
    ∃ Z0 : ι → Occurrence K S (W.asSystem hν A),
      W.DiagramEq (X := A) (Y := B) (Sum.elim xs Z0)
        (Sum.elim (fun a => f.mapOcc (xs a)) Z) := by
  sorry

end
end AEC
