module

public import AEC.Section7.infra_79s_tied_type
public import AEC.Section7.infra_79s_tied_congr

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: tied freeness of a marked list does not depend on the indexing of the list
- excerpt: aec.tex 2981 "There are at most ρ^λ = ρ possible lists in the resulting fixed S_j. ... Consequently one fixed list d witnesses nonfree extensions at stationarily many stages."
- note: piece of `infra_78s_stage`: the fixed list is counted up to reindexing by its length (a cardinal ≤ λ); freeness is invariant under that reindexing. Stub (Dec 8).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Reindexing a list keeps tied freeness (any scheme).** -/
theorem infra_78s_tied_reindex {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A B Y : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f)
    (j : SystemArrow K S (W.asSystem hμ B) (W.asSystem hμ Y))
    (hj : W.permitted (X := B) (Y := Y) j) {I I' : Type u}
    (V : I → Occurrence K S (W.asSystem hμ Y)) (V' : I' → Occurrence K S (W.asSystem hμ Y))
    (π : I' ≃ I) (hV : ∀ t, V' t = V (π t)) (hI : #I < μ)
    (h : General.IsTiedFree f ((asTuple j hj V).restrict f hf) (asTuple j hj V) (Equiv.refl _)) :
    General.IsTiedFree f ((asTuple j hj V').restrict f hf) (asTuple j hj V') (Equiv.refl _) := by
  sorry

end
end AEC
