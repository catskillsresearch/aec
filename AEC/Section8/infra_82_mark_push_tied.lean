module

public import AEC.Section7.AllDominated
public import AEC.Section7.GeneralVocabulary

/-!
- result: Lemma 8.2 (The pair isomorphism test)
- source: AEC/Section8/text.md:30
- step: The prescribed type of the mark in the second base is the free extension of its type in the first base.
- excerpt: Suppose first that a pair maps to another pair at the same level. The prescribed type of the mark in the second base is the free extension of its type in the first base. For each bounded t in the first upper object, Lemma 7.2 therefore says that its joint type with the mark in the second base is the free extension of its old joint type. Choose bounded approximation lists in the old base computing this joint type and its mark marginal at the needed testing arities, and include the base entries of t.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_82_mark_push_tied {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {A B HA HB : W.Object μ hμ}
    (inclA : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ HA))
    (hinclA : W.permitted (X := A) (Y := HA) inclA)
    (inclB : SystemArrow K S (W.asSystem hμ B) (W.asSystem hμ HB))
    (hinclB : W.permitted (X := B) (Y := HB) inclB)
    (fX : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
    (_hfX : W.permitted (X := A) (Y := B) fX)
    (fY : SystemArrow K S (W.asSystem hμ HA) (W.asSystem hμ HB))
    (_hfY : W.permitted (X := HA) (Y := HB) fY)
    (_hcomm : SystemArrow.comp inclA fY = SystemArrow.comp fX inclB)
    {idx : Type u} (b : idx → Occurrence K S (W.asSystem hμ HA))
    (b' : idx → Occurrence K S (W.asSystem hμ HB))
    (_hcarry : ∀ i, fY.mapOcc (b i) = b' i) :
    General.IsTiedFreeMixed fX (asTuple inclA hinclA b) (asTuple inclB hinclB b')
      (Equiv.refl idx) := by
  sorry

end
end AEC
