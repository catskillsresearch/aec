module

public import AEC.Section7.AllDominated
public import AEC.Section7.GeneralVocabulary

/-!
An arrow that carries a tuple, with the two inclusions commuting, sends the tuple to a
tied-free extension. A good approximation row has the same diagram as the type-joint, and
the sequence-move carries that row to the target parameters. Pushing the row along the
target inclusion produces the image of the row, not the image of the tuple: the two heads
are not the same list, and a joint diagram does not allow one head to replace the other.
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
