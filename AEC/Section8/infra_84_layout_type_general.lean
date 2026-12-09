module

public import AEC.Section8.Lemma84Layout

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: aec.tex:3411
- step: Lemma 7.2 determines the joint type of layout (8).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.4 proof, aec.tex 3411–3413): "The joint bounded diagrams of U and
A_{H'} inside T are the diagrams of the natural layout U_H ∪ A_{H'} inside U_{H'}. (8)
Indeed, each bounded tuple of U, together with b, is isolated over A, whereas the
marginal of b over A_{H'} is the prescribed free extension. Lemma 7.2 determines its
joint type. The argument applies both to (8) and to the specified image inside T'. It
includes equalities between the two parts of the layout; an additional actual overlap
is not ignored."

The layout is the one built for this frame (`V`, `A_{H'}`, `V → A_{H'}` over `A`,
`A_{H'} → C` over `V`, and (8)). For each bounded `u` from `U` and each bounded `z`
from `A_{H'}`, the joint type of `(u, b, z)` over `A_{H'}` inside `T` equals its type
in (8), and the same holds in `T'` through `U ≃ U'`. The type is the type of one
concatenated list, so an overlap of the two parts is part of the comparison.
`general_lemma_7_2` is the tool; this is not that lemma's full statement. -/
theorem infra_84_layout_type_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} (F : Infra84Frame W P) :
    ∃ B : Infra84Built F,
      ∀ {ι : Type u} (u : ι → Occurrence K S (W.asSystem F.M.hμ F.M.Y)), #ι < F.ν →
      ∀ {β : Type u} (z : β → Occurrence K S (W.asSystem F.M.hμ B.AH)), #β < F.ν →
        SameGaloisType (B.jointT u z) (B.jointUH u z) (Equiv.refl _) (Equiv.refl _) ∧
        SameGaloisType (B.jointT' u z) (B.jointUH u z) (Equiv.refl _) (Equiv.refl _) ∧
        W.DiagramEq (X := F.Tt) (Y := B.UH) (B.jointT u z).val (B.jointUH u z).val ∧
        W.DiagramEq (X := F.Tt') (Y := B.UH) (B.jointT' u z).val (B.jointUH u z).val := by
  sorry

end
end AEC
