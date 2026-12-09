module

public import AEC.Section8.Lemma84Layout

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: aec.tex:3413
- step: Equal joint types give equal diagrams, including overlap.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (aec.tex 3411, 3413): the joint bounded diagrams are the diagrams of layout (8),
and "an additional actual overlap is not ignored." Equal Galois types of the concatenated
lists give equal diagrams of those lists. The concatenation is one list, so an equality
between the `U`-part and the `A_{H'}`-part is part of the diagram. Sections 4 and 6 have no
`theorem` converting `SameGaloisType` to `DiagramEq`; the any-scheme tool is
`infra_79s_diagramEq_of_sameGalois` (Section 7). -/
theorem infra_84_joint_diag {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {F : Infra84Frame W P} (B : Infra84Built F)
    {ι β : Type u} (u : ι → Occurrence K S (W.asSystem F.M.hμ F.M.Y))
    (z : β → Occurrence K S (W.asSystem F.M.hμ B.AH))
    (hT : SameGaloisType (B.jointT u z) (B.jointUH u z) (Equiv.refl _) (Equiv.refl _))
    (hT' : SameGaloisType (B.jointT' u z) (B.jointUH u z) (Equiv.refl _) (Equiv.refl _)) :
    W.DiagramEq (X := F.Tt) (Y := B.UH) (B.jointT u z).val (B.jointUH u z).val ∧
      W.DiagramEq (X := F.Tt') (Y := B.UH) (B.jointT' u z).val (B.jointUH u z).val := by
  sorry

end
end AEC
