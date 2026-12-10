module

public import AEC.Section8.Lemma84Layout
public import AEC.Section8.infra_84_iso_over_A
public import AEC.Section8.infra_84_built_marg

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: aec.tex:3413
- step: The same joint type inside T', through U ≃ U'.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (aec.tex 3413): "The argument applies both to (8) and to the specified image inside
T'." REPAIR OF STUB DECOMPOSITION (aec.tex 2710 "There is a specified actual type p_B over B,
called its free lift"). The image joint is the same assembly as `infra_84_joint_T`, through
`F.iso` and `infra_84_iso_isolated`. `infra_84_T_section` puts the `T'` reading at
`B.base.μ`. `F.ready.unique` identifies that section with the layout tuple, both hosted at
the base level, and `infra_79s_trans_at` carries the equality back to `Tt'`. `hTA` is the
hypothesis already on `infra_84_built`. One `SameGaloisType` for `T'`. -/
theorem infra_84_joint_Tprime {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    (_hpack : IsWorkingPackage W) (hTA : P.TiedAlongGeneral)
    {F : Infra84Frame W P} (B : Infra84Built F)
    (_hmarg : Infra84Marg B) {ι : Type u} (u : ι → Occurrence K S (W.asSystem F.M.hμ F.M.Y))
    (hu : #ι < F.ν)
    (_hiso : IsRelativelyIsolated (uIdx := F.M.bIdx) (cIdx := ι)
      (asTuple F.M.incl F.M.incl_arrow (seqJoint F.M.b u)) (Equiv.refl (F.M.bIdx ⊕ ι)))
    {β : Type u} (z : β → Occurrence K S (W.asSystem B.base.hμ B.AH)) (hz : #β < F.ν) :
    SameGaloisType (B.jointT' u z) (B.jointUH u z) (Equiv.refl _) (Equiv.refl _) := by
  sorry

end
end AEC
