module

public import AEC.Section8.Lemma84Layout
public import AEC.Section7.RelativeIsolation

/-!
- result: Lemma 8.4, internal lemma
- source: aec.tex:3412
- step: the image of an isolated joint under U ≃ U' is isolated over A.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- REPAIR OF STUB DECOMPOSITION (aec.tex 3412 "each bounded tuple of U, together with b,
is isolated over A", and 3413 "The argument applies both to (8) and to the specified image
inside T'"). `F.iso` is the specified isomorphism `U ≃ U'` over `A` (`MarkedArrow.comm`
and `hfix`). Isolation of `(b, u)` in `U` passes to the image lists `iso.onY.mapOcc`
in `U'`. This is only the isolation, not the mixed free lift. -/
theorem infra_84_iso_isolated {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    (F : Infra84Frame W P)
    {ι : Type u} (u : ι → Occurrence K S (W.asSystem F.M.hμ F.M.Y))
    (_hu : #ι < F.ν)
    (hiso : IsRelativelyIsolated (uIdx := F.M.bIdx) (cIdx := ι)
      (asTuple F.M.incl F.M.incl_arrow (seqJoint F.M.b u))
      (Equiv.refl (F.M.bIdx ⊕ ι))) :
    IsRelativelyIsolated (uIdx := F.M.bIdx) (cIdx := ι)
      (asTuple F.M'.incl F.M'.incl_arrow
        (seqJoint (fun j => F.iso.onY.mapOcc (F.M.b j))
          (fun i => F.iso.onY.mapOcc (u i))))
      (Equiv.refl (F.M.bIdx ⊕ ι)) := by
  sorry

end
end AEC
