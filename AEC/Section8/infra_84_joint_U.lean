module

public import AEC.Section8.Lemma84Layout
public import AEC.Section7.GeneralPackage

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: aec.tex:3412
- step: Inside the layout, the joint with the mark is the free lift over A_{H'}.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (aec.tex 3412): inside layout (8), all at level `ν`, Lemma 7.2 gives the free lift
of `tp(b, u/A)` over `A_{H'}`. The extension is `U_H ⊆ U_{H'}` over `A → A_{H'}`, the marginal
of `b` over `A_{H'}` is the mark of `D.val H'`, and `(b, u)` is isolated over `A`. One
`IsFreeLift`, not the joint with a tuple `z` and not the reading in `T`. -/
theorem infra_84_joint_U {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    (hpack : IsWorkingPackage W) {F : Infra84Frame W P} (B : Infra84Built F)
    {ι : Type u} (u : ι → Occurrence K S (W.asSystem F.M.hμ F.M.Y))
    (hu : #ι < F.ν)
    (hiso : IsRelativelyIsolated (uIdx := F.M.bIdx) (cIdx := ι)
      (asTuple F.M.incl F.M.incl_arrow (seqJoint F.M.b u)) (Equiv.refl (F.M.bIdx ⊕ ι))) :
    IsFreeLift
      (asTuple F.M.incl F.M.incl_arrow (seqJoint F.M.b u))
      (⟨F.M.μ, F.M.hμ, B.UH, B.layA, B.hlayA, F.M.bIdx ⊕ ι,
        Sum.elim (fun j => B.layU.mapOcc (F.M.b j)) (fun i => B.layU.mapOcc (u i))⟩ :
        TupleOver K S W F.M.hμ B.AH)
      B.aAH B.haAH (Equiv.refl (F.M.bIdx ⊕ ι)) := by
  sorry

end
end AEC
