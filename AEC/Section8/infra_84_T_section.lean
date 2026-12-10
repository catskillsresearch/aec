module

public import AEC.Section8.Lemma84Layout
public import AEC.Section8.infra_84_cor67_general

/-!
- result: Lemma 8.4, internal lemma
- source: aec.tex:2802
- step: the T reading, hosted at the larger level, has a section at the level of A_{H'}.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- REPAIR OF STUB DECOMPOSITION (aec.tex 2802 "A type over an object at a smaller eligible
level is computed in a section of that level; Corollary 6.7 makes this independent of the
section"; aec.tex 3412 "Lemma 7.2 determines its joint type"). The reading of `(b, u)` in
`Tt` over `A_{H'}` is hosted at `F.μ`. A tuple over the same base, hosted at an object of
level `B.base.μ` (`F.M.μ` by `B.hlev'`), has the same Galois type. `F.ready.h67` is
Corollary 6.7 (`infra_84_cor67_general`). The second conjunct is the `T'` reading through
`iso`. Not the joint with a tuple `z`. -/
theorem infra_84_T_section {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    (hpack : IsWorkingPackage W) {F : Infra84Frame W P} (B : Infra84Built F)
    {ι : Type u} (u : ι → Occurrence K S (W.asSystem F.M.hμ F.M.Y))
    (_hu : #ι < F.ν) :
    let qT :=
      (⟨F.μ, F.hμ, F.Tt, F.cT, F.hcT, F.M.bIdx ⊕ ι,
          Sum.elim (fun j => F.uT.mapOcc (F.M.b j)) (fun i => F.uT.mapOcc (u i))⟩ :
        TupleOver K S W F.hμ F.C).restrict B.jAH B.hjAH
    let qT' :=
      (⟨F.μ, F.hμ, F.Tt', F.cT', F.hcT', F.M.bIdx ⊕ ι,
          Sum.elim (fun j => F.uT'.mapOcc (F.iso.onY.mapOcc (F.M.b j)))
            (fun i => F.uT'.mapOcc (F.iso.onY.mapOcc (u i)))⟩ :
        TupleOver K S W F.hμ F.C).restrict B.jAH B.hjAH
    ∃ (hostS hostS' : W.Object B.base.μ B.base.hμ)
      (incl : SystemArrow K S (W.asSystem B.base.hμ B.AH) (W.asSystem B.base.hμ hostS))
      (incl' : SystemArrow K S (W.asSystem B.base.hμ B.AH) (W.asSystem B.base.hμ hostS'))
      (hincl : W.permitted (X := B.AH) (Y := hostS) incl)
      (hincl' : W.permitted (X := B.AH) (Y := hostS') incl')
      (val : (F.M.bIdx ⊕ ι) → Occurrence K S (W.asSystem B.base.hμ hostS))
      (val' : (F.M.bIdx ⊕ ι) → Occurrence K S (W.asSystem B.base.hμ hostS')),
      SameGaloisType qT
        (⟨B.base.μ, B.base.hμ, hostS, incl, hincl, F.M.bIdx ⊕ ι, val⟩ :
          TupleOver K S W B.base.hμ B.AH)
        (Equiv.refl (F.M.bIdx ⊕ ι)) (Equiv.refl (F.M.bIdx ⊕ ι)) ∧
      SameGaloisType qT'
        (⟨B.base.μ, B.base.hμ, hostS', incl', hincl', F.M.bIdx ⊕ ι, val'⟩ :
          TupleOver K S W B.base.hμ B.AH)
        (Equiv.refl (F.M.bIdx ⊕ ι)) (Equiv.refl (F.M.bIdx ⊕ ι)) := by
  sorry

end
end AEC
