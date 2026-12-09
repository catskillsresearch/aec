module

public import AEC.Section8.Lemma84Layout
public import AEC.Section8.infra_84_joint_C

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: aec.tex:3412
- step: Restrict the free lift over C along A_{H'} → C.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (aec.tex 3412) read with the factorization `A → A_{H'} → C`. A mixed tied-free
extension over `C` restricts along `A_{H'} → C` to a same-level tied-free extension over
`A_{H'}`. The single-model form of this restriction is `infra_72_tiedFree_restrict_factor`. -/
theorem infra_84_joint_restrict {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {F : Infra84Frame W P} (B : Infra84Built F)
    {ι : Type u} (u : ι → Occurrence K S (W.asSystem F.M.hμ F.M.Y))
    (hu : #ι < F.ν)
    (hC : General.IsTiedFreeMixed F.aC
      (asTuple F.M.incl F.M.incl_arrow (seqJoint F.M.b u))
      (⟨F.μ, F.hμ, F.Tt, F.cT, F.hcT, F.M.bIdx ⊕ ι,
        Sum.elim (fun j => F.uT.mapOcc (F.M.b j)) (fun i => F.uT.mapOcc (u i))⟩ :
        TupleOver K S W F.hμ F.C)
      (Equiv.refl (F.M.bIdx ⊕ ι)))
    (hfact : SystemArrow.comp B.aAH B.jAH = F.aC) :
    General.IsTiedFree B.aAH
      (asTuple F.M.incl F.M.incl_arrow (seqJoint F.M.b u))
      ((⟨F.μ, F.hμ, F.Tt, F.cT, F.hcT, F.M.bIdx ⊕ ι,
        Sum.elim (fun j => F.uT.mapOcc (F.M.b j)) (fun i => F.uT.mapOcc (u i))⟩ :
        TupleOver K S W F.hμ F.C).restrict B.jAH B.hjAH)
      (Equiv.refl (F.M.bIdx ⊕ ι)) := by
  sorry

end
end AEC
