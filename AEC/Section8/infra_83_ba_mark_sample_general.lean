module

public import AEC.Section8.TiedAlongGeneral
public import AEC.Section8.BAMatch83

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: AEC/Section8/text.md:42
- step: the sample mark realizes p_X, read back along toA.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Definition 8.1, aec.tex 3303): "for every arrow X → X', including an arrow between
eligible levels, p_{X'} is the free extension of p_X, after identifying the base by that arrow."
The sample is a marked pair, so its mark realizes `P.assign` (`MarkedPair.realizes`). Read through
`σ : bIdx ≃ M.bIdx` and restricted along `toA`, that is the type of `u_*` over `X_H`. -/
theorem infra_83_ba_mark_sample_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ D.T)
    {M : Type u} [SL.L.Structure M] (E : ExpWit83 SL.toSampleLangData83G DD M)
    (toA : SystemArrow K S (W.asSystem (D.hT.1 hI) (D.X I hI))
      (W.asSystem E.Sm.M.hμ E.Sm.M.X))
    (htoA : W.permitted (X := D.X I hI) (Y := E.Sm.M.X) toA)
    (σ : D.bIdx I hI ≃ E.Sm.M.bIdx) :
    SameGaloisType
      ((asTuple E.Sm.M.incl E.Sm.M.incl_arrow (fun k => E.Sm.M.b (σ k))).restrict toA htoA)
      ((P.assign E.Sm.M.hμ E.Sm.M.X).restrict toA htoA)
      (σ.trans E.Sm.M.realEq) (Equiv.refl _) := by
  sorry

end
end AEC
