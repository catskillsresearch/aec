module

public import AEC.Section8.infra_83_ba_mark_transport_general
public import AEC.Section8.infra_83_ba_mark_sample_general
public import AEC.Section7.infra_79s_galois_trans
public import AEC.Section6.ProductTiedScheme
public import AEC.Section8.ReflectGeneral

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: AEC/Section8/text.md:42
- step: the three Galois identifications compose.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The mark in `Y_H`, the sample mark over `toA`, and `p_{X_H}` as the free extension of `p_X`
are one type. REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): amalgamation at the sample
level is `hamR`, from aec.tex 2643 "At sufficiently closed levels, C has amalgamation" and aec.tex
3339 "on a further class of sufficiently closed eligible levels". The identifying equivalence is
built from the located `σ`, not from `hmarkC`.
interpretation (aec.tex 3379, 3303). -/
theorem infra_83_ba_mark_join_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (hpack : IsWorkingPackage W)
    (hamR : ∀ μ (hμR : μ ∈ R) (hμ : μ ∈ W.eligible), General.AmalgamationAt W hμ)
    (D : Template83G W P R DD SL Hc) (hLS : D.VertexLS)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ D.T)
    {M : Type u} [SL.L.Structure M] (E : ExpWit83 SL.toSampleLangData83G DD M)
    (toA : SystemArrow K S (W.asSystem (D.hT.1 hI) (D.X I hI))
      (W.asSystem E.Sm.M.hμ E.Sm.M.X))
    (htoA : W.permitted (X := D.X I hI) (Y := E.Sm.M.X) toA)
    (σ : D.bIdx I hI ≃ E.Sm.M.bIdx)
    (htr : SameGaloisType (asTuple (D.incl I hI) (hLS.1 I hI).1 (D.b I hI))
      (((asTuple E.Sm.M.incl E.Sm.M.incl_arrow (fun k => E.Sm.M.b (σ k))).restrict toA htoA))
      (Equiv.refl _) (Equiv.refl _))
    (hsam : SameGaloisType
      ((asTuple E.Sm.M.incl E.Sm.M.incl_arrow (fun k => E.Sm.M.b (σ k))).restrict toA htoA)
      ((P.assign E.Sm.M.hμ E.Sm.M.X).restrict toA htoA)
      (σ.trans E.Sm.M.realEq) (Equiv.refl _))
    (htie : SameGaloisType (P.assign (D.hT.1 hI) (D.X I hI))
      ((P.assign E.Sm.M.hμ E.Sm.M.X).restrict toA htoA)
      ((P.arity (D.hT.1 hI) (D.X I hI)).trans (P.arity E.Sm.M.hμ E.Sm.M.X).symm)
      (Equiv.refl _)) :
    ∃ realEq : D.bIdx I hI ≃ (P.assign (D.hT.1 hI) (D.X I hI)).idx,
      SameGaloisType (asTuple (D.incl I hI) (hLS.1 I hI).1 (D.b I hI))
        (P.assign (D.hT.1 hI) (D.X I hI)) realEq (Equiv.refl _) := by
  sorry

end
end AEC
