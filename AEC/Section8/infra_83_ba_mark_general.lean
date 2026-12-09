module

public import AEC.Section8.Lemma83GeneralStages
public import AEC.Section8.TiedAlongGeneral

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: AEC/Section8/text.md:42
- step: Bounded horizontal arity: the mark realizes the prescribed type.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **The mark realizes `p_{X_H}`** (proof of Lemma 8.3, aec.tex 3379): "The host-order embedding
identifies u with u_* and embeds X_H into X. The mixed stationary prescription first shows that the
mark in Y_H realizes p_{X_H}." REPAIR OF STUB DECOMPOSITION (Dec 8 night; not of the paper): first
piece of `infra_83_bounded_arity_isolation_general`.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): the identification `realEq` is produced
here (3372 "The mixed stationary prescription first shows that the mark in Y_H realizes
p_{X_H}"), no longer a field of the evaluated template. -/
theorem infra_83_ba_mark_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalUnbounded K] (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hiso : P.CommutesWithIso)
    (hTA : P.TiedAlongGeneral) (hord : IsOrdinaryScheme W)
    (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R)
    {SL : SampleLang83G W P R} {Hc : Hulls83G SL} (D : Template83G W P R DD SL Hc)
    (hLS : D.VertexLS)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ D.T) :
    ∃ realEq : D.bIdx I hI ≃ (P.assign (D.hT.1 hI) (D.X I hI)).idx,
      SameGaloisType (asTuple (D.incl I hI) (hLS.1 I hI).1 (D.b I hI))
        (P.assign (D.hT.1 hI) (D.X I hI)) realEq (Equiv.refl _) := by
  sorry

end
end AEC
