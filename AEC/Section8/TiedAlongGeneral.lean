module

public import AEC.Section8.StationaryPrescription
public import AEC.Section7.GeneralVocabulary

@[expose] public section

/-!
# Definition 8.1 with tied freeness, any working scheme

Moved here (unchanged) from `AEC/Section8/ReflectGeneral.lean` so that the same-level and
mixed-level Lemma 8.2 steps can use it (Dec 8).
-/

namespace AEC
section

universe u

open Cardinal FirstOrder

/-- **Definition 8.1, tied free extension along arrows (general `W`).** "for every arrow X → X',
including an arrow between eligible levels, p_{X'} is the free extension of p_X, after identifying
the base by that arrow", in the tied reading of `StationaryPrescription.TiedAlong` (cycle 97/98
audit), now with the general mixed tied freeness `General.IsTiedFreeMixed`. -/
def StationaryPrescription.TiedAlongGeneral {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (P : StationaryPrescription K S W) : Prop :=
  ∀ {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    (X : W.Object ν hν) (Y : W.Object μ hμ)
    (f : SystemArrow K S (W.asSystem hν X) (W.asSystem hμ Y))
    (hf : W.permitted (X := X) (Y := Y) f),
    SameGaloisType (P.assign hν X) ((P.assign hμ Y).restrict f hf)
      ((P.arity hν X).trans (P.arity hμ Y).symm) (Equiv.refl _) ∧
    General.IsTiedFreeMixed f (P.assign hν X) (P.assign hμ Y)
      ((P.arity hν X).trans (P.arity hμ Y).symm)

end
end AEC
