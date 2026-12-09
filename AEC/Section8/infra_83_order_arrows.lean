module

public import AEC.Section8.Lemma83GeneralBundle

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: AEC/Section8/text.md:42
- step: Order embeddings give the componentwise arrows of Definition 8.1, also between such levels.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Lemma 8.3, second sentence (aec.tex 3339): "Order embeddings give the componentwise arrows of
Definition 8.1, also between such levels." Transport `F^b(f)` along the presentations: componentwise
strong embeddings preserving the specified maps (`Section8Arrows`, 3301), commuting with the
inclusions and carrying the mark (`Lemma83Values`).
REPAIR OF STUB DECOMPOSITION (Dec 8 night; not of the paper): new stub, clause (2) of
`Lemma83Conclusion` from the values bundle. -/
theorem infra_83_order_arrows {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hiso : P.CommutesWithIso)
    (F : TermTemplate K S.doubled) (T : Set Cardinal.{u})
    (val : (I : Type u) → [LinearOrder I] → [WellFoundedLT I] → [Nonempty I] →
        #I ∈ T → MarkedPair K S W P)
    (eX : (I : Type u) → [LinearOrder I] → [WellFoundedLT I] → [Nonempty I] →
        (hI : #I ∈ T) → ∀ v, ((F.present I).obj (Sum.inl v)).carrier ≃[K.τ]
          ((W.asSystem (val I hI).hμ (val I hI).X).obj v).carrier)
    (eY : (I : Type u) → [LinearOrder I] → [WellFoundedLT I] → [Nonempty I] →
        (hI : #I ∈ T) → ∀ v, ((F.present I).obj (Sum.inr v)).carrier ≃[K.τ]
          ((W.asSystem (val I hI).hμ (val I hI).Y).obj v).carrier)
    (hV : Lemma83Values W P F T val eX eY) :
    ∀ (I J : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
        [LinearOrder J] [WellFoundedLT J] [Nonempty J] (f : I ↪o J)
        (hI : #I ∈ T) (hJ : #J ∈ T),
      ∃ arr : MarkedArrow K S W P (val I hI) (val J hJ),
        (∀ v x, arr.onX.onVertex v (eX I hI v x) =
          eX J hJ v ((F.onOrder f).onVertex (Sum.inl v) x)) ∧
        (∀ v x, arr.onY.onVertex v (eY I hI v x) =
          eY J hJ v ((F.onOrder f).onVertex (Sum.inr v) x)) := by
  sorry

end
end AEC
