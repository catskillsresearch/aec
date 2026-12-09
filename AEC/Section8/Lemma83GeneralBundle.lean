module

public import AEC.Section8.Lemma83StepsSupport
public import AEC.Section8.MarkedPair
public import AEC.Section5.TermTemplate

/-!
# Lemma 8.3, any scheme: the template-values bundle

Definition of what the first sentence of Lemma 8.3 asserts about a template `F^b` on a class `T`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **The values of `F^b` are marked pairs, presented by `F^b`** (Lemma 8.3, aec.tex 3339: "its
values on well-orders are objects of C^b"). Clause (1) of `Lemma83Conclusion` (edge and specified
maps carried over by the presentations), together with: the order arrow `F^b(f)` carries the mark
to the mark (Definition 8.1, 3309 "The inclusions and the mark are part of the structure. An arrow
is a commuting pair of componentwise strong embeddings taking the mark to the mark"; in the proof the
marks are named in the fixed expanded language, 3351 "Expand a sample by sorts for the orders and
charts"). REPAIR OF STUB DECOMPOSITION (Dec 8 night; not of the paper): introduced so that
`infra_83_values_general` states the first sentence of Lemma 8.3 and `infra_83_from_values` the
remaining two. -/
def Lemma83Values {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (F : TermTemplate K S.doubled) (T : Set Cardinal.{u})
    (val : (I : Type u) → [LinearOrder I] → [WellFoundedLT I] → [Nonempty I] →
        #I ∈ T → MarkedPair K S W P)
    (eX : (I : Type u) → [LinearOrder I] → [WellFoundedLT I] → [Nonempty I] →
        (hI : #I ∈ T) → ∀ v, ((F.present I).obj (Sum.inl v)).carrier ≃[K.τ]
          ((W.asSystem (val I hI).hμ (val I hI).X).obj v).carrier)
    (eY : (I : Type u) → [LinearOrder I] → [WellFoundedLT I] → [Nonempty I] →
        (hI : #I ∈ T) → ∀ v, ((F.present I).obj (Sum.inr v)).carrier ≃[K.τ]
          ((W.asSystem (val I hI).hμ (val I hI).Y).obj v).carrier) : Prop :=
  (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T),
    (val I hI).μ = #I ∧
    (∀ v x, (val I hI).incl.onVertex v (eX I hI v x) =
      eY I hI v ((F.present I).edge
        (show S.doubled.specified (Sum.inl v) (Sum.inr v) from rfl) x)) ∧
    (∀ i j (h : S.specified i j) x,
      (W.asSystem (val I hI).hμ (val I hI).X).edge h (eX I hI i x) =
        eX I hI j ((F.present I).edge
          (show S.doubled.specified (Sum.inl i) (Sum.inl j) from h) x)) ∧
    (∀ i j (h : S.specified i j) x,
      (W.asSystem (val I hI).hμ (val I hI).Y).edge h (eY I hI i x) =
        eY I hI j ((F.present I).edge
          (show S.doubled.specified (Sum.inr i) (Sum.inr j) from h) x))) ∧
  (∀ (I J : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
      [LinearOrder J] [WellFoundedLT J] [Nonempty J] (f : I ↪o J)
      (hI : #I ∈ T) (hJ : #J ∈ T),
    ∃ σ : (val I hI).bIdx ≃ (val J hJ).bIdx, ∀ k,
      (val J hJ).b (σ k) = ⟨((val I hI).b k).1, eY J hJ _
        ((F.onOrder f).onVertex (Sum.inr _) ((eY I hI _).symm ((val I hI).b k).2))⟩)

end
end AEC
