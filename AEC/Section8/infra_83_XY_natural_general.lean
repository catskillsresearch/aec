module

public import AEC.Section8.Lemma83GeneralXY

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: AEC/Section8/text.md:42
- step: the transports commute with the specified maps and the order maps.
-/

@[expose] public section

namespace AEC
namespace Charts83G

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R}

/-- English (Lemma 8.3 proof, 3368-3369): "The vertex LS witnesses prove X_H → Y_H → L_H
componentwise strong over X_H → L_H. They also prove this for maps induced by order embeddings of
H, including mixed sizes." The transports are system arrows (they commute with the specified maps,
3369 "Since arrows of C are componentwise, these are underlying arrows") and are natural in `I`.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): piece of `infra_83_XY_transport_general`. -/
theorem infra_83_XY_natural_general (Hc : Hulls83G SL) (ι : XYιT Hc) (lam : XYlamT Hc)
    (hι : IsXYι Hc ι) (hlam : IsXYlam Hc lam) :
    (∀ (I : Type u) [LinearOrder I] [Nonempty I] {i j : S.Vertex} (h : S.specified i j),
      (ι I j).comp ((W.template.present (Ch Hc 0 I)).edge h) =
        ((W.template.present (Ch Hc 1 I)).edge h).comp (ι I i)) ∧
    (∀ (I : Type u) [LinearOrder I] [Nonempty I] {i j : S.Vertex} (h : S.specified i j),
      (lam I j).comp ((W.template.present (Ch Hc 1 I)).edge h) =
        ((W.template.present (Ch Hc 0 I ⊕ₗ Ch Hc 2 I)).edge h).comp (lam I i)) ∧
    ∀ (I J : Type u) [LinearOrder I] [Nonempty I] [LinearOrder J] [Nonempty J]
      (f : I ↪o J) v x,
      ι J v ((W.template.onOrder (chMap Hc 0 f)).onVertex v x) =
        (W.template.onOrder (chMap Hc 1 f)).onVertex v (ι I v x) := by
  sorry

end Charts83G
end AEC
