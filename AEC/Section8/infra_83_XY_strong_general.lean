module

public import AEC.Section8.Lemma83GeneralXY

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: AEC/Section8/text.md:42
- step: the transports are strong.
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

/-- English (Lemma 8.3 proof, 3368-3370): "The vertex LS witnesses prove X_H → Y_H → L_H
componentwise strong over X_H → L_H. ... Each witness model is an isomorphic copy of its sample
model, and the full component map is a directed union of these strong maps."
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): piece of `infra_83_XY_transport_general`. -/
theorem infra_83_XY_strong_general (Hc : Hulls83G SL) (ι : XYιT Hc) (lam : XYlamT Hc)
    (hι : IsXYι Hc ι) (hlam : IsXYlam Hc lam) :
    (∀ (I : Type u) [LinearOrder I] [Nonempty I] v, K.Strong (ι I v)) ∧
      ∀ (I : Type u) [LinearOrder I] [Nonempty I] v, K.Strong (lam I v) := by
  sorry

end Charts83G
end AEC
