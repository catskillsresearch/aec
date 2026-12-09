module

public import AEC.Section8.Lemma83GeneralXY

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: AEC/Section8/text.md:42
- step: the composite X_H → Y_H → L_H is F of the inclusion J_H → J_H + W_H.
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

/-- English (Lemma 8.3 proof, 3364-3368): "L_H = F(J_H + W_H) ... X_H → Y_H → L_H componentwise
strong over X_H → L_H": the composite of the transports is `F(inl)` (in the samples,
`Sample83G.overX`).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): piece of `infra_83_XY_transport_general`. -/
theorem infra_83_XY_lam_general (Hc : Hulls83G SL) (ι : XYιT Hc) (lam : XYlamT Hc)
    (hι : IsXYι Hc ι) (hlam : IsXYlam Hc lam) :
    ∀ (I : Type u) [LinearOrder I] [Nonempty I] v x,
      lam I v (ι I v x) =
        (W.template.onOrder (sumLexEmbedLeftIncl (Ch Hc 0 I) (Ch Hc 2 I))).onVertex v x := by
  sorry

end Charts83G
end AEC
