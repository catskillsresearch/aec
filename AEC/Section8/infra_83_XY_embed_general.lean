module

public import AEC.Section8.Lemma83GeneralXY

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: AEC/Section8/text.md:42
- step: the transports exist and are determined by the representations.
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

/-- English (Lemma 8.3 proof, 3364-3366): "The evaluation and representation functions give both
directions of generation: X_H = F(J_H), Y_H ≃ F(Z_H), L_H = F(J_H + W_H). Representation equalities
concern fixed finite tuples of terms and therefore hold in actual homogeneous samples." Every point
has a related image (`RelJZ`, `RelZL`: the representations exist in the witness samples), and the
related images form `τ`-embeddings (the atomic diagram of finitely many points is computed in one
witness sample, where `X → Y → L` are embeddings).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): piece of `infra_83_XY_transport_general`. -/
theorem infra_83_XY_embed_general (Hc : Hulls83G SL) :
    ∃ (ι : XYιT Hc) (lam : XYlamT Hc), IsXYι Hc ι ∧ IsXYlam Hc lam := by
  sorry

end Charts83G
end AEC
