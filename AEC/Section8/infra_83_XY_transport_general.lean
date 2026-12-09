module

public import AEC.Section8.Lemma83GeneralCharts

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: AEC/Section8/text.md:42
- step: the inclusions X_H → Y_H → L_H on the values of the old template.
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

/-- English (Lemma 8.3 proof, 3364-3368): "The evaluation and representation functions give both
directions of generation: X_H = F(J_H), Y_H ≃ F(Z_H), L_H = F(J_H + W_H). Representation equalities
concern fixed finite tuples of terms and therefore hold in actual homogeneous samples. ... The
vertex LS witnesses prove X_H → Y_H → L_H componentwise strong over X_H → L_H." The any-scheme
form of `infra_83_XY_incl_transport`.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): leaf of `infra_83_eval_template_general`.
interpretation: the transports are stated on every nonempty order (a template is defined on all
of them, Definition 5.2); they are term-defined, so the witness covers apply on any order. -/
theorem infra_83_XY_transport_general (Hc : Hulls83G SL) : Nonempty (XYTrans83G Hc) := by
  sorry

end Charts83G
end AEC
