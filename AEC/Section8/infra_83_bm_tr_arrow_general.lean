module

public import AEC.Section8.BAMatch83

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: AEC/Section8/text.md:42
- step: the host-order arrow induced by a chart embedding.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3382): "The host-order embedding identifies u with u_* and
embeds X_H into X." Substitution of positions along an order embedding of the chart
(aec.tex 2103 "Substitution of positions along an order embedding induces an arrow") is a system
arrow of the presentations `F(α) → F(β)`, read through the identifications `eX`, `eY` by
`transport83`. One statement for `X_H → X` (`φJ`, `genX`, `eJ`) and for `L_H → L`
(`lexSumEmb83 φJ φW`, `genL`, `eL`).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): piece of `infra_83_bm_toA_general`. -/
theorem infra_83_bm_tr_arrow_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S)
    {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    (X : W.Object μ hμ) (Y : W.Object ν hν)
    {α β : Type u} [LinearOrder α] [Nonempty α] [LinearOrder β] [Nonempty β] (φ : α ↪o β)
    (eX : ∀ v, ((W.template.present α).obj v).carrier ≃[K.τ]
      ((W.asSystem hμ X).obj v).carrier)
    (eY : ∀ v, ((W.template.present β).obj v).carrier ≃[K.τ]
      ((W.asSystem hν Y).obj v).carrier) :
    ∃ f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν Y),
      ∀ v x, f.onVertex v (eX v x) =
        eY v ((W.template.onOrder φ).onVertex v x) := by
  sorry

end
end AEC
