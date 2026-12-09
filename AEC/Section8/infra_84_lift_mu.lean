module

public import AEC.Section8.Lemma84Layout
public import AEC.Section6.infra_67s_strip_embed
public import AEC.Section5.SingleModelScheme

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: aec.tex:3369
- step: Extend H' to a well-order of size μ and take the Lemma 8.3 arrow.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (aec.tex 3369): "They also prove this for maps induced by order embeddings of H,
including mixed sizes."
REPAIR OF STUB DECOMPOSITION (not of the paper). `general_lemma_7_2` places both hosts at one
level. For the tail level `μ`, extend the well-order `H'` of size `ν` to `H' ⊕ₗ lvlOrder μ`,
which has size `μ`. The order-embedding clause of Lemma 8.3 supplies `gX : A_{H'} → A_{H''}`
and `gY : U_{H'} → U_{H''}`, a marked arrow, so the inclusions commute and the mark goes to
the mark. -/
theorem infra_84_lift_mu {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    (D : Lemma83Data W P) (F : Infra84Frame W P)
    (hν : F.ν ∈ D.T) (hμ : F.μ ∈ D.T)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I = F.ν) :
    ∃ (J : Type u) (_ : LinearOrder J) (_ : WellFoundedLT J) (_ : Nonempty J)
      (hJ : #J ∈ D.T), #J = F.μ ∧
      ∃ (f : I ↪o J)
        (step : MarkedArrow K S W P (D.val I (hI.symm ▸ hν)) (D.val J hJ)),
        (∀ v x, step.onX.onVertex v (D.eX I (hI.symm ▸ hν) v x) =
          D.eX J hJ v ((D.template.onOrder f).onVertex (Sum.inl v) x)) ∧
        ∀ v x, step.onY.onVertex v (D.eY I (hI.symm ▸ hν) v x) =
          D.eY J hJ v ((D.template.onOrder f).onVertex (Sum.inr v) x) := by
  sorry

end
end AEC
