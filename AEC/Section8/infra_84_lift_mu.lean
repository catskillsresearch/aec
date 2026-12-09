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
the mark. The arrow already starts at `D.val H'`. `Infra84Built.hUH` identifies `B.UH` with
`(D.val H').Y`, so no further reindexing of the source is required. -/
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
  have hinf : ℵ₀ ≤ F.μ := W.eligible_infinite _ F.hμ
  have hle : F.ν ≤ F.μ := F.hνμ.le
  haveI : WellFoundedLT (lvlOrder F.μ) := inferInstance
  haveI : WellFoundedLT (stripAppend I (lvlOrder F.μ)) := inferInstance
  haveI : Nonempty (stripAppend I (lvlOrder F.μ)) :=
    stripAppend_nonempty I (lvlOrder F.μ)
  have hcard : #(stripAppend I (lvlOrder F.μ)) = F.μ := by
    change #(I ⊕ lvlOrder F.μ) = F.μ
    rw [mk_sum, lift_id, lift_id, hI, mk_lvlOrder hinf]
    exact add_eq_right hinf hle
  have hJ : #(stripAppend I (lvlOrder F.μ)) ∈ D.T := hcard.symm ▸ hμ
  refine ⟨stripAppend I (lvlOrder F.μ), inferInstance, inferInstance,
      stripAppend_nonempty I (lvlOrder F.μ), hJ, hcard, stripInl I (lvlOrder F.μ), ?_⟩
  exact @Lemma83Data.arrows K S W P D I (stripAppend I (lvlOrder F.μ))
    inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance
    (stripInl I (lvlOrder F.μ)) (hI.symm ▸ hν) hJ

end
end AEC
