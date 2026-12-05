module

public import AEC.Section8.MarkedPair
public import AEC.Section8.MarkedPairExistsGeneral
public import AEC.Section5.Results

@[expose] public section

/-!
# Lemma 8.2 pointed clause, general-scheme partials

English: "Necessity of the displayed type condition follows from invariance."
The → direction of the pointed iff is scheme-general and needs no Prop 7.5.
The ← direction (existence of the pair iso from the type match) still needs
Proposition 7.5 / `infra_75_iso` on the working scheme.
-/

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Necessity half of the pointed pair-isomorphism test (invariance). General `W`. -/
theorem infra_82_pointed_necessity {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    (M N : MarkedPair K S W P)
    (e : SystemArrow K S (W.asSystem M.hμ M.X) (W.asSystem N.hμ N.X))
    (he : W.permitted (X := M.X) (Y := N.X) e) (σ : M.bIdx ≃ N.bIdx)
    {ι : Type u} (t : ι → Occurrence K S (W.asSystem M.hμ M.Y))
    (t' : ι → Occurrence K S (W.asSystem N.hμ N.Y))
    (arr : MarkedArrow K S W P M N)
    (hX : arr.onX = e) (hσ : arr.markMap = σ)
    (hmap : ∀ i, arr.onY.mapOcc (t i) = t' i) :
    (∀ i (x : Occurrence K S (W.asSystem M.hμ M.X)),
        t i = M.incl.mapOcc x → t' i = N.incl.mapOcc (e.mapOcc x)) ∧
      SameGaloisType (asTuple M.incl M.incl_arrow (Sum.elim t M.b))
        (markedJointOver M N e he σ t') (Equiv.refl _) (Equiv.refl _) := by
  subst hX hσ
  have hcomm : ∀ v x, arr.onY.onVertex v (M.incl.onVertex v x) =
      N.incl.onVertex v (arr.onX.onVertex v x) := fun v x =>
    congrArg (fun f => SystemArrow.onVertex f v x) arr.comm
  refine ⟨fun i x hx => ?_, ?_⟩
  · rw [← hmap i, hx]
    exact congrArg (Sigma.mk x.1) (hcomm x.1 x.2)
  · refine ⟨N.μ, N.hμ, N.Y, arr.onY, SystemArrow.refl _, arr.onY_arrow,
      W.structural_iso _ _ _ (W.isStructIso_refl _), fun v => ?_, fun i => ?_⟩
    · apply FirstOrder.Language.Embedding.ext
      intro x
      exact hcomm v x
    · rcases i with i | j
      · exact hmap i
      · exact arr.preserves_mark j

/-- Sufficiency half of the pointed pair-isomorphism test (← direction).
Needs Prop 7.5 / `infra_75_iso` for general `W`. Tip-only upstream of
`infra_82_pointed_general`. -/
theorem infra_82_pointed_sufficiency_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    (M N : MarkedPair K S W P)
    (e : SystemArrow K S (W.asSystem M.hμ M.X) (W.asSystem N.hμ N.X))
    (he : W.permitted (X := M.X) (Y := N.X) e) (σ : M.bIdx ≃ N.bIdx)
    {ι : Type u} (t : ι → Occurrence K S (W.asSystem M.hμ M.Y))
    (t' : ι → Occurrence K S (W.asSystem N.hμ N.Y))
    (_hι : #ι < M.μ)
    (h : (∀ i (x : Occurrence K S (W.asSystem M.hμ M.X)),
            t i = M.incl.mapOcc x → t' i = N.incl.mapOcc (e.mapOcc x)) ∧
          SameGaloisType (asTuple M.incl M.incl_arrow (Sum.elim t M.b))
            (markedJointOver M N e he σ t') (Equiv.refl _) (Equiv.refl _)) :
    ∃ arr : MarkedArrow K S W P M N, arr.onX = e ∧ arr.markMap = σ ∧
      (∀ v, Function.Bijective (arr.onY.onVertex v)) ∧
      ∀ i, arr.onY.mapOcc (t i) = t' i := by
  sorry

/-- Empty / base-valued prescriptions yield marked pairs at every eligible level. -/
theorem infra_82_exists_of_empty_mark {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hempty : ∀ μ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ), IsEmpty (P.assign hμ X).idx) :
    ∃ T, ∃ hT : Tail W.eligible T,
      ∀ μ (hμ : μ ∈ T) (X : W.Object μ (Tail.mem hT hμ)),
        ∃ M : MarkedPair K S W P, M.μ = μ ∧
          ∃ e : SystemArrow K S (W.asSystem _ X) (W.asSystem _ M.X),
            W.permitted (X := X) (Y := M.X) e ∧ ∀ v, Function.Bijective (e.onVertex v) := by
  let hT : Tail W.eligible W.eligible := ⟨fun _ h => h, W.eligible_unbounded⟩
  refine ⟨W.eligible, hT, fun μ hμ X => ?_⟩
  exact infra_82_marked_pair_of_base_values W P (Tail.mem hT hμ) X
    fun i => (hempty μ (Tail.mem hT hμ) X).elim i

end
end AEC
