module

public import AEC.Section8.Lemma84Layout
public import AEC.Section7.GeneralIsolation
public import AEC.Section6.infra_freeLift_push_tgt

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: aec.tex:3412
- step: The marginal of b over A_{H'} is the free lift of b/A.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- interpretation (aec.tex 3412 "the marginal of b over A_{H'} is the prescribed free
extension"). The free-lift witness for `b` over `A` is the mark. `infra_freeLift_push_tgt`
pushes it along `layU` at `M.μ` (`hM` gives `q.ν = M.μ`). The push keeps the base `A`.
`hglue` (`M.incl ≫ layU = aAH ≫ layA`) is `congrArg` on the whole inclusion, so the pushed
tuple is the marginal read back along `aAH`. The Lean majority clause does not read the
query, so the length-zero sequence of the mark travels with the push. `hpack`, `hready`,
amalgamation, and the bounds are the standing data of `lemma_8_4`. -/
theorem infra_84_joint_U_marg {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    (hpack : IsWorkingPackage W) {F : Infra84Frame W P} (B : Infra84Built F)
    (hready : Infra84Ready W W.eligible F.T)
    (hap : General.AmalgamationAt W F.M.hμ)
    (hidx : #F.M.bIdx < F.M.μ) (hbig : ℵ₀ < F.M.μ) :
    IsFreeLift
      (asTuple F.M.incl F.M.incl_arrow F.M.b)
      (⟨F.M.μ, F.M.hμ, B.UH, B.layA, B.hlayA, F.M.bIdx,
          fun j => B.layU.mapOcc (F.M.b j)⟩ : TupleOver K S W B.base.hμ B.AH)
      B.aAH B.haAH (Equiv.refl F.M.bIdx) := by
  classical
  let mark := asTuple F.M.incl F.M.incl_arrow F.M.b
  let idA := SystemArrow.refl (W.asSystem F.M.hμ F.M.X)
  have hidA : W.permitted (X := F.M.X) (Y := F.M.X) idA :=
    W.structural_iso _ _ _ (W.isStructIso_refl _)
  have hY : W.permitted (X := F.M.Y) (Y := F.M.Y)
      (SystemArrow.refl (W.asSystem F.M.hμ F.M.Y)) :=
    W.structural_iso _ _ _ (W.isStructIso_refl _)
  have hSelf : SameGaloisType mark (mark.restrict idA hidA)
      (Equiv.refl F.M.bIdx) (Equiv.refl F.M.bIdx) := by
    refine ⟨F.M.μ, F.M.hμ, F.M.Y, SystemArrow.refl _, SystemArrow.refl _, hY, hY, ?_, ?_⟩
    · intro v
      dsimp only [mark, idA, TupleOver.restrict, SystemArrow.comp, SystemArrow.refl]
      exact (Language.Embedding.comp_refl _).trans (Language.Embedding.comp_refl _).symm
    · intro i
      simp only [Equiv.refl_symm, Equiv.refl_apply, SystemArrow.refl, SystemArrow.mapOcc,
        TupleOver.restrict, Language.Embedding.refl_apply]
      rfl
  let I0 : ApproximationSequence mark :=
    { τ := 0
      κIndex := PEmpty.{u + 1}
      family := fun i => i.elim
      concat_bounded := by
        rw [Cardinal.mk_prod]
        have hempty : #(PEmpty.{u + 1}) = 0 := Cardinal.mk_eq_zero_iff.mpr ⟨PEmpty.elim⟩
        rw [hempty, Cardinal.lift_zero, zero_mul]
        exact Cardinal.aleph0_pos.trans hbig
      few_exceptions := by
        intro ι Z hι
        have hempty : IsEmpty {i : PEmpty.{u + 1} //
            ¬ W.DiagramEq (X := mark.host) (Y := F.M.X) (typeJoint Z) (seqJoint (i.elim) Z)} :=
          ⟨fun s => s.1.elim⟩
        exact (Cardinal.mk_eq_zero_iff.mpr hempty).trans_le bot_le }
  have hτ : I0.τ < F.M.μ := Cardinal.aleph0_pos.trans hbig
  have hmaj : ∀ {ι : Type u} (Z : ι → Occurrence K S (W.asSystem F.M.hμ F.M.X)),
      #ι ≤ I0.τ →
      ∃ (Z0 : ι → Occurrence K S (W.asSystem F.M.hμ F.M.X))
        (xs : F.M.bIdx ⊕ ι → Occurrence K S (W.asSystem F.M.hμ F.M.Y)),
        IsMajorityValue I0 Z0 mark.hν mark.host xs := by
    intro ι Z hι
    haveI : IsEmpty ι := Cardinal.mk_eq_zero_iff.mp (le_antisymm hι bot_le)
    refine ⟨fun i => IsEmpty.elim ‹IsEmpty ι› i, fun t =>
      match t with
      | Sum.inl j => mark.val j
      | Sum.inr i => IsEmpty.elim ‹IsEmpty ι› i, ?_⟩
    unfold IsMajorityValue
    have hempty : IsEmpty {i : I0.κIndex //
        ¬ W.DiagramEq (X := F.M.X) (Y := mark.host)
          (seqJoint (I0.family i) (fun i => IsEmpty.elim ‹IsEmpty ι› i))
          (fun t => match t with
            | Sum.inl j => mark.val j
            | Sum.inr i => IsEmpty.elim ‹IsEmpty ι› i)} := ⟨fun s => s.1.elim⟩
    exact (Cardinal.mk_eq_zero_iff.mpr hempty).trans_le bot_le
  have hPush := infra_freeLift_push_tgt (W := W) hpack idA hidA (Equiv.refl F.M.bIdx)
    hSelf I0 hmaj B.layU B.hlayU hap rfl (le_refl _) hidx hidx hτ hτ
  rcases hPush with ⟨hGal, _, _⟩
  rcases hGal with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, hv⟩
  refine ⟨⟨ρ, hρ, top, f1, f2, hf1, hf2, ?_, ?_⟩, I0, ?_⟩
  · intro v
    have hc' := hc v
    have hdrop : (idA.comp (SystemArrow.comp F.M.incl B.layU)).onVertex v =
        (SystemArrow.comp F.M.incl B.layU).onVertex v := by
      dsimp only [idA, SystemArrow.comp, SystemArrow.refl]
      exact Language.Embedding.comp_refl _
    have hglue := congrArg (fun g => g.onVertex v) B.hglue
    have hinc : (idA.comp (SystemArrow.comp F.M.incl B.layU)).onVertex v =
        (SystemArrow.comp B.aAH B.layA).onVertex v :=
      hdrop.trans hglue
    refine hc'.trans (congrArg (fun emb => (f2.onVertex v).comp emb) hinc)
  · intro i
    exact hv i
  · intro ι Z hι
    haveI : IsEmpty ι := Cardinal.mk_eq_zero_iff.mp (le_antisymm hι bot_le)
    refine ⟨fun i => IsEmpty.elim ‹IsEmpty ι› i, fun t =>
      match t with
      | Sum.inl j => B.layU.mapOcc (F.M.b j)
      | Sum.inr i => IsEmpty.elim ‹IsEmpty ι› i, ?_⟩
    unfold IsMajorityValue
    have hempty : IsEmpty {i : I0.κIndex // ¬ W.DiagramEq (X := F.M.X) (Y := B.UH)
        (seqJoint (I0.family i) (fun i => IsEmpty.elim ‹IsEmpty ι› i))
        (fun t => match t with
          | Sum.inl j => B.layU.mapOcc (F.M.b j)
          | Sum.inr i => IsEmpty.elim ‹IsEmpty ι› i)} := ⟨fun s => s.1.elim⟩
    exact (Cardinal.mk_eq_zero_iff.mpr hempty).trans_le bot_le

end
end AEC
