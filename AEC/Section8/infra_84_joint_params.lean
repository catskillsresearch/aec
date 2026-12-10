module

public import AEC.Section8.Lemma84Layout
public import AEC.Section8.infra_84_joint_U
public import AEC.Section8.infra_84_joint_restrict

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: aec.tex:3413
- step: Equal types over A_{H'} give equal joint types with a tuple of A_{H'}.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (aec.tex 3413): "It includes equalities between the two parts of the layout."
Equal Galois types of `(b, u)` over `A_{H'}`, one read in `T` and one in `U_{H'}`, give equal
types of the joint with any bounded tuple `z` of `A_{H'}`. -/
theorem infra_84_joint_params {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {F : Infra84Frame W P} (B : Infra84Built F)
    {ι : Type u} (u : ι → Occurrence K S (W.asSystem F.M.hμ F.M.Y))
    (hu : #ι < F.ν)
    {β : Type u} (z : β → Occurrence K S (W.asSystem B.base.hμ B.AH))
    (hz : #β < F.ν)
    (hTU : SameGaloisType
      ((⟨F.μ, F.hμ, F.Tt, F.cT, F.hcT, F.M.bIdx ⊕ ι,
        Sum.elim (fun j => F.uT.mapOcc (F.M.b j)) (fun i => F.uT.mapOcc (u i))⟩ :
        TupleOver K S W F.hμ F.C).restrict B.jAH B.hjAH)
      (⟨F.M.μ, F.M.hμ, B.UH, B.layA, B.hlayA, F.M.bIdx ⊕ ι,
        Sum.elim (fun j => B.layU.mapOcc (F.M.b j)) (fun i => B.layU.mapOcc (u i))⟩ :
        TupleOver K S W B.base.hμ B.AH)
      (Equiv.refl _) (Equiv.refl _)) :
    SameGaloisType (B.jointT u z) (B.jointUH u z) (Equiv.refl _) (Equiv.refl _) := by
  classical
  rcases hTU with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩
  refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, ?_⟩
  intro i
  cases i with
  | inl s =>
      cases s with
      | inl a => exact hval (Sum.inr a)
      | inr j => exact hval (Sum.inl j)
  | inr k =>
      have hpush := DFunLike.congr_fun (hcomm (z k).1) (z k).2
      simp only [Infra84Built.jointT, Infra84Built.jointUH, SystemArrow.comp,
        SystemArrow.mapOcc, Language.Embedding.comp_apply, Equiv.refl_symm, Equiv.refl_apply]
        at hpush ⊢
      exact Sigma.ext rfl (heq_of_eq hpush)

/-- The same joint, read in `T'` through `U ≃ U'`. -/
theorem infra_84_joint_params_prime {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {F : Infra84Frame W P} (B : Infra84Built F)
    {ι : Type u} (u : ι → Occurrence K S (W.asSystem F.M.hμ F.M.Y))
    (hu : #ι < F.ν)
    {β : Type u} (z : β → Occurrence K S (W.asSystem B.base.hμ B.AH))
    (hz : #β < F.ν)
    (hTU : SameGaloisType
      ((⟨F.μ, F.hμ, F.Tt', F.cT', F.hcT', F.M.bIdx ⊕ ι,
        Sum.elim (fun j => F.uT'.mapOcc (F.iso.onY.mapOcc (F.M.b j)))
          (fun i => F.uT'.mapOcc (F.iso.onY.mapOcc (u i)))⟩ :
        TupleOver K S W F.hμ F.C).restrict B.jAH B.hjAH)
      (⟨F.M.μ, F.M.hμ, B.UH, B.layA, B.hlayA, F.M.bIdx ⊕ ι,
        Sum.elim (fun j => B.layU.mapOcc (F.M.b j)) (fun i => B.layU.mapOcc (u i))⟩ :
        TupleOver K S W B.base.hμ B.AH)
      (Equiv.refl _) (Equiv.refl _)) :
    SameGaloisType (B.jointT' u z) (B.jointUH u z) (Equiv.refl _) (Equiv.refl _) := by
  classical
  rcases hTU with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩
  refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, ?_⟩
  intro i
  cases i with
  | inl s =>
      cases s with
      | inl a => exact hval (Sum.inr a)
      | inr j => exact hval (Sum.inl j)
  | inr k =>
      have hpush := DFunLike.congr_fun (hcomm (z k).1) (z k).2
      simp only [Infra84Built.jointT', Infra84Built.jointUH, SystemArrow.comp,
        SystemArrow.mapOcc, Language.Embedding.comp_apply, Equiv.refl_symm, Equiv.refl_apply]
        at hpush ⊢
      exact Sigma.ext rfl (heq_of_eq hpush)

end
end AEC
