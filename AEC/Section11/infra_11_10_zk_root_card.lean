module

public import AEC.Section11.Claim1110
public import AEC.Section10.Results

/-!
- result: Claim 11.10 (Uniqueness of finite fresh types), zero axes, step 1 (root size)
- source: aec.tex:4486
- step: All objects at the level have full P-rank by Corollary 10.10.
- excerpt: All objects at the level have full P-rank by Corollary 10.10.
- reading: on zero axes the root `Y_∅` is pointed, its point set is the closure of its single
  piece (rank `μ`), so by Corollary 10.10's rank clause (beyond its threshold) `‖Y_∅‖ = μ`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_10_zk_root_card (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) :
    ∃ lam : Cardinal.{u}, D.lam0 < lam ∧
      ∀ {L : Set (Finset (Fin 0))} (Y : GeometricSystem K 0 L) (PY : Y.IsPointed D)
        (μ : Cardinal.{u}), lam < μ → Y.UniformAt μ → Model.card (Y.vertex ∅) = μ := by
  obtain ⟨lam, hlam, -, -, hrank⟩ := corollary_10_10 K D hD hls0
  refine ⟨lam, hlam, ?_⟩
  intro L Y PY μ hlμ hU
  have hu : (∅ : Finset (Fin 0)) = Finset.univ := Finset.univ_eq_empty.symm
  have hmem : (Finset.univ : Finset (Fin 0)) ∈ L := by
    have h := Y.admissible
    rw [← hu]
    cases h
    rfl
  rw [hu]
  let M : PointedModel K D :=
    ⟨Y.vertex Finset.univ, PY.copy _, PY.copy_strong _, PY.copy_delta _⟩
  let Q : Set (Y.vertex Finset.univ).carrier :=
    {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ Finset.univ, ∃ z, z ∈ Y.piece s hs ∧ Y.le hst z = y}
  have hsL : ∀ s : Finset (Fin 0), s = Finset.univ := fun s => Subsingleton.elim _ _
  have hQ : Q = Y.le (Finset.Subset.refl _) '' Y.piece Finset.univ hmem := by
    ext y; constructor
    · rintro ⟨s, hs, hst, z, hz, rfl⟩
      obtain rfl := hsL s
      exact ⟨z, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, hmem, _, z, hz, rfl⟩
  have hQc : #Q = μ := by
    rw [hQ, Cardinal.mk_image_eq (Y.le _).injective, Y.piece_card, hU.2]
  have hQle : #Q ≤ Model.card M.M := Cardinal.mk_set_le Q
  have hcl : {x | InPointSet D M.M M.copy x} = PointClosureOf (pointIndep D M.M M.copy) Q := by
    have h1 := Y.span Finset.univ
    rw [PY.inP_eq] at h1
    have h2 : Y.indep Finset.univ = pointIndep D M.M M.copy :=
      funext fun S => propext (PY.indep_eq _ S)
    rw [h2] at h1
    exact h1
  have hind : ∀ F : Set M.M.carrier, F.Finite → F ⊆ Q → pointIndep D M.M M.copy F := by
    intro F hF hFQ
    refine PY.piece_indep F hF (fun y hy => ?_)
    obtain ⟨s, hs, hst, z, hz, rfl⟩ := hFQ hy
    exact ⟨s, hs, z, hz, rfl⟩
  have := hrank M (Y.inK _) (lt_of_lt_of_le hlμ ((le_of_eq hQc.symm).trans hQle)) Q hind hcl
  exact this.symm.trans hQc

end
end AEC
