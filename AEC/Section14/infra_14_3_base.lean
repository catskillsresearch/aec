module

public import AEC.Section14.ResultsSupport

/-!
For κ = γ all pieces have size γ, so Theorem 12.2 applies at the chosen common level.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_3_base (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) :
    ∃ γ : Cardinal.{u}, aleph0 ≤ γ ∧
      ∀ {n : ℕ} {L : Set (Finset (Fin n))} (_hL : Admissible n L)
        (A : CardinalAssignment n L γ)
        (_hconst : ∀ s, s ∈ L → A.kappa s = γ)
        (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
        (_hassign : ∀ s (hs : s ∈ L),
          X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s)
        (h : PrescribedBoundaryIso K X Y), h.IsPointed PX PY →
          BoundaryExtendsToTop PX PY h := by
  classical
  -- One threshold per shape, by induction on the number of axes.
  have allk : ∀ k {L : Set (Finset (Fin k))}, Admissible k L →
      ∃ θ : Cardinal.{u}, ∀ μ, θ ≤ μ → ExactBoundaryLiftingAt D k L μ := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k IH =>
      intro L hL
      obtain ⟨θ, hθ⟩ := infra_12_2_step K D hD k
        (fun m hm L' hL' => by
          obtain ⟨θm, hθm⟩ := IH m hm hL'
          refine ⟨Set.Ici θm, ?_, fun μ hμ => hθm μ (by simpa [Set.mem_Ici] using hμ)⟩
          intro κ
          refine ⟨κ ⊔ θm, ?_, ?_⟩
          · exact le_sup_left (a := κ) (b := θm)
          · rw [Set.mem_Ici]
            exact le_sup_right (a := κ) (b := θm))
        hL
      exact ⟨θ, hθ⟩
  let θn (k : ℕ) : Cardinal.{u} :=
    ⨆ F : Finset (Finset (Fin k)),
      if h : Admissible k (↑F : Set (Finset (Fin k))) then
        Classical.choose (allk k h) else 0
  let γ : Cardinal.{u} := ℵ₀ ⊔ ⨆ k : ℕ, θn k
  have hγ : ℵ₀ ≤ γ := le_sup_left
  refine ⟨γ, hγ, ?_⟩
  intro n L hL A hconst X Y PX PY hassign h hpt
  have hθ : Classical.choose (allk n hL) ≤ γ := by
    have hF : ∃ F : Finset (Finset (Fin n)), (↑F : Set (Finset (Fin n))) = L :=
      ⟨L.toFinset, by simp⟩
    obtain ⟨F, hFL⟩ := hF
    have hAd : Admissible n (↑F) := by simpa [hFL] using hL
    have hle : Classical.choose (allk n hAd) ≤ θn n := by
      have hmem : Classical.choose (allk n hAd) ≤
          (if h : Admissible n (↑F) then Classical.choose (allk n h) else 0) := by
        simp [hAd]
      exact hmem.trans (le_ciSup (f := fun F : Finset (Finset (Fin n)) =>
        if h : Admissible n (↑F) then Classical.choose (allk n h) else 0)
        Cardinal.bddAbove_of_small F)
    have hθn : θn n ≤ γ := le_sup_right.trans' (le_ciSup Cardinal.bddAbove_of_small n)
    -- choose_spec is the same θ only for the same proof hL, not hAd
    exact (le_of_eq (by
      have : Classical.choose (allk n hL) = Classical.choose (allk n hAd) := by
        subst hFL
        rfl
      exact this)).trans (hle.trans hθn)
  have hlift := Classical.choose_spec (allk n hL) γ hθ
  let X' : GeometricSystem K n L := { X with level := γ }
  let Y' : GeometricSystem K n L := { Y with level := γ }
  have hUX : X'.UniformAt γ := by
    refine ⟨rfl, ?_⟩
    intro s hs
    rw [(hassign s hs).1, hconst s hs]
  have hUY : Y'.UniformAt γ := by
    refine ⟨rfl, ?_⟩
    intro s hs
    rw [(hassign s hs).2, hconst s hs]
  let PX' : X'.IsPointed D :=
    { copy := PX.copy
      copy_strong := PX.copy_strong
      copy_delta := PX.copy_delta
      copy_comm := PX.copy_comm
      inP_eq := PX.inP_eq
      indep_eq := PX.indep_eq
      piece_disjoint := PX.piece_disjoint
      piece_indep := PX.piece_indep }
  let PY' : Y'.IsPointed D :=
    { copy := PY.copy
      copy_strong := PY.copy_strong
      copy_delta := PY.copy_delta
      copy_comm := PY.copy_comm
      inP_eq := PY.inP_eq
      indep_eq := PY.indep_eq
      piece_disjoint := PY.piece_disjoint
      piece_indep := PY.piece_indep }
  let h' : PrescribedBoundaryIso K X' Y' :=
    { onFace := h.onFace
      onFace_strong := h.onFace_strong
      comm := h.comm }
  have hpt' : h'.IsPointed PX' PY' := hpt
  obtain ⟨e, heS, heC, heF, heL⟩ := hlift X' Y' PX' PY' hUX hUY h' hpt'
  refine ⟨e Finset.univ, heS _, heC _, ?_⟩
  intro s hs x
  rw [heL s Finset.univ (Finset.subset_univ s) x, heF s hs x]

end
end AEC
