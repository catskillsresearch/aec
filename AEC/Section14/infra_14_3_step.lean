module

public import AEC.Section14.ResultsSupport

/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: AEC/Section14/text.md:65
- step: Suppose κ > γ and the assertion is known at every smaller maximum.
- excerpt: Proof. We induct on the cardinal $ κ = max_{s∈L} κ_{s}, $ proving the assertion simultaneously for all finite shapes and all assignments with that maximum. For κ = γ all pieces have size γ, so Theorem 12.2 applies at the chosen common level. Suppose κ > γ and the assertion is known at every smaller maximum.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_3_step (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    {γ : Cardinal.{u}} (hγ : ℵ₀ ≤ γ) (hls0 : ls K ≤ D.lam0) (hγ0 : D.lam0 < γ)
    (hγbasis : ∀ M : PointedModel K D, K.Mem M.M → γ ≤ Model.card M.M →
      ∀ Q : Set M.M.carrier,
        (∀ F : Set M.M.carrier, F.Finite → F ⊆ Q → pointIndep D M.M M.copy F) →
        {x | InPointSet D M.M M.copy x} = PointClosureOf (pointIndep D M.M M.copy) Q →
        #Q = Model.card M.M)
    {κ : Cardinal.{u}} (hκ : γ < κ)
    (ih : ∀ {n : ℕ} {L : Set (Finset (Fin n))} (_hL : Admissible n L)
      (A : CardinalAssignment n L γ)
      (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
      (_hassign : ∀ s (hs : s ∈ L),
        X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s)
      (_hbelow : ∀ s, s ∈ L → A.kappa s < κ)
      (h : PrescribedBoundaryIso K X Y), h.IsPointed PX PY →
        BoundaryExtendsToTop PX PY h) :
    ∀ {n : ℕ} {L : Set (Finset (Fin n))} (_hL : Admissible n L)
      (A : CardinalAssignment n L γ)
      (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
      (_hassign : ∀ s (hs : s ∈ L),
        X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s)
      (_hmax : ∀ s, s ∈ L → A.kappa s ≤ κ)
      (_hreach : ∃ s, s ∈ L ∧ A.kappa s = κ)
      (h : PrescribedBoundaryIso K X Y), h.IsPointed PX PY →
        BoundaryExtendsToTop PX PY h := by
  sorry

end
end AEC
