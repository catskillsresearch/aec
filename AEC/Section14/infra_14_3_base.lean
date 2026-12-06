module

public import AEC.Section14.ResultsSupport

/-!
# Hole tip `infra_14_3_base`

At the common uniform level every piece has size `γ`, so Theorem 12.2 supplies the top
isomorphism for every finite shape at once.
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
  sorry

end
end AEC
