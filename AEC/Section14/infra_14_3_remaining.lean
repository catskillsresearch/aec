module

public import AEC.Section14.ResultsSupport

/-!
# Hole tip `infra_14_3_remaining`

Single open tip: this module ends with the hole theorem.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Remaining hole extracted from `infra_14_3_assemble`: tip-only `sorry` upstream of assemble. -/
theorem infra_14_3_remaining (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) :
    ∃ γ : Cardinal.{u}, aleph0 ≤ γ ∧
      ∀ {n : ℕ} {L : Set (Finset (Fin n))}, Admissible n L →
      ∀ (A : CardinalAssignment n L γ)
        (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
        (∀ s (hs : s ∈ L), X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s) →
        ∀ h : PrescribedBoundaryIso K X Y, h.IsPointed PX PY →
          ∃ e : (X.vertex Finset.univ).carrier ≃[K.τ] (Y.vertex Finset.univ).carrier,
            K.Strong e.toEmbedding ∧
            (∀ a, e (PX.copy Finset.univ a) = PY.copy Finset.univ a) ∧
            ∀ (s : Finset (Fin n)) (hs : s ≠ Finset.univ) (x : (X.vertex s).carrier),
              e (X.le (Finset.subset_univ s) x) =
                Y.le (Finset.subset_univ s) (h.onFace s hs x) := by
  sorry

end
end AEC
