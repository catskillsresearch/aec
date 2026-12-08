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
  sorry

end
end AEC
