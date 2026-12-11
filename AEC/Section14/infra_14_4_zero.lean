module

public import AEC.Section14.ResultsSupport
public import AEC.Section14.infra_14_4_basis
public import AEC.Section14.infra_14_4_zero_system
public import AEC.Section10.Results

/-!
- result: Corollary 14.4 (Pointed categoricity on a tail)
- source: AEC/Section14/text.md:107
- step: On zero axes the only active piece is a basis of the whole point geometry.
- size: Its size is the model cardinality by Corollary 10.10 ("for every pointed model M with ‖M‖ > λ, |P(M)| = rk(P(M)) = ‖M‖"), so the statement carries the threshold λ.
- excerpt: Proof. On zero axes the only active piece is a basis of the whole point geometry. Its size is the model cardinality by Corollary 10.10. Apply Theorem 14.3 with the one-element cardinal assignment κ. The boundary is empty.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_4_zero (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) :
    ∃ lam : Cardinal.{u}, ∀ M : PointedModel K D, lam < Model.card M.M →
    ∃ (X : GeometricSystem K 0 ({∅} : Set (Finset (Fin 0)))) (PX : X.IsPointed D),
      X.vertex Finset.univ = M.M ∧
      HEq (PX.copy Finset.univ) M.copy ∧
      ∀ (hs : (∅ : Finset (Fin 0)) ∈ ({∅} : Set (Finset (Fin 0)))),
        X.pieceRank ∅ hs = Model.card M.M := by
  obtain ⟨lam, hlam, -, -, hrank⟩ := corollary_10_10 K D hD hD0 hls0
  refine ⟨lam, fun M hM => ?_⟩
  obtain ⟨Q, hQ, hspan⟩ := infra_14_4_basis K D hD hls0 M (hlam.trans hM).le
  obtain ⟨X, PX, hXv, hXc, hXr⟩ := infra_14_4_zero_system K D M Q hQ hspan
  exact ⟨X, PX, hXv, hXc, fun hs => (hXr hs).trans
    (hrank M (K.strong_mem_cod M.copy M.copy_strong) hM Q hQ hspan)⟩

end
end AEC
