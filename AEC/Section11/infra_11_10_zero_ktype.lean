module

public import AEC.Section11.Claim1110
public import AEC.Section10.Results

/-!
- result: Claim 11.10 (Uniqueness of finite fresh types), zero axes
- source: aec.tex:4486
- step: At zero axes this is the base-change calculation of Proposition 10.7.
- excerpt: Proof. At zero axes this is the base-change calculation of Proposition 10.7. Types in the pointed scheme over a whole pointed base are the underlying K-types: an amalgam or type identification over that base already fixes the point. All objects at the level have full P-rank by Corollary 10.10.
- reading: on zero axes a jointly fresh tuple is a list of distinct new basis elements of the
  root over `P(X_∅)`; it is independent over the whole pointed base `X_∅`, so by Proposition 10.7
  (at its sufficiently closed levels) it is a product of copies of `p^{X_∅}`; products over the
  base have one K-type. This stub states the K-type conclusion: a K-amalgam of the two roots over
  `X_∅` identifying the tuples.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_10_zero_ktype (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ T : Set Cardinal.{u}, (∀ κ : Cardinal.{u}, ∃ μ, κ ≤ μ ∧ μ ∈ T ∧ μ.IsStrongLimit) ∧
      (∀ μ ∈ T, D.lam0 < μ) ∧
      ∀ μ ∈ T, n = 0 →
      ∀ (X Y0 Y1 : GeometricSystem K n L) (PX : X.IsPointed D) (P0 : Y0.IsPointed D)
        (P1 : Y1.IsPointed D),
        X.UniformAt μ → Y0.UniformAt μ → Y1.UniformAt μ →
        ∀ (f0 : GeometricArrow K X Y0) (f1 : GeometricArrow K X Y1),
          f0.IsPointed PX P0 → f1.IsPointed PX P1 →
          ∀ (k : ℕ) (labs : Fin k → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
            (b0 : ∀ i, (Y0.vertex (labs i)).carrier)
            (b1 : ∀ i, (Y1.vertex (labs i)).carrier),
            JointlyFreshIndexed f0 labs hlabs b0 →
            JointlyFreshIndexed f1 labs hlabs b1 →
            ∃ (N : Model K.τ) (h0 : ∀ t, Language.Embedding K.τ (Y0.vertex t).carrier N.carrier)
              (h1 : ∀ t, Language.Embedding K.τ (Y1.vertex t).carrier N.carrier),
              K.Mem N ∧ (∀ t, K.Strong (h0 t)) ∧ (∀ t, K.Strong (h1 t)) ∧
              (∀ t, (h0 t).comp (f0.onVertex t) = (h1 t).comp (f1.onVertex t)) ∧
              ∀ i, h0 (labs i) (b0 i) = h1 (labs i) (b1 i) := by
  sorry

end
end AEC
