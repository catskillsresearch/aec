module

public import AEC.Section11.Lemma115

/-!
- result: Lemma 11.5 (Structural properties and the last-axis description), last-axis description, arrow to system: the glued system is pointed
- excerpt: aec.tex 4372 "use X and Y as the two layers"; the copies of M₀ are those of X and Y (Definition 11.1, 4332; the arrow is pointed, 4338).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The glued system is pointed, with the copies of `X` on the lower layer (aec.tex 4372). -/
theorem infra_11_5_glue_pointed (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) (μ : Cardinal.{u})
    (Q : Set (Finset (Fin n))) (hQ : Q ⊆ L) (hQu : UpwardClosed L Q)
    (X Y : GeometricSystem K n L) (hX : X.UniformAt μ) (hY : Y.UniformAt μ)
    (f : GeometricArrow K X Y) (C : ∀ s, s ∈ L → Set (Y.vertex s).carrier)
    (hC : IsPieceExtension f C) (hCQ : ∀ s (hs : s ∈ L), s ∈ Q → #(C s hs) = μ)
    (hCn : ∀ s (hs : s ∈ L), s ∉ Q → C s hs = ∅)
    (PX : X.IsPointed D) (PY : Y.IsPointed D) (hfP : f.IsPointed PX PY)
    (Z : GeometricSystem K (n + 1) (extendFamily n L Q))
    (a : ∀ s, (X.vertex s).carrier ≃[K.τ] (Z.vertex (castUp n s)).carrier)
    (b : ∀ s, (Y.vertex s).carrier ≃[K.τ] (Z.vertex (withLast n s)).carrier)
    (hZ : Z.UniformAt μ ∧
      (∀ {s t} (h : s ⊆ t) x, a t (X.le h x) = Z.le (castUp_mono h) (a s x)) ∧
      (∀ {s t} (h : s ⊆ t) y, b t (Y.le h y) = Z.le (withLast_mono h) (b s y)) ∧
      (∀ s x, b s (f.onVertex s x) = Z.layerMap hL hQ s (a s x)) ∧
      (∀ s (S : Set (X.vertex s).carrier), Z.indep (castUp n s) (a s '' S) ↔ X.indep s S) ∧
      (∀ s (S : Set (Y.vertex s).carrier), Z.indep (withLast n s) (b s '' S) ↔ Y.indep s S) ∧
      (∀ s, Z.inP (castUp n s) = a s '' X.inP s) ∧
      (∀ s, Z.inP (withLast n s) = b s '' Y.inP s) ∧
      (∀ s (hs : s ∈ L), a s '' X.piece s hs =
        Z.piece (castUp n s) (castUp_mem_extendFamily hs)) ∧
      (∀ s (hs : s ∈ L), b s '' C s hs = Z.upperComplement s hs)) :
    ∃ PZ : Z.IsPointed D, ∀ s c, a s (PX.copy s c) = PZ.copy (castUp n s) c := by
  sorry

end
end AEC
