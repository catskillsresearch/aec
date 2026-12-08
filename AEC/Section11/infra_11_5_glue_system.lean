module

public import AEC.Section11.Lemma115

/-!
- result: Lemma 11.5 (Structural properties and the last-axis description), last-axis description, arrow to system: the glued system
- excerpt: aec.tex 4372 "Conversely, extend pieces of X to pieces of Y along such an arrow, give the old pieces labels s and their complements labels s ∪ {k}, and use X and Y as the two layers. The span identities give a system of shape L'."
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The glued system of shape `L'`: lower layer `X`, upper layer `Y`, old pieces at the labels `s`,
complements at the labels `s ∪ {k}`; its vertices are identified with those of `X` and `Y`
compatibly with inclusions, the arrow, independence, point sets and pieces, and it is uniform
at `µ` (aec.tex 4372). -/
theorem infra_11_5_glue_system (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) (μ : Cardinal.{u})
    (Q : Set (Finset (Fin n))) (hQ : Q ⊆ L) (hQu : UpwardClosed L Q)
    (X Y : GeometricSystem K n L) (hX : X.UniformAt μ) (hY : Y.UniformAt μ)
    (f : GeometricArrow K X Y) (C : ∀ s, s ∈ L → Set (Y.vertex s).carrier)
    (hC : IsPieceExtension f C) (hCQ : ∀ s (hs : s ∈ L), s ∈ Q → #(C s hs) = μ)
    (hCn : ∀ s (hs : s ∈ L), s ∉ Q → C s hs = ∅) :
    ∃ (Z : GeometricSystem K (n + 1) (extendFamily n L Q))
      (a : ∀ s, (X.vertex s).carrier ≃[K.τ] (Z.vertex (castUp n s)).carrier)
      (b : ∀ s, (Y.vertex s).carrier ≃[K.τ] (Z.vertex (withLast n s)).carrier),
      Z.UniformAt μ ∧
      (∀ {s t} (h : s ⊆ t) x, a t (X.le h x) = Z.le (castUp_mono h) (a s x)) ∧
      (∀ {s t} (h : s ⊆ t) y, b t (Y.le h y) = Z.le (withLast_mono h) (b s y)) ∧
      (∀ s x, b s (f.onVertex s x) = Z.layerMap hL hQ s (a s x)) ∧
      (∀ s (S : Set (X.vertex s).carrier), Z.indep (castUp n s) (a s '' S) ↔ X.indep s S) ∧
      (∀ s (S : Set (Y.vertex s).carrier), Z.indep (withLast n s) (b s '' S) ↔ Y.indep s S) ∧
      (∀ s, Z.inP (castUp n s) = a s '' X.inP s) ∧
      (∀ s, Z.inP (withLast n s) = b s '' Y.inP s) ∧
      (∀ s (hs : s ∈ L), a s '' X.piece s hs =
        Z.piece (castUp n s) (castUp_mem_extendFamily hs)) ∧
      (∀ s (hs : s ∈ L), b s '' C s hs = Z.upperComplement s hs) := by
  sorry

end
end AEC
