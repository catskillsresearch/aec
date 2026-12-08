module

public import AEC.Section11.Lemma115

/-!
- result: Lemma 11.5, restriction of systems and arrows to a subset of the axes
- excerpt: aec.tex 4364 "Restriction to any subset of axes preserves systems and arrows"; proof
  4371 "On restricting to axes B ⊆ A, retain the pieces whose labels are contained in B. They are a
  basis of P(X_B) and satisfy the required span identities. For a retained vertex all its proper
  subsets are still retained; its relative independence test is therefore exactly the old test."
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_5_restrict_systems (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) {m : ℕ} (ι : Fin m ↪o Fin n)
    (hA : Admissible m (restrictFamily ι L)) (μ : Cardinal.{u}) (hμ : D.lam0 ≤ μ) :
    ∀ (X : GeometricSystem K n L) (PX : X.IsPointed D), X.UniformAt μ →
      ∃ (X' : GeometricSystem K m (restrictFamily ι L)) (PX' : X'.IsPointed D),
        X'.UniformAt μ ∧ (∀ s, X'.vertex s = X.vertex (s.map ι.toEmbedding)) ∧
        ∀ (Y : GeometricSystem K n L) (PY : Y.IsPointed D), Y.UniformAt μ →
          ∀ f : PointedSystemMap PX PY,
            ∃ (Y' : GeometricSystem K m (restrictFamily ι L)) (PY' : Y'.IsPointed D)
              (f' : PointedSystemMap PX' PY'), Y'.UniformAt μ ∧
              (∀ s, Y'.vertex s = Y.vertex (s.map ι.toEmbedding)) ∧
              ∀ s, HEq (f'.onVertex s) (f.onVertex (s.map ι.toEmbedding)) := by
  sorry

end
end AEC
