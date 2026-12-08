module

public import AEC.Section11.Lemma114

/-!
- result: Lemma 11.4 (Replacement and extension of relative bases), partitions extend along relative-independence preserving embeddings
- excerpt: aec.tex 4364 "Conversely, let (B_s) be an arbitrary witnessing partition of the domain, viewed as a subsystem of Y. Preservation implies that B_s is independent over D_s(Y). Extend it to a relative basis B_s ∪ C_s of P(Y_s) over D_s(Y). The first assertion, applied to Y, says that these choices assemble into a witnessing partition of Y. This proves both the equivalence and the final assertion."
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_4_extend_of_preserves (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (X Y : GeometricSystem K n L) (PX : X.IsPointed D)
    (PY : Y.IsPointed D) (hX : X.LargeVertices D) (hY : Y.LargeVertices D)
    (f : PointedSystemEmb PX PY) (hf : f.PreservesRelIndep)
    (R : ∀ s, s ∈ L → Set (X.vertex s).carrier) (hR : X.IsWitnessingPartition R) :
    ∃ Q : ∀ s, s ∈ L → Set (Y.vertex s).carrier, Y.IsWitnessingPartition Q ∧
      ∀ s (hs : s ∈ L), f.onVertex s '' R s hs ⊆ Q s hs := by
  sorry

end
end AEC
