module

public import AEC.Section11.Lemma115

/-!
- result: Lemma 11.4 (Replacement and extension of relative bases), first assertion at the root
  label, for the image of a root basis under a root isomorphism of pointed systems
- excerpt: aec.tex 4354 "Suppose X is a geometric system. For each active s, choose any basis B_s of
  P(X_s) over D_s(X). Then the B_s form a witnessing partition for X." At the root, D_∅(X) is the
  closure of the empty set (4338 "For t = ∅ this is the closure of the empty set in the
  pregeometry"). Proof 4360 "Replacing H_s by any basis of the same flat over its lower span
  preserves both independence and the span of the union."
- use: Theorem 11.9, aec.tex 4480 "If an auxiliary root basis has been chosen, replace the target
  root basis by its image under the prescribed root isomorphism; Lemma 11.4 permits that
  replacement without changing any prescribed nonroot piece."
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The pieces of `Z` with the root piece replaced by `B`. -/
def GeometricSystem.rootReplaced {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} (Z : GeometricSystem K n L) (B : Set (Z.vertex ∅).carrier) :
    ∀ s, s ∈ L → Set (Z.vertex s).carrier :=
  fun s hs => if h : s = ∅ then (by subst h; exact B) else Z.piece s hs

theorem infra_11_4_replace_root (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ θ : Cardinal.{u}, ∀ μ, θ ≤ μ →
      ∀ (Z Z' : GeometricSystem K n L) (PZ : Z.IsPointed D) (PZ' : Z'.IsPointed D),
        Z.UniformAt μ → Z'.UniformAt μ →
      ∀ e0 : (Z.vertex ∅).carrier ≃[K.τ] (Z'.vertex ∅).carrier,
        (∀ a, e0 (PZ.copy ∅ a) = PZ'.copy ∅ a) →
        Z'.IsWitnessingPartition (Z'.rootReplaced (e0 '' Z.piece ∅ hL.empty_mem)) := by
  sorry

end
end AEC
