module

public import AEC.Section11.Theorem119
public import AEC.Section11.infra_11_5_split
public import AEC.Section11.infra_11_5_maps
public import AEC.Section11.infra_11_4_replace_root

/-!
- result: Theorem 11.9 (Classification with prescribed basis maps), first assertion, next axis
- excerpt: aec.tex 4551 "Suppose the second assertion is known for all shapes on fewer axes. For a
  shape with last-axis description L', apply the first assertion for L to its lower layers and then
  the second assertion for L to its upper layers. The pieces added at labels in Q are exactly the
  pieces bearing labels s ∪ {k} in L'. Prescribe their given bijections, and prescribe the empty
  maps at the other labels. This produces the desired isomorphism of the two-layer systems by
  Lemma 11.5. If an auxiliary root basis has been chosen, replace the target root basis by its
  image under the prescribed root isomorphism; Lemma 11.4 permits that replacement without changing
  any prescribed nonroot piece. Thus the first assertion at the next number of axes follows from
  the preceding second assertion."
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_9_first_step (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L Q : Set (Finset (Fin n))} (hL : Admissible n L)
    (hQ : Q ⊆ L) (hup : UpwardClosed L Q) (T : Set Cardinal.{u})
    (hT : EligibleSubclass Set.univ T)
    (h : ∀ μ ∈ T, ClassifyExtend D n L μ ∧ ClassifyAmalgam D n L μ) :
    ∃ T', EligibleSubclass T T' ∧ ∀ μ ∈ T', ClassifyExtend D (n + 1) (extendFamily n L Q) μ := by
  sorry

end
end AEC
