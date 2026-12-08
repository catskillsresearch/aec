module

public import AEC.Section11.Theorem119

/-!
- result: Theorem 11.9 (Classification with prescribed basis maps), second assertion
- excerpt: aec.tex 4553 "It remains to prove the second assertion for a fixed shape L whose first
  assertion has now been established. Refine the levels using Proposition 11.7. All the
  one-dimensional calculus and dominated-hull results are then available for G_L. The rest of the
  proof is given in four claims." 4555 "We finish the second assertion of the theorem. ... Construct
  alternating isomorphisms between subextensions of the two targets ... Claim 11.12 ... Claim 11.13,
  transported by the current isomorphism, embeds the enlarged subextension into the second target
  ... The union of these countably many coherent isomorphisms covers both targets".
- levels: the categoricity levels, intersected with Claim 11.10's, fed to Proposition 11.7; then
  Claim 11.13's (which contain Claim 11.11's and Theorem 7.9/7.13's refinements) and Claim 11.12's.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_9_second (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L) (T : Set Cardinal.{u})
    (hT : EligibleSubclass Set.univ T) (h : ∀ μ ∈ T, ClassifyExtend D n L μ) :
    ∃ T', EligibleSubclass T T' ∧ ∀ μ ∈ T', ClassifyAmalgam D n L μ := by
  sorry

end
end AEC
