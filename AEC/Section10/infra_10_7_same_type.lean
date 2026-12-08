module

public import AEC.Section10.ResultsSupport

/-!
- result: Proposition 10.7 (Change of base for the geometry)
- source: aec.tex:4080-4090 (proof of Proposition 10.7, converse)
- step: Since $ D^{K} $ (x, Z) \(= D^{K} (x_{j},\) Z), the two candidate types over B agree on every test of the uniform comparison size. Bounded testing makes their full types equal.
- interpretation (Dec 8, NOT a repair of the English proof): "a sufficiently closed level much
  larger than λ₀" (aec.tex 4074) is read as Prop 6.15's "closed under the bounds below with that
  cardinal included in their fixed input data". The converse's last step "Bounded testing makes
  their full types equal" (aec.tex 4090) needs the level closed under the testing bounds; our
  bounded testing (`TestingBoundAt`) holds only on such levels. So B's level must lie in an
  unbounded set T ⊆ W.eligible of levels above λ₀ closed under W's testing function
  (`general_tail_closed_under`), NOT merely be any eligible level ≥ a threshold. This is reading
  the paper's own closure condition, not patching a gap.
- excerpt: For the converse let x be a finite list independent over P (B). Fix a parameter test Z ⊆ B large enough to be used in the uniform comparison of the type of x over B, but with |Z| < λ₀. ... A known product of the $ p^{B} $ has this same joint diagram with Z ... Since $ D^{K} $ (x, Z) \(= D^{K} (x_{j},\) Z), the two candidate types over B agree on every test of the uniform comparison size. Bounded testing makes their full types equal. This proves the converse.

A list `xs` independent over `P(B)` has, over `B`, the type of a known product `ys` of copies of
`p^B` of the same length: the two extensions amalgamate over `B` with `xs` sent to `ys`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_7_same_type (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    (W : WorkingScheme K oneVertexShape.{u}) (hW : IsWorkingPackage W)
    (hlev : ∀ μ ∈ W.eligible, D.lam0 < μ)
    (hne : ∀ μ (hμ : μ ∈ W.eligible), Nonempty (W.Object μ hμ))
    (C : PointedCopies D W) (hT5 : ∃ T5 : Set Cardinal.{u}, EligibleSubclass W.eligible T5) :
    ∃ lam : Cardinal.{u}, D.lam0 < lam ∧ ∃ T : Set Cardinal.{u}, Tail W.eligible T ∧
      ∀ (B : PointedModel K D) (N : Model K.τ)
        (g : Language.Embedding K.τ B.M.carrier N.carrier),
        C.IsLargeObject T lam B → K.Mem B.M → K.Mem N → K.Strong g →
        ∀ xs : List N.carrier, (∀ x ∈ xs, InPointSet D N (g.comp B.copy) x) →
          (∀ F : List B.M.carrier, FiniteIndependent D B.M B.copy F →
              FiniteIndependent D N (g.comp B.copy) (F.map g ++ xs)) →
        ∀ (N₀ : Model K.τ) (g₀ : Language.Embedding K.τ B.M.carrier N₀.carrier)
          (ys : List N₀.carrier),
          K.Mem N₀ → K.Strong g₀ → ys.length = xs.length →
          (∀ y ∈ ys, D.realizes N₀ (g₀.comp B.copy) y) →
          (∀ i : Fin ys.length,
            ∃ (M' : Model K.τ) (k : Language.Embedding K.τ M'.carrier N₀.carrier)
              (b : Language.Embedding K.τ B.M.carrier M'.carrier),
              K.Mem M' ∧ K.Strong k ∧ K.Strong b ∧ (∀ x, k (b x) = g₀ x) ∧
              (∀ j : Fin ys.length, j < i → ∃ y, k y = ys.get j) ∧
              ∀ y, k y ≠ ys.get i) →
          ∃ (N' : Model K.τ) (h : Language.Embedding K.τ N.carrier N'.carrier)
            (h₀ : Language.Embedding K.τ N₀.carrier N'.carrier),
            K.Mem N' ∧ K.Strong h ∧ K.Strong h₀ ∧ (∀ x, h (g x) = h₀ (g₀ x)) ∧
            xs.map h = ys.map h₀ := by
  sorry

end
end AEC
