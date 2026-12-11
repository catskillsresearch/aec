module

public import AEC.Section12.ResultsSupport
public import AEC.Section12.infra_12_2_remaining
public import AEC.Section12.infra_12_3_remaining
public import AEC.Section12.infra_12_5_remaining
public import AEC.Section12.infra_12_6_remaining

/-!
# Parent module (assemble + paper goals)

Hole tips are in separate `infra_*.lean` modules. Shared defs/setup live in
`ResultsSupport.lean`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_2_assemble (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, ExactBoundaryLiftingAt D n L μ := by
  have := infra_12_2_setup
  have := infra_12_2_main_construction
  have := infra_12_2_key_estimate
  have := infra_12_2_coherence
  have := infra_12_2_closure
  exact infra_12_2_remaining K D hD hD0 hls0 hL
/-- **Theorem 12.2** (Exact geometric boundary lifting). For every finite allowed shape, at all
sufficiently closed uniform levels, every prescribed boundary isomorphism between two systems of
that shape extends to a pointed isomorphism of their tops; the top isomorphism with its
prescribed restrictions is an isomorphism of the systems.

**Statement (restated, honest form, open):** systems are pointed geometric systems of the
minimal type `D` (standing hypotheses added), the boundary isomorphism is pointed, levels range
over an unbounded class `T` of uniform levels, and the conclusion is `ExactBoundaryLiftingAt`
(a pointed system isomorphism agreeing with `h`). The former statement for arbitrary systems was
false (`AEC.Audit.theorem_12_2_arbitrary_false`). -/
theorem theorem_12_2 (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, ExactBoundaryLiftingAt D n L μ :=
  infra_12_2_assemble K D hD hD0 hls0 hL
theorem infra_12_3_assemble (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) (SD : StableDiagram K) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ T : Set Cardinal.{u}, (∀ κ, ∃ μ, κ ≤ μ ∧ μ ∈ T) ∧
      ∀ μ ∈ T, (∀ m < n, ∀ L' : Set (Finset (Fin m)), Admissible m L' →
          ExactBoundaryLiftingAt D m L' μ) →
      ∀ (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
        X.UniformAt μ → Y.UniformAt μ →
        ∀ h : PrescribedBoundaryIso K X Y, h.IsPointed PX PY →
        ∀ {α : Type u} (occ : α → Σ s : {s : Finset (Fin n) // s ≠ Finset.univ},
            (X.vertex s.1).carrier),
          #α < μ →
          ∀ (σ : Cardinal.{u}) (hσ : #α ≤ σ)
            (hX : SD.t σ ≤ Model.card (X.vertex Finset.univ))
            (hY : SD.t σ ≤ Model.card (Y.vertex Finset.univ)),
            SD.same hσ (X.inK Finset.univ) (Y.inK Finset.univ) hX hY
              (fun i => X.le (Finset.subset_univ _) (occ i).2)
              (fun i => Y.le (Finset.subset_univ _) (h.onFace (occ i).1.1 (occ i).1.2 (occ i).2)) := by
  have := infra_12_3_setup
  have := infra_12_3_main_construction
  have := infra_12_3_key_estimate
  have := infra_12_3_coherence
  have := infra_12_3_closure
  exact infra_12_3_remaining K D hD hD0 hls0 SD hL
/-- **Lemma 12.3** (Joint boundary comparisons). Assume exact geometric boundary lifting for all
allowed shapes on fewer than `n` axes. At a sufficiently closed uniform level, a prescribed
boundary isomorphism between two `n`-axis systems preserves the bounded `K`-diagram of every
occurrence-tagged boundary list, computed in the top models.

**Statement (restated, honest form, open):** systems are pointed for `D`, `h` is pointed, the
level is in an unbounded class `T`, and the inductive hypothesis (exact lifting on fewer axes,
`ExactBoundaryLiftingAt`) is explicit. The former statement about arbitrary systems was false
(`AEC.Audit.lemma_12_3_false`: faces disjoint in one top, identified in the other). -/
theorem lemma_12_3 (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) (SD : StableDiagram K) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ T : Set Cardinal.{u}, (∀ κ, ∃ μ, κ ≤ μ ∧ μ ∈ T) ∧
      ∀ μ ∈ T, (∀ m < n, ∀ L' : Set (Finset (Fin m)), Admissible m L' →
          ExactBoundaryLiftingAt D m L' μ) →
      ∀ (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
        X.UniformAt μ → Y.UniformAt μ →
        ∀ h : PrescribedBoundaryIso K X Y, h.IsPointed PX PY →
        ∀ {α : Type u} (occ : α → Σ s : {s : Finset (Fin n) // s ≠ Finset.univ},
            (X.vertex s.1).carrier),
          #α < μ →
          ∀ (σ : Cardinal.{u}) (hσ : #α ≤ σ)
            (hX : SD.t σ ≤ Model.card (X.vertex Finset.univ))
            (hY : SD.t σ ≤ Model.card (Y.vertex Finset.univ)),
            SD.same hσ (X.inK Finset.univ) (Y.inK Finset.univ) hX hY
              (fun i => X.le (Finset.subset_univ _) (occ i).2)
              (fun i => Y.le (Finset.subset_univ _) (h.onFace (occ i).1.1 (occ i).1.2 (occ i).2)) :=
  infra_12_3_assemble K D hD hD0 hls0 SD hL
theorem infra_12_5_assemble (K : AbstractElementaryClass.{u}) (E : OrderPresentation K)
    (D : StableDiagram K) : Lemma125Conclusion K E D := by
  have := infra_12_5_setup
  have := infra_12_5_main_construction
  have := infra_12_5_key_estimate
  have := infra_12_5_coherence
  have := infra_12_5_closure
  exact infra_12_5_remaining K E D
/-- **Lemma 12.5** (Testing on rationally tiled parameter orders). There is a monotone bound
`g(σ, τ)` such that two placements of tuples of length at most `σ` in order enlargements of `J`,
with a fixed tuple `c` of length at most `τ`, have the same comparison over the parameter layout
together with `c` once they agree on every parameter query of size at most `g(σ, τ)`.

**Statement (paper form, open):** `Lemma125Conclusion`. The parameter layout is the rationally
tiled order `J = J₀ + Σ Hᵢ × ℚ` and the queries come from `B = ⋃_{A ∈ 𝒜} E(J_A)`, at levels
`µ = |J|` of an unbounded class above `σ, τ, |J₀|` and the bound. The former statement used all of
`E(I)` for an arbitrary order `I`, which is stronger than the English (the proof uses the `Q`
fibers). The earlier original form is refuted in `AEC.Audit.lemma_12_5_original_false`. -/
theorem lemma_12_5 (K : AbstractElementaryClass.{u}) (E : OrderPresentation K)
    (D : StableDiagram K) : Lemma125Conclusion K E D :=
  infra_12_5_assemble K E D
theorem infra_12_6_assemble (K : AbstractElementaryClass.{u}) (E : OrderPresentation K)
    (D : StableDiagram K) :
    ∃ T : Set Cardinal.{u}, (∀ κ, ∃ μ, κ ≤ μ ∧ μ ∈ T) ∧
      ∀ μ ∈ T, ∀ {J Jstar : Type u} [LinearOrder J] [LinearOrder Jstar]
        [Nonempty J] [Nonempty Jstar] (incl : J ↪o Jstar) (V : Set J),
        #J = μ → V.OrdConnected → #V = μ →
        ∀ {α : Type u} (σ : Cardinal.{u}), #α ≤ σ → σ < μ →
        ∀ (zStar : α → SupportTerm E.lab E.arity Jstar) (old : Set α),
          (∀ i ∈ old, ∃ t : SupportTerm E.lab E.arity J, (∀ a, t.pos a ∉ V) ∧
            zStar i = SupportTerm.along incl t) →
          ∃ z : α → SupportTerm E.lab E.arity J,
            (∀ i ∈ old, zStar i = SupportTerm.along incl (z i)) ∧
            ∀ {ι : Type u} (q : ι → SupportTerm E.lab E.arity J), (∀ k a, (q k).pos a ∉ V) →
              ∀ (κ : Cardinal.{u}) (hq : #(α ⊕ ι) ≤ κ), κ < μ →
                SameNaturalDiagram K E D κ hq
                  (Sum.elim z q) (Sum.elim zStar (fun k => SupportTerm.along incl (q k))) := by
  have := infra_12_6_setup
  have := infra_12_6_main_construction
  have := infra_12_6_key_estimate
  have := infra_12_6_coherence
  have := infra_12_6_closure
  exact infra_12_6_remaining K E D
/-- **Lemma 12.6** (Realization using an unoccupied strip). Let `E(J)` be a pointed presentation
of cardinality `μ` at a sufficiently closed uniform level, `V ⊆ J` a convex substrip of
cardinality `μ`, and `B ⊆ E(J)` a parameter layout represented by positions in `J \ V`. If a
bounded tuple `z*` of `E(J*)`, `J ⊆ J*`, has a placed comparison over `B`, a tuple `z` of `E(J)`
has the same comparison over every bounded list from `B`, retaining specified old entries whose
representations avoid `V`.

**Statement (restated, honest form, open):** the unoccupied convex strip `V` (`OrdConnected`,
`#V = #J = μ`, `μ` in an unbounded class `T` of levels) is restored; the conclusion is the
comparison over every bounded list `q` of terms with positions in `J \ V` (the layout `B`); old
entries must have representations avoiding `V`. The former statement had no strip (false:
`AEC.Audit.lemma_12_6_false`, `J` a point). The pointedness of `E` is not represented. -/
theorem lemma_12_6 (K : AbstractElementaryClass.{u}) (E : OrderPresentation K)
    (D : StableDiagram K) :
    ∃ T : Set Cardinal.{u}, (∀ κ, ∃ μ, κ ≤ μ ∧ μ ∈ T) ∧
      ∀ μ ∈ T, ∀ {J Jstar : Type u} [LinearOrder J] [LinearOrder Jstar]
        [Nonempty J] [Nonempty Jstar] (incl : J ↪o Jstar) (V : Set J),
        #J = μ → V.OrdConnected → #V = μ →
        ∀ {α : Type u} (σ : Cardinal.{u}), #α ≤ σ → σ < μ →
        ∀ (zStar : α → SupportTerm E.lab E.arity Jstar) (old : Set α),
          (∀ i ∈ old, ∃ t : SupportTerm E.lab E.arity J, (∀ a, t.pos a ∉ V) ∧
            zStar i = SupportTerm.along incl t) →
          ∃ z : α → SupportTerm E.lab E.arity J,
            (∀ i ∈ old, zStar i = SupportTerm.along incl (z i)) ∧
            ∀ {ι : Type u} (q : ι → SupportTerm E.lab E.arity J), (∀ k a, (q k).pos a ∉ V) →
              ∀ (κ : Cardinal.{u}) (hq : #(α ⊕ ι) ≤ κ), κ < μ →
                SameNaturalDiagram K E D κ hq
                  (Sum.elim z q) (Sum.elim zStar (fun k => SupportTerm.along incl (q k))) :=
  infra_12_6_assemble K E D

end
end AEC
