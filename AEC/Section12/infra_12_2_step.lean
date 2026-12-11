module

public import AEC.Section12.ResultsSupport

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: AEC/Section12/text.md:18
- step: We prove the theorem by induction on the number of axes.
- excerpt: We prove the theorem by induction on the number of axes. At zero axes it is pointed categoricity. The induction at a positive number of axes has two parts: preserving the joint diagrams of the entire boundary, and realizing successive extensions of a partial match inside the given target. The first part supplies, among other things, the missing compatibility on actual intersections.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_2_step (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (n : ℕ)
    (ih : ∀ m, m < n → ∀ {L : Set (Finset (Fin m))}, Admissible m L →
      ∃ T : Set Cardinal.{u}, (∀ κ, ∃ μ, κ ≤ μ ∧ μ ∈ T) ∧
        ∀ μ ∈ T, ExactBoundaryLiftingAt D m L μ)
    {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ θ : Cardinal.{u}, ∀ μ, θ ≤ μ → ExactBoundaryLiftingAt D n L μ := by
  /- Proof notes for a later attempt:
     * Re-assessed (Dec 11): a massive project. It is the induction step for Theorem 12.2 and
       needs the occurrence-tagged boundary comparison (Lemma 12.3, `infra_12_3_above`) and
       testing on tiled orders (`infra_12_5_raw`), both open and massive, specialized to the
       induction hypothesis `ih`. Nothing in Section 12 beyond placeholders is available; treat
       12.2, 12.3, 12.5, 12.6 as one development.
     * The boundary-diagram and inside-target extension arguments are separate
       substeps; the former needs occurrence-tagged lists from multiple faces.
     * The induction hypothesis gives unbounded good levels for each proper
       shape, while the conclusion requires one threshold above which the
       entire lifting property holds. The proof must also refine to levels
       uniform for the one-dimensional scheme and tiling bounds.
     * `ExactBoundaryLiftingAt` requires more than a top equivalence: it must
       preserve the pointed copies, the prescribed boundary maps, and every
       inclusion square. Compatibility of repeated boundary occurrences is
       part of the diagram argument, not an automatic consequence of facewise
       extensions.
     * Do not use the global Lemmas 12.3, 12.5, and 12.6 as hard prerequisites
       here. Their assembly depends transitively on Theorem 12.2, so those
       edges make a cycle. The induction step needs versions specialized to
       this `ih` (or a mutually proved package), not the global conclusions.
     * Any step-local testing/realization statements must expose the fewer-axis
       lifting hypothesis explicitly so the induction closes without circular
       reliance on the theorem being proved.
     * The current supporting module contains only placeholder `True` lemmas
       for the setup, construction, estimate, coherence, and closure steps;
       none supplies the occurrence-tagged comparison or target realization.
  -/
  sorry

end
end AEC
