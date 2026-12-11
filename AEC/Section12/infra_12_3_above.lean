module

public import AEC.Section12.ResultsSupport
public import AEC.Section10.ResultsSupport

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: AEC/Section12/text.md:20
- step: Assume exact geometric boundary lifting for all allowed shapes on fewer than n axes.
- excerpt: Assume exact geometric boundary lifting for all allowed shapes on fewer than n axes. At a sufficiently closed uniform level, a prescribed boundary isomorphism between two n-axis systems preserves the bounded K-diagram of every occurrence-tagged boundary list, computed in the respective top models.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_3_above (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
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
  /- Proof notes for a later attempt:
     * Re-assessed (Dec 11): a massive project. The splitting-tree argument needs a formal notion
       of an occurrence-tagged splitting tree over several faces, coherent lifts of the
       prescribed boundary maps on overlapping subfaces (the hypothesis `ExactBoundaryLiftingAt`
       only lifts one boundary at a time), and the orbit-bound contradiction at the level; none
       of this is in the repo (Section 12 modules contain only placeholders). It is also one of
       the three lemmas (12.3, 12.5, 12.6) whose global assembly depends on Theorem 12.2, so it
       is best proved together with `infra_12_2_step` as a mutual induction package.
     * The lower-dimensional `ExactBoundaryLiftingAt` hypotheses extend one
       prescribed boundary at a time; they do not directly identify the joint
       diagram of occurrences on incomparable faces.
     * A differing diagram needs a bounded splitting-tree witness. At each
       split, lift the prescribed maps on proper subfaces coherently, retain
       the occurrence tags, and pass the distinguishing query to the top
       models. The resulting number of distinct branches must contradict the
       working-scheme orbit bound at a sufficiently closed level.
     * The direct induction on faces does not close by applying
       `ExactBoundaryLiftingAt` independently: those extensions need not agree
       on overlapping subfaces, so the resulting top-model comparisons need
       not preserve the joint diagram of `occ`.
     * The generic overlap counterexample does not refute this strengthened
       statement: its hypotheses do not supply the lower-dimensional exact
       boundary lifts.
  -/
  sorry

end
end AEC
