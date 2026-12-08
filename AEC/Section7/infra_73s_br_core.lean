module

public import AEC.Section7.infra_72_tied_of_isolated_scheme

/-!
- result: Proposition 7.3 (isolation dichotomy), arbitrary working scheme
- step: the block copy: a bounded fragment Z_0 such that every competitor has the restriction of q to a
  block copy i : A_* → A whose image contains the approximation list
- excerpt: aec.tex 2866-2876 "Choose an infinite χ large enough for the testing theorem at arity σ, for the
  approximation lists for q and its marginal p, and for the finitely many joint comparisons made below.
  These choices are uniform in σ. ... Present A = F (I) on a well-order of the level cardinality µ. We may
  choose I to have more than σ disjoint consecutive blocks, each of order type and cardinality µ ... Let
  J_0 consist of the supports of the approximation lists, together with an initial segment of order type
  χ^+ in every candidate block. Its size has a bound depending only on σ. Let Z_0 be the set of all term
  values on J_0. ... Choose q^1 ≠ q^0 = q with the same marginal p and the same diagram on Z_0. By Lemma
  6.4, give both types placements over the displayed presentation of A, and amalgamate their support
  orders over I. ... We can therefore choose a candidate block J whose interior contains neither a hit nor
  a cut of either placement. Set A_* = F (J_0 ∪ J) ≤ A. ... The restrictions of q^0 and q^1 to A_* are
  equal. ... The testing theorem proves equality over A_*. ... an isomorphism f: A_* ≃ A may be chosen to
  fix those bounded lists, by bounded diagram homogeneity."
- note: piece of `infra_73s_block_restrict`; port of `infra_73_block_restriction` (BlockRestriction.lean)
  to the General presentation API (`TermPresentationData` / `General.NaturalPresentation`: `pres`,
  `natural`, `arrow`; Lemma 6.4 `General.general_64_wellOrdered`; homogeneity `W.diagram_iso`; testing
  `infra_72_differing_test`). The order combinatorics (`Infra73MeetsBlock`, `infra_73_clean_block`,
  `infra_73_mv`, `infra_73_reservoir`) are order-generic and are reused. The input bound `c` is "χ large
  enough for the testing theorem ... and for the finitely many joint comparisons made below" (2866): the
  approximation list is at least `c(σ)` long. Here A_* is returned with its inclusion
  `i` and a preimage `xs` of the list; the isomorphism f is `infra_73s_br_fix`. Planned further split when
  started: Lemma 6.4 placements of q, q^1 over A ≅ F(Bk ×ₗ M) (`General.general_64_wellOrdered`), the clean
  block (`infra_73_clean_block`), the moved-query answer (port of `infra_73_moved_answer` via
  `TermPresentationData.natural`), and the testing theorem over A_* (`infra_72_differing_test`). Interpretation (uniformity in σ read as: for each bound `c` one `h` and
  one eligible subclass serve every σ below the level), not a repair.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Prop 7.3, block restriction: the block copy A_* (any scheme).** -/
theorem infra_73s_br_core {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (c : Cardinal.{u} → Cardinal.{u}) :
    ∃ h : Cardinal.{u} → Cardinal.{u}, ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) {A : W.Object μ hμ} (q : TupleOver K S W hμ A)
        {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx),
        q.ν = μ → #q.idx < μ →
        ∃ seq : ApproximationSequence q, c (#q.idx + ℵ₀) ≤ seq.τ ∧ seq.τ < μ ∧
          seq.τ + ℵ₀ < #(seq.κIndex) ∧
        ∃ (ι : Type u) (Z : ι → Occurrence K S (W.asSystem hμ A)),
          #ι ≤ h (#q.idx + ℵ₀) ∧ #ι < μ ∧
          ∀ (q' : TupleOver K S W hμ A) (e' : q'.idx ≃ uIdx ⊕ cIdx), q'.ν = μ →
            SameGaloisType (q.marginal e) (q'.marginal e') (Equiv.refl uIdx) (Equiv.refl uIdx) →
            W.DiagramEq (X := q.host) (Y := q'.host)
              (alignJoint e (typeJoint (p := q) Z)) (alignJoint e' (typeJoint (p := q') Z)) →
            ∃ (Astar : W.Object μ hμ) (i : SystemArrow K S (W.asSystem hμ Astar) (W.asSystem hμ A))
              (hi : W.permitted (X := Astar) (Y := A) i)
              (xs : seq.κIndex × q.idx → Occurrence K S (W.asSystem hμ Astar)),
              (∀ k j, (⟨(xs (k, j)).1, i.onVertex (xs (k, j)).1 (xs (k, j)).2⟩ :
                Occurrence K S (W.asSystem hμ A)) = seq.family k j) ∧
              SameGaloisType (q.restrict i hi) (q'.restrict i hi) e e' := by
  sorry

end
end AEC
