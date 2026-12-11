module

public import AEC.Section10.ResultsSupport

/-!
- result: Lemma 10.8 (Anchoring a singleton type)
- source: AEC/Section10/text.md:110
- step: If A is a sufficiently closed pointed model and r is a nonalgebraic singleton type over A, a list c ⊆ A of length at most β can be named so that:
- excerpt: If A is a sufficiently closed pointed model and r is a nonalgebraic singleton type over A, a list c ⊆ A of length at most β can be named so that:
- note: (Dec 8, interpretation, NOT a repair) levels in an unbounded countably sup-closed class `T`
  ("sufficiently closed"); `r^B` is computed at `B`'s level (aec.tex 2802; 457): the uniqueness hosts
  `N1`, `N2` and the existence host have `B`'s size.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_8_prescription (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (SD : StableDiagram K)
    {β lam : Cardinal.{u}} (hβ : aleph0 ≤ β) (hβ0 : D.lam0 ≤ β) (hlam : SD.t β ≤ lam) :
    ∃ T : Set Cardinal.{u},
    (∀ κ : Cardinal.{u}, ∃ μ, κ ≤ μ ∧ μ ∈ T) ∧ CountablySupClosed T ∧ (∀ μ ∈ T, lam ≤ μ) ∧
    ∀ (A : PointedModel K D) (A' : Model K.τ)
      (gA : Language.Embedding K.τ A.M.carrier A'.carrier) (a : A'.carrier)
      (hA : K.Mem A.M) (hAcard : lam ≤ Model.card A.M) (hAT : Model.card A.M ∈ T),
      K.Mem A' → K.Strong gA → (∀ x, gA x ≠ a) →
      ∃ (ι : Type u) (c : ι → A.M.carrier) (hι : #(ι ⊕ D.M0.carrier) ≤ β)
        (R : (B : PointedModel K D) → (N : Model K.τ) →
          Language.Embedding K.τ B.M.carrier N.carrier → N.carrier → Prop),
        R A A' gA a ∧
        (∀ (B : PointedModel K D) (cB : ι → B.M.carrier) (hB : K.Mem B.M)
            (hBcard : lam ≤ Model.card B.M) (hBT : Model.card B.M ∈ T),
            SD.same hι hA hB (hlam.trans hAcard) (hlam.trans hBcard)
              (Sum.elim c A.copy) (Sum.elim cB B.copy) →
            (∃ (N : Model K.τ) (g : Language.Embedding K.τ B.M.carrier N.carrier) (b : N.carrier),
              K.Mem N ∧ Model.card N = Model.card B.M ∧ K.Strong g ∧ (∀ x, g x ≠ b) ∧ R B N g b) ∧
            ∀ (N1 N2 : Model K.τ) (g1 : Language.Embedding K.τ B.M.carrier N1.carrier)
              (g2 : Language.Embedding K.τ B.M.carrier N2.carrier) (b1 : N1.carrier)
              (b2 : N2.carrier),
              K.Mem N1 → K.Mem N2 → Model.card N1 = Model.card B.M → Model.card N2 = Model.card B.M →
              K.Strong g1 → K.Strong g2 →
              (∀ x, g1 x ≠ b1) → (∀ x, g2 x ≠ b2) → R B N1 g1 b1 → R B N2 g2 b2 →
              ∃ (N : Model K.τ) (h1 : Language.Embedding K.τ N1.carrier N.carrier)
                (h2 : Language.Embedding K.τ N2.carrier N.carrier),
                K.Mem N ∧ h1 b1 = h2 b2 ∧ ∀ x, h1 (g1 x) = h2 (g2 x)) ∧
        (∀ (B B' : PointedModel K D) (cB : ι → B.M.carrier) (cB' : ι → B'.M.carrier)
          (h : Language.Embedding K.τ B.M.carrier B'.M.carrier),
          Model.card B.M ∈ T → Model.card B'.M ∈ T →
            K.Strong h → h.comp B.copy = B'.copy → (∀ i, h (cB i) = cB' i) →
          ∀ (N : Model K.τ) (g : Language.Embedding K.τ B'.M.carrier N.carrier) (b : N.carrier),
            R B' N g b → R B N (g.comp h) b) ∧
        ∀ (κ : Cardinal.{u}), ∃ (B : PointedModel K D) (cB : ι → B.M.carrier)
          (hB : K.Mem B.M) (hBcard : lam ≤ Model.card B.M),
          Model.card B.M ∈ T ∧ κ ≤ Model.card B.M ∧
          SD.same hι hA hB (hlam.trans hAcard) (hlam.trans hBcard)
            (Sum.elim c A.copy) (Sum.elim cB B.copy) := by
  /- Proof notes for a later attempt:
     * Re-attempted after the Section 10/11 work: the statement is four separate constructions
       in one (existence of `R`, uniqueness over `B`, free-arrow preservation `R B' → R B`,
       recurrence at arbitrarily large `κ`), each of which needs the explicit majority
       prescription built from a Theorem 6.10 approximation list of `r` at `A`. Nothing proved
       since (the scheme-level hull/avoid, tiled arrows) touches this; no sub-step was found
       that closes without that list and the cross-level transport. Suggested order: define
       the descriptor (list `c`, relation `R`), prove uniqueness (needs `D.unique_ext`-style
       amalgamation at `B`'s level), then preservation, then existence and recurrence.
     * `infra_10_8_bounds` supplies the uniform `β` and `lam`; this theorem
         still has to extract the named approximation list from each
         nonalgebraic singleton type and define the relation `R`.
     * The intended descriptor is the majority prescription on joint diagrams
         of that list with bounded queries. The list length must be bounded
         independently of `A`, and the prescription must recover `r` at `A`.
     * To prove uniqueness and free-arrow preservation, transport those
         majority answers to equal named diagrams and compare them at the
         receiving model's eligible level. A generic free extension alone does
         not provide this uniform, name-preserving prescription.
     * The remaining proof should reuse the single-model approximation and
         majority construction from Theorem 6.10 and the bounded-diagram
         homogeneity in `hpack`'s downstream working package; the main unresolved
         work is making the descriptor and cross-level transport explicit.
     * The existing `infra_610_place_on_B` constructs a free lift for one
         chosen approximation sequence. It does not choose one bounded named
         descriptor whose predicate `R` works uniformly for every matching
         model, nor prove that this predicate recurs and transports along all
         arrows in `T`.
    * Directly instantiating `infra_610_place_on_B` is not enough: it takes
        same-level objects of the single-model scheme and a preselected
        `ApproximationSequence` as inputs, whereas this statement must first
        extract `ι`, `c`, and `R` uniformly from the external pointed model
        and then establish recurrence for all matching pointed models.
  -/
  sorry

end
end AEC
