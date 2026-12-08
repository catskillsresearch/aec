module

public import AEC.Section6.infra_67s_strip_embed

/-!
- result: Corollary 6.7 (realization into a larger level), arbitrary working scheme, chart of `N` and a presentation suborder
- step: for `ν < µ` eligible and a permitted `i : A → N` from a level-`ν` object into a level-`µ` object, there are a well-ordered chart `N ≅ G(µ)`, a suborder `S ⊆ µ` of size `ν`, and a permitted `a : A → G(S)` with `i ≫ θ = a ≫ G(S ↪ µ)`
- excerpt: eventual.pdf p.30 (after Definition 5.2) "The mixed downward assertion in the second condition usually needs no separate construction. In a chart for the large object, choose finite supports for the requested occurrences. Their union has size at most ν; enlarge it to a suborder of size ν and use the presentation arrow. If an already given small object is also to be included, put supports for all its occurrences into the request and use coherence."
- note: Interpretation (proof route of Corollary 6.7, eventual.pdf p.43 "Perform the compact placement in a chart of N"), not a repair: the chart of `N` is a well-ordered presentation (Definition 5.2(2) "Every object at a level is isomorphic to a well-ordered presentation"; all level objects are isomorphic by the empty-diagram clause); the image of `A` is put into a presentation suborder exactly as in the quoted construction, and coherence (`General.factorImage`) makes `A → G(S)` an arrow. This is the scheme form of the single-model route of `exists_strong_embedding_into_larger` (`exists_suborder_cover`).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Chart of `N` with a presentation suborder holding `A` (`infra_67s_chart_suborder`).** -/
theorem infra_67s_chart_suborder {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {fs : W.template.FiniteSupport}
    (G : General.NaturalPresentation W fs (fun J _ => IsPadded J))
    {ν μ : Cardinal.{u}} (hν : ν ∈ W.eligible) (hμ : μ ∈ W.eligible) (hνμ : ν < μ)
    (A : W.Object ν hν) (N : W.Object μ hμ)
    (i : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ N))
    (hi : W.permitted (X := A) (Y := N) i) :
    ∃ (Sₒ : Type u) (_ : LinearOrder Sₒ) (_ : Nonempty Sₒ) (_ : WellFoundedLT Sₒ)
      (hS : #Sₒ = ν) (s : Sₒ ↪o lvlOrder μ)
      (θ : SystemArrow K S (W.asSystem hμ N)
        (W.asSystem hμ (G.pres hμ (lvlOrder μ) (mk_lvlOrder (W.eligible_infinite μ hμ)))))
      (sarr : SystemArrow K S (W.asSystem hν (G.pres hν Sₒ hS))
        (W.asSystem hμ (G.pres hμ (lvlOrder μ) (mk_lvlOrder (W.eligible_infinite μ hμ)))))
      (a : SystemArrow K S (W.asSystem hν A) (W.asSystem hν (G.pres hν Sₒ hS))),
      W.IsStructIso (X := N) (Y := G.pres hμ (lvlOrder μ) (mk_lvlOrder (W.eligible_infinite μ hμ)))
          θ ∧
        W.permitted (X := G.pres hν Sₒ hS)
          (Y := G.pres hμ (lvlOrder μ) (mk_lvlOrder (W.eligible_infinite μ hμ))) sarr ∧
        (∀ v x, sarr.onVertex v (G.e hν Sₒ hS v x) =
          G.e hμ (lvlOrder μ) (mk_lvlOrder (W.eligible_infinite μ hμ)) v
            ((W.template.onOrder s).onVertex v x)) ∧
        W.permitted (X := A) (Y := G.pres hν Sₒ hS) a ∧
        i.comp θ = a.comp sarr := by
  sorry

end
end AEC
