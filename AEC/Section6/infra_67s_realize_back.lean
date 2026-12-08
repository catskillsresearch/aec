module

public import AEC.Section7.GeneralPackage

/-!
- result: Corollary 6.7 (realization into a larger level), arbitrary working scheme, return step
- step: an amalgam at level `μ` of `A → B` (level `ν < μ`) and `A → N` yields an arrow `B → N` over `A`
- excerpt: eventual.pdf p.43 (proof of Corollary 6.7) "The placed tuple, all of A, and the previously assigned list together have cardinality at most ν, which is bounded at µ. Saturation at µ therefore realizes their whole joint diagram back in the actual N, fixing the existing parameters."
- note: Interpretation (proof route), not a repair: the paper's saturation step is applied once, to the whole of `B` together with all of `A` (cardinality at most `ν`, bounded at `µ`), inside a level-`µ` amalgam `Z` of `B` and `N` over `A` (the stub `infra_67s_amalgam_at_mu`, the paper's "compact placement in a chart of N"); "Mixed preservation and an isomorphism of µ-objects implementing the matching enumeration" then gives the arrow: the realization in `N` is matched with the copy in `Z` by a structural isomorphism `Z ≅ N` (`diagram_iso`), and `B → Z → N` is a composite of permitted arrows.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Corollary 6.7, return step (any scheme).** If `ν < μ` are eligible levels, `f : A → B` is an
arrow of level-`ν` objects, `i : A → N` an arrow into a level-`μ` object, and `k : B → Z`,
`c : N → Z` are permitted arrows into a level-`μ` object with `f ≫ k = i ≫ c`, then there is a
permitted `g : B → N` with `f ≫ g = i`. Proof (eventual.pdf p.43 "Saturation at µ therefore
realizes their whole joint diagram back in the actual N, fixing the existing parameters"):
saturation at `µ` realizes the joint diagram of `A` and `B` in `Z` over the image of `A` in `N`;
a structural isomorphism `Z ≅ N` matches the two enumerations, and `g = k ≫ θ`. -/
theorem infra_67s_realize_back {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible} (hνμ : ν < μ)
    {A B : W.Object ν hν} {N Z : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hν B))
    (i : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ N))
    (k : SystemArrow K S (W.asSystem hν B) (W.asSystem hμ Z))
    (c : SystemArrow K S (W.asSystem hμ N) (W.asSystem hμ Z))
    (hk : W.permitted (X := B) (Y := Z) k) (hc : W.permitted (X := N) (Y := Z) c)
    (hcomm : f.comp k = i.comp c) :
    ∃ g : SystemArrow K S (W.asSystem hν B) (W.asSystem hμ N),
      W.permitted (X := B) (Y := N) g ∧ f.comp g = i := by
  sorry

end
end AEC
