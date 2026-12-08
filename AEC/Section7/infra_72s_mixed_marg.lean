module

public import AEC.Section7.infra_72_tied_of_isolated_scheme

/-!
- result: Lemma 7.2 (second assertion, mixed-level form), arbitrary working scheme
- step: the hypothesis tp(u/B) = tp(u/A)_{B^fr} read in the level-ν sections
- excerpt: aec.tex 2850 "In the mixed-level case, perform these comparisons at the uniform test bound below the source level. Mixed realization supplies the required sections, and the same argument applies to those diagrams."
- note: piece of `infra_72s_tied_of_isolated_mixed`; scheme form of `infra_72_tiedFree_restrict_factor` composed with the level-ν realization (`hMT` of the single-model `infra_72_tied_of_isolated_mixed`). Not a repair.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Lemma 7.2 mixed, the marginal hypothesis in the sections.** With the sections
`A → B₀ → B` and `C → host(qB)` of `infra_72s_mixed_ext`, if the `u`-marginal of `qB` is a mixed
tied-free extension of that of `q` along `f`, the `u`-marginal of the tuple `val'` of `C` over
`B₀` is a same-level tied-free extension of that of `q` along `f₀`. -/
theorem infra_72s_mixed_marg {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    (hνμ : ν ≤ μ) {A B₀ C : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (f₀ : SystemArrow K S (W.asSystem hν A) (W.asSystem hν B₀))
    (j : SystemArrow K S (W.asSystem hν B₀) (W.asSystem hμ B))
    (hj : W.permitted (X := B₀) (Y := B) j)
    (hcomp : f₀.comp j = f)
    (q : TupleOver K S W hν A) (qB : TupleOver K S W hμ B) (eB : q.idx ≃ qB.idx)
    {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx)
    (huν : #uIdx < ν) (hBν : ν ≤ qB.ν)
    (jC : SystemArrow K S (W.asSystem hν C) (W.asSystem qB.hν qB.host))
    (hjC : W.permitted (X := C) (Y := qB.host) jC)
    (inc' : SystemArrow K S (W.asSystem hν B₀) (W.asSystem hν C))
    (hinc' : W.permitted (X := B₀) (Y := C) inc')
    (hsq : inc'.comp jC = j.comp qB.incl)
    (val' : qB.idx → Occurrence K S (W.asSystem hν C))
    (hval : ∀ k, jC.mapOcc (val' k) = qB.val k)
    (hMarg : General.IsTiedFreeMixed f (q.marginal e)
      (qB.marginal (eB.symm.trans e)) (Equiv.refl uIdx)) :
    General.IsTiedFreeMixed f₀ (q.marginal e)
      ((⟨ν, hν, C, inc', hinc', qB.idx, val'⟩ : TupleOver K S W hν B₀).marginal
        (eB.symm.trans e)) (Equiv.refl uIdx) := by
  sorry

end
end AEC
