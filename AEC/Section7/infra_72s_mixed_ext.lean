module

public import AEC.Section7.infra_72_tied_of_isolated_scheme

/-!
- result: Lemma 7.2 (second assertion, mixed-level form), arbitrary working scheme
- step: the hypothesis tp(u, c/A)-extension read in level-ν sections
- excerpt: aec.tex 2850 "In the mixed-level case, perform these comparisons at the uniform test bound below the source level. Mixed realization supplies the required sections, and the same argument applies to those diagrams."
- note: piece of `infra_72s_tied_of_isolated_mixed`; scheme form of `infra_72_ext_factor` composed with the level-ν realization of `infra_78_same_level_realization`. Not a repair.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Lemma 7.2 mixed, the extension hypothesis in the sections.** `A → B₀ → B` factors `f`
with `B₀` at the level `ν` of `A`, and `C` (level `ν`) is a section of the host of `qB`
receiving `B₀` and the tuple. If `qB` restricted along `f` has the type of `q`, then the tuple
`val'` of `C`, read over `B₀` and restricted along `A → B₀`, has the type of `q`. -/
theorem infra_72s_mixed_ext {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A B₀ C : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f)
    (f₀ : SystemArrow K S (W.asSystem hν A) (W.asSystem hν B₀))
    (hf₀ : W.permitted (X := A) (Y := B₀) f₀)
    (j : SystemArrow K S (W.asSystem hν B₀) (W.asSystem hμ B))
    (hcomp : f₀.comp j = f)
    (q : TupleOver K S W hν A) (qB : TupleOver K S W hμ B) (eB : q.idx ≃ qB.idx)
    (jC : SystemArrow K S (W.asSystem hν C) (W.asSystem qB.hν qB.host))
    (hjC : W.permitted (X := C) (Y := qB.host) jC)
    (inc' : SystemArrow K S (W.asSystem hν B₀) (W.asSystem hν C))
    (hinc' : W.permitted (X := B₀) (Y := C) inc')
    (hsq : inc'.comp jC = j.comp qB.incl)
    (val' : qB.idx → Occurrence K S (W.asSystem hν C))
    (hval : ∀ k, jC.mapOcc (val' k) = qB.val k)
    (hExt : SameGaloisType q (qB.restrict f hf) eB (Equiv.refl qB.idx)) :
    SameGaloisType q
      ((⟨ν, hν, C, inc', hinc', qB.idx, val'⟩ : TupleOver K S W hν B₀).restrict f₀ hf₀)
      eB (Equiv.refl qB.idx) := by
  sorry

end
end AEC
