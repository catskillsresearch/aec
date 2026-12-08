module

public import AEC.Section7.GeneralPackage

/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- source: aec.tex:3022–3026 ("Fix any bounded tuple d in U'. The tuple (b, d) is still bounded at ν. The maps in (6) place all its images in A'. ... Lemma 6.17 gives tp(b, d/A) = tp(b, d/A')^fr_A. The type on the left is isolated, by the length-ν assertion at level λ. Its uniform fragment bound for the actual arity |b, d| < ν is below ν. Downward transfer gives isolation of tp(b, d/A') relative to b.")
- step: This argument applies separately to every bounded d ⊆ U'; it makes no assumption that d lies in one stage of the countable construction. Thus U' is all-dominated over A' + b.
- note: general-scheme version of `infra_79_descent` (single-model). Ingredients: Lemma 6.17
  (`general_lemma_6_17`, proved for arbitrary schemes) and the mixed-level Lemma 7.6
  (aec.tex 2802: "The second assertion also holds when A is at a smaller eligible level than B").
- excerpt: Downward transfer gives isolation of tp(b, d/A') relative to b. ... Thus U' is all-dominated over A' + b.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Theorem 7.9, descent (arbitrary scheme).** Level-`λ` pair `A ≤ U`, level-`ν` pair
`A' ≤ U'` (`ν ≤ λ` sufficiently closed) with a commuting square and `ν` approximate retractions
`r_j : U → A` that almost fix `A` and send `U'` into `A'`. If every `tp(bU, c/A)` with `|c| < ν`
is isolated relative to `bU` (the image of a bounded `b'` in `U'`), then `U'` is all-dominated
over `A' + b'`. -/
theorem infra_79s_descent {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν ≤ l →
      ∀ (A U : W.Object l hl) (A' U' : W.Object ν hν)
        (toA : SystemArrow K S (W.asSystem hν A') (W.asSystem hl A))
        (toU : SystemArrow K S (W.asSystem hν U') (W.asSystem hl U))
        (incl : SystemArrow K S (W.asSystem hl A) (W.asSystem hl U))
        (incl' : SystemArrow K S (W.asSystem hν A') (W.asSystem hν U'))
        (htoA : W.permitted (X := A') (Y := A) toA)
        (htoU : W.permitted (X := U') (Y := U) toU)
        (hincl : W.permitted (X := A) (Y := U) incl)
        (hincl' : W.permitted (X := A') (Y := U') incl'),
        (∀ v, (incl.onVertex v).comp (toA.onVertex v) =
          (toU.onVertex v).comp (incl'.onVertex v)) →
      ∀ {ιs : Type u} (r : ιs → SystemArrow K S (W.asSystem hl U) (W.asSystem hl A)),
        #ιs = ν → (∀ i, W.permitted (X := U) (Y := A) (r i)) →
        (∀ a : Occurrence K S (W.asSystem hl A),
          Finite {i : ιs // (r i).onVertex a.1 (incl.onVertex a.1 a.2) ≠ a.2}) →
        (∀ v i (x : ((W.asSystem hν U').obj v).carrier),
          ∃ y, toA.onVertex v y = (r i).onVertex v (toU.onVertex v x)) →
      ∀ {uIdx : Type u} (b' : uIdx → Occurrence K S (W.asSystem hν U'))
        (bU : uIdx → Occurrence K S (W.asSystem hl U)), #uIdx < ν →
        (∀ k, bU k = ⟨(b' k).1, toU.onVertex (b' k).1 (b' k).2⟩) →
        (∀ {J : Type u} (c : J → Occurrence K S (W.asSystem hl U)), #J < ν →
          IsRelativelyIsolated (uIdx := uIdx) (cIdx := J)
            (asTuple incl hincl (seqJoint bU c)) (Equiv.refl (uIdx ⊕ J))) →
        AllDominated incl' hincl' uIdx b' := by
  sorry

end
end AEC
