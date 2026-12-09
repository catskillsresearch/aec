module

public import AEC.Section7.infra_713s_wt_defs

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: the limit step: the coherent union of a chain of stages, mapped into the ambient
- excerpt: aec.tex 3062 "At limits take the coherent unions."
- note: piece of `infra_713s_witness` (Lemma 7.12(1), arbitrary scheme); general-scheme counterpart of `infra_712_limit`. Stub (Dec 8).
-/

@[expose] public section

namespace AEC
noncomputable section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **7.12(1) limit step (scheme).** -/
theorem infra_713s_wt_limit {W : WorkingScheme K S} (hW : IsWorkingPackage W) {μ : Cardinal.{u}}
    (hμ : μ ∈ W.eligible) (N : W.Object μ hμ) (ι : Type u) [LinearOrder ι] [Nonempty ι] :
    #ι ≤ μ →
    ∀ (M : ι → W.Object μ hμ)
      (m : ∀ {i j : ι}, i ≤ j → SystemArrow K S (W.asSystem hμ (M i)) (W.asSystem hμ (M j))),
      (∀ {i j : ι} (h : i ≤ j), W.permitted (X := M i) (Y := M j) (m h)) →
      (∀ {i j k : ι} (hij : i ≤ j) (hjk : j ≤ k) (v : S.Vertex),
        ((m hjk).onVertex v).comp ((m hij).onVertex v) = (m (hij.trans hjk)).onVertex v) →
      ∀ (g : ∀ i, SystemArrow K S (W.asSystem hμ (M i)) (W.asSystem hμ N)),
        (∀ i, W.permitted (X := M i) (Y := N) (g i)) →
        (∀ {i j : ι} (hij : i ≤ j) (v : S.Vertex),
          ((g j).onVertex v).comp ((m hij).onVertex v) = (g i).onVertex v) →
        ∃ (U : W.Object μ hμ) (u : ∀ i, SystemArrow K S (W.asSystem hμ (M i)) (W.asSystem hμ U))
          (h : SystemArrow K S (W.asSystem hμ U) (W.asSystem hμ N)),
          (∀ i, W.permitted (X := M i) (Y := U) (u i)) ∧ W.permitted (X := U) (Y := N) h ∧
          (∀ {i j : ι} (hij : i ≤ j) (v : S.Vertex),
            ((u j).onVertex v).comp ((m hij).onVertex v) = (u i).onVertex v) ∧
          (∀ v (x : ((W.asSystem hμ U).obj v).carrier), ∃ i y, (u i).onVertex v y = x) ∧
          ∀ i (v : S.Vertex), (h.onVertex v).comp ((u i).onVertex v) = (g i).onVertex v := by
  sorry

end
end AEC
