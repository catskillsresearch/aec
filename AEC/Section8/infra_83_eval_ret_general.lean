module

public import AEC.Section8.infra_83_eval_occ_general

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: AEC/Section8/text.md:42
- step: the retractions of the evaluation and their supports.
-/

@[expose] public section

namespace AEC
namespace Charts83G

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof): 3348 "Include a sort of retraction indices and an evaluation function for a family r_i: Y → X from Corollary 6.16"; 3376 "The positions representing r_i(u) in J_H, for the λ distinguished retraction indices, require only the additional index i". The retraction `r_i` at the `i`-th distinguished retraction index is the expansion's `retFn`, and it adds only `i` to the horizontal support.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): leaf of `infra_83_eval_template_general`
(a field group of `Template83G` for the evaluation `X_I = N.pres J_I`, `Y_I = N.pres Z_I`).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): about the constructed occurrence map
`occo` of `infra_83_eval_occ_general` instead of an arbitrary `occH` (for an arbitrary map the
statement is false). -/
theorem infra_83_eval_ret_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} (Hc : Hulls83G SL) (A : EvalCol83G SL Hc)
    {fs : W.template.FiniteSupport} (N : General.NaturalPresentation W fs (fun J _ => IsPadded J)) :
    ∃ (ret : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T), I → ∀ v,
        ((W.asSystem (A.hT.1 hI) (Yo Hc A N I hI)).obj v).carrier → ((W.asSystem (A.hT.1 hI) (Xo Hc A N I hI)).obj v).carrier),
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T), ∀ i v y,
        occo Hc A N I hI ⟨v, (inclo Hc A N I hI).onVertex v (ret I hI i v y)⟩ =
          @Language.Structure.funMap SL.L _ (A.lstr I hI) 2 (SL.retFn v)
            ![A.seq I hI i SL.retSlot, occo Hc A N I hI ⟨v, y⟩]) ∧
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T), ∀ i v y (s : Finset I), InSupp83 (FbT Hc) I s (Sum.inr v) ((eYo Hc A N I hI v).symm y) →
        InSupp83 (FbT Hc) I (insert i s) (Sum.inl v) ((eXo Hc A N I hI v).symm (ret I hI i v y))) := by
  sorry

end Charts83G
end AEC
