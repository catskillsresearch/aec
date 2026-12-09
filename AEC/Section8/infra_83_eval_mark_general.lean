module

public import AEC.Section8.infra_83_eval_occ_general

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: AEC/Section8/text.md:42
- step: the mark of Y_H, carried by the order maps and named by closed terms.
-/

@[expose] public section

namespace AEC
namespace Charts83G

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof): 3346 "... the inclusions, and the mark"; 3309 "An arrow is a commuting pair of componentwise strong embeddings taking the mark to the mark". The mark of `Y_I` is the set of occurrences the expansion's mark relation picks out; carried by `F^b(f)` (`hmark`) and named by closed terms (`markSupp`).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): leaf of `infra_83_eval_template_general`
(a field group of `Template83G` for the evaluation `X_I = N.pres J_I`, `Y_I = N.pres Z_I`).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): about the constructed occurrence map
`occo` of `infra_83_eval_occ_general` instead of an arbitrary `occH` (for an arbitrary map the
statement is false).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): `realEq` moved to the bounded-arity stage
(`infra_83_ba_mark_general`; 3372 "The mixed stationary prescription first shows that the mark in
Y_H realizes p_{X_H}"). -/
theorem infra_83_eval_mark_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} (Hc : Hulls83G SL) (A : EvalCol83G SL Hc)
    {fs : W.template.FiniteSupport} (N : General.NaturalPresentation W fs (fun J _ => IsPadded J)) :
    ∃ (bIdx : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T), Type u)
      (b : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T), bIdx I hI → Occurrence K S (W.asSystem (A.hT.1 hI) (Yo Hc A N I hI))),
      (∀ (I J : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] [LinearOrder J] [WellFoundedLT J] [Nonempty J] (f : I ↪o J) (hI : #I ∈ A.T) (hJ : #J ∈ A.T),
        ∃ σ : bIdx I hI ≃ bIdx J hJ, ∀ k,
          b J hJ (σ k) = ⟨(b I hI k).1, eYo Hc A N J hJ _
            (((FbT Hc).onOrder f).onVertex (Sum.inr _) ((eYo Hc A N I hI _).symm (b I hI k).2))⟩) ∧
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T), ∀ x,
        @Language.Structure.RelMap SL.L _ (A.lstr I hI) 1 SL.markRel ![x] ↔ ∃ k, x = occo Hc A N I hI (b I hI k)) ∧
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T), ∀ k (s : Finset I), s.Nonempty →
        InSupp83 (FbT Hc) I s (Sum.inr (b I hI k).1) ((eYo Hc A N I hI _).symm (b I hI k).2)) := by
  sorry

end Charts83G
end AEC
