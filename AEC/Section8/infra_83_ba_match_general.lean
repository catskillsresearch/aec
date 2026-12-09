module

public import AEC.Section8.Lemma83GeneralStages
public import AEC.Section8.TiedAlongGeneral

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: AEC/Section8/text.md:42
- step: Bounded horizontal arity: matching a bounded list with an actual sample tuple.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Matching a bounded list with an actual sample tuple** (proof of Lemma 8.3, aec.tex 3372-3383):
for a bounded list `u = (b, c)` of `Y_H` whose entries use at most `q` horizontal indices,
"Take an actual sample homogeneous at these arities, with a horizontal index set containing an order
copy of H. The specified positions match those representing an actual tuple u_* ∈ Y and its images
under the corresponding actual retractions. Choose the sample with order saturation above λ. Extend
the partial matches to embeddings of the entire orders J_H, W_H into the respective sample orders.
... The host-order embedding identifies u with u_* and embeds X_H into X. ... We next prove the
stronger assertion needed for isolation: tp(u_*/X) is the free extension of tp(u/X_H)" (here only
the identification `hExt`; (7) is derived in `infra_83_isolation_matched_general`). "The images of
u_* under the λ selected actual retractions belong to the embedded X_H" (`himg`); "The actual
sample pair is all-dominated" (`hIso`). The sample level is in `R` (`SL.expands`).
REPAIR OF STUB DECOMPOSITION (Dec 8 night; not of the paper): second piece of
`infra_83_bounded_arity_isolation_general`. -/
theorem infra_83_ba_match_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalUnbounded K] (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hiso : P.CommutesWithIso)
    (hTA : P.TiedAlongGeneral) (hord : IsOrdinaryScheme W)
    (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R)
    {SL : SampleLang83G W P R} {Hc : Hulls83G SL} (D : Template83G W P R DD SL Hc)
    (hLS : D.VertexLS)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ D.T) (q : ℕ)
    (cIdx : Type u) (c : cIdx → Occurrence K S (W.asSystem (D.hT.1 hI) (D.Y I hI)))
    (hc : #cIdx < #I) (hq : ∀ k, D.HorizSupport I hI q (c k)) :
    ∃ l, ∃ hl : l ∈ W.eligible, l ∈ R ∧ #I ≤ l ∧
      ∃ (A U : W.Object l hl) (toA : SystemArrow K S (W.asSystem (D.hT.1 hI) (D.X I hI))
          (W.asSystem hl A)) (htoA : W.permitted (X := D.X I hI) (Y := A) toA)
        (incl : SystemArrow K S (W.asSystem hl A) (W.asSystem hl U))
        (hincl : W.permitted (X := A) (Y := U) incl)
        (ι : Type u) (r : ι → SystemArrow K S (W.asSystem hl U) (W.asSystem hl A)),
        (∀ i, W.permitted (X := U) (Y := A) (r i)) ∧ #ι = #I ∧
        (∀ a : Occurrence K S (W.asSystem hl A),
          Finite {i : ι // (r i).onVertex a.1 (incl.onVertex a.1 a.2) ≠ a.2}) ∧
        ∃ dU : D.bIdx I hI ⊕ cIdx → Occurrence K S (W.asSystem hl U),
          #(D.bIdx I hI ⊕ cIdx) < #I ∧
          (∀ i s, ∃ y, toA.onVertex (dU s).1 y = (r i).onVertex (dU s).1 (dU s).2) ∧
          SameGaloisType (asTuple (D.incl I hI) (hLS.1 I hI).1 (seqJoint (D.b I hI) c))
            ((asTuple incl hincl dU).restrict toA htoA) (Equiv.refl _) (Equiv.refl _) ∧
          IsRelativelyIsolated (uIdx := D.bIdx I hI) (cIdx := cIdx) (asTuple incl hincl dU)
            (Equiv.refl _) := by
  sorry

end
end AEC
