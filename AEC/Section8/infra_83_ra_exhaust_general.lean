module

public import AEC.Section8.RemoveArity83
public import AEC.Section8.TiedAlongGeneral


/-!
- result: Lemma 8.3 (The marked-pair template)
- source: AEC/Section8/text.md:42
- step: Removing the arity restriction: exhausting lists of uniformly bounded horizontal arity.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Exhausting lists** (proof of Lemma 8.3, aec.tex 3388-3390): "Choose nested bounded lists
exhausting Y_H in countably many steps. They may be chosen so that at each step every entry uses at
most a fixed finite number of horizontal indices: increase a cardinal bound cofinally to λ and the
finite index-arity bound at the same time. Every term has finite arity. Include also full
enumerations of small vertex witness models for finite index sets in the corresponding bounded part
of H. Their enumerated entries still have uniformly finite horizontal arity per entry, independently
of term depth." Stage `n` has size below `#I`, its entries have horizontal support at most `q n`
(`Template83G.HorizSupport`), and the vertex witness models (values of `F^b` on finite suborders)
are each enumerated inside one stage (`StageCover83`).
Bounded stages use `Template83G.smallF` (values of `F^b` on finite suborders are bounded) and
`EvalCol83G.hTL` (`ℵ₀ ≤ #I`); countable cofinality is `hcof`.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): second piece of
`infra_83_remove_arity_general`. -/
theorem infra_83_ra_exhaust_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalUnbounded K] (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hiso : P.CommutesWithIso)
    (hTA : P.TiedAlongGeneral) (hord : IsOrdinaryScheme W)
    (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R)
    {SL : SampleLang83G W P R} {Hc : Hulls83G SL} (D : Template83G W P R DD SL Hc)
    (hLS : D.VertexLS)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ D.T)
    (hcof : Ordinal.cof (#I).ord = ℵ₀) :
    ∃ (α : ℕ → Type u) (c : ∀ n, α n → Occurrence K S (W.asSystem (D.hT.1 hI) (D.Y I hI)))
      (e : ∀ n, α n → α (n + 1)) (q : ℕ → ℕ),
      (∀ n, #(α n) < #I) ∧ (∀ n i, c (n + 1) (e n i) = c n i) ∧ (∀ o, ∃ n i, c n i = o) ∧
      (∀ n i, D.HorizSupport I hI (q n) (c n i)) ∧ StageCover83 c := by
  sorry

end
end AEC
