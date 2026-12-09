module

public import AEC.Section8.Lemma83GeneralStages
public import AEC.Section7.infra_79s_mixed_76

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: AEC/Section8/text.md:42
- step: Bounded horizontal arity: isolation from a matched actual sample tuple (any scheme).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Isolation from a matched sample tuple, at levels of `T`** (proof of Lemma 8.3, "Bounded
horizontal arity", aec.tex 3381-3385): for `A' ≤ Y'` at `ν` and an actual pair `A ≤ U` at
`l ≥ ν` with `toA : A' → A` ("The host-order embedding identifies u with u_* and embeds X_H into
X"), `ν` retractions `r_i : U → A` almost fixing `A`, a tuple `u_* = dU` of `U` identified with
`u = d'` over `A'` whose retraction images lie in `toA[A']` ("The images of u_* under the λ selected
actual retractions belong to the embedded X_H") and whose type over `A` is isolated relative to its
first part ("The actual sample pair is all-dominated"): then `tp(u/A')` is isolated relative to its
first part ("Apply Lemma 7.6 to (7) ... It follows that tp(b, c/X_H) is isolated relative to b").
The any-scheme form of the conclusion of `infra_83_isolation_of_matched_tuple`. -/
def MatchedIsolation83 {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (T : Set Cardinal.{u}) : Prop :=
  ∀ ν l (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν ∈ T → l ∈ T → ν ≤ l →
  ∀ (A U : W.Object l hl) (A' Y' : W.Object ν hν)
    (toA : SystemArrow K S (W.asSystem hν A') (W.asSystem hl A))
    (htoA : W.permitted (X := A') (Y := A) toA)
    (incl : SystemArrow K S (W.asSystem hl A) (W.asSystem hl U))
    (hincl : W.permitted (X := A) (Y := U) incl)
    (incl' : SystemArrow K S (W.asSystem hν A') (W.asSystem hν Y'))
    (hincl' : W.permitted (X := A') (Y := Y') incl')
    {ι : Type u} (r : ι → SystemArrow K S (W.asSystem hl U) (W.asSystem hl A)),
    (∀ i, W.permitted (X := U) (Y := A) (r i)) → #ι = ν →
    (∀ a : Occurrence K S (W.asSystem hl A),
      Finite {i : ι // (r i).onVertex a.1 (incl.onVertex a.1 a.2) ≠ a.2}) →
    ∀ {uIdx cIdx : Type u} (d' : uIdx ⊕ cIdx → Occurrence K S (W.asSystem hν Y'))
      (dU : uIdx ⊕ cIdx → Occurrence K S (W.asSystem hl U)),
    #(uIdx ⊕ cIdx) < ν →
    (∀ i s, ∃ y, toA.onVertex (dU s).1 y = (r i).onVertex (dU s).1 (dU s).2) →
    SameGaloisType (asTuple incl' hincl' d') ((asTuple incl hincl dU).restrict toA htoA)
      (Equiv.refl _) (Equiv.refl _) →
    IsRelativelyIsolated (uIdx := uIdx) (cIdx := cIdx) (asTuple incl hincl dU) (Equiv.refl _) →
    IsRelativelyIsolated (uIdx := uIdx) (cIdx := cIdx) (asTuple incl' hincl' d') (Equiv.refl _)

theorem MatchedIsolation83.mono {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {T R : Set Cardinal.{u}} (h : MatchedIsolation83 W T) (hRT : R ⊆ T) :
    MatchedIsolation83 W R :=
  fun ν l hν hl hνR hlR => h ν l hν hl (hRT hνR) (hRT hlR)

/-- **Isolation from a matched sample tuple, any scheme** (aec.tex 3381-3385; the any-scheme port
of `infra_83_isolation_of_matched_tuple`): at sufficiently closed levels ("Choose a test bound
χ < λ above the costs for the arity of u, and retain a set of κ selected retractions with
χ + ℵ₀ < κ < λ ... That Lemma gives (7)", Lemma 6.11; "Apply Lemma 7.6 to (7); its fragment bound
is below λ by closure"). REPAIR OF STUB DECOMPOSITION (Dec 8 night; not of the paper): third piece
of `infra_83_bounded_arity_isolation_general`; its closed levels are intersected into `R` in
`infra_83_values_general` (3363 "Let H be a well-order of a sufficiently closed input size λ"). -/
theorem infra_83_isolation_matched_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalUnbounded K] (W : WorkingScheme K S)
    (hpack : IsWorkingPackage W) :
    ∃ T, EligibleSubclass W.eligible T ∧ MatchedIsolation83 W T := by
  sorry

end
end AEC
