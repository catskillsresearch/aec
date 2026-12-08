module

public import AEC.Section7.infra_78s_eb_engine

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the successor step of the recursion — the next stage serves the at-most-λ requests of the current one (level-λ pairs, Lemma 6.9 copies over the new base) and, if some list is nonisolated relative to b, carries a nonfree extension of it
- excerpt: aec.tex 2969-2973 "At successor stages, process all at-most-λ lists in the current parameter sets. There are at most ρ^λ = ρ of them. Mixed Löwenheim--Skolem supplies the requested level-λ pairs. Lemma 6.9 supplies copies of each top list in the current base, at the test sizes below λ and with the displayed exception estimate. Their total number of coordinates is at most ρ. ... At any such stage, if some list d of length at most λ from S_i makes tp(b, d/X_i) nonisolated relative to b, apply Proposition 7.3. It gives a same-level extension of X_i in which this joint type has a nonfree extension while the b-marginal remains free. By type-identifying amalgamation, extend Y_i into a common Y_{i+1}, identifying the old (b, d) with that realization. The new base is the extension just chosen. Transitivity preserves (5). At other stages use compatible extensions and the bookkeeping closures."
- note: piece of `infra_78s_eb_matrix`; general-scheme counterpart of the single-model SuccessorStep / RnextClosure / Bookkeeping (successor part). The levels are drawn from an eligible subclass (Mixed Löwenheim–Skolem, Lemma 6.9, Proposition 7.3, type-identifying amalgamation at κ). Stub (Dec 8).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
  {W : WorkingScheme K S} {μ κ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
  {hκ : κ ∈ W.eligible} {X : W.Object μ hμ} {p : TupleOver K S W hμ X}
  {seq : ApproximationSequence p} {ρ : Cardinal.{u}}

/-- Successor bookkeeping, pairs, for one step `s → t` (stage form of `Matrix78.BkSucc1`). -/
def General.BkS1_78 (s t : General.Stage78 W hμ hκ X p seq ρ) (f : General.StageArr78 s t) : Prop :=
  ∀ (A0 : Set (Occurrence K S (W.asSystem hκ s.Xo))) (B0 : Set (Occurrence K S (W.asSystem hκ s.Yo))),
    A0 ⊆ s.R → B0 ⊆ s.Sb → #A0 ≤ μ → #B0 ≤ μ →
    ∃ (A V : W.Object μ hμ)
      (fa : SystemArrow K S (W.asSystem hμ A) (W.asSystem hκ t.Xo))
      (fv : SystemArrow K S (W.asSystem hμ V) (W.asSystem hκ t.Yo))
      (incl : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ V)),
      W.permitted (X := A) (Y := t.Xo) fa ∧ W.permitted (X := V) (Y := t.Yo) fv ∧
      W.permitted (X := A) (Y := V) incl ∧
      SystemArrow.comp incl fv = SystemArrow.comp fa t.j ∧
      f.fX.mapOcc '' A0 ⊆ Set.range fa.mapOcc ∧ f.fY.mapOcc '' B0 ⊆ Set.range fv.mapOcc ∧
      Set.range fa.mapOcc ⊆ t.R ∧ Set.range fv.mapOcc ⊆ t.Sb

/-- Successor bookkeeping, copies, for one step `s → t` (stage form of `Matrix78.BkSucc2`). -/
def General.BkS2_78 (s t : General.Stage78 W hμ hκ X p seq ρ) (f : General.StageArr78 s t) : Prop :=
  ∀ {J : Type u} (d : J → Occurrence K S (W.asSystem hκ s.Yo)), #J ≤ μ → (∀ a, d a ∈ s.Sb) →
    ∃ (κI : Type u) (fam : κI → J → Occurrence K S (W.asSystem hκ t.Xo)),
      μ ≤ #κI ∧ #(κI × J) < κ ∧ (∀ l a, fam l a ∈ t.R) ∧
      ∀ {ι : Type u} (Z : ι → Occurrence K S (W.asSystem hκ t.Xo)), #ι < μ →
        #{l : κI // ¬ W.DiagramEq (X := t.Yo) (Y := t.Xo)
          (typeJoint (p := asTuple t.j t.j_arrow (f.fY.mapOcc ∘ d)) Z)
          (seqJoint (fam l) Z)} ≤ #ι + ℵ₀

/-- The successor dichotomy for one step `s → t` (stage form of `Matrix78.Dich`). -/
def General.DichS78 (s t : General.Stage78 W hμ hκ X p seq ρ) (f : General.StageArr78 s t) : Prop :=
  (∃ (J : Type u) (d : J → Occurrence K S (W.asSystem hκ s.Yo)), #J ≤ μ ∧ (∀ a, d a ∈ s.Sb) ∧
      ¬ IsRelativelyIsolated (asTuple s.j s.j_arrow (seqJoint s.b d)) (Equiv.refl _)) →
    ∃ (J : Type u) (d : J → Occurrence K S (W.asSystem hκ s.Yo)), #J ≤ μ ∧ (∀ a, d a ∈ s.Sb) ∧
      ¬ IsRelativelyIsolated (asTuple s.j s.j_arrow (seqJoint s.b d)) (Equiv.refl _) ∧
      ¬ General.IsTiedFree f.fX
        ((asTuple t.j t.j_arrow (f.fY.mapOcc ∘ seqJoint s.b d)).restrict f.fX f.hfX)
        (asTuple t.j t.j_arrow (f.fY.mapOcc ∘ seqJoint s.b d)) (Equiv.refl _)

/-- **The successor step.** -/
theorem infra_78s_eb_succ (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ κ ρ, μ ∈ T → κ ∈ T → ∀ (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible),
        μ < ρ → ρ ^ μ = ρ → Order.succ ρ < κ →
        ∀ (X : W.Object μ hμ) (p : TupleOver K S W hμ X) (θ : Cardinal.{u}), ℵ₀ ≤ θ → θ < μ →
        (Finite p.idx ∨ (#p.idx ≤ θ ∧ General.SatisfiesContinuityTied Cl p)) → p.ν = μ →
        ∀ (seq : ApproximationSequence p) (s : General.Stage78 W hμ hκ X p seq ρ),
          ∃ t, ∃ f : General.StageArr78 s t,
            General.BkS1_78 s t f ∧ General.BkS2_78 s t f ∧ General.DichS78 s t f := by
  sorry

end
end AEC
