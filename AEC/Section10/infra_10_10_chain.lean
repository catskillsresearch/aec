module

public import AEC.Section10.ResultsSupport
public import AEC.Section4.StableDiagramConstruction
public import AEC.Section4.ClosedLevels
public import Mathlib.Data.Fintype.Card

/-!
# Hole tip `infra_10_10_chain`

Löwenheim–Skolem chain that cuts a bad pointed pair down to size `λ`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal Ordinal Function

/-- The stabilized diagram of `M₀` passes to a strong submodel that still contains the copy. -/
def DiagramRestricts {K : AbstractElementaryClass.{u}} (D : MinimalData K) : Prop :=
  ∀ (N M : Model K.τ)
    (c : Language.Embedding K.τ D.M0.carrier M.carrier)
    (i : Language.Embedding K.τ N.carrier M.carrier),
    D.Delta M c → K.Strong i →
    ∀ himg : ∀ x, ∃ y, i y = c x,
    D.Delta N (factorEmbedding c i himg)

theorem infra_10_10_chain {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    {lam : Cardinal.{u}} (hlam : D.lam0 < lam) (hls : ls K ≤ lam) {A B : PointedModel K D}
    (f : Language.Embedding K.τ A.M.carrier B.M.carrier) (hf : K.Strong f)
    (hcopy : f.comp A.copy = B.copy) (hcard : lam ≤ Model.card A.M)
    (hP : ∀ y, InPointSet D B.M B.copy y ↔ ∃ x, InPointSet D A.M A.copy x ∧ f x = y)
    (hsurj : ¬ Function.Surjective f) (hΔ : DiagramRestricts D) :
    ∃ (A' B' : PointedModel K D) (f' : Language.Embedding K.τ A'.M.carrier B'.M.carrier),
      K.Strong f' ∧ f'.comp A'.copy = B'.copy ∧ Model.card A'.M = lam ∧
        Model.card B'.M = lam ∧ (∀ y, InPointSet D B'.M B'.copy y → ∃ x, f' x = y) ∧
          ¬ Function.Surjective f' := by
  classical
  -- `λ₀` is infinite: a non-surjective self-embedding of equal finite cardinals is impossible.
  have hinf0 : ℵ₀ ≤ D.lam0 := by
    obtain ⟨N, g, a, _, _, hN, _, hmiss⟩ :=
      D.exists_ext D.M0 (Language.Embedding.refl K.τ D.M0.carrier) D.inM0
        (K.strong_refl _ D.inM0) D.card_eq
    have hns : ¬ Surjective (⇑g) := fun hs => by
      obtain ⟨b, hb⟩ := hs a
      exact hmiss b hb
    by_contra hsmall
    have hlt : #D.M0.carrier < ℵ₀ := by
      have hmk : #D.M0.carrier = D.lam0 := by simpa [Model.card] using D.card_eq
      rw [hmk]
      exact lt_of_not_ge hsmall
    have hltN : #N.carrier < ℵ₀ := by
      have hmk : #N.carrier = D.lam0 := by simpa [Model.card] using hN
      rw [hmk]
      exact lt_of_not_ge hsmall
    haveI : Finite D.M0.carrier := mk_lt_aleph0_iff.mp hlt
    haveI : Finite N.carrier := mk_lt_aleph0_iff.mp hltN
    have heq : #D.M0.carrier = #N.carrier := by
      have h1 : #D.M0.carrier = D.lam0 := by simpa [Model.card] using D.card_eq
      have h2 : #N.carrier = D.lam0 := by simpa [Model.card] using hN
      exact h1.trans h2.symm
    have eeqv : D.M0.carrier ≃ N.carrier := Classical.choice (Cardinal.eq.mp heq)
    haveI : Fintype D.M0.carrier := Fintype.ofFinite _
    haveI : Fintype N.carrier := Fintype.ofFinite _
    exact hns ((Finite.injective_iff_surjective_of_equiv eeqv).mp g.injective)
  have hinf : ℵ₀ ≤ lam := hinf0.trans (le_of_lt hlam)
  have hreg : (Order.succ D.lam0).IsRegular := isRegular_succ hinf0
  have hρle : Order.succ D.lam0 ≤ lam := Order.succ_le_of_lt hlam
  let δ : Ordinal := (Order.succ D.lam0).ord
  have hδcof : δ.cof = Order.succ D.lam0 := hreg.cof_ord
  have hBlarge : lam ≤ Model.card B.M := by
    have hle : #A.M.carrier ≤ #B.M.carrier := mk_le_of_injective f.injective
    have hA : lam ≤ #A.M.carrier := by simpa [Model.card] using hcard
    simpa [Model.card] using hA.trans hle
  obtain ⟨b0, hb0⟩ : ∃ b0 : B.M.carrier, ∀ x, f x ≠ b0 := by
    rw [Surjective] at hsurj
    push Not at hsurj
    simpa using hsurj
  obtain ⟨seed, hseed⟩ :=
    (le_mk_iff_exists_set).mp (by simpa [Model.card] using hcard)
  sorry

end
end AEC
