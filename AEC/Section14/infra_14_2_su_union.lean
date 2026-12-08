module

public import AEC.Section2.DirectedLimit
public import AEC.Section4.ClosedLevels

/-!
# Hole tip `infra_14_2_su_union` (Lemma 14.2, the limit of the countable closure)

aec.tex 5312 (Lemma 14.2, proof): "Take the unions of the chosen models through the countable
process. Coherence makes all successive and vertex inclusions strong, and the AEC chain axioms
give strong limit models U_{t,-} ≤_K X_{t,-} and U_{t,+} ≤_K X_{t,+}."

One vertex at a time: an increasing `ω`-sequence of strong submodels of `M` (increasing as
subsets of `M`) has a strong union in `M` whose image is the union of the images.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Finitely many sets of size at most an infinite `χ` have a sigma of size at most `χ`. -/
theorem su_card_sigma {ι : Type} [Finite ι] {β : ι → Type u} (S : ∀ j, Set (β j))
    {χ : Cardinal.{u}} (hχ : aleph0 ≤ χ) (h : ∀ j, #(S j) ≤ χ) : #(Σ j, S j) ≤ χ := by
  rw [mk_sigma]
  refine (sum_le_lift_mk_mul_iSup _).trans ?_
  have h1 : Cardinal.lift.{u} #ι ≤ χ :=
    (Cardinal.lift_lt_aleph0.2 (Cardinal.lt_aleph0_of_finite ι)).le.trans hχ
  have h2 : iSup (fun j => #(S j)) ≤ χ := ciSup_le' h
  exact (mul_le_mul' h1 h2).trans (mul_eq_self hχ).le

/-- Two sets of size at most an infinite `χ` have a union of size at most `χ`. -/
theorem su_card_union {α : Type u} {a b : Set α} {χ : Cardinal.{u}} (hχ : aleph0 ≤ χ)
    (ha : #a ≤ χ) (hb : #b ≤ χ) : #(↥(a ∪ b)) ≤ χ :=
  (mk_union_le a b).trans ((add_le_add ha hb).trans (add_eq_self hχ).le)

theorem infra_14_2_su_union (K : AbstractElementaryClass.{u}) (M : Model K.τ) (hM : K.Mem M)
    (N : ℕ → Model K.τ) (f : ∀ k, Language.Embedding K.τ (N k).carrier M.carrier)
    (hf : ∀ k, K.Strong (f k))
    (hmono : ∀ k, Set.range (f k) ⊆ Set.range (f (k + 1))) :
    ∃ (U : Model K.τ) (g : Language.Embedding K.τ U.carrier M.carrier),
      K.Mem U ∧ K.Strong g ∧ Set.range g = ⋃ k, Set.range (f k) := by
  sorry

end
end AEC
