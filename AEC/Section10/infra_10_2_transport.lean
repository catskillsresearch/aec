module

public import AEC.Section10.infra_10_2_free_ext

/-!
- result: Proposition 10.2 (A minimal type)
- source: aec.tex:4004 and 3990; Definition 10.3 (aec.tex 4010)
- step: A minimal p₀ therefore exists. Its unique nonalgebraic extensions are free by existence of free lifts.
- excerpt: A minimal $ p_{0}$ therefore exists. Its unique nonalgebraic extensions are free by existence of free lifts.
- note: K is categorical in λ₀, so the minimal type found over some λ₀-model is carried to the given
  `M₀` by an isomorphism. Realization of `p₀` is read as in Definition 10.3: "in a strong section
  N ≤_K M of size λ₀ containing M₀ ∪ {a}, the type tp(a/M₀) is p₀". Existence of nonalgebraic
  extensions is `infra_10_2_free_ext`; uniqueness is minimality.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- A minimal λ₀-type over some λ₀-model gives the realization predicate of Proposition 10.2 over
any λ₀-model `M₀`. -/
theorem infra_10_2_transport (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {lam0 : Cardinal.{u}} (hlam0 : LamClosedLevel K lam0) {As : Model K.τ} (hAs : K.Mem As)
    (hAsc : Model.card As = lam0) (ps : LamType K lam0 As) (hmin : ps.Minimal)
    {M0 : Model K.τ} (hM : K.Mem M0) (hcard : Model.card M0 = lam0) :
    ∃ realizes : (M : Model K.τ) → Language.Embedding K.τ M0.carrier M.carrier → M.carrier → Prop,
      (∀ a : M0.carrier, ¬ realizes M0 (Language.Embedding.refl K.τ M0.carrier) a) ∧
      (∀ (A : Model K.τ) (f : Language.Embedding K.τ M0.carrier A.carrier),
        K.Mem A → K.Strong f → Model.card A = lam0 →
        ∃ (N : Model K.τ) (g : Language.Embedding K.τ A.carrier N.carrier) (a : N.carrier),
          K.Mem N ∧ K.Strong g ∧ Model.card N = lam0 ∧ realizes N (g.comp f) a ∧ ∀ b, g b ≠ a) ∧
      (∀ (A : Model K.τ) (f : Language.Embedding K.τ M0.carrier A.carrier)
        (N1 N2 : Model K.τ)
        (g1 : Language.Embedding K.τ A.carrier N1.carrier)
        (g2 : Language.Embedding K.τ A.carrier N2.carrier)
        (a1 : N1.carrier) (a2 : N2.carrier),
        K.Mem A → K.Strong f → Model.card A = lam0 →
        K.Mem N1 → K.Mem N2 → Model.card N1 = lam0 → Model.card N2 = lam0 →
        K.Strong g1 → K.Strong g2 →
        realizes N1 (g1.comp f) a1 → realizes N2 (g2.comp f) a2 →
        (∀ b, g1 b ≠ a1) → (∀ b, g2 b ≠ a2) →
        ∃ (N : Model K.τ) (h1 : Language.Embedding K.τ N1.carrier N.carrier)
          (h2 : Language.Embedding K.τ N2.carrier N.carrier),
          K.Mem N ∧ K.Strong h1 ∧ K.Strong h2 ∧ h1 a1 = h2 a2 ∧ ∀ x, h1 (g1 x) = h2 (g2 x)) := by
  sorry

end
end AEC
