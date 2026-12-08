module

public import AEC.Section10.infra_10_7_st_defs

/-!
- result: Proposition 10.7 (Change of base for the geometry), converse
- source: aec.tex:4080
- step: To make the successor choice, include in the bounded match the entire enumeration of M₀,
  Z, and all earlier copies. ... Saturation realizes its joint diagram inside B. Diagram equality
  is witnessed by an isomorphism ... The total parameters at every choice are bounded at the level
  of B.
- note: one successor choice. `B` sits strongly in `N` and has size `μ`, a level of the
  single-model scheme; for any parameter set `Par ⊆ B` of size `< μ`, a strong hull of size `μ`
  in `N` through `B` and the list `xs` is isomorphic to `B` over `Par` (Proposition 4.3:
  "Diagram equality is witnessed by an isomorphism"), so pulling `xs` back realizes its joint
  diagram with `Par` inside `B`. The result is stated with the map `k : B → N` (strong, equal to
  `g` on `Par`, carrying the copy `y` to `xs`), which carries every finite comparison over `Par`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- One successor choice by saturation (aec.tex 4080): inside `M` (of size `μ`, a level of the
single-model scheme) a copy `y` of the list `xs` of `N` over a parameter set `Par` of size `< μ`,
witnessed by a strong `k : M → N` agreeing with `g` on `Par` and carrying `y` onto `xs`. -/
theorem infra_10_7_st_copies_step (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {μ : Cardinal.{u}} (hμ : μ ∈ (singleModelData_of_categorical K).eligible)
    (M N : Model K.τ) (hM : K.Mem M) (hN : K.Mem N) (hcM : Model.card M = μ)
    (g : Language.Embedding K.τ M.carrier N.carrier) (hg : K.Strong g)
    (xs : List N.carrier) (Par : Set M.carrier) (hPar : #Par < μ) :
    ∃ (y : List M.carrier) (k : Language.Embedding K.τ M.carrier N.carrier),
      K.Strong k ∧ (∀ p ∈ Par, k p = g p) ∧ y.map k = xs := by
  sorry

end
end AEC
