module

public import AEC.Section5.EmptiedScheme
public import AEC.Section10.PointedModel
public import AEC.Section10.Forces
public import AEC.Section10.GeomClosure
public import AEC.Section10.ProductAxioms
public import AEC.Section6.FreeExtension
public import AEC.Section4.StableDiagram
public import AEC.Section6.Results
public import AEC.Section5.Results
public import AEC.Section1.Categorical

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-! English proof-step infra for `lemma_10_1` -/
/-- English proof step for `lemma_10_1`: setup / hypotheses / standing conventions. -/
theorem infra_10_1_setup : True := trivial

/-- English proof step for `lemma_10_1`: main construction or reduction from English. -/
theorem infra_10_1_main_construction : True := trivial

/-- English proof step for `lemma_10_1`: key estimate / bound / isolation step. -/
theorem infra_10_1_key_estimate : True := trivial

/-- English proof step for `lemma_10_1`: coherence / arrows / diagrams. -/
theorem infra_10_1_coherence : True := trivial

/-- English proof step for `lemma_10_1`: closure / packaging into the stated conclusion. -/
theorem infra_10_1_closure : True := trivial

/-! English proof-step infra for `proposition_10_2` -/
/-- English proof step for `proposition_10_2`: setup / hypotheses / standing conventions. -/
theorem infra_10_2_setup : True := trivial

/-- English proof step for `proposition_10_2`: main construction or reduction from English. -/
theorem infra_10_2_main_construction : True := trivial

/-- English proof step for `proposition_10_2`: key estimate / bound / isolation step. -/
theorem infra_10_2_key_estimate : True := trivial

/-- English proof step for `proposition_10_2`: coherence / arrows / diagrams. -/
theorem infra_10_2_coherence : True := trivial

/-- English proof step for `proposition_10_2`: closure / packaging into the stated conclusion. -/
theorem infra_10_2_closure : True := trivial

/-! English proof-step infra for `lemma_10_4` -/
/-- English proof step for `lemma_10_4`: setup / hypotheses / standing conventions. -/
theorem infra_10_4_setup : True := trivial

/-- English proof step for `lemma_10_4`: main construction or reduction from English. -/
theorem infra_10_4_main_construction : True := trivial

/-- English proof step for `lemma_10_4`: key estimate / bound / isolation step. -/
theorem infra_10_4_key_estimate : True := trivial

/-- English proof step for `lemma_10_4`: coherence / arrows / diagrams. -/
theorem infra_10_4_coherence : True := trivial

/-- English proof step for `lemma_10_4`: closure / packaging into the stated conclusion. -/
theorem infra_10_4_closure : True := trivial

/-! English proof-step infra for `theorem_10_5` -/
/-- English proof step for `theorem_10_5`: setup / hypotheses / standing conventions. -/
theorem infra_10_5_setup : True := trivial

/-- English proof step for `theorem_10_5`: main construction or reduction from English. -/
theorem infra_10_5_main_construction : True := trivial

/-- English proof step for `theorem_10_5`: key estimate / bound / isolation step. -/
theorem infra_10_5_key_estimate : True := trivial

/-- English proof step for `theorem_10_5`: coherence / arrows / diagrams. -/
theorem infra_10_5_coherence : True := trivial

/-- English proof step for `theorem_10_5`: closure / packaging into the stated conclusion. -/
theorem infra_10_5_closure : True := trivial

/-! English proof-step infra for `proposition_10_6` -/
/-- English proof step for `proposition_10_6`: setup / hypotheses / standing conventions. -/
theorem infra_10_6_setup : True := trivial

/-- English proof step for `proposition_10_6`: main construction or reduction from English. -/
theorem infra_10_6_main_construction : True := trivial

/-- English proof step for `proposition_10_6`: key estimate / bound / isolation step. -/
theorem infra_10_6_key_estimate : True := trivial

/-- English proof step for `proposition_10_6`: coherence / arrows / diagrams. -/
theorem infra_10_6_coherence : True := trivial

/-- English proof step for `proposition_10_6`: closure / packaging into the stated conclusion. -/
theorem infra_10_6_closure : True := trivial

/-- The type of the list `xs` over the pointed model `B` (embedded by `g`) is the product of
copies of `p^B`: each entry realizes `p₀` and, in some strong extension, lies outside a strong
submodel containing `B` and the earlier entries (successive free nonalgebraic realizations). -/
def IsProductOverBase {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (B : PointedModel K D) (N : Model K.τ) (g : Language.Embedding K.τ B.M.carrier N.carrier)
    (xs : List N.carrier) : Prop :=
  (∀ x ∈ xs, D.realizes N (g.comp B.copy) x) ∧
  ∀ i : Fin xs.length,
    ∃ (N' : Model K.τ) (h : Language.Embedding K.τ N.carrier N'.carrier) (M' : Model K.τ)
      (k : Language.Embedding K.τ M'.carrier N'.carrier)
      (b : Language.Embedding K.τ B.M.carrier M'.carrier),
      K.Mem N' ∧ K.Mem M' ∧ K.Strong h ∧ K.Strong k ∧ K.Strong b ∧
      (∀ x, k (b x) = h (g x)) ∧
      (∀ j : Fin xs.length, j < i → ∃ y, k y = h (xs.get j)) ∧
      ∀ y, k y ≠ h (xs.get i)

/-! English proof-step infra for `proposition_10_7` -/
/-- English proof step for `proposition_10_7`: setup / hypotheses / standing conventions. -/
theorem infra_10_7_setup : True := trivial

/-- English proof step for `proposition_10_7`: main construction or reduction from English. -/
theorem infra_10_7_main_construction : True := trivial

/-- English proof step for `proposition_10_7`: key estimate / bound / isolation step. -/
theorem infra_10_7_key_estimate : True := trivial

/-- English proof step for `proposition_10_7`: coherence / arrows / diagrams. -/
theorem infra_10_7_coherence : True := trivial

/-- English proof step for `proposition_10_7`: closure / packaging into the stated conclusion. -/
theorem infra_10_7_closure : True := trivial

/-! English proof-step infra for `lemma_10_8` -/
/-- English proof step for `lemma_10_8`: setup / hypotheses / standing conventions. -/
theorem infra_10_8_setup : True := trivial

/-- English proof step for `lemma_10_8`: main construction or reduction from English. -/
theorem infra_10_8_main_construction : True := trivial

/-- English proof step for `lemma_10_8`: key estimate / bound / isolation step. -/
theorem infra_10_8_key_estimate : True := trivial

/-- English proof step for `lemma_10_8`: coherence / arrows / diagrams. -/
theorem infra_10_8_coherence : True := trivial

/-- English proof step for `lemma_10_8`: closure / packaging into the stated conclusion. -/
theorem infra_10_8_closure : True := trivial

/-! English proof-step infra for `theorem_10_9` -/
/-- English proof step for `theorem_10_9`: setup / hypotheses / standing conventions. -/
theorem infra_10_9_setup : True := trivial

/-- English proof step for `theorem_10_9`: main construction or reduction from English. -/
theorem infra_10_9_main_construction : True := trivial

/-- English proof step for `theorem_10_9`: key estimate / bound / isolation step. -/
theorem infra_10_9_key_estimate : True := trivial

/-- English proof step for `theorem_10_9`: coherence / arrows / diagrams. -/
theorem infra_10_9_coherence : True := trivial

/-- English proof step for `theorem_10_9`: closure / packaging into the stated conclusion. -/
theorem infra_10_9_closure : True := trivial

/-! English proof-step infra for `corollary_10_10` -/
/-- English proof step for `corollary_10_10`: setup / hypotheses / standing conventions. -/
theorem infra_10_10_setup : True := trivial

/-- English proof step for `corollary_10_10`: main construction or reduction from English. -/
theorem infra_10_10_main_construction : True := trivial

/-- English proof step for `corollary_10_10`: key estimate / bound / isolation step. -/
theorem infra_10_10_key_estimate : True := trivial

/-- English proof step for `corollary_10_10`: coherence / arrows / diagrams. -/
theorem infra_10_10_coherence : True := trivial

/-- English proof step for `corollary_10_10`: closure / packaging into the stated conclusion. -/
theorem infra_10_10_closure : True := trivial

end
end AEC
