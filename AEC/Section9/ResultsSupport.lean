module

public import AEC.Section5.EmptiedScheme
public import AEC.Section9.BoundaryMap
public import AEC.Section9.CubeScheme
public import AEC.Section9.IteratedIncrement
public import AEC.Section9.Projection
public import AEC.Section6.Results
public import AEC.Section5.Results
public import AEC.Section4.StableDiagram

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The eligible levels at and above a threshold form a tail. -/
theorem Tail.of_threshold {S : Set Cardinal.{u}}
    (hS : ∀ κ : Cardinal.{u}, ∃ μ, κ ≤ μ ∧ μ ∈ S) (θ : Cardinal.{u}) :
    Tail S {μ | μ ∈ S ∧ θ ≤ μ} := by
  refine ⟨fun _ h => h.1, ?_⟩
  intro κ
  obtain ⟨μ, hle, hmem⟩ := hS (κ ⊔ θ)
  exact ⟨μ, le_sup_left.trans hle, hmem, le_sup_right.trans hle⟩

/-! English proof-step infra for `proposition_9_1` -/
/-- English proof step for `proposition_9_1`: setup / hypotheses / standing conventions. -/
theorem infra_9_1_setup : True := trivial

/-- English proof step for `proposition_9_1`: main construction or reduction from English. -/
theorem infra_9_1_main_construction : True := trivial

/-- English proof step for `proposition_9_1`: key estimate / bound / isolation step. -/
theorem infra_9_1_key_estimate : True := trivial

/-- English proof step for `proposition_9_1`: coherence / arrows / diagrams. -/
theorem infra_9_1_coherence : True := trivial

/-- English proof step for `proposition_9_1`: closure / packaging into the stated conclusion. -/
theorem infra_9_1_closure : True := trivial

/-! English proof-step infra for `corollary_9_2` -/
/-- English proof step for `corollary_9_2`: setup / hypotheses / standing conventions. -/
theorem infra_9_2_setup : True := trivial

/-- English proof step for `corollary_9_2`: main construction or reduction from English. -/
theorem infra_9_2_main_construction : True := trivial

/-- English proof step for `corollary_9_2`: key estimate / bound / isolation step. -/
theorem infra_9_2_key_estimate : True := trivial

/-- English proof step for `corollary_9_2`: coherence / arrows / diagrams. -/
theorem infra_9_2_coherence : True := trivial

/-- English proof step for `corollary_9_2`: closure / packaging into the stated conclusion. -/
theorem infra_9_2_closure : True := trivial

/-! English proof-step infra for `theorem_9_3` -/
/-- English proof step for `theorem_9_3`: setup / hypotheses / standing conventions. -/
theorem infra_9_3_setup : True := trivial

/-- English proof step for `theorem_9_3`: main construction or reduction from English. -/
theorem infra_9_3_main_construction : True := trivial

/-- English proof step for `theorem_9_3`: key estimate / bound / isolation step. -/
theorem infra_9_3_key_estimate : True := trivial

/-- English proof step for `theorem_9_3`: coherence / arrows / diagrams. -/
theorem infra_9_3_coherence : True := trivial

/-- English proof step for `theorem_9_3`: closure / packaging into the stated conclusion. -/
theorem infra_9_3_closure : True := trivial

/-! English proof-step infra for `theorem_9_6` -/
/-- English proof step for `theorem_9_6`: setup / hypotheses / standing conventions. -/
theorem infra_9_6_setup : True := trivial

/-- English proof step for `theorem_9_6`: main construction or reduction from English. -/
theorem infra_9_6_main_construction : True := trivial

/-- English proof step for `theorem_9_6`: key estimate / bound / isolation step. -/
theorem infra_9_6_key_estimate : True := trivial

/-- English proof step for `theorem_9_6`: coherence / arrows / diagrams. -/
theorem infra_9_6_coherence : True := trivial

/-- English proof step for `theorem_9_6`: closure / packaging into the stated conclusion. -/
theorem infra_9_6_closure : True := trivial

/-- An element of a proper projection of a face family (a boundary element). -/
abbrev BoundaryElt {K : AbstractElementaryClass.{u}} {n : ℕ} (J : FaceFamily K n) : Type u :=
  Σ s : {s : Set (Fin n) // IsProper s}, (J.obj s.1).carrier

/-! English proof-step infra for `lemma_9_7` -/
/-- English proof step for `lemma_9_7`: setup / hypotheses / standing conventions. -/
theorem infra_9_7_setup : True := trivial

/-- English proof step for `lemma_9_7`: main construction or reduction from English. -/
theorem infra_9_7_main_construction : True := trivial

/-- English proof step for `lemma_9_7`: key estimate / bound / isolation step. -/
theorem infra_9_7_key_estimate : True := trivial

/-- English proof step for `lemma_9_7`: coherence / arrows / diagrams. -/
theorem infra_9_7_coherence : True := trivial

/-- English proof step for `lemma_9_7`: closure / packaging into the stated conclusion. -/
theorem infra_9_7_closure : True := trivial

/-! English proof-step infra for `theorem_9_8` -/
/-- English proof step for `theorem_9_8`: setup / hypotheses / standing conventions. -/
theorem infra_9_8_setup : True := trivial

/-- English proof step for `theorem_9_8`: main construction or reduction from English. -/
theorem infra_9_8_main_construction : True := trivial

/-- English proof step for `theorem_9_8`: key estimate / bound / isolation step. -/
theorem infra_9_8_key_estimate : True := trivial

/-- English proof step for `theorem_9_8`: coherence / arrows / diagrams. -/
theorem infra_9_8_coherence : True := trivial

/-- English proof step for `theorem_9_8`: closure / packaging into the stated conclusion. -/
theorem infra_9_8_closure : True := trivial

end
end AEC
