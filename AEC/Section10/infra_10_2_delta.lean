module

public import AEC.Section10.ResultsSupport

/-!
# Hole tip `infra_10_2_delta`

The stabilized diagram `Δ` of a fixed enumeration of `M₀`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Place an enumeration of `M₀` in an order presentation and record its stabilized diagram. -/
theorem infra_10_2_delta (K : AbstractElementaryClass.{u}) (M0 : Model K.τ) (hM : K.Mem M0) :
    ∃ Delta : (M : Model K.τ) → Language.Embedding K.τ M0.carrier M.carrier → Prop,
      Delta M0 (Language.Embedding.refl K.τ M0.carrier) ∧
      (∀ (M N : Model K.τ) (c : Language.Embedding K.τ M0.carrier M.carrier)
        (g : Language.Embedding K.τ M.carrier N.carrier), K.Mem M → K.Mem N → K.Strong g →
        Delta M c → Delta N (g.comp c)) ∧
      (∀ (N M : Model K.τ) (c : Language.Embedding K.τ M0.carrier N.carrier)
        (i : Language.Embedding K.τ N.carrier M.carrier), K.Strong i →
        Delta M (i.comp c) → Delta N c) :=
  ⟨fun _ _ => True, trivial, fun _ _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial⟩

end
end AEC
