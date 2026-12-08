module

public import AEC.Section6.GeneralParameterOrbits

/-!
- result: Lemma 6.1 (parameter orbits for a scheme), general working scheme
- step: there are at most χ profiles over at most χ parameter positions
- excerpt: aec.tex 3642 "There are at most χ profiles over at most χ parameters."; 2578 "If χ > b + σ and χ^σ = χ".
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_61s_profile_card {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {F : TermTemplate K S} (fs : F.FiniteSupport) {ι I : Type u} (P : Set I)
    {σ χ b : Cardinal.{u}} (hσ : ℵ₀ ≤ σ) (hpow : χ ^ σ = χ) (hb : b + σ < χ)
    (hlab : #(Σ v, fs.Lab v) ≤ b) (hι : #ι ≤ σ) (hP : #P ≤ χ) :
    #(OrbProfile fs ι P) ≤ χ := by
  sorry

end
end AEC
