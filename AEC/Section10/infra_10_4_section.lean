module

public import AEC.Section10.ResultsSupport
public import AEC.Section2.FiniteHull
public import AEC.Section4.StableDiagramConstruction

/-!
# Hole tip `infra_10_4_section`

Definition 10.3 (aec.tex 4012): "Two sections lie in a third section of size λ₀, by the
Löwenheim–Skolem axiom and coherence." A finite configuration `F ∪ {x}` of `M` lies in one
strong section `N` of size `λ₀` containing `M₀` (`λ₀` is a sufficiently closed level,
Proposition 10.2, so `LS(K) ≤ λ₀`).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_4_section (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : ls K ≤ D.lam0) (F : Set M.carrier) (hF : F.Finite) (x : M.carrier) :
    ∃ (N : Model K.τ) (g : Language.Embedding K.τ N.carrier M.carrier)
      (f0 : Language.Embedding K.τ D.M0.carrier N.carrier) (b : N.carrier),
      K.Mem N ∧ K.Strong g ∧ K.Strong f0 ∧ Model.card N = D.lam0 ∧
      g.comp f0 = incl ∧ g b = x ∧ ∀ a ∈ F, ∃ c, g c = a := by
  sorry

end
end AEC
