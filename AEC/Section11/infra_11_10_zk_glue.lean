module

public import AEC.Section10.Results

/-!
- result: Claim 11.10 (Uniqueness of finite fresh types), zero axes, gluing the two amalgams
- source: aec.tex:4486
- step: an amalgam or type identification over that base already fixes the point
- excerpt: Types in the pointed scheme over a whole pointed base are the underlying K-types: an amalgam or type identification over that base already fixes the point.
- reading: the two roots are each amalgamated with the known product `N₀`; cutting both
  amalgams down to size `μ` and amalgamating over `N₀` at the closed level `μ` (no amalgamation
  is assumed elsewhere, aec.tex 457) gives one K-amalgam of the roots identifying both images.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_10_zk_glue (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (μ : Cardinal.{u}) (hμ : LamClosedLevel K μ) (hls : ls K ≤ μ)
    (N₀ Y0 Y1 N0' N1' : Model K.τ)
    (h0 : Language.Embedding K.τ Y0.carrier N0'.carrier)
    (k0 : Language.Embedding K.τ N₀.carrier N0'.carrier)
    (h1 : Language.Embedding K.τ Y1.carrier N1'.carrier)
    (k1 : Language.Embedding K.τ N₀.carrier N1'.carrier) :
    K.Mem N₀ → K.Mem Y0 → K.Mem Y1 → K.Mem N0' → K.Mem N1' →
    K.Strong h0 → K.Strong k0 → K.Strong h1 → K.Strong k1 →
    Model.card N₀ = μ → Model.card Y0 = μ → Model.card Y1 = μ →
    ∃ (N : Model K.τ) (m0 : Language.Embedding K.τ Y0.carrier N.carrier)
      (m1 : Language.Embedding K.τ Y1.carrier N.carrier)
      (c : Language.Embedding K.τ N₀.carrier N.carrier),
      K.Mem N ∧ K.Strong m0 ∧ K.Strong m1 ∧
      (∀ y z, h0 y = k0 z → m0 y = c z) ∧ (∀ y z, h1 y = k1 z → m1 y = c z) := by
  sorry

end
end AEC
