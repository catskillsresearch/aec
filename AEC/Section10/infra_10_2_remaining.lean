module

public import AEC.Section10.ResultsSupport
public import AEC.Section10.infra_10_2_base
public import AEC.Section10.infra_10_2_type
public import AEC.Section10.infra_10_2_product
public import AEC.Section10.infra_10_2_delta

/-!
# Proposition 10.2

Assemble a closed level, a minimal type, its products, and the stabilized diagram of `M₀`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Remaining hole extracted from `infra_10_2_assemble`. -/
theorem infra_10_2_remaining (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] :
    ∃ D : MinimalData K, aleph0 ≤ D.lam0 ∧ D.LamClosed := by
  obtain ⟨lam0, hlam, hcl, M0, hM, hcard⟩ := infra_10_2_base K
  obtain ⟨realizes, hnon, hex, huniq⟩ := infra_10_2_type K hcl hM hcard
  obtain ⟨productCopies, hsing, hempty⟩ := infra_10_2_product K realizes
  obtain ⟨Delta, hDelta, hDeltaS, hDeltaR⟩ := infra_10_2_delta K M0 hM
  exact ⟨
    { lam0 := lam0
      M0 := M0
      inM0 := hM
      card_eq := hcard
      realizes := realizes
      productCopies := productCopies
      nonalgebraic := hnon
      singleton := hsing
      empty := hempty
      exists_ext := hex
      unique_ext := huniq
      Delta := Delta
      Delta_base := hDelta
      Delta_strong := hDeltaS
      Delta_reflect := hDeltaR },
    hlam, hcl⟩

end
end AEC
