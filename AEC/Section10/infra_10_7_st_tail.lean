module

public import AEC.Section10.infra_10_7_st_defs

/-!
- result: Proposition 10.7 (Change of base for the geometry), converse
- source: aec.tex:4074
- step: Let B be a pointed model at a sufficiently closed level much larger than λ₀.
- excerpt: Let B be a pointed model at a sufficiently closed level much larger than $λ_{0}$. (Read as the closure tail of the single-model bounds inside the eligible subclass of Proposition 10.6, Convention 5.3.)
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The sufficiently closed levels of Proposition 10.7: an unbounded class of eligible levels of
the pointed scheme, each a closed single-model level above `λ₀`. -/
theorem infra_10_7_st_tail (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    (W : WorkingScheme K oneVertexShape.{u}) (hlev : ∀ μ ∈ W.eligible, D.lam0 < μ)
    (hT5 : ∃ T5 : Set Cardinal.{u}, EligibleSubclass W.eligible T5) :
    ∃ T : Set Cardinal.{u}, StrongTail W.eligible T ∧
      ∀ μ ∈ T, ClosedLevel K (singleModelData_of_categorical K).E (singleModelData_of_categorical K).D (singleModelData_of_categorical K).g μ ∧ D.lam0 < μ := by
  obtain ⟨T5, hT5⟩ := hT5
  refine ⟨{μ | μ ∈ General.closureTail (singleModelData_of_categorical K) T5 ∧ ℵ₀ < μ},
    ⟨⟨fun μ hμ => hT5.1 hμ.1.1, fun κ => ?_⟩, fun κ => ?_⟩,
    fun μ hμ => ⟨closedLevel_of_closureTail hμ.1 hμ.2, hlev μ (hT5.1 hμ.1.1)⟩⟩
  · obtain ⟨μ, hκ, hcl, h0, -⟩ :=
      general_closedTail_under (singleModelData_of_categorical K) T5 hT5.2.1 hT5.2.2 id κ
    exact ⟨μ, hκ, hcl, h0⟩
  · -- closure under `σ ↦ 2^σ` makes the closure point a strong limit
    obtain ⟨μ, hκ, hcl, h0, hpow⟩ :=
      general_closedTail_under (singleModelData_of_categorical K) T5 hT5.2.1 hT5.2.2
        (fun σ => (2 : Cardinal.{u}) ^ σ) κ
    refine ⟨μ, hκ, ⟨hcl, h0⟩, ⟨(aleph0_pos.trans h0).ne', fun x hx => ?_⟩⟩
    by_cases hxω : ℵ₀ ≤ x
    · exact hpow x hxω hx
    · obtain ⟨m, rfl⟩ := Cardinal.lt_aleph0.mp (not_le.mp hxω)
      have : (2 : Cardinal.{u}) ^ (m : Cardinal.{u}) < ℵ₀ := by
        exact Cardinal.power_lt_aleph0 (Cardinal.natCast_lt_aleph0 (n := 2)) (Cardinal.natCast_lt_aleph0 (n := m))
      exact this.trans h0

end
end AEC
