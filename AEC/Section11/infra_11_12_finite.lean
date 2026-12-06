module

public import AEC.Section11.infra_11_12_finite_hull
public import AEC.Section11.infra_11_12_finite_chain
public import AEC.Section11.infra_11_12_finite_bound

/-!
Let X → Y be an arrow. A finite tuple d of Y is contained in a subextension X → U → Y whose complementary pieces have finite sizes.

For finite d, take an all-dominated object over X + d and embed it into Y by Proposition 7.5. Call its image U. Suppose one complementary piece of U is infinite. Choose a sequence (aᵢ : i < ω) from that piece. It is jointly fresh and hence product-independent over X. The witnessing-chain assertion of Theorem 7.13 retains this configuration in a chain inside U. The tuple d is finite, so Proposition 6.13 at the limit of cofinality ω makes tp(d/V_ω; U) free from some Vₙ. Proposition 6.12 then gives that aₙ and d have product over X. Domination makes tp(aₙ/U) free from X. This is impossible by Claim 11.11. Therefore every complementary piece of U is finite.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_12_finite (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ} {L : Set (Finset (Fin n))}
    (hL : Admissible n L) :
    ∃ μ0 : Cardinal.{u}, ∀ μ, μ0 ≤ μ → aleph0 ≤ μ → GLCategoricalAt D n L μ →
      ∀ (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
        X.UniformAt μ → Y.UniformAt μ →
        ∀ f : GeometricArrow K X Y, f.IsPointed PX PY →
          ∀ {ι : Type u} (d : ι → Σ t : Finset (Fin n), (Y.vertex t).carrier),
            #ι < aleph0 →
            ∃ (U : GeometricSystem K n L) (g : GeometricArrow K X U)
              (h : GeometricArrow K U Y)
              (extra : ∀ s, s ∈ L → Set (U.vertex s).carrier),
              U.UniformAt μ ∧ IsPointedSubextension D PX PY f g h extra ∧
              CoordinatesInImage h d ∧ ∀ s hs, #(↥(extra s hs)) < aleph0 := by
  obtain ⟨μH, hH⟩ := infra_11_12_finite_hull K D hD hL
  obtain ⟨μC, hC⟩ := infra_11_12_finite_chain K D hD hL
  obtain ⟨μB, hB⟩ := infra_11_12_finite_bound K D hD hL
  refine ⟨max μH (max μC μB), ?_⟩
  intro μ hμ hinf hcat X Y PX PY hX hY f hf ι d hfin
  have hμH : μH ≤ μ := le_trans (le_max_left _ _) hμ
  have hμC : μC ≤ μ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hμ
  have hμB : μB ≤ μ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hμ
  obtain ⟨U, g, h, extra, hU, hsub, himg⟩ :=
    hH μ hμH hinf hcat X Y PX PY hX hY f hf d hfin
  have hchain := hC μ hμC hinf hcat X Y U PX PY f g h extra hX hY hU hf hsub
  have hfinPieces := hB μ hμB hinf hcat X Y U PX PY f g h extra hX hY hU hf hsub hchain
  exact ⟨U, g, h, extra, hU, hsub, himg, hfinPieces⟩

end
end AEC
