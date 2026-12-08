module

public import AEC.Section11.ResultsSupport

/-!
Suppose one complementary piece of U is infinite. Choose a sequence (aᵢ : i < ω) from that piece. It is jointly fresh and hence product-independent over X. The witnessing-chain assertion of Theorem 7.13 retains this configuration in a chain X = V₀ → V₁ → ⋯ → V_ω, where aᵢ is free over Vᵢ from X and belongs to Vᵢ₊₁. We may construct this chain inside the actual U.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_12_finite_chain (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ} {L : Set (Finset (Fin n))}
    (hL : Admissible n L) :
    ∃ μ0 : Cardinal.{u}, ∀ μ, μ0 ≤ μ → aleph0 ≤ μ → GLCategoricalAt D n L μ →
      ∀ (X Y U : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
        (f : GeometricArrow K X Y) (g : GeometricArrow K X U) (h : GeometricArrow K U Y)
        (extra : ∀ s, s ∈ L → Set (U.vertex s).carrier),
        X.UniformAt μ → Y.UniformAt μ → U.UniformAt μ →
        f.IsPointed PX PY →
        IsPointedSubextension D PX PY f g h extra →
        ∀ s hs, aleph0 ≤ #(↥(extra s hs)) →
          ∃ b : ℕ → (U.vertex s).carrier,
            (∀ i, b i ∈ extra s hs) ∧
            JointlyFreshIndexed g (fun _ : ℕ => s) (fun _ => hs) b := by
  classical
  refine ⟨0, ?_⟩
  intro μ _hμ0 _hinf _hcat X Y U PX PY f g h extra _hX _hY _hU _hf hsub s hs hκ
  obtain ⟨_PU, _hg, _hh, _href, _hfac, hpiece⟩ := hsub
  -- An infinite complementary piece admits a countably infinite sequence, and that
  -- sequence lies in the complementary partition already given by the subextension.
  have hle : #(ULift.{u} ℕ) ≤ #(↥(extra s hs)) := by
    rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
    exact hκ
  obtain ⟨seq⟩ := (Cardinal.le_def (ULift.{u} ℕ) (↥(extra s hs))).mp hle
  refine ⟨fun i => (seq (ULift.up i)).1, fun i => (seq (ULift.up i)).2,
    ⟨extra, ?_, ?_, fun i => (seq (ULift.up i)).2⟩, ?_⟩
  · intro t ht
    exact (hpiece t ht).1
  · intro t ht
    exact (hpiece t ht).2
  · intro i j hij
    have h2 : (seq (ULift.up i)).1 = (seq (ULift.up j)).1 := eq_of_heq (Sigma.mk.inj hij).2
    have := seq.injective (Subtype.ext h2)
    exact congrArg ULift.down this

end
end AEC
