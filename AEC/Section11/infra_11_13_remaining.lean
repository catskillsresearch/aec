module

public import AEC.Section11.infra_11_13_above

/-!
# Hole tip `infra_11_13_remaining`

Claim 11.13 on the tail of eligible levels above its threshold.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_13_remaining (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ T, ∃ hT : Tail W.eligible T,
      ∀ μ (hμ : μ ∈ T), GLCategoricalAt D n L μ →
      ∀ (Xg Ug : GeometricSystem K n L) (PX : Xg.IsPointed D) (PU : Ug.IsPointed D)
        (f : GeometricArrow K Xg Ug), f.IsPointed PX PU →
        ∀ {ι : Type u} (label : ι → Finset (Fin n)) (active : ∀ i, label i ∈ L)
        (b : ∀ i, (Ug.vertex (label i)).carrier),
        Xg.UniformAt μ → Ug.UniformAt μ → #ι < μ →
        EnumeratesComplements f label active b →
        (∀ (Xs Us : W.Object μ (Tail.mem hT hμ))
          (sf : SystemArrow K S (W.asSystem _ Xs) (W.asSystem _ Us))
          (hsf : W.permitted (X := Xs) (Y := Us) sf)
          (FX : SchemeFace W (Tail.mem hT hμ) Xs Xg)
          (FU : SchemeFace W (Tail.mem hT hμ) Us Ug),
          SchemeFacesAgree f sf FX FU →
          AllDominated sf hsf ι (fun i =>
            FU.toOccurrence (⟨label i, active i, b i⟩ : Coordinate Ug))) ∧
        ∀ (Yg : GeometricSystem K n L) (PY : Yg.IsPointed D) (g : GeometricArrow K Xg Yg)
          (c : ∀ i, (Yg.vertex (label i)).carrier),
          g.IsPointed PX PY → Yg.UniformAt μ →
          JointlyFreshIndexed g label active c →
          ∃ h : GeometricArrow K Ug Yg, h.IsPointed PU PY ∧
            FactorsThrough g f h ∧ ∀ i, h.onVertex (label i) (b i) = c i := by
  obtain ⟨θ, hθ⟩ := infra_11_13_above K D hD S W hpack hL
  let T : Set Cardinal.{u} := {μ | μ ∈ W.eligible ∧ θ ≤ μ}
  have hT : Tail W.eligible T := by
    refine ⟨fun _ h => h.1, ?_⟩
    intro κ
    obtain ⟨μ, hle, hmem⟩ := W.eligible_unbounded (κ ⊔ θ)
    exact ⟨μ, le_sup_left.trans hle, hmem, le_sup_right.trans hle⟩
  refine ⟨T, hT, ?_⟩
  intro μ hμ hcat Xg Ug PX PU f hf ι label active b hX hU hι hEnum
  exact hθ μ hμ.1 hμ.2 hcat Xg Ug PX PU f hf label active b hX hU hι hEnum

end
end AEC
