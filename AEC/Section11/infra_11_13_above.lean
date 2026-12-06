module

public import AEC.Section11.infra_11_13_dominated
public import AEC.Section11.infra_11_13_embed

/-!
If X → U has a bounded list b enumerating all its complementary pieces, then U is all-dominated over X + b. It embeds over X into any extension realizing a prescribed matching of these coordinates.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_13_above (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ θ : Cardinal.{u}, ∀ μ (hμ : μ ∈ W.eligible), θ ≤ μ → GLCategoricalAt D n L μ →
      ∀ (Xg Ug : GeometricSystem K n L) (PX : Xg.IsPointed D) (PU : Ug.IsPointed D)
        (f : GeometricArrow K Xg Ug), f.IsPointed PX PU →
        ∀ {ι : Type u} (label : ι → Finset (Fin n)) (active : ∀ i, label i ∈ L)
        (b : ∀ i, (Ug.vertex (label i)).carrier),
        Xg.UniformAt μ → Ug.UniformAt μ → #ι < μ →
        EnumeratesComplements f label active b →
        (∀ (Xs Us : W.Object μ hμ)
          (sf : SystemArrow K S (W.asSystem _ Xs) (W.asSystem _ Us))
          (hsf : W.permitted (X := Xs) (Y := Us) sf)
          (FX : SchemeFace W hμ Xs Xg)
          (FU : SchemeFace W hμ Us Ug),
          SchemeFacesAgree f sf FX FU →
          AllDominated sf hsf ι (fun i =>
            FU.toOccurrence (⟨label i, active i, b i⟩ : Coordinate Ug))) ∧
        ∀ (Yg : GeometricSystem K n L) (PY : Yg.IsPointed D) (g : GeometricArrow K Xg Yg)
          (c : ∀ i, (Yg.vertex (label i)).carrier),
          g.IsPointed PX PY → Yg.UniformAt μ →
          JointlyFreshIndexed g label active c →
          ∃ h : GeometricArrow K Ug Yg, h.IsPointed PU PY ∧
            FactorsThrough g f h ∧ ∀ i, h.onVertex (label i) (b i) = c i := by
  obtain ⟨θD, hDom⟩ := infra_11_13_dominated K D hD S W hpack hL
  obtain ⟨θE, hEmb⟩ := infra_11_13_embed K D hD S W hpack hL
  refine ⟨max θD θE, ?_⟩
  intro μ hμ hθ hcat Xg Ug PX PU f hf ι label active b hX hU hcard hEnum
  have hθD : θD ≤ μ := le_trans (le_max_left _ _) hθ
  have hθE : θE ≤ μ := le_trans (le_max_right _ _) hθ
  refine ⟨?_, ?_⟩
  · intro Xs Us sf hsf FX FU hAgree
    exact hDom μ hμ hθD hcat Xg Ug PX PU f hf label active b hX hU hcard hEnum
      Xs Us sf hsf FX FU hAgree
  · intro Yg PY g c hg hY hfresh
    exact hEmb μ hμ hθE hcat Xg Ug PX PU f hf label active b hX hU hcard hEnum
      Yg PY g c hg hY hfresh

end
end AEC
