module

public import AEC.Section11.Claim1111

/-!
- result: Claim 11.11 (Free lifts preserve freshness)
- step: the fresh singleton type at an active label is unique (Claim 11.10 for one coordinate).
- excerpt: aec.tex 4504 "For each active s, let p_{s^X} denote the unique fresh singleton type
  given by the claim"; 4506 "Bounded jointly fresh lists have a unique whole type specified by
  their labels"; 4466 (Claim 11.10) "at all sufficiently closed uniform levels µ".
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Two fresh singletons over `X` with the same active label have the same type over `X`. -/
theorem infra_11_11_fresh_one (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) {n : ℕ}
    {L : Set (Finset (Fin n))} :
    ∃ T, EligibleSubclass W.eligible T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X Y0 Y1 : W.Object μ hμ)
        (sf0 : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y0))
        (hf0 : W.permitted (X := X) (Y := Y0) sf0)
        (sf1 : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y1))
        (hf1 : W.permitted (X := X) (Y := Y1) sf1)
        (GX GY0 GY1 : GeometricSystem K n L)
        (g0 : GeometricArrow K GX GY0) (g1 : GeometricArrow K GX GY1)
        (FX : SchemeFace W hμ X GX)
        (FY0 : SchemeFace W hμ Y0 GY0) (FY1 : SchemeFace W hμ Y1 GY1)
        (s : Finset (Fin n)) (hs : s ∈ L)
        (a0 : (GY0.vertex s).carrier) (a1 : (GY1.vertex s).carrier),
        GX.level = μ → GY0.level = μ → GY1.level = μ →
        SchemeFacesAgree g0 sf0 FX FY0 → SchemeFacesAgree g1 sf1 FX FY1 →
        JointlyFreshIndexed g0 (fun _ : PUnit.{u+1} => s) (fun _ => hs) (fun _ => a0) →
        JointlyFreshIndexed g1 (fun _ : PUnit.{u+1} => s) (fun _ => hs) (fun _ => a1) →
        SameGaloisType
          (asTuple sf0 hf0 (fun _ : PUnit.{u+1} =>
            FY0.toOccurrence (⟨s, hs, a0⟩ : Coordinate GY0)))
          (asTuple sf1 hf1 (fun _ : PUnit.{u+1} =>
            FY1.toOccurrence (⟨s, hs, a1⟩ : Coordinate GY1)))
          (Equiv.refl _) (Equiv.refl _) := by
  sorry

end
end AEC
