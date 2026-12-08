module

public import AEC.Section11.Claim1113
public import AEC.Section10.Results

/-!
- result: Claim 11.13 (Primeness over bounded complementary pieces), first clause
- step: the embedded all-dominated object is all of `U`.
- excerpt: aec.tex 4546 "Its image V contains in each vertex the old P-set and all the
  complementary coordinates with labels below that vertex. Relative closedness and the span
  identity imply P(V_t) = P(U_t) for every t. The no-proper-pair conclusion then gives V_t = U_t
  for every vertex. Thus V = U".
- reading: the threshold is Corollary 10.10's (4316 "All model sizes exceed the threshold of
  Corollary 10.10. Thus a strong inclusion of pointed models with equal P-sets is equality").
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_13_dom_onto (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) :
    ∃ θ : Cardinal.{u}, ∀ μ (hμ : μ ∈ W.eligible), θ ≤ μ →
      ∀ (X U Z : W.Object μ hμ)
        (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ U))
        (hsf : W.permitted (X := X) (Y := U) sf)
        (f : GeometricArrow K (Gd.G X) (Gd.G U)),
        f.IsPointed (Gd.P X) (Gd.P U) → SchemeFacesAgree f sf (Gd.F X) (Gd.F U) →
        ∀ {ι : Type u} (label : ι → Finset (Fin n)) (active : ∀ i, label i ∈ L)
          (b : ∀ i, ((Gd.G U).vertex (label i)).carrier),
          EnumeratesComplements f label active b →
          ∀ (incl : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Z))
            (c : ι → Occurrence K S (W.asSystem _ Z))
            (emb : SystemArrow K S (W.asSystem _ Z) (W.asSystem _ U)),
            W.permitted (X := Z) (Y := U) emb → SystemArrow.comp incl emb = sf →
            (∀ i, emb.mapOcc (c i) =
              (Gd.F U).toOccurrence (⟨label i, active i, b i⟩ : Coordinate (Gd.G U))) →
            ∀ v, Function.Surjective (emb.onVertex v) := by
  sorry

end
end AEC
