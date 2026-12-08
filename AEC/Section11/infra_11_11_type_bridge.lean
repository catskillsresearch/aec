module

public import AEC.Section11.Claim1111

/-!
- result: Claim 11.11 (Free lifts preserve freshness), inside Theorem 11.9's proof
- step: a type identification of pointed geometric systems over the base is a Galois-type
  identification in the scheme `G_L`.
- excerpt: aec.tex 4486 "Types in the pointed scheme over a whole pointed base are the underlying
  K-types: an amalgam or type identification over that base already fixes the point." The arrows
  of `G_L` are the pointed geometric arrows (Proposition 11.7, 4426 "with its actual system
  isomorphisms and its arrows from Definition 11.1").
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Claim 11.10's pointed type identification, read in the scheme `G_L`. -/
theorem infra_11_11_type_bridge (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (μ : Cardinal.{u}) (hμ : μ ∈ W.eligible) (X Y0 Y1 : W.Object μ hμ)
    (sf0 : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y0))
    (hf0 : W.permitted (X := X) (Y := Y0) sf0)
    (sf1 : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y1))
    (hf1 : W.permitted (X := X) (Y := Y1) sf1)
    (g0 : GeometricArrow K (Gd.G X) (Gd.G Y0)) (g1 : GeometricArrow K (Gd.G X) (Gd.G Y1))
    (hp0 : g0.IsPointed (Gd.P X) (Gd.P Y0)) (hp1 : g1.IsPointed (Gd.P X) (Gd.P Y1))
    (hface0 : SchemeFacesAgree g0 sf0 (Gd.F X) (Gd.F Y0))
    (hface1 : SchemeFacesAgree g1 sf1 (Gd.F X) (Gd.F Y1))
    (k : ℕ) (labs : Fin k → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
    (b0 : ∀ i, ((Gd.G Y0).vertex (labs i)).carrier)
    (b1 : ∀ i, ((Gd.G Y1).vertex (labs i)).carrier)
    (h : SamePointedGeometricType D μ (Gd.P Y0) (Gd.P Y1) g0 g1 labs b0 b1)
    {ι : Type u} (ix : ι → Fin k) :
    SameGaloisType
      (asTuple sf0 hf0 (fun j : ι =>
        (Gd.F Y0).toOccurrence (⟨labs (ix j), hlabs (ix j), b0 (ix j)⟩ : Coordinate (Gd.G Y0))))
      (asTuple sf1 hf1 (fun j : ι =>
        (Gd.F Y1).toOccurrence (⟨labs (ix j), hlabs (ix j), b1 (ix j)⟩ : Coordinate (Gd.G Y1))))
      (Equiv.refl _) (Equiv.refl _) := by
  sorry

end
end AEC
