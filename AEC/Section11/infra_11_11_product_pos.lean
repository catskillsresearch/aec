module

public import AEC.Section11.Claim1111

/-!
- result: Claim 11.11 (Free lifts preserve freshness)
- source: AEC/Section11/text.md:200
- step: Claim 11.10 then says that every jointly fresh finite tuple has this product type.
- excerpt: Realize a finite product successively by free lifts along a chain of extensions. The assertion just proved puts each new coordinate in a complementary piece over the preceding system. Extending pieces along the chain makes the whole tuple jointly fresh over X. Claim 11.10 then says that every jointly fresh finite tuple has this product type.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_11_product_pos (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (T : Set Cardinal.{u}) (hT : Tail W.eligible T)
    (hfree : FreeLiftFresh K S W Gd T hT)
    (μ : Cardinal.{u}) (hμ : μ ∈ T) (X Y : W.Object μ (Tail.mem hT hμ))
    (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (hsf : W.permitted (X := X) (Y := Y) sf)
    (geo : GeometricArrow K (Gd.G X) (Gd.G Y))
    (k : ℕ) (hk : k ≠ 0) (labs : Fin k → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
    (b : ∀ i, ((Gd.G Y).vertex (labs i)).carrier)
    (hpt : geo.IsPointed (Gd.P X) (Gd.P Y))
    (hface : SchemeFacesAgree geo sf (Gd.F X) (Gd.F Y))
    (hfr : JointlyFreshIndexed geo labs hlabs b) :
    ∃ (joint : TupleOver K S W (Tail.mem hT hμ) X)
      (E : (Σ i : Fin k, ((freshList sf hsf (Gd.F Y) (fun j : ULift.{u} (Fin k) => labs j.down)
          (fun j => hlabs j.down) (fun j => b j.down)).one (ULift.up i)).idx) ≃ joint.idx),
      General.IsFiniteProductTied k (fun i => (freshList sf hsf (Gd.F Y)
          (fun j : ULift.{u} (Fin k) => labs j.down) (fun j => hlabs j.down)
          (fun j => b j.down)).one (ULift.up i)) joint E ∧
      SameGaloisType ((freshList sf hsf (Gd.F Y) (fun j : ULift.{u} (Fin k) => labs j.down)
          (fun j => hlabs j.down) (fun j => b j.down)).subConcat k ULift.up) joint E
        (Equiv.refl joint.idx) := by
  sorry

end
end AEC
