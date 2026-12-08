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
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) {n : ℕ}
    {L : Set (Finset (Fin n))} (T : Set Cardinal.{u}) (hT : Tail W.eligible T)
    (hfree : FreeLiftFresh K S W (n := n) (L := L) T hT) :
    ∀ μ (hμ : μ ∈ T) (X Y : W.Object μ (Tail.mem hT hμ))
      (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
      (hsf : W.permitted (X := X) (Y := Y) sf)
      (GX GY : GeometricSystem K n L) (geo : GeometricArrow K GX GY)
      (FX : SchemeFace W (Tail.mem hT hμ) X GX)
      (FY : SchemeFace W (Tail.mem hT hμ) Y GY)
      (k : ℕ) (hk : k ≠ 0) (labs : Fin k → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
      (b : ∀ i, (GY.vertex (labs i)).carrier),
      GX.level = μ → GY.level = μ →
      SchemeFacesAgree geo sf FX FY →
      JointlyFreshIndexed geo labs hlabs b →
      ∃ (joint : TupleOver K S W (Tail.mem hT hμ) X)
        (E : (Σ i : Fin k, ((freshList sf hsf FY (fun j : ULift.{u} (Fin k) => labs j.down)
            (fun j => hlabs j.down) (fun j => b j.down)).one (ULift.up i)).idx) ≃ joint.idx),
        General.IsFiniteProductTied k (fun i => (freshList sf hsf FY
            (fun j : ULift.{u} (Fin k) => labs j.down) (fun j => hlabs j.down)
            (fun j => b j.down)).one (ULift.up i)) joint E ∧
        SameGaloisType ((freshList sf hsf FY (fun j : ULift.{u} (Fin k) => labs j.down)
            (fun j => hlabs j.down) (fun j => b j.down)).subConcat k ULift.up) joint E
          (Equiv.refl joint.idx) := by
  sorry

end
end AEC
