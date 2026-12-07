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
      ∃ p : Fin k → TupleOver K S W (Tail.mem hT hμ) X,
        (∀ i, ∃ (e : (p i).idx ≃ PUnit.{u+1}) (GP : GeometricSystem K n L)
            (FP : SchemeFace W (p i).hν (p i).host GP)
            (geoP : GeometricArrow K GX GP),
            GP.level = (p i).ν ∧
            SchemeFacesAgree geoP (p i).incl FX FP ∧
            ∃ hvt : FP.vertex ((p i).val (e.symm PUnit.unit)).1 = labs i,
              JointlyFreshIndexed geoP (fun _ : PUnit.{u+1} => labs i) (fun _ => hlabs i)
                (fun _ => castCarrier hvt
                  (FP.carrier ((p i).val (e.symm PUnit.unit)).1
                    ((p i).val (e.symm PUnit.unit)).2))) ∧
        ∃ joint : TupleOver K S W (Tail.mem hT hμ) X,
          ∃ e : ULift.{u} (Fin k) ≃ joint.idx,
            IsFiniteProduct k p joint ∧
            SameGaloisType
              (asTuple sf hsf (fun i : ULift.{u} (Fin k) =>
                FY.toOccurrence (⟨labs i.down, hlabs i.down, b i.down⟩ : Coordinate GY)))
              joint e (Equiv.refl joint.idx) ∧
            ∀ i : Fin k, ∃ e' : (p i).idx ≃ PUnit.{u+1},
              SameGaloisType (p i)
                (asTuple sf hsf (fun _ : PUnit.{u+1} =>
                  FY.toOccurrence (⟨labs i, hlabs i, b i⟩ : Coordinate GY)))
                e' (Equiv.refl _) := by
  sorry

end
end AEC
