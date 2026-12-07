module

public import AEC.Section11.Claim1111

/-!
The empty jointly fresh tuple is the empty product: the identity arrow on the target identifies
the empty tuple with itself.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_11_product_zero (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) {n : ℕ} {L : Set (Finset (Fin n))}
    (T : Set Cardinal.{u}) (hT : Tail W.eligible T)
    (μ : Cardinal.{u}) (hμ : μ ∈ T) (X Y : W.Object μ (Tail.mem hT hμ))
    (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (hsf : W.permitted (X := X) (Y := Y) sf)
    (GX GY : GeometricSystem K n L) (geo : GeometricArrow K GX GY)
    (FX : SchemeFace W (Tail.mem hT hμ) X GX)
    (FY : SchemeFace W (Tail.mem hT hμ) Y GY)
    (k : ℕ) (hk : k = 0) (labs : Fin k → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
    (b : ∀ i, (GY.vertex (labs i)).carrier)
    (_hX : GX.level = μ) (_hY : GY.level = μ)
    (_hface : SchemeFacesAgree geo sf FX FY)
    (_hfr : JointlyFreshIndexed geo labs hlabs b) :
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
  subst hk
  let emptyVal : ULift (Fin 0) → Occurrence K S (W.asSystem _ Y) :=
    fun i => FY.toOccurrence (⟨labs i.down, hlabs i.down, b i.down⟩ : Coordinate GY)
  let joint : TupleOver K S W (Tail.mem hT hμ) X := asTuple sf hsf emptyVal
  have hempty : IsEmpty joint.idx := ⟨fun u => u.down.elim0⟩
  refine ⟨fun i => i.elim0, fun i => i.elim0, joint, Equiv.refl _, hempty, ?_, fun i => i.elim0⟩
  refine ⟨μ, Tail.mem hT hμ, Y, SystemArrow.refl _, SystemArrow.refl _,
      W.structural_iso Y Y _ (W.isStructIso_refl Y),
      W.structural_iso Y Y _ (W.isStructIso_refl Y), fun v => rfl, ?_⟩
  intro i
  exact i.down.elim0

end
end AEC
