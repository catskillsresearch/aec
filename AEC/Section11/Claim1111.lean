module

public import AEC.Section11.ResultsSupport

/-!
# Claim 11.11 — the three clauses

A free lift of a fresh singleton stays fresh. A finite jointly fresh tuple has the product of
its singleton types. A bounded jointly fresh list has one type, and an all-dominated hull.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable (K : AbstractElementaryClass.{u}) (S : SystemShape.{u}) (W : WorkingScheme K S)
  {n : ℕ} {L : Set (Finset (Fin n))}

/-- The free lift of a fresh singleton at an active label stays fresh. -/
abbrev FreeLiftFresh (T : Set Cardinal.{u}) (hT : Tail W.eligible T) : Prop :=
  ∀ μ (hμ : μ ∈ T) (X V : W.Object μ (Tail.mem hT hμ))
    (f : SystemArrow K S (W.asSystem _ X) (W.asSystem _ V))
    (hf : W.permitted (X := X) (Y := V) f)
    (p : TupleOver K S W (Tail.mem hT hμ) X)
    (q : TupleOver K S W (Tail.mem hT hμ) V)
    (e : p.idx ≃ q.idx) (ep : p.idx ≃ PUnit.{u+1})
    (s : Finset (Fin n)) (hs : s ∈ L)
    (GX GV GP GQ : GeometricSystem K n L)
    (geoXV : GeometricArrow K GX GV) (geoXP : GeometricArrow K GX GP)
    (geoVQ : GeometricArrow K GV GQ)
    (FX : SchemeFace W (Tail.mem hT hμ) X GX)
    (FV : SchemeFace W (Tail.mem hT hμ) V GV)
    (FP : SchemeFace W p.hν p.host GP)
    (FQ : SchemeFace W q.hν q.host GQ),
    GX.level = μ → GV.level = μ → GP.level = p.ν → GQ.level = q.ν →
    IsFreeLift p q f hf e →
    SchemeFacesAgree geoXV f FX FV →
    SchemeFacesAgree geoXP p.incl FX FP →
    SchemeFacesAgree geoVQ q.incl FV FQ →
    (∃ hvt : FP.vertex ((p.val (ep.symm PUnit.unit)).1) = s,
      JointlyFreshIndexed geoXP (fun _ : PUnit.{u+1} => s) (fun _ => hs)
        (fun _ => castCarrier hvt
          (FP.carrier ((p.val (ep.symm PUnit.unit)).1)
            ((p.val (ep.symm PUnit.unit)).2)))) →
    ∃ hvt : FQ.vertex ((q.val (e (ep.symm PUnit.unit))).1) = s,
      JointlyFreshIndexed geoVQ (fun _ : PUnit.{u+1} => s) (fun _ => hs)
        (fun _ => castCarrier hvt
          (FQ.carrier ((q.val (e (ep.symm PUnit.unit))).1)
            ((q.val (e (ep.symm PUnit.unit))).2)))

/-- A finite jointly fresh tuple is the product of its fresh singletons. -/
abbrev FiniteFreshProduct (T : Set Cardinal.{u}) (hT : Tail W.eligible T) : Prop :=
  ∀ μ (hμ : μ ∈ T) (X Y : W.Object μ (Tail.mem hT hμ))
    (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (hsf : W.permitted (X := X) (Y := Y) sf)
    (GX GY : GeometricSystem K n L) (geo : GeometricArrow K GX GY)
    (FX : SchemeFace W (Tail.mem hT hμ) X GX)
    (FY : SchemeFace W (Tail.mem hT hμ) Y GY)
    (k : ℕ) (labs : Fin k → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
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
              e' (Equiv.refl _)

/-- A bounded jointly fresh list has one type over the base and an all-dominated hull. -/
abbrev BoundedFreshHull (T : Set Cardinal.{u}) (hT : Tail W.eligible T) : Prop :=
  ∀ μ (hμ : μ ∈ T) (X Y0 Y1 : W.Object μ (Tail.mem hT hμ)) {ι : Type u}
    (sf0 : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y0))
    (hf0 : W.permitted (X := X) (Y := Y0) sf0)
    (sf1 : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y1))
    (hf1 : W.permitted (X := X) (Y := Y1) sf1)
    (GX GY0 GY1 : GeometricSystem K n L)
    (g0 : GeometricArrow K GX GY0) (g1 : GeometricArrow K GX GY1)
    (FX : SchemeFace W (Tail.mem hT hμ) X GX)
    (FY0 : SchemeFace W (Tail.mem hT hμ) Y0 GY0)
    (FY1 : SchemeFace W (Tail.mem hT hμ) Y1 GY1)
    (labs : ι → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
    (b0 : ∀ i, (GY0.vertex (labs i)).carrier)
    (b1 : ∀ i, (GY1.vertex (labs i)).carrier),
    #ι < μ → GX.level = μ → GY0.level = μ → GY1.level = μ →
    SchemeFacesAgree g0 sf0 FX FY0 →
    SchemeFacesAgree g1 sf1 FX FY1 →
    JointlyFreshIndexed g0 labs hlabs b0 →
    JointlyFreshIndexed g1 labs hlabs b1 →
    SameGaloisType
      (asTuple sf0 hf0 (fun i =>
        FY0.toOccurrence (⟨labs i, hlabs i, b0 i⟩ : Coordinate GY0)))
      (asTuple sf1 hf1 (fun i =>
        FY1.toOccurrence (⟨labs i, hlabs i, b1 i⟩ : Coordinate GY1)))
      (Equiv.refl ι) (Equiv.refl ι) ∧
    ∃ (Z : W.Object μ (Tail.mem hT hμ))
      (incl : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Z))
      (hincl : W.permitted (X := X) (Y := Z) incl)
      (c : ι → Occurrence K S (W.asSystem _ Z)),
      AllDominated incl hincl ι c ∧
      SameGaloisType
        (asTuple sf0 hf0 (fun i =>
          FY0.toOccurrence (⟨labs i, hlabs i, b0 i⟩ : Coordinate GY0)))
        (asTuple incl hincl c) (Equiv.refl ι) (Equiv.refl ι)

end
end AEC
