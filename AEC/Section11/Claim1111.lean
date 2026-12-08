module

public import AEC.Section11.ResultsSupport
public import AEC.Section7.GeneralVocabulary

/-!
# Claim 11.11 — the three clauses

A free lift of a fresh singleton stays fresh. A finite jointly fresh tuple has the product of
its singleton types. A bounded jointly fresh list has one type, and an all-dominated hull.

Free lifts and products are the tied notions of Theorem 6.10 / Proposition 6.12 as restated in
the repo (`General.IsTiedFree`, `General.IsFiniteProductTied`); the untied `IsFreeLift` is
degenerate (`AEC/Audit/FreeFromVacuous.lean`). aec.tex 4520: "Realize a finite product
successively by free lifts along a chain of extensions."
-/

@[expose] public section

namespace AEC
section

universe u v w

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The coordinates `b_i` of `Y`, read through the face `FY`, as a list of singletons over `X`
(the list of Theorem 7.13, aec.tex 4520 "A bounded jointly fresh list is consequently
product-independent in the sense of Theorem 7.13"). -/
def freshList {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}
    {n : ℕ} {L : Set (Finset (Fin n))} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X Y : W.Object μ hμ}
    (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (hsf : W.permitted (X := X) (Y := Y) sf)
    {G : GeometricSystem K n L} (FY : SchemeFace W hμ Y G) {ι : Type u}
    (labs : ι → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
    (b : ∀ i, (G.vertex (labs i)).carrier) : TupleList W hμ X where
  δ := ι
  host := Y
  incl := sf
  incl_arrow := hsf
  indexAt := fun _ => PUnit.{u+1}
  val := fun i _ => FY.toOccurrence (⟨labs i, hlabs i, b i⟩ : Coordinate G)

instance freshList.finiteEach {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {n : ℕ} {L : Set (Finset (Fin n))} {μ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {X Y : W.Object μ hμ}
    (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (hsf : W.permitted (X := X) (Y := Y) sf)
    {G : GeometricSystem K n L} (FY : SchemeFace W hμ Y G) {ι : Type u}
    (labs : ι → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
    (b : ∀ i, (G.vertex (labs i)).carrier) : (freshList sf hsf FY labs hlabs b).FiniteEach :=
  ⟨fun _ => inferInstanceAs (Finite PUnit)⟩

/-- A subfamily of a jointly fresh family along an injective reindexing is jointly fresh. -/
theorem JointlyFreshIndexed.comp {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L}
    {f : GeometricArrow K X Y} {ι : Type v} {κ : Type w} {label : ι → Finset (Fin n)}
    {active : ∀ i, label i ∈ L} {val : ∀ i, (Y.vertex (label i)).carrier}
    (h : JointlyFreshIndexed f label active val) (ix : κ → ι) (hix : Function.Injective ix) :
    JointlyFreshIndexed f (fun j => label (ix j)) (fun j => active (ix j))
      (fun j => val (ix j)) := by
  obtain ⟨⟨extra, h1, h2, h3⟩, hinj⟩ := h
  exact ⟨⟨extra, h1, h2, fun j => h3 (ix j)⟩, fun a b hab => hix (hinj hab)⟩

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
    General.IsTiedFree f p q e →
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

/-- A finite jointly fresh tuple is the (tied) product of its singleton types: aec.tex 4506
"Finite jointly fresh tuples have the product of their singleton types". -/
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
    ∃ (joint : TupleOver K S W (Tail.mem hT hμ) X)
      (E : (Σ i : Fin k, ((freshList sf hsf FY (fun j : ULift.{u} (Fin k) => labs j.down)
          (fun j => hlabs j.down) (fun j => b j.down)).one (ULift.up i)).idx) ≃ joint.idx),
      General.IsFiniteProductTied k (fun i => (freshList sf hsf FY
          (fun j : ULift.{u} (Fin k) => labs j.down) (fun j => hlabs j.down)
          (fun j => b j.down)).one (ULift.up i)) joint E ∧
      SameGaloisType ((freshList sf hsf FY (fun j : ULift.{u} (Fin k) => labs j.down)
          (fun j => hlabs j.down) (fun j => b j.down)).subConcat k ULift.up) joint E
        (Equiv.refl joint.idx)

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

variable {K S W}

theorem FreeLiftFresh.mono {T T' : Set Cardinal.{u}} {hT : Tail W.eligible T}
    {hT' : Tail W.eligible T'} (hsub : T' ⊆ T)
    (h : FreeLiftFresh K S W (n := n) (L := L) T hT) :
    FreeLiftFresh K S W (n := n) (L := L) T' hT' :=
  fun μ hμ => h μ (hsub hμ)

theorem FiniteFreshProduct.mono {T T' : Set Cardinal.{u}} {hT : Tail W.eligible T}
    {hT' : Tail W.eligible T'} (hsub : T' ⊆ T)
    (h : FiniteFreshProduct K S W (n := n) (L := L) T hT) :
    FiniteFreshProduct K S W (n := n) (L := L) T' hT' :=
  fun μ hμ => h μ (hsub hμ)

end
end AEC
