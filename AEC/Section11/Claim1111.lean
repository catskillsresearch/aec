module

public import AEC.Section11.ResultsSupport
public import AEC.Section7.GeneralVocabulary
public import AEC.Section11.Claim1110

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

/-- **The scheme `G_L` of Theorem 11.9's proof** (aec.tex 4482: "Refine the levels using
Proposition 11.7. All the one-dimensional calculus and dominated-hull results are then available
for G_L. The rest of the proof is given in four claims."). Its objects are read as pointed
geometric systems uniform at their level by the scheme's own faces, its arrows are the arrows of
Definition 11.1 (aec.tex 4338, `PointedSystemMap`; Proposition 11.7, aec.tex 4426: "with its
actual system isomorphisms and its arrows from Definition 11.1"; the fields are those of
`proposition_11_7`), every pointed system uniform at an eligible level is an object (4332),
and at its levels
Claim 11.10 holds (the claims are proved in order on the refined levels; 4504 "For each active s,
let p_{s^X} denote the unique fresh singleton type given by the claim"). -/
structure GLSchemeData {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    {S : SystemShape.{u}} (W : WorkingScheme K S) (D : MinimalData K) (n : ℕ)
    (L : Set (Finset (Fin n))) where
  face : ∀ μ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ), GLFace D W hμ X n L
  uniform : ∀ μ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ), (face μ hμ X).G.UniformAt μ
  /-- Every pointed system uniform at an eligible level is an object (its own face): aec.tex
  4332 "The resulting scheme is denoted G_L". -/
  realize : ∀ μ (hμ : μ ∈ W.eligible) (G : GeometricSystem K n L) (PG : G.IsPointed D),
    G.UniformAt μ → ∃ (X : W.Object μ hμ) (h : (face μ hμ X).G = G), HEq (face μ hμ X).PG PG
  /-- Permitted arrows are the arrows of Definition 11.1 (aec.tex 4338, partitions not named). -/
  permitted_iff : ∀ μ ν (hμ : μ ∈ W.eligible) (hν : ν ∈ W.eligible) (X : W.Object μ hμ)
    (Y : W.Object ν hν) (sf : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν Y)),
    W.permitted (X := X) (Y := Y) sf ↔
      ∃ f : PointedSystemMap (face μ hμ X).PG (face ν hν Y).PG,
        SchemeFacesAgreeP f sf (face μ hμ X).F (face ν hν Y).F
  /-- Every arrow of Definition 11.1 between objects is a scheme arrow. -/
  arrow_exists : ∀ μ ν (hμ : μ ∈ W.eligible) (hν : ν ∈ W.eligible) (X : W.Object μ hμ)
    (Y : W.Object ν hν) (f : PointedSystemMap (face μ hμ X).PG (face ν hν Y).PG),
    ∃ sf : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν Y),
      SchemeFacesAgreeP f sf (face μ hμ X).F (face ν hν Y).F
  fresh : ∀ μ, μ ∈ W.eligible → FreshUniqueness K D (n := n) (L := L) μ

namespace GLSchemeData
variable {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K] {S : SystemShape.{u}}
  {W : WorkingScheme K S} {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))}

/-- The pointed geometric system of an object. -/
abbrev G (Gd : GLSchemeData W D n L) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    (X : W.Object μ hμ) : GeometricSystem K n L := (Gd.face μ hμ X).G
/-- Its face. -/
abbrev F (Gd : GLSchemeData W D n L) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    (X : W.Object μ hμ) : SchemeFace W hμ X (Gd.G X) := (Gd.face μ hμ X).F
/-- Its pointing. -/
abbrev P (Gd : GLSchemeData W D n L) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    (X : W.Object μ hμ) : (Gd.G X).IsPointed D := (Gd.face μ hμ X).PG

end GLSchemeData

variable (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] (S : SystemShape.{u})
  (W : WorkingScheme K S) {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))}
  (Gd : GLSchemeData W D n L)

/-- The free lift of a fresh singleton at an active label stays fresh (in `G_L`). -/
abbrev FreeLiftFresh (T : Set Cardinal.{u}) (hT : Tail W.eligible T) : Prop :=
  ∀ μ (hμ : μ ∈ T) (X V : W.Object μ (Tail.mem hT hμ))
    (f : SystemArrow K S (W.asSystem _ X) (W.asSystem _ V))
    (hf : W.permitted (X := X) (Y := V) f)
    (p : TupleOver K S W (Tail.mem hT hμ) X)
    (q : TupleOver K S W (Tail.mem hT hμ) V)
    (e : p.idx ≃ q.idx) (ep : p.idx ≃ PUnit.{u+1})
    (s : Finset (Fin n)) (hs : s ∈ L)
    (geoXV : GeometricArrow K (Gd.G X) (Gd.G V)) (geoXP : GeometricArrow K (Gd.G X) (Gd.G p.host))
    (geoVQ : GeometricArrow K (Gd.G V) (Gd.G q.host)),
    geoXV.IsPointed (Gd.P X) (Gd.P V) → geoXP.IsPointed (Gd.P X) (Gd.P p.host) →
    geoVQ.IsPointed (Gd.P V) (Gd.P q.host) →
    General.IsTiedFree f p q e →
    SchemeFacesAgree geoXV f (Gd.F X) (Gd.F V) →
    SchemeFacesAgree geoXP p.incl (Gd.F X) (Gd.F p.host) →
    SchemeFacesAgree geoVQ q.incl (Gd.F V) (Gd.F q.host) →
    (∃ hvt : (Gd.F p.host).vertex ((p.val (ep.symm PUnit.unit)).1) = s,
      JointlyFreshIndexed geoXP (fun _ : PUnit.{u+1} => s) (fun _ => hs)
        (fun _ => castCarrier hvt
          ((Gd.F p.host).carrier ((p.val (ep.symm PUnit.unit)).1)
            ((p.val (ep.symm PUnit.unit)).2)))) →
    ∃ hvt : (Gd.F q.host).vertex ((q.val (e (ep.symm PUnit.unit))).1) = s,
      JointlyFreshIndexed geoVQ (fun _ : PUnit.{u+1} => s) (fun _ => hs)
        (fun _ => castCarrier hvt
          ((Gd.F q.host).carrier ((q.val (e (ep.symm PUnit.unit))).1)
            ((q.val (e (ep.symm PUnit.unit))).2)))

/-- A finite jointly fresh tuple is the (tied) product of its singleton types: aec.tex 4506
"Finite jointly fresh tuples have the product of their singleton types". -/
abbrev FiniteFreshProduct (T : Set Cardinal.{u}) (hT : Tail W.eligible T) : Prop :=
  ∀ μ (hμ : μ ∈ T) (X Y : W.Object μ (Tail.mem hT hμ))
    (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (hsf : W.permitted (X := X) (Y := Y) sf)
    (geo : GeometricArrow K (Gd.G X) (Gd.G Y))
    (k : ℕ) (labs : Fin k → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
    (b : ∀ i, ((Gd.G Y).vertex (labs i)).carrier),
    geo.IsPointed (Gd.P X) (Gd.P Y) →
    SchemeFacesAgree geo sf (Gd.F X) (Gd.F Y) →
    JointlyFreshIndexed geo labs hlabs b →
    ∃ (joint : TupleOver K S W (Tail.mem hT hμ) X)
      (E : (Σ i : Fin k, ((freshList sf hsf (Gd.F Y) (fun j : ULift.{u} (Fin k) => labs j.down)
          (fun j => hlabs j.down) (fun j => b j.down)).one (ULift.up i)).idx) ≃ joint.idx),
      General.IsFiniteProductTied k (fun i => (freshList sf hsf (Gd.F Y)
          (fun j : ULift.{u} (Fin k) => labs j.down) (fun j => hlabs j.down)
          (fun j => b j.down)).one (ULift.up i)) joint E ∧
      SameGaloisType ((freshList sf hsf (Gd.F Y) (fun j : ULift.{u} (Fin k) => labs j.down)
          (fun j => hlabs j.down) (fun j => b j.down)).subConcat k ULift.up) joint E
        (Equiv.refl joint.idx)

/-- A bounded jointly fresh list has one type over the base and an all-dominated hull. -/
abbrev BoundedFreshHull (T : Set Cardinal.{u}) (hT : Tail W.eligible T) : Prop :=
  ∀ μ (hμ : μ ∈ T) (X Y0 Y1 : W.Object μ (Tail.mem hT hμ)) {ι : Type u}
    (sf0 : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y0))
    (hf0 : W.permitted (X := X) (Y := Y0) sf0)
    (sf1 : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y1))
    (hf1 : W.permitted (X := X) (Y := Y1) sf1)
    (g0 : GeometricArrow K (Gd.G X) (Gd.G Y0)) (g1 : GeometricArrow K (Gd.G X) (Gd.G Y1))
    (labs : ι → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
    (b0 : ∀ i, ((Gd.G Y0).vertex (labs i)).carrier)
    (b1 : ∀ i, ((Gd.G Y1).vertex (labs i)).carrier),
    #ι < μ → g0.IsPointed (Gd.P X) (Gd.P Y0) → g1.IsPointed (Gd.P X) (Gd.P Y1) →
    SchemeFacesAgree g0 sf0 (Gd.F X) (Gd.F Y0) →
    SchemeFacesAgree g1 sf1 (Gd.F X) (Gd.F Y1) →
    JointlyFreshIndexed g0 labs hlabs b0 →
    JointlyFreshIndexed g1 labs hlabs b1 →
    SameGaloisType
      (asTuple sf0 hf0 (fun i =>
        (Gd.F Y0).toOccurrence (⟨labs i, hlabs i, b0 i⟩ : Coordinate (Gd.G Y0))))
      (asTuple sf1 hf1 (fun i =>
        (Gd.F Y1).toOccurrence (⟨labs i, hlabs i, b1 i⟩ : Coordinate (Gd.G Y1))))
      (Equiv.refl ι) (Equiv.refl ι) ∧
    ∃ (Z : W.Object μ (Tail.mem hT hμ))
      (incl : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Z))
      (hincl : W.permitted (X := X) (Y := Z) incl)
      (c : ι → Occurrence K S (W.asSystem _ Z)),
      AllDominated incl hincl ι c ∧
      SameGaloisType
        (asTuple sf0 hf0 (fun i =>
          (Gd.F Y0).toOccurrence (⟨labs i, hlabs i, b0 i⟩ : Coordinate (Gd.G Y0))))
        (asTuple incl hincl c) (Equiv.refl ι) (Equiv.refl ι)

variable {K S W Gd}

theorem FreeLiftFresh.mono {T T' : Set Cardinal.{u}} {hT : Tail W.eligible T}
    {hT' : Tail W.eligible T'} (hsub : T' ⊆ T)
    (h : FreeLiftFresh K S W Gd T hT) :
    FreeLiftFresh K S W Gd T' hT' :=
  fun μ hμ => h μ (hsub hμ)

theorem FiniteFreshProduct.mono {T T' : Set Cardinal.{u}} {hT : Tail W.eligible T}
    {hT' : Tail W.eligible T'} (hsub : T' ⊆ T)
    (h : FiniteFreshProduct K S W Gd T hT) :
    FiniteFreshProduct K S W Gd T' hT' :=
  fun μ hμ => h μ (hsub hμ)

end
end AEC
