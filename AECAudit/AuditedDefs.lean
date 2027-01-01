module

public import AEC.Section5.WorkingScheme
public import AEC.Section6.FreeExtension
public import AEC.Section6.ProductType
public import AEC.Section7.ProductIndependent
public import AEC.Section11.JointFreshness

@[expose] public section

/-!
# Audited historical definitions

These definitions were earlier, over-general readings of notions from the source preprint
that were audited and refuted in `AECAudit`. They are not used in the proof of
`AEC.shelah_eventual_categoricity_uniform` or `AEC.eventually_categorical_of_unbounded`, and are kept here so the audit theorems remain
self-contained without constraining simplification of the main `AEC` library.
-/

namespace AEC
section

universe u

open Cardinal

/-- **Ordinary (unmarked) working scheme** (audited in `AECAudit.StructuralIso75`). -/
def IsOrdinaryScheme {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) : Prop :=
  ∀ {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (X Y : W.Object μ hμ)
    (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y)),
    W.IsStructIso (X := X) (Y := Y) f ↔ ∀ v, Function.Bijective (f.onVertex v)

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}

/-- Untied `IsFreeFrom` (audited in `AECAudit.FreeFromVacuous`). -/
def IsFreeFrom {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {A : W.Object μ hμ} {B : W.Object ν hν}
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hν B))
    (hf : W.permitted (X := A) (Y := B) f)
    (q : GaloisTypeRep K S W hν B) : Prop :=
  ∃ p : GaloisTypeRep K S W hμ A, ∃ e : p.idx ≃ q.idx, IsFreeLift p q f hf e

/-- Untied `IsProduct` (audited in `AECAudit.FreeFromVacuous` / `WitnessingChainVacuous`). -/
def IsProduct {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    (p q joint : GaloisTypeRep K S W hμ A) (e : p.idx ⊕ q.idx ≃ joint.idx) : Prop :=
  ∃ (x : GaloisTypeRep K S W hμ A) (ex : p.idx ≃ x.idx),
    SameGaloisType p x ex (Equiv.refl x.idx) ∧ x.ν = μ ∧
    ∃ (y : GaloisTypeRep K S W x.hν x.host) (ey : q.idx ≃ y.idx),
      IsFreeLift q y x.incl x.incl_arrow ey ∧ y.ν = μ ∧ joint.ν = μ ∧
      SameGaloisType joint (x.join y)
        (e.symm.trans (Equiv.sumCongr ex ey)) (Equiv.refl (x.idx ⊕ y.idx))

/-- Untied `IsFiniteProduct`. -/
def IsFiniteProduct {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ} :
    (n : ℕ) → (Fin n → GaloisTypeRep K S W hμ A) → GaloisTypeRep K S W hμ A → Prop
  | 0, _, joint => IsEmpty joint.idx
  | n + 1, b, joint =>
      ∃ left : GaloisTypeRep K S W hμ A,
        IsFiniteProduct n (fun i => b i.castSucc) left ∧
        ∃ e : left.idx ⊕ (b (Fin.last n)).idx ≃ joint.idx,
          IsProduct left (b (Fin.last n)) joint e

/-- Untied `ProductIndependent` (audited in `AECAudit.WitnessingChainVacuous`). -/
def ProductIndependent {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    (L : TupleList W hμ A) : Prop :=
  ∀ (n : ℕ) (ix : Fin n → L.δ), Function.Injective ix →
    ∃ joint : GaloisTypeRep K S W hμ A, ∃ e : (L.subConcat n ix).idx ≃ joint.idx,
      IsFiniteProduct n (fun i => L.one (ix i)) joint ∧
      SameGaloisType (L.subConcat n ix) joint e (Equiv.refl joint.idx)

/-- `X → Y` factors as `X → U → Y` (audited in `AECAudit.Counterexamples`). -/
def FactorsThrough {n : ℕ} {L : Set (Finset (Fin n))}
    {X Y U : GeometricSystem K n L} (f : GeometricArrow K X Y)
    (xu : GeometricArrow K X U) (uy : GeometricArrow K U Y) : Prop :=
  ∀ t, (uy.onVertex t).comp (xu.onVertex t) = f.onVertex t

/-- Earlier untied `SameGeometricType` (audited in `AECAudit.Counterexamples`). -/
def SameGeometricType {n : ℕ} {L : Set (Finset (Fin n))}
    {k : ℕ} {X Y0 Y1 : GeometricSystem K n L} (f0 : GeometricArrow K X Y0)
    (f1 : GeometricArrow K X Y1) (labs : Fin k → Finset (Fin n))
    (b0 : ∀ i, (Y0.vertex (labs i)).carrier)
    (b1 : ∀ i, (Y1.vertex (labs i)).carrier) : Prop :=
  ∃ (Z : GeometricSystem K n L) (g0 : GeometricArrow K Y0 Z) (g1 : GeometricArrow K Y1 Z),
    (∀ t, (g0.onVertex t).comp (f0.onVertex t) = (g1.onVertex t).comp (f1.onVertex t)) ∧
    ∀ i, g0.onVertex (labs i) (b0 i) = g1.onVertex (labs i) (b1 i)

end
end AEC
