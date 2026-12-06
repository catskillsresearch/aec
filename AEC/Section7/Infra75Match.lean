module

public import AEC.Section7.AllDominated
public import AEC.Section5.Results
public import AEC.Section6.ApproximationSequence
public import AEC.Section4.Prop43BAF

/-!
# Partial matches for Proposition 7.5(2)

A forth step extends a matched bounded list by new points of the first all-dominated
object. A back step extends it by new points of the second.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- Extend a matched bounded list by a bounded list from the first object. -/
def ForthStep (W : WorkingScheme K S) (T : Set Cardinal.{u})
    (hT : EligibleSubclass W.eligible T) : Prop :=
  ∀ μ (hμ : μ ∈ T)
    {X Y Y₂ : W.Object μ (hT.1 hμ)}
    (incl : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (hincl : W.permitted (X := X) (Y := Y) incl)
    (incl₂ : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y₂))
    (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
    {bIdx : Type u}
    (b : bIdx → Occurrence K S (W.asSystem _ Y))
    (b₂ : bIdx → Occurrence K S (W.asSystem _ Y₂))
    (_hb : #bIdx < μ)
    (hAll : AllDominated incl hincl bIdx b)
    (hAll₂ : AllDominated incl₂ hincl₂ bIdx b₂)
    (_hGal : SameGaloisType (asTuple incl hincl b) (asTuple incl₂ hincl₂ b₂)
      (Equiv.refl bIdx) (Equiv.refl bIdx))
    {ι : Type u} (c : ι → Occurrence K S (W.asSystem _ Y))
    (c₂ : ι → Occurrence K S (W.asSystem _ Y₂))
    {κ : Type u} (d : κ → Occurrence K S (W.asSystem _ Y)),
    #ι < μ → #κ < μ →
    SameGaloisType (asTuple incl hincl (seqJoint b c))
      (asTuple incl₂ hincl₂ (seqJoint b₂ c₂)) (Equiv.refl _) (Equiv.refl _) →
    ∃ e : κ → Occurrence K S (W.asSystem _ Y₂),
      SameGaloisType (asTuple incl hincl (seqJoint b (seqJoint c d)))
        (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ e)))
        (Equiv.refl _) (Equiv.refl _)

/-- Extend a matched bounded list by a bounded list from the second object. -/
def BackStep (W : WorkingScheme K S) (T : Set Cardinal.{u})
    (hT : EligibleSubclass W.eligible T) : Prop :=
  ∀ μ (hμ : μ ∈ T)
    {X Y Y₂ : W.Object μ (hT.1 hμ)}
    (incl : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (hincl : W.permitted (X := X) (Y := Y) incl)
    (incl₂ : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y₂))
    (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
    {bIdx : Type u}
    (b : bIdx → Occurrence K S (W.asSystem _ Y))
    (b₂ : bIdx → Occurrence K S (W.asSystem _ Y₂))
    (_hb : #bIdx < μ)
    (hAll : AllDominated incl hincl bIdx b)
    (hAll₂ : AllDominated incl₂ hincl₂ bIdx b₂)
    (_hGal : SameGaloisType (asTuple incl hincl b) (asTuple incl₂ hincl₂ b₂)
      (Equiv.refl bIdx) (Equiv.refl bIdx))
    {ι : Type u} (c : ι → Occurrence K S (W.asSystem _ Y))
    (c₂ : ι → Occurrence K S (W.asSystem _ Y₂))
    {κ : Type u} (d : κ → Occurrence K S (W.asSystem _ Y₂)),
    #ι < μ → #κ < μ →
    SameGaloisType (asTuple incl hincl (seqJoint b c))
      (asTuple incl₂ hincl₂ (seqJoint b₂ c₂)) (Equiv.refl _) (Equiv.refl _) →
    ∃ e : κ → Occurrence K S (W.asSystem _ Y),
      SameGaloisType (asTuple incl hincl (seqJoint b (seqJoint c e)))
        (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ d)))
        (Equiv.refl _) (Equiv.refl _)

/-- An increasing chain of partial matches, one relation per vertex, covering both objects,
the base arrow, and the bounded data. -/
structure CoveredChain (W : WorkingScheme K S) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X Y Y₂ : W.Object μ hμ}
    (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (incl₂ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y₂))
    {bIdx : Type u}
    (b : bIdx → Occurrence K S (W.asSystem hμ Y))
    (b₂ : bIdx → Occurrence K S (W.asSystem hμ Y₂)) where
  R : (v : S.Vertex) → ℕ →
    Set (((W.asSystem hμ Y).obj v).carrier × ((W.asSystem hμ Y₂).obj v).carrier)
  mono : ∀ v n, R v n ⊆ R v (n + 1)
  cd : ∀ v n, CommonDomain K.τ (R v n)
  tot : ∀ v (y : ((W.asSystem hμ Y).obj v).carrier), ∃ n z, (y, z) ∈ R v n
  surj : ∀ v (z : ((W.asSystem hμ Y₂).obj v).carrier), ∃ n y, (y, z) ∈ R v n
  base : ∀ v (x : ((W.asSystem hμ X).obj v).carrier), ∃ n,
    (incl.onVertex v x, incl₂.onVertex v x) ∈ R v n
  mark : ∀ i, ∃ (h : (b i).1 = (b₂ i).1) (n : ℕ),
    ((b i).2,
      cast (congrArg (fun v => ((W.asSystem hμ Y₂).obj v).carrier) h.symm) (b₂ i).2) ∈
      R (b i).1 n
  /-- Each stage follows the specified arrows: the image of a matched pair is matched. -/
  intertwine : ∀ {i j} (h : S.specified i j) (n : ℕ)
    (x : ((W.asSystem hμ Y).obj i).carrier)
    (y : ((W.asSystem hμ Y₂).obj i).carrier),
    (x, y) ∈ R i n →
    ((W.asSystem hμ Y).edge h x, (W.asSystem hμ Y₂).edge h y) ∈ R j n

end
end AEC
