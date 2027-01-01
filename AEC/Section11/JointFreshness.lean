module

public import AEC.Section11.GeometricSystem

@[expose] public section

namespace AEC
section

universe u v

open Cardinal

/-- A coordinate in a designated vertex. -/
structure Coordinate {K : AbstractElementaryClass.{u}} {n : ℕ} {L : Set (Finset (Fin n))}
    (Y : GeometricSystem K n L) where
  label : Finset (Fin n)
  active : label ∈ L
  val : (Y.vertex label).carrier

/-- **Definition 11.8.** A list of coordinates is jointly fresh over `X` when it is a sublist of
the complementary pieces of some extension of the pieces of `X`. The sets `C_s` are those
complementary pieces. -/
def JointlyFresh {K : AbstractElementaryClass.{u}} {n : ℕ} {L : Set (Finset (Fin n))}
    {X Y : GeometricSystem K n L} (f : GeometricArrow K X Y)
    (coords : List (Coordinate Y)) : Prop :=
  ∃ extra : ∀ s (_hs : s ∈ L), Set (Y.vertex s).carrier,
    (∀ s hs, Disjoint (f.onVertex s '' X.piece s hs) (extra s hs)) ∧
    (∀ s hs, f.onVertex s '' X.piece s hs ∪ extra s hs = Y.piece s hs) ∧
    ∀ c ∈ coords, c.val ∈ extra c.label c.active

/-- Transport an element along an equality of vertex labels. -/
def castCarrier {K : AbstractElementaryClass.{u}} {n : ℕ} {L : Set (Finset (Fin n))}
    {Y : GeometricSystem K n L} {s t : Finset (Fin n)} (h : s = t)
    (x : (Y.vertex s).carrier) : (Y.vertex t).carrier :=
  (congrArg (fun u => (Y.vertex u).carrier) h) ▸ x

theorem castCarrier_trans {K : AbstractElementaryClass.{u}} {n : ℕ} {L : Set (Finset (Fin n))}
    {Y : GeometricSystem K n L} {r s t : Finset (Fin n)} (e1 : r = s) (e2 : s = t)
    (w : (Y.vertex r).carrier) :
    castCarrier e2 (castCarrier e1 w) = castCarrier (e1.trans e2) w := by
  subst e1; subst e2; rfl

theorem castCarrier_self {K : AbstractElementaryClass.{u}} {n : ℕ} {L : Set (Finset (Fin n))}
    {Y : GeometricSystem K n L} {r : Finset (Fin n)} (e : r = r) (w : (Y.vertex r).carrier) :
    castCarrier e w = w := rfl

theorem castCarrier_inj {K : AbstractElementaryClass.{u}} {n : ℕ} {L : Set (Finset (Fin n))}
    {Y : GeometricSystem K n L} {a b : Finset (Fin n)} (e : a = b)
    {x y : (Y.vertex a).carrier} (h : castCarrier e x = castCarrier e y) : x = y := by
  subst e; exact h

/-- **Definition 11.8** for an index of any cardinality. A `List` is finite, while a bounded
fresh list in the claims may have any size below the level. The entries lie in the
complementary pieces of some extension of the pieces of `X`, and they are distinct occurrences:
aec.tex 4458 "is jointly fresh over X if it is a *sublist* of the complementary pieces";
"Coordinates are regarded as occurrences in their designated vertex sorts." Without
distinctness a repeated entry `(a, a)` and a distinct pair `(c, d)` would both be fresh, and
Claim 11.10 would be false (no injective amalgam identifies them). -/
def JointlyFreshIndexed {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L}
    (f : GeometricArrow K X Y) {ι : Type v} (label : ι → Finset (Fin n))
    (active : ∀ i, label i ∈ L) (val : ∀ i, (Y.vertex (label i)).carrier) : Prop :=
  (∃ extra : ∀ s (_hs : s ∈ L), Set (Y.vertex s).carrier,
    (∀ s hs, Disjoint (f.onVertex s '' X.piece s hs) (extra s hs)) ∧
    (∀ s hs, f.onVertex s '' X.piece s hs ∪ extra s hs = Y.piece s hs) ∧
    ∀ i, val i ∈ extra (label i) (active i)) ∧
  Function.Injective (fun i => (⟨label i, val i⟩ : Σ t : Finset (Fin n), (Y.vertex t).carrier))

/-- The indexed coordinates are exactly the complementary pieces of `X → Y`, each listed once.

**Interpretation, not a repair (Dec 8).** aec.tex 4544 "a bounded list b enumerating all its
complementary pieces": coordinates are occurrences (4458 "Coordinates are regarded as occurrences
in their designated vertex sorts") and the list enumerates them without repetition, as a sublist
of the complementary pieces; the proof of Claim 11.13 uses that b is jointly fresh ("The list b is
product-independent by Claim 11.11"), which needs distinct entries (Definition 11.8). -/
def EnumeratesComplements {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L}
    (f : GeometricArrow K X Y) {ι : Type v} (label : ι → Finset (Fin n))
    (active : ∀ i, label i ∈ L) (val : ∀ i, (Y.vertex (label i)).carrier) : Prop :=
  (∃ extra : ∀ s (_hs : s ∈ L), Set (Y.vertex s).carrier,
    (∀ s hs, Disjoint (f.onVertex s '' X.piece s hs) (extra s hs)) ∧
    (∀ s hs, f.onVertex s '' X.piece s hs ∪ extra s hs = Y.piece s hs) ∧
    (∀ i, val i ∈ extra (label i) (active i)) ∧
    ∀ s hs (x : (Y.vertex s).carrier), x ∈ extra s hs →
      ∃ i, ∃ h : label i = s, x = castCarrier h (val i)) ∧
  Function.Injective (fun i => (⟨label i, val i⟩ : Σ t : Finset (Fin n), (Y.vertex t).carrier))

/-- Each entry of `d` lies in the image of `U → Y`. -/
def CoordinatesInImage {K : AbstractElementaryClass.{u}} {n : ℕ} {L : Set (Finset (Fin n))}
    {U Y : GeometricSystem K n L} (h : GeometricArrow K U Y) {ι : Type u}
    (d : ι → Σ t : Finset (Fin n), (Y.vertex t).carrier) : Prop :=
  ∀ i, ∃ x : (U.vertex (d i).1).carrier, h.onVertex (d i).1 x = (d i).2

/-- `extra` is a complementary-piece partition of the active pieces of `Y` over `X`. -/
def IsPieceExtension {K : AbstractElementaryClass.{u}} {n : ℕ} {L : Set (Finset (Fin n))}
    {X Y : GeometricSystem K n L} (f : GeometricArrow K X Y)
    (extra : ∀ s, s ∈ L → Set (Y.vertex s).carrier) : Prop :=
  ∀ s (hs : s ∈ L),
    Disjoint (f.onVertex s '' X.piece s hs) (extra s hs) ∧
    f.onVertex s '' X.piece s hs ∪ extra s hs = Y.piece s hs

/-- The total number of elements in the complementary pieces. -/
def complementTotal {K : AbstractElementaryClass.{u}} {n : ℕ} {L : Set (Finset (Fin n))}
    {Y : GeometricSystem K n L}
    (extra : ∀ s, s ∈ L → Set (Y.vertex s).carrier) : Cardinal.{u} :=
  Cardinal.lift #(Σ s : {s : Finset (Fin n) // s ∈ L}, ↥(extra s.1 s.2))

end
end AEC
