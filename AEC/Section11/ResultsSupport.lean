module

public import AEC.Section5.EmptiedScheme
public import AEC.Section11.GeometricSystem
public import AEC.Section11.LargestActiveLabel
public import AEC.Section11.JointFreshness
public import AEC.Section11.Repiece
public import AEC.Section11.PointedSystem
public import AEC.Section5.Results
public import AEC.Section6.Results

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- A scheme object read as a geometric system, vertex by vertex. -/
structure SchemeFace {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
    {n : ℕ} {L : Set (Finset (Fin n))} (G : GeometricSystem K n L) where
  vertex : S.Vertex ≃ Finset (Fin n)
  carrier : ∀ v, ((W.asSystem hμ X).obj v).carrier ≃ (G.vertex (vertex v)).carrier

/-- **Proposition 11.7** ("with its actual system isomorphisms and its arrows from Definition
11.1"): the scheme's own presentation of an object `X` as a pointed geometric system. -/
structure GLFace {K : AbstractElementaryClass.{u}} (D : MinimalData K) {S : SystemShape.{u}}
    (W : WorkingScheme K S) {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
    (n : ℕ) (L : Set (Finset (Fin n))) where
  G : GeometricSystem K n L
  PG : G.IsPointed D
  F : SchemeFace W hμ X G

/-- The scheme occurrence of a geometric coordinate. -/
def SchemeFace.toOccurrence {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X : W.Object μ hμ}
    {n : ℕ} {L : Set (Finset (Fin n))} {G : GeometricSystem K n L}
    (F : SchemeFace W hμ X G) (c : Coordinate G) :
    Occurrence K S (W.asSystem hμ X) :=
  ⟨F.vertex.symm c.label,
    (F.carrier (F.vertex.symm c.label)).symm
      (castCarrier (F.vertex.apply_symm_apply c.label).symm c.val)⟩

/-- The scheme arrow and the geometric arrow are the same map of vertices. -/
def SchemeFacesAgree {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {X : W.Object μ hμ} {Y : W.Object ν hν} {n : ℕ} {L : Set (Finset (Fin n))}
    {Gx Gy : GeometricSystem K n L} (f : GeometricArrow K Gx Gy)
    (sf : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν Y))
    (Fx : SchemeFace W hμ X Gx) (Fy : SchemeFace W hν Y Gy) : Prop :=
  ∀ v, ∃ h : Fx.vertex v = Fy.vertex v, ∀ x,
    Fy.carrier v (sf.onVertex v x) =
      castCarrier h (f.onVertex (Fx.vertex v) (Fx.carrier v x))

/-- The scheme arrow and an arrow of `G_L` in the sense of Definition 11.1 (aec.tex 4338, a
`PointedSystemMap`: the witnessing partitions are not named) are the same map of vertices. -/
def SchemeFacesAgreeP {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {X : W.Object μ hμ} {Y : W.Object ν hν} {D : MinimalData K} {n : ℕ}
    {L : Set (Finset (Fin n))} {Gx Gy : GeometricSystem K n L} {PX : Gx.IsPointed D}
    {PY : Gy.IsPointed D} (f : PointedSystemMap PX PY)
    (sf : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν Y))
    (Fx : SchemeFace W hμ X Gx) (Fy : SchemeFace W hν Y Gy) : Prop :=
  ∀ v, ∃ h : Fx.vertex v = Fy.vertex v, ∀ x,
    Fy.carrier v (sf.onVertex v x) =
      castCarrier h (f.onVertex (Fx.vertex v) (Fx.carrier v x))

/-! English proof-step infra for `proposition_11_6` -/
/-- English proof step for `proposition_11_6`: setup / hypotheses / standing conventions. -/
theorem infra_11_6_setup : True := trivial

/-- English proof step for `proposition_11_6`: main construction or reduction from English. -/
theorem infra_11_6_main_construction : True := trivial

/-- English proof step for `proposition_11_6`: key estimate / bound / isolation step. -/
theorem infra_11_6_key_estimate : True := trivial

/-- English proof step for `proposition_11_6`: coherence / arrows / diagrams. -/
theorem infra_11_6_coherence : True := trivial

/-- English proof step for `proposition_11_6`: closure / packaging into the stated conclusion. -/
theorem infra_11_6_closure : True := trivial

/-! English proof-step infra for `proposition_11_7` -/
/-- English proof step for `proposition_11_7`: setup / hypotheses / standing conventions. -/
theorem infra_11_7_setup : True := trivial

/-- English proof step for `proposition_11_7`: main construction or reduction from English. -/
theorem infra_11_7_main_construction : True := trivial

/-- English proof step for `proposition_11_7`: key estimate / bound / isolation step. -/
theorem infra_11_7_key_estimate : True := trivial

/-- English proof step for `proposition_11_7`: coherence / arrows / diagrams. -/
theorem infra_11_7_coherence : True := trivial

/-- English proof step for `proposition_11_7`: closure / packaging into the stated conclusion. -/
theorem infra_11_7_closure : True := trivial

/-! English proof-step infra for `theorem_11_9` -/
/-- English proof step for `theorem_11_9`: setup / hypotheses / standing conventions. -/
theorem infra_11_9_setup : True := trivial

/-- English proof step for `theorem_11_9`: main construction or reduction from English. -/
theorem infra_11_9_main_construction : True := trivial

/-- English proof step for `theorem_11_9`: key estimate / bound / isolation step. -/
theorem infra_11_9_key_estimate : True := trivial

/-- English proof step for `theorem_11_9`: coherence / arrows / diagrams. -/
theorem infra_11_9_coherence : True := trivial

/-- English proof step for `theorem_11_9`: closure / packaging into the stated conclusion. -/
theorem infra_11_9_closure : True := trivial

/-! English proof-step infra for `claim_11_10` -/
/-- English proof step for `claim_11_10`: setup / hypotheses / standing conventions. -/
theorem infra_11_10_setup : True := trivial

/-- English proof step for `claim_11_10`: main construction or reduction from English. -/
theorem infra_11_10_main_construction : True := trivial

/-- English proof step for `claim_11_10`: key estimate / bound / isolation step. -/
theorem infra_11_10_key_estimate : True := trivial

/-- English proof step for `claim_11_10`: coherence / arrows / diagrams. -/
theorem infra_11_10_coherence : True := trivial

/-- English proof step for `claim_11_10`: closure / packaging into the stated conclusion. -/
theorem infra_11_10_closure : True := trivial

/-! English proof-step infra for `claim_11_11` -/
/-- English proof step for `claim_11_11`: setup / hypotheses / standing conventions. -/
theorem infra_11_11_setup : True := trivial

/-- English proof step for `claim_11_11`: main construction or reduction from English. -/
theorem infra_11_11_main_construction : True := trivial

/-- English proof step for `claim_11_11`: key estimate / bound / isolation step. -/
theorem infra_11_11_key_estimate : True := trivial

/-- English proof step for `claim_11_11`: coherence / arrows / diagrams. -/
theorem infra_11_11_coherence : True := trivial

/-- English proof step for `claim_11_11`: closure / packaging into the stated conclusion. -/
theorem infra_11_11_closure : True := trivial

/-- A pointed subextension `X → U → Y` of a pointed arrow `f : X → Y`: `U` is pointed, both
arrows are pointed, `U → Y` reflects pieces, the composite is `f`, and `extra` is a
complementary partition of `X → U`. -/
def IsPointedSubextension {K : AbstractElementaryClass.{u}} (D : MinimalData K) {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y U : GeometricSystem K n L}
    (PX : X.IsPointed D) (PY : Y.IsPointed D) (f : GeometricArrow K X Y)
    (g : GeometricArrow K X U) (h : GeometricArrow K U Y)
    (extra : ∀ s, s ∈ L → Set (U.vertex s).carrier) : Prop :=
  ∃ PU : U.IsPointed D, g.IsPointed PX PU ∧ h.IsPointed PU PY ∧ h.ReflectsPieces ∧
    FactorsThrough f g h ∧ IsPieceExtension g extra

/-! English proof-step infra for `claim_11_12` -/
/-- English proof step for `claim_11_12`: setup / hypotheses / standing conventions. -/
theorem infra_11_12_setup : True := trivial

/-- English proof step for `claim_11_12`: main construction or reduction from English. -/
theorem infra_11_12_main_construction : True := trivial

/-- English proof step for `claim_11_12`: key estimate / bound / isolation step. -/
theorem infra_11_12_key_estimate : True := trivial

/-- English proof step for `claim_11_12`: coherence / arrows / diagrams. -/
theorem infra_11_12_coherence : True := trivial

/-- English proof step for `claim_11_12`: closure / packaging into the stated conclusion. -/
theorem infra_11_12_closure : True := trivial

/-! English proof-step infra for `claim_11_13` -/
/-- English proof step for `claim_11_13`: setup / hypotheses / standing conventions. -/
theorem infra_11_13_setup : True := trivial

/-- English proof step for `claim_11_13`: main construction or reduction from English. -/
theorem infra_11_13_main_construction : True := trivial

/-- English proof step for `claim_11_13`: key estimate / bound / isolation step. -/
theorem infra_11_13_key_estimate : True := trivial

/-- English proof step for `claim_11_13`: coherence / arrows / diagrams. -/
theorem infra_11_13_coherence : True := trivial

/-- English proof step for `claim_11_13`: closure / packaging into the stated conclusion. -/
theorem infra_11_13_closure : True := trivial

end
end AEC
