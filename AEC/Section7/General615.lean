module

public import AEC.Section7.GeneralVocabulary
public import AEC.Section6.FreshStripAbstract
public import AEC.Section5.PresentationClause

@[expose] public section

/-!
# Proposition 6.15 for a presentation `G` of a working scheme (`fid_67_general_package`)

Paper, Proposition 6.15 (aec.tex 2761): "Let C already satisfy the working package. In addition to its
fixed template F, one may use a presentation G with the following properties: it has a fixed set of
finite-support labels; every presentation G(J) used below, for an order of size µ, is an object of C at
level µ; order embeddings give C-arrows; and the diagrams of its term lists are natural, including in the
order enlargements and padded orders used. Assume also that these labels represent every element of G(J).
Require µ to exceed the cardinality of the label set of G and to be closed under the bounds below with
that cardinal included in their fixed input data. Put A = G(J). Insert into J a fresh convex strip of
size µ with countably many disjoint convex substrips, each of size µ, and denote the resulting object by
A⁺. Then every same-level extension of A embeds into A⁺ over A. In particular this applies to G = F and
to well-ordered presentations."

Definition 5.2(2) (aec.tex 2096-2111): "For every well-order I of eligible cardinality µ, F(I) is an
object of C_µ. Its elements are represented by labels applied to finite increasing lists from I; equality,
the symbols of the system structure, and the specified maps are evaluated from the labels and the finite
order and equality patterns. Substitution of positions along an order embedding induces an arrow, including
when the source and target levels differ. Every object at a level is isomorphic to a well-ordered
presentation."  Definition 5.2(3): "On term lists diagrams are natural: they depend only on labels and the
order and equality pattern of all positions used, including in comparisons between eligible levels."

`PresentationData W fs μ hμ` packages these hypotheses for `G = W.template` at one eligible level `μ`. It
has the *shape* of the existential in `HasTermPresentations.present` (`pres`, `e`, edge compatibility,
arrows) but for every order of size `μ`, not only well-orders; `HasPresentations W F` does not match
exactly (vertexwise language equivalence without edges; arrows only for well-orders) and is not reused.
-/

universe u

open Cardinal FirstOrder

namespace AEC.General

noncomputable section

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- The hypotheses of Proposition 6.15 on the presentation `G = W.template` at level `μ`, for orders of
size `μ`: (a) `G(J)` is an object of `C` at level `μ` (`pres`, `e`, `e_edge`); (b) order embeddings give
`C`-arrows (`arrow`); (c) the labels `fs.Lab` represent every element is `fs.realize_surjective`;
(d) the diagrams of term lists are natural (`natural`): they are unchanged when the positions used are
moved along an order embedding of the set of positions used. -/
structure PresentationData (W : WorkingScheme K S) (fs : W.template.FiniteSupport)
    (μ : Cardinal.{u}) (hμ : μ ∈ W.eligible) where
  pres : ∀ (I : Type u) [LinearOrder I] [Nonempty I], #I = μ → W.Object μ hμ
  e : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I = μ) (v : S.Vertex),
    ((W.template.present I).obj v).carrier ≃[K.τ] ((W.asSystem hμ (pres I hI)).obj v).carrier
  e_edge : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I = μ) {i j : S.Vertex}
    (h : S.specified i j) (x : ((W.template.present I).obj i).carrier),
    (W.asSystem hμ (pres I hI)).edge h (e I hI i x) =
      e I hI j ((W.template.present I).edge h x)
  arrow : ∀ (I J : Type u) [LinearOrder I] [LinearOrder J] [Nonempty I] [Nonempty J]
    (f : I ↪o J) (hI : #I = μ) (hJ : #J = μ),
    ∃ arr : SystemArrow K S (W.asSystem hμ (pres I hI)) (W.asSystem hμ (pres J hJ)),
      W.permitted (X := pres I hI) (Y := pres J hJ) arr ∧
      ∀ v x, arr.onVertex v (e I hI v x) = e J hJ v ((W.template.onOrder f).onVertex v x)
  natural : ∀ (J J' : Type u) [LinearOrder J] [LinearOrder J'] [Nonempty J] [Nonempty J']
    (hJ : #J = μ) (hJ' : #J' = μ) {α : Type u} (_hα : #α < μ) (v : α → S.Vertex)
    (t : ∀ i, SupportTerm (fs.Lab (v i)) (fs.arity (v i)) J) (U : Set J)
    (hU : ∀ i a, (t i).pos a ∈ U) (ρ : ↥U ↪o J'),
    W.DiagramEq (X := pres J hJ) (Y := pres J' hJ')
      (fun i => ⟨v i, e J hJ (v i) (fs.realize (v i) (t i))⟩)
      (fun i => ⟨v i, e J' hJ' (v i) (fs.realize (v i)
        ⟨(t i).label, fun a => ρ ⟨(t i).pos a, hU i a⟩,
          ρ.strictMono.comp ((t i).increasing.codRestrict (fun a => hU i a))⟩)⟩)

variable {W : WorkingScheme K S} {fs : W.template.FiniteSupport} {μ : Cardinal.{u}}
  {hμ : μ ∈ W.eligible}

/-- Move an occurrence of `G(I)` along an order embedding `I ↪o Jt` into `G(Jt)`. -/
def PresentationData.pushOcc (G : PresentationData W fs μ hμ) {I Jt : Type u}
    [LinearOrder I] [Nonempty I] [LinearOrder Jt] [Nonempty Jt] (slot : I ↪o Jt)
    (hI : #I = μ) (hJt : #Jt = μ) (c : Occurrence K S (W.asSystem hμ (G.pres I hI))) :
    Occurrence K S (W.asSystem hμ (G.pres Jt hJt)) :=
  ⟨c.1, G.e Jt hJt c.1 ((W.template.onOrder slot).onVertex c.1 ((G.e I hI c.1).symm c.2))⟩

/-- Image of an occurrence under a system arrow. -/
def occMap {X Y : SystemObject K S} (f : SystemArrow K S X Y) (c : Occurrence K S X) :
    Occurrence K S Y :=
  ⟨c.1, f.onVertex c.1 c.2⟩

/-- `z` lifts `d` over `f` along `slot`: the tuple `z` in `G(Jt)` has, over every bounded list `c` of
`G(I)`, the diagram that `d` has over `f c` in `B` (the general-scheme form of `LiftsTuple`, "realizes
the type of `d` over `G(I)`"). -/
def PresentationData.Lifts (G : PresentationData W fs μ hμ) {I Jt : Type u}
    [LinearOrder I] [Nonempty I] [LinearOrder Jt] [Nonempty Jt] (slot : I ↪o Jt)
    (hI : #I = μ) (hJt : #Jt = μ) {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hμ (G.pres I hI)) (W.asSystem hμ B))
    {α : Type u} (d : α → Occurrence K S (W.asSystem hμ B))
    (z : α → Occurrence K S (W.asSystem hμ (G.pres Jt hJt))) : Prop :=
  ∀ {β : Type u} (c : β → Occurrence K S (W.asSystem hμ (G.pres I hI))), #β < μ →
    W.DiagramEq (X := B) (Y := G.pres Jt hJt)
      (Sum.elim (fun i => occMap f (c i)) d)
      (Sum.elim (fun i => G.pushOcc slot hI hJt (c i)) z)

/-- **Step 1 of Proposition 6.15 for `G` (`general_615_realize_in_substrip`).** Paper: Prop 6.15, "every
same-level extension of A embeds into A⁺ over A", proof by saturation of `G(S ∪ V)`, a level object
"because |V| = µ". At a closed level `µ`, `G(I) ≤ G(Jt)` with an arbitrary substrip `Vs ⊆ Jt` of size
`µ` convex-adjacent to `I` (every position of `I` lies on one side of all of `Vs`), and a same-level
extension `f : G(I) → B`, every bounded tuple `d` of `B` is realized in `G(Jt)` over `G(I)`. -/
theorem general_615_realize_in_substrip (hW : IsWorkingPackage W) {T5 : Set Cardinal.{u}}
    (C : LevelClosure W T5) (hμC : μ ∈ C.tail)
    (hlab : ∀ v, #(fs.Lab v) < μ) (G : PresentationData W fs μ hμ)
    {I : Type u} [LinearOrder I] [Nonempty I] (hI : #I = μ)
    {Jt : Type u} [LinearOrder Jt] [Nonempty Jt] (hJt : #Jt = μ) (slot : I ↪o Jt)
    (Vs : Set Jt) (hVs : #Vs = μ)
    (hside : ∀ i, (∀ a ∈ Vs, slot i < a) ∨ (∀ a ∈ Vs, a < slot i))
    {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hμ (G.pres I hI)) (W.asSystem hμ B))
    (hf : W.permitted (X := G.pres I hI) (Y := B) f)
    {α : Type u} (d : α → Occurrence K S (W.asSystem hμ B)) (hα : #α < μ) :
    ∃ z : α → Occurrence K S (W.asSystem hμ (G.pres Jt hJt)), G.Lifts slot hI hJt f d z := by
  sorry

section Tower

variable {Γ : Type u} [LinearOrder Γ] [Nonempty Γ] {J : Type u} [LinearOrder J] [Nonempty J]

/-- **Step 2 (`general_615_tower_step`).** One stage of the `ω`-tower: a lift `prev` of the bounded list
`jl` into `G(X (n+1))` extends, along a bounded enlargement `jl' ∘ ι = jl`, to a lift into
`G(X (n+2))` compatible with the stage inclusion (analog of `infra_615_tower_step`). -/
theorem general_615_tower_step (hW : IsWorkingPackage W) {T5 : Set Cardinal.{u}}
    (C : LevelClosure W T5) (hμC : μ ∈ C.tail)
    (hlab : ∀ v, #(fs.Lab v) < μ) (G : PresentationData W fs μ hμ)
    (T : StripTower Γ J μ) {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hμ (G.pres J T.card_base)) (W.asSystem hμ B))
    (hf : W.permitted (X := G.pres J T.card_base) (Y := B) f)
    {n : ℕ} {β β' : Type u} (hβ : #β < μ) (hβ' : #β' < μ)
    (jl : β → Occurrence K S (W.asSystem hμ B))
    (jl' : β' → Occurrence K S (W.asSystem hμ B))
    (ι : β → β') (hι : ∀ x, jl' (ι x) = jl x)
    (prev : β → Occurrence K S (W.asSystem hμ (G.pres ↥(T.X (n + 1)) (T.card (n + 1)))))
    (hlift : G.Lifts (T.bse (n + 1)) T.card_base (T.card (n + 1)) f jl prev) :
    ∃ step : β' → Occurrence K S (W.asSystem hμ (G.pres ↥(T.X (n + 2)) (T.card (n + 2)))),
      G.Lifts (T.bse (n + 2)) T.card_base (T.card (n + 2)) f jl' step ∧
      ∀ x, step (ι x) = G.pushOcc (T.inc (n + 1)) (T.card (n + 1)) (T.card (n + 2)) (prev x) := by
  sorry

/-- **Step 3 (`general_615_tower_exhaust`), with edge naturality.** Every same-level extension `f : G(J) → B`
embeds into `G(Γ)` over `G(J)` along the tower `T` by a permitted arrow. The arrow is built on the
vertices from the stage lifts of `general_615_tower_step`; it commutes with the specified maps by the
naturality of the diagrams of term lists (`pattern_edge`, `PresentationData.natural`), and it is permitted
by the exhaustion clause `SatisfiesExhaustion` (analog of `infra_615_tower_exhaust`). -/
theorem general_615_tower_exhaust (hW : IsWorkingPackage W) {T5 : Set Cardinal.{u}}
    (C : LevelClosure W T5) (hμC : μ ∈ C.tail)
    (hlab : ∀ v, #(fs.Lab v) < μ) (G : PresentationData W fs μ hμ)
    (T : StripTower Γ J μ) (hΓ : #Γ = μ) {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hμ (G.pres J T.card_base)) (W.asSystem hμ B))
    (hf : W.permitted (X := G.pres J T.card_base) (Y := B) f) :
    ∃ g : SystemArrow K S (W.asSystem hμ B) (W.asSystem hμ (G.pres Γ hΓ)),
      W.permitted (X := B) (Y := G.pres Γ hΓ) g ∧
      ∀ v x, g.onVertex v (f.onVertex v (G.e J T.card_base v x)) =
        G.e Γ hΓ v ((W.template.onOrder T.emb).onVertex v x) := by
  sorry

end Tower

end

end AEC.General
