module

public import AEC.Section11.TiledAlignment
public import AEC.Section5.PackageClauses
public import AEC.Section4.ClosedLevels
public import AEC.Section2.DirectedLimit
public import AEC.Section11.TiledMove
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import AEC.Section11.GLObjectCode
public import AEC.Section11.TiledOrbitBound
public import AEC.Section11.Infra_11_5_b
public import AEC.Section11.GLPreScheme
public import AEC.Section3.Lemma310
public import AEC.Section2.SmallModel
public import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
public import Mathlib.SetTheory.Cardinal.Pigeonhole
public import Mathlib.SetTheory.Cardinal.Regular
public import AEC.Section3.RenamingKill
public import AEC.Section5.PresentationClause
public import AEC.Section4.UniformTesting
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.WellFoundedSet
public import AEC.Section11.PointedOrderTemplate
public import AEC.Section11.GLShape
public import AEC.Section3.UniformOrbitBound
public import AEC.Section4.Prop43BAF

@[expose] public section
/-! ### From infra_11_7_aligned -/
section
/-!
- result: Proposition 11.7, aligned small geometric system (Stage B5)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:410-422
- excerpt: "Given at most a parameters in the large system, the resulting small presentation
  contains them, has size a in every tile and buffer, and computes the support records of all
  its θ-tuples correctly. Its inclusion is an actual arrow by Proposition 11.6."

The cofinal family of small profile ordinals and the large profile ordinal are inputs to this
local alignment step, as in Proposition 3.9. `infra_11_7_common_profile` produces them with a
common system-orbit profile, and `infra_11_7_reversal` carries out the two-union contradiction.
-/


namespace AEC
section

universe u
open Cardinal

theorem infra_11_7_aligned {K : AbstractElementaryClass.{u}} {D : MinimalTypeData K}
    (T : PointedOrderTemplate D) {n : ℕ} {L : Set (Finset (Fin n))}
    (σ : ActiveLabel L ↪ ℕ) (θ a μ : Cardinal.{u}) (β : Ordinal.{u})
    (hθ : ℵ₀ ≤ θ) (ha : Order.succ θ ≤ a) (hμ : a < μ)
    (hβ : AdditivelyIndecomposable β) (hβcard : β.card = μ) (hcofβ : a < Ordinal.cof β)
    (Deltas : Set Ordinal.{u})
    (hspec : ∀ δ ∈ Deltas, AdditivelyIndecomposable δ ∧ δ.card = a ∧
      θ < Ordinal.cof δ ∧ δ < (Order.succ a).ord)
    (hcofinal : ∀ η : Ordinal.{u}, η < (Order.succ a).ord → ∃ δ ∈ Deltas, η ≤ δ)
    (hpres : Prop116Presents T n L a) (hmaps : Prop116Arrows T n L a μ)
    (d : TiledOrders T.J₀ σ) (hd : d.IsAt μ)
    (eb : ∀ i, HOrder β ≃o d.buffer i) (et : ∀ i, HOrder β ≃o d.tile i)
    {Y : GeometricSystem K n L} {PY : Y.IsPointed D} (pY : TiledPresentation T d PY)
    {χ : Type u} (ys : χ → Σ s, (Y.vertex s).carrier) (hχ : #χ ≤ a) :
    ∃ δ ∈ Deltas, ∃ d' : TiledOrders T.J₀ σ,
      d'.IsAt a ∧
      (∀ i, Nonempty (HOrder δ ≃o d'.buffer i)) ∧
      (∀ i, Nonempty (HOrder δ ≃o d'.tile i)) ∧
      ∃ (X : GeometricSystem K n L) (PX : X.IsPointed D)
        (pX : TiledPresentation T d' PX) (f : PointedSystemMap PX PY),
        X.UniformAt a ∧ (∀ s, Model.card (X.vertex s) = a) ∧
        (∀ j, ∃ x : (X.vertex (ys j).1).carrier, f.onVertex (ys j).1 x = (ys j).2) ∧
        ∀ {ι : Type u}, #ι ≤ θ → ∀ (c : TiledRecordCode T σ ι)
          (xs : ι → Σ s, (X.vertex s).carrier), c.RealizesTuple pX xs →
            c.RealizesTuple pY (fun j => ⟨(xs j).1, f.onVertex (xs j).1 (xs j).2⟩) := by
  classical
  have hinf : ℵ₀ ≤ a := hθ.trans ((Order.le_succ θ).trans ha)
  choose terms hterms using fun j => T.E.realize_surjective (pY.iso (ys j).1 (ys j).2)
  let Args := Σ j : χ, Fin (T.E.arity (terms j).label)
  have hargs : #Args ≤ a := by
    let f : Args → χ × ULift.{u} ℕ := fun p => (p.1, ⟨p.2.val⟩)
    have hf : Function.Injective f := by
      rintro ⟨i, k⟩ ⟨j, l⟩ h
      have hij : i = j := congrArg Prod.fst h
      subst j
      have hkl : k = l := Fin.ext (congrArg (fun p => p.2.down) h)
      subst l
      rfl
    calc
      #Args ≤ #(χ × ULift.{u} ℕ) := Cardinal.mk_le_of_injective hf
      _ = #χ * ℵ₀ := by simp
      _ ≤ a * a := mul_le_mul' hχ hinf
      _ = a := Cardinal.mul_eq_self hinf
  obtain ⟨δ, hδ, d', e, hd', heb, het, hcover, hocc⟩ :=
    TiledOrders.exists_aligned_embedding θ a μ β hθ ha hμ hβ hβcard hcofβ Deltas hspec
      hcofinal d eb et (fun p : Args => ((terms p.1).pos p.2).val) hargs
  obtain ⟨X, PX, hX, hcard, ⟨pX⟩⟩ := hpres σ d' hd'
  obtain ⟨f, hf⟩ := hmaps σ d' d hd' hd X Y PX PY pX pY e
  refine ⟨δ, hδ, d', hd', heb, het, X, PX, pX, f, hX, hcard, ?_, ?_⟩
  · intro j
    have hpos : ∀ k, (terms j).pos k ∈ Set.range (e.vertexMap (ys j).1) := by
      intro k
      obtain ⟨q, hq⟩ := hcover ⟨j, k⟩
      have hret : d'.Retained (ys j).1 q := by
        intro i hi
        apply ((terms j).pos k).property i
        rw [← hq, e.tileOf_posMap]
        exact hi
      exact ⟨⟨q, hret⟩, Subtype.ext hq⟩
    choose pos hpos using hpos
    have hinc : StrictMono pos := by
      intro k l hkl
      apply (e.vertexMap (ys j).1).lt_iff_lt.mp
      rw [hpos, hpos]
      exact (terms j).increasing hkl
    let t := EMTerm.mk (terms j).label pos hinc
    refine ⟨(pX.iso (ys j).1).symm (T.E.realize t), ?_⟩
    apply (pY.iso (ys j).1).injective
    rw [hf, FirstOrder.Language.Equiv.apply_symm_apply, T.E.realize_map]
    have ht : EMTerm.mk t.label ((e.vertexMap (ys j).1) ∘ t.pos)
        ((e.vertexMap (ys j).1).strictMono.comp t.increasing) = terms j :=
      EMTerm.ext_of_label_eq rfl (fun k => hpos k)
    rw [ht, hterms]
  · intro ι hι c xs hx
    exact hx.map hθ pX pY e hocc f hf hι c xs

end
end AEC
end

/-! ### From infra_11_7_diagrams -/
section
/-!
- result: Proposition 5.8, first route (used for Proposition 11.7, Stage B8): the comparison of
  lists at one input level
- source: source/openai-tex/build/sections/05-working-schemes.tex:484-492
- excerpt: "For the first route, fix an arity bound σ. At a sufficiently large eligible cardinal
  κ, arrow comparison on lists of this arity is reflexive and transitive, and reversal makes it
  symmetric. A list in a larger object can be put into a level-κ subobject. Two choices of that
  subobject are included in a third by mixed downward closure and coherence. Their arrow classes
  therefore agree. This defines the level-κ comparison in all larger objects and shows that it
  is preserved under mixed arrows."

`RouteScheme K S` is the input of the first route: the objects and arrows of a finite-system
scheme (Definition 5.2(1), without unions), categoricity at its levels, mixed downward closure
(Definition 5.2(2)), arity-by-arity reversal and the orbit bound (Proposition 5.8(1)), and the
finite character of the arrow condition (`loc`), which is how "an isomorphism of systems is an
arrow" and the exhaustion criterion enter for a scheme with an additional arrow condition
(`AEC/Section5/text.md:126`). It carries no diagrams.

`RouteScheme.Cmp hκ X Y xs ys` is the level-`κ` comparison: `xs` lies in a level-`κ` subobject
`X' → X`, `ys` in a level-`κ` subobject `Y' → Y`, and an arrow `X' → Y'` carries the one list to
the other. The lemmas of this file are the sentences of the excerpt.

Lists are indexed by arbitrary types; the size that matters is the number of distinct entries
`#(Set.range xs)` (reversal for index types of size at most `σ` gives reversal for lists with
at most `σ` distinct entries).
-/


namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- The image of an occurrence under a system arrow. -/
abbrev SystemArrow.occImage {X Y : SystemObject K S} (f : SystemArrow K S X Y)
    (o : Occurrence K S X) : Occurrence K S Y :=
  ⟨o.1, f.onVertex o.1 o.2⟩

theorem SystemArrow.occImage_injective {X Y : SystemObject K S} (f : SystemArrow K S X Y) :
    Function.Injective f.occImage := by
  rintro ⟨v, x⟩ ⟨w, y⟩ h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.mp h
  exact congrArg (Sigma.mk v) ((f.onVertex v).injective (eq_of_heq h))

theorem RouteScheme.mk_range_comp_inj {α β γ : Type u} {f : β → γ} (hf : Function.Injective f)
    (g : α → β) : #(Set.range (fun a => f (g a))) = #(Set.range g) := by
  have h : Set.range (fun a => f (g a)) = f '' Set.range g := by
    ext y
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨g a, ⟨a, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨a, rfl⟩
  rw [h, Cardinal.mk_image_eq hf]

/-- **The input of the first route of Proposition 5.8.** Objects and arrows of a finite-system
scheme at a class of input levels, with: the structural clauses (identity, composition,
coherence); categoricity (`cat`); mixed downward closure (`down`); reversal on lists of at most
`σ` entries at all sufficiently large levels (`rev`); a bound on the orbits at each arity,
independent of the level (`orb`); and the finite character of the arrow condition (`loc`). -/
structure RouteScheme (K : AbstractElementaryClass.{u}) (S : SystemShape.{u}) where
  eligible : Set Cardinal.{u}
  eligible_unbounded : ∀ κ : Cardinal.{u}, ∃ μ, κ ≤ μ ∧ μ ∈ eligible
  eligible_infinite : ∀ μ ∈ eligible, ℵ₀ ≤ μ
  vertex_nonempty : Nonempty S.Vertex
  Object : ∀ μ : Cardinal.{u}, μ ∈ eligible → Type u
  nonempty : ∀ μ (h : μ ∈ eligible), Nonempty (Object μ h)
  asSystem : ∀ {μ} (h : μ ∈ eligible), Object μ h → SystemObject K S
  vertex_card : ∀ {μ} (h : μ ∈ eligible) (X : Object μ h) (v : S.Vertex),
    Model.card ((asSystem h X).obj v) = μ
  permitted : ∀ {μ ν} {hμ : μ ∈ eligible} {hν : ν ∈ eligible}
    (X : Object μ hμ) (Y : Object ν hν),
    SystemArrow K S (asSystem hμ X) (asSystem hν Y) → Prop
  permitted_refl : ∀ {μ} {hμ : μ ∈ eligible} (X : Object μ hμ),
    permitted X X (SystemArrow.refl (asSystem hμ X))
  comp : ∀ {μ ν ρ} {hμ : μ ∈ eligible} {hν : ν ∈ eligible} {hρ : ρ ∈ eligible}
    {X : Object μ hμ} {Y : Object ν hν} {Z : Object ρ hρ}
    (f : SystemArrow K S (asSystem hμ X) (asSystem hν Y))
    (g : SystemArrow K S (asSystem hν Y) (asSystem hρ Z)),
    permitted X Y f → permitted Y Z g → permitted X Z (SystemArrow.comp f g)
  coherent : ∀ {μ ν ρ} {hμ : μ ∈ eligible} {hν : ν ∈ eligible} {hρ : ρ ∈ eligible}
    {X : Object μ hμ} {Y : Object ν hν} {Z : Object ρ hρ}
    (xy : SystemArrow K S (asSystem hμ X) (asSystem hν Y))
    (xz : SystemArrow K S (asSystem hμ X) (asSystem hρ Z))
    (yz : SystemArrow K S (asSystem hν Y) (asSystem hρ Z)),
    permitted X Z xz → permitted Y Z yz →
    (∀ v, (yz.onVertex v).comp (xy.onVertex v) = xz.onVertex v) →
    permitted X Y xy
  /-- Categoricity at the input levels: any two objects of a level are joined by an arrow. -/
  cat : ∀ {μ} {hμ : μ ∈ eligible} (X Y : Object μ hμ),
    ∃ f : SystemArrow K S (asSystem hμ X) (asSystem hμ Y), permitted X Y f
  /-- Mixed downward closure (Definition 5.2(2)). -/
  down : ∀ {μ ν : Cardinal.{u}} (hμ : μ ∈ eligible) (hν : ν ∈ eligible)
    (X : Object μ hμ) (ι : Type u) (occ : ι → Occurrence K S (asSystem hμ X)),
    ν ≤ μ → #ι ≤ ν →
    ∃ Y : Object ν hν, ∃ f : SystemArrow K S (asSystem hν Y) (asSystem hμ X),
      permitted Y X f ∧ ∀ i, ∃ y : Occurrence K S (asSystem hν Y),
        occ i = ⟨y.1, f.onVertex y.1 y.2⟩
  /-- Reversal (Proposition 5.8(1)): at all sufficiently large levels, an arrow between two
  objects of the level is undone on every list of at most `σ` occurrences by an arrow back. -/
  rev : ∀ σ : Cardinal.{u}, ∃ b : Cardinal.{u}, ∀ {μ : Cardinal.{u}} (hμ : μ ∈ eligible),
    b ≤ μ → ∀ (X Y : Object μ hμ) (f : SystemArrow K S (asSystem hμ X) (asSystem hμ Y)),
      permitted X Y f →
      ∀ (ι : Type u) (xs : ι → Occurrence K S (asSystem hμ X)), #ι ≤ σ →
        ∃ g : SystemArrow K S (asSystem hμ Y) (asSystem hμ X), permitted Y X g ∧
          ∀ i, g.onVertex (xs i).1 (f.onVertex (xs i).1 (xs i).2) = (xs i).2
  /-- The orbit bound (Proposition 5.8(1)): at each arity, at all sufficiently large levels,
  a family of lists no one of which is carried to another by an arrow has at most `B`
  members; `B` does not depend on the level. -/
  orb : ∀ α : Type u, ∃ b B : Cardinal.{u}, ∀ {μ : Cardinal.{u}} (hμ : μ ∈ eligible),
    b ≤ μ → ∀ {ι : Type u} (Z : ι → Object μ hμ)
      (zs : ∀ i, α → Occurrence K S (asSystem hμ (Z i))),
      (∀ i j, i ≠ j → ¬ ∃ f : SystemArrow K S (asSystem hμ (Z i)) (asSystem hμ (Z j)),
        permitted (Z i) (Z j) f ∧ ∀ a, zs j a = ⟨(zs i a).1, f.onVertex (zs i a).1 (zs i a).2⟩) →
      #ι ≤ B
  /-- Finite character of the arrow condition. A system embedding between two objects of a
  level which, on every finite set of occurrences, is implemented by arrows through subobjects
  (`X' → X`, `X' → Y'`, `Y' → Y`) is an arrow. For componentwise strongness alone this is
  automatic; for an additional arrow condition it is the separate obligation of
  Proposition 5.8. -/
  loc : ∀ {μ : Cardinal.{u}} {hμ : μ ∈ eligible} (X Y : Object μ hμ)
    (F : SystemArrow K S (asSystem hμ X) (asSystem hμ Y)),
    (∀ s : Finset (Occurrence K S (asSystem hμ X)),
      ∃ (κ : Cardinal.{u}) (hκ : κ ∈ eligible) (X' Y' : Object κ hκ)
        (i : SystemArrow K S (asSystem hκ X') (asSystem hμ X))
        (j : SystemArrow K S (asSystem hκ Y') (asSystem hμ Y))
        (h : SystemArrow K S (asSystem hκ X') (asSystem hκ Y')),
        permitted X' X i ∧ permitted Y' Y j ∧ permitted X' Y' h ∧
        ∀ o ∈ s, ∃ o' : Occurrence K S (asSystem hκ X'),
          i.occImage o' = o ∧ j.occImage (h.occImage o') = F.occImage o) →
    permitted X Y F

namespace RouteScheme

variable (A : RouteScheme K S)

/-- An object of level `μ` has at most `μ` occurrences. -/
theorem mk_occurrence_le {μ : Cardinal.{u}} (hμ : μ ∈ A.eligible) (X : A.Object μ hμ) :
    #(Occurrence K S (A.asSystem hμ X)) ≤ μ := by
  have hinf : ℵ₀ ≤ μ := A.eligible_infinite μ hμ
  have hV : ∀ v : S.Vertex, #((A.asSystem hμ X).obj v).carrier = μ :=
    fun v => A.vertex_card hμ X v
  have hfin : #S.Vertex ≤ ℵ₀ := (@Cardinal.lt_aleph0_of_finite _ S.vertexFinite).le
  change #(Σ v : S.Vertex, ((A.asSystem hμ X).obj v).carrier) ≤ μ
  rw [Cardinal.mk_sigma, show (fun v : S.Vertex =>
    #((A.asSystem hμ X).obj v).carrier) = fun _ => μ from funext hV, Cardinal.sum_const']
  exact Cardinal.mul_le_of_le hinf (hfin.trans hinf) le_rfl

/-- An arrow does not lower the level. -/
theorem level_le {μ ν : Cardinal.{u}} {hμ : μ ∈ A.eligible} {hν : ν ∈ A.eligible}
    {X : A.Object μ hμ} {Y : A.Object ν hν}
    (f : SystemArrow K S (A.asSystem hμ X) (A.asSystem hν Y)) : μ ≤ ν := by
  obtain ⟨v⟩ := A.vertex_nonempty
  rw [← A.vertex_card hμ X v, ← A.vertex_card hν Y v]
  exact Cardinal.mk_le_of_injective (f.onVertex v).injective

/-- The reversal threshold for lists of at most `σ` entries. -/
noncomputable def revBound (σ : Cardinal.{u}) : Cardinal.{u} := Classical.choose (A.rev σ)

/-- Reversal on a list with at most `σ` distinct entries, indexed by any type. -/
theorem reverse {σ μ : Cardinal.{u}} {hμ : μ ∈ A.eligible} (hb : A.revBound σ ≤ μ)
    {X Y : A.Object μ hμ} (f : SystemArrow K S (A.asSystem hμ X) (A.asSystem hμ Y))
    (hf : A.permitted X Y f) {α : Type u} (xs : α → Occurrence K S (A.asSystem hμ X))
    (hw : #(Set.range xs) ≤ σ) :
    ∃ g : SystemArrow K S (A.asSystem hμ Y) (A.asSystem hμ X), A.permitted Y X g ∧
      ∀ a, g.occImage (f.occImage (xs a)) = xs a := by
  obtain ⟨g, hg, hgf⟩ := Classical.choose_spec (A.rev σ) hμ hb X Y f hf (Set.range xs)
    (fun o => o.1) hw
  refine ⟨g, hg, fun a => ?_⟩
  have h := hgf ⟨xs a, a, rfl⟩
  exact congrArg (Sigma.mk (xs a).1) h

/-- **Coherence supplies comparisons**: a subobject whose image lies in the image of another
maps into it by an arrow commuting with the two inclusions. -/
theorem comparison {μ ν ρ : Cardinal.{u}} {hμ : μ ∈ A.eligible} {hν : ν ∈ A.eligible}
    {hρ : ρ ∈ A.eligible} {X : A.Object μ hμ} {Y : A.Object ν hν} {Z : A.Object ρ hρ}
    (xz : SystemArrow K S (A.asSystem hμ X) (A.asSystem hρ Z))
    (yz : SystemArrow K S (A.asSystem hν Y) (A.asSystem hρ Z))
    (hxz : A.permitted X Z xz) (hyz : A.permitted Y Z yz)
    (himg : ∀ v (x : ((A.asSystem hμ X).obj v).carrier),
      ∃ y, yz.onVertex v y = xz.onVertex v x) :
    ∃ xy : SystemArrow K S (A.asSystem hμ X) (A.asSystem hν Y),
      A.permitted X Y xy ∧ SystemArrow.comp xy yz = xz := by
  let jv v := factorEmbedding (xz.onVertex v) (yz.onVertex v) (himg v)
  have hj v x : yz.onVertex v (jv v x) = xz.onVertex v x := factorEmbedding_apply _ _ _ _
  let xy : SystemArrow K S (A.asSystem hμ X) (A.asSystem hν Y) :=
    { onVertex := jv
      onVertex_strong := fun v =>
        strong_factorEmbedding _ _ (xz.onVertex_strong v) (yz.onVertex_strong v) _
      comm := by
        intro a b hab
        ext x
        apply (yz.onVertex b).injective
        simpa only [FirstOrder.Language.Embedding.comp_apply, hj] using
          (DFunLike.congr_fun (xz.comm hab) x).trans
            ((congrArg ((A.asSystem hρ Z).edge hab) (hj a x).symm).trans
              (DFunLike.congr_fun (yz.comm hab) (jv a x)).symm) }
  have hc v : (yz.onVertex v).comp (xy.onVertex v) = xz.onVertex v :=
    factorEmbedding_comp _ _ _
  exact ⟨xy, A.coherent xy xz yz hxz hyz hc, SystemArrow.ext hc⟩

/-- **A common small section** (`AEC/Section5/text.md:128`: "Two choices of that subobject are
included in a third by mixed downward closure and coherence"). -/
theorem common_section {μ κ : Cardinal.{u}} (hμ : μ ∈ A.eligible) (hκ : κ ∈ A.eligible)
    (X : A.Object μ hμ) (Y₁ Y₂ : A.Object κ hκ)
    (f₁ : SystemArrow K S (A.asSystem hκ Y₁) (A.asSystem hμ X))
    (f₂ : SystemArrow K S (A.asSystem hκ Y₂) (A.asSystem hμ X))
    (hf₁ : A.permitted Y₁ X f₁) (hf₂ : A.permitted Y₂ X f₂)
    (ι : Type u) (occ : ι → Occurrence K S (A.asSystem hμ X)) (hκμ : κ ≤ μ) (hι : #ι ≤ κ) :
    ∃ (Y : A.Object κ hκ) (f : SystemArrow K S (A.asSystem hκ Y) (A.asSystem hμ X))
      (g₁ : SystemArrow K S (A.asSystem hκ Y₁) (A.asSystem hκ Y))
      (g₂ : SystemArrow K S (A.asSystem hκ Y₂) (A.asSystem hκ Y)),
      A.permitted Y X f ∧ A.permitted Y₁ Y g₁ ∧ A.permitted Y₂ Y g₂ ∧
      SystemArrow.comp g₁ f = f₁ ∧ SystemArrow.comp g₂ f = f₂ ∧
      ∀ i, ∃ y : Occurrence K S (A.asSystem hκ Y), occ i = f.occImage y := by
  have hinf : ℵ₀ ≤ κ := A.eligible_infinite κ hκ
  let Idx : Type u := (Occurrence K S (A.asSystem hκ Y₁) ⊕
    Occurrence K S (A.asSystem hκ Y₂)) ⊕ ι
  let occ' : Idx → Occurrence K S (A.asSystem hμ X) :=
    Sum.elim (Sum.elim (fun y => f₁.occImage y) (fun y => f₂.occImage y)) occ
  have hIdx : #Idx ≤ κ := by
    change #((Occurrence K S (A.asSystem hκ Y₁) ⊕
      Occurrence K S (A.asSystem hκ Y₂)) ⊕ ι) ≤ κ
    rw [Cardinal.mk_sum, Cardinal.mk_sum]
    simp only [Cardinal.lift_id, Cardinal.lift_add]
    exact Cardinal.add_le_of_le hinf (Cardinal.add_le_of_le hinf
      (A.mk_occurrence_le hκ Y₁) (A.mk_occurrence_le hκ Y₂)) hι
  obtain ⟨Y, f, hf, hcov⟩ := A.down hμ hκ X Idx occ' hκμ hIdx
  have himg₁ : ∀ v (x : ((A.asSystem hκ Y₁).obj v).carrier),
      ∃ y, f.onVertex v y = f₁.onVertex v x := by
    intro v x
    obtain ⟨⟨w, y⟩, he⟩ := hcov (Sum.inl (Sum.inl ⟨v, x⟩))
    obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.mp he
    exact ⟨y, (eq_of_heq he).symm⟩
  have himg₂ : ∀ v (x : ((A.asSystem hκ Y₂).obj v).carrier),
      ∃ y, f.onVertex v y = f₂.onVertex v x := by
    intro v x
    obtain ⟨⟨w, y⟩, he⟩ := hcov (Sum.inl (Sum.inr ⟨v, x⟩))
    obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.mp he
    exact ⟨y, (eq_of_heq he).symm⟩
  obtain ⟨g₁, hg₁, hc₁⟩ := A.comparison f₁ f hf₁ hf himg₁
  obtain ⟨g₂, hg₂, hc₂⟩ := A.comparison f₂ f hf₂ hf himg₂
  exact ⟨Y, f, g₁, g₂, hf, hg₁, hg₂, hc₁, hc₂, fun i => hcov (Sum.inr i)⟩

/-- An object embeds by an arrow into an object of any larger input level (categoricity at the
smaller level and a small section of an object of the larger level). -/
theorem exists_up {μ ν : Cardinal.{u}} (hμ : μ ∈ A.eligible) (hν : ν ∈ A.eligible)
    (hμν : μ ≤ ν) (X : A.Object μ hμ) :
    ∃ (Z : A.Object ν hν) (f : SystemArrow K S (A.asSystem hμ X) (A.asSystem hν Z)),
      A.permitted X Z f := by
  obtain ⟨Z⟩ := A.nonempty ν hν
  obtain ⟨Y, f, hf, -⟩ := A.down hν hμ Z PEmpty.{u + 1} (fun i => i.elim) hμν (by simp)
  obtain ⟨g, hg⟩ := A.cat X Y
  exact ⟨Z, SystemArrow.comp g f, A.comp g f hg hf⟩

/-- **The level-`κ` comparison** of a list in `X` with a list in `Y`: the first lies in a
level-`κ` subobject of `X`, the second in a level-`κ` subobject of `Y`, and an arrow between
the two subobjects carries the one to the other. -/
def Cmp {κ : Cardinal.{u}} (hκ : κ ∈ A.eligible) {α : Type u} {μ ν : Cardinal.{u}}
    {hμ : μ ∈ A.eligible} {hν : ν ∈ A.eligible} (X : A.Object μ hμ) (Y : A.Object ν hν)
    (xs : α → Occurrence K S (A.asSystem hμ X))
    (ys : α → Occurrence K S (A.asSystem hν Y)) : Prop :=
  ∃ (X' Y' : A.Object κ hκ)
    (i : SystemArrow K S (A.asSystem hκ X') (A.asSystem hμ X))
    (j : SystemArrow K S (A.asSystem hκ Y') (A.asSystem hν Y))
    (h : SystemArrow K S (A.asSystem hκ X') (A.asSystem hκ Y'))
    (xs' : α → Occurrence K S (A.asSystem hκ X')),
    A.permitted X' X i ∧ A.permitted Y' Y j ∧ A.permitted X' Y' h ∧
    (∀ a, xs a = i.occImage (xs' a)) ∧ ∀ a, ys a = j.occImage (h.occImage (xs' a))

variable {A}

section CmpLemmas

variable {μ ν ρ : Cardinal.{u}} {hμ : μ ∈ A.eligible} {hν : ν ∈ A.eligible}
  {hρ : ρ ∈ A.eligible} {X : A.Object μ hμ} {Y : A.Object ν hν} {Z : A.Object ρ hρ}
  {α : Type u}

/-- An arrow out of an object of level `μ` preserves the level-`μ` comparison. -/
theorem Cmp.of_arrow (f : SystemArrow K S (A.asSystem hμ X) (A.asSystem hν Y))
    (hf : A.permitted X Y f) (xs : α → Occurrence K S (A.asSystem hμ X)) :
    A.Cmp hμ X Y xs (fun a => f.occImage (xs a)) :=
  ⟨X, X, SystemArrow.refl _, f, SystemArrow.refl _, xs, A.permitted_refl X, hf,
    A.permitted_refl X, fun _ => rfl, fun _ => rfl⟩

theorem Cmp.of_arrow' (f : SystemArrow K S (A.asSystem hμ X) (A.asSystem hν Y))
    (hf : A.permitted X Y f) (xs : α → Occurrence K S (A.asSystem hμ X)) :
    A.Cmp hμ Y X (fun a => f.occImage (xs a)) xs :=
  ⟨X, X, f, SystemArrow.refl _, SystemArrow.refl _, xs, hf, A.permitted_refl X,
    A.permitted_refl X, fun _ => rfl, fun _ => rfl⟩

theorem Cmp.refl (xs : α → Occurrence K S (A.asSystem hμ X)) : A.Cmp hμ X X xs xs :=
  Cmp.of_arrow (SystemArrow.refl _) (A.permitted_refl X) xs

/-- Compared lists have the same vertices. -/
theorem Cmp.vertex_eq {κ : Cardinal.{u}} {hκ : κ ∈ A.eligible}
    {xs : α → Occurrence K S (A.asSystem hμ X)} {ys : α → Occurrence K S (A.asSystem hν Y)}
    (h : A.Cmp hκ X Y xs ys) (a : α) : (xs a).1 = (ys a).1 := by
  obtain ⟨X', Y', i, j, h, xs', -, -, -, hx, hy⟩ := h
  rw [hx a, hy a]

/-- Compared lists have the same equalities among their entries. -/
theorem Cmp.ker {κ : Cardinal.{u}} {hκ : κ ∈ A.eligible}
    {xs : α → Occurrence K S (A.asSystem hμ X)} {ys : α → Occurrence K S (A.asSystem hν Y)}
    (h : A.Cmp hκ X Y xs ys) (a b : α) : xs a = xs b ↔ ys a = ys b := by
  obtain ⟨X', Y', i, j, h, xs', -, -, -, hx, hy⟩ := h
  rw [hx a, hx b, hy a, hy b]
  constructor
  · intro e
    rw [i.occImage_injective e]
  · intro e
    rw [h.occImage_injective (j.occImage_injective e)]

theorem Cmp.mk_range_eq {κ : Cardinal.{u}} {hκ : κ ∈ A.eligible}
    {xs : α → Occurrence K S (A.asSystem hμ X)} {ys : α → Occurrence K S (A.asSystem hν Y)}
    (h : A.Cmp hκ X Y xs ys) : #(Set.range xs) = #(Set.range ys) := by
  obtain ⟨X', Y', i, j, h, xs', -, -, -, hx, hy⟩ := h
  obtain rfl : xs = fun a => i.occImage (xs' a) := funext hx
  obtain rfl : ys = fun a => j.occImage (h.occImage (xs' a)) := funext hy
  rw [mk_range_comp_inj i.occImage_injective xs',
    mk_range_comp_inj (f := fun o => j.occImage (h.occImage o))
      (fun _ _ e => h.occImage_injective (j.occImage_injective e)) xs']

/-- The comparison respects reindexing. -/
theorem Cmp.reindex {κ : Cardinal.{u}} {hκ : κ ∈ A.eligible}
    {xs : α → Occurrence K S (A.asSystem hμ X)} {ys : α → Occurrence K S (A.asSystem hν Y)}
    (h : A.Cmp hκ X Y xs ys) {β : Type u} (r : β → α) :
    A.Cmp hκ X Y (fun b => xs (r b)) (fun b => ys (r b)) := by
  obtain ⟨X', Y', i, j, h, xs', hi, hj, hh, hx, hy⟩ := h
  exact ⟨X', Y', i, j, h, fun b => xs' (r b), hi, hj, hh, fun b => hx (r b), fun b => hy (r b)⟩

/-- Reversal makes the comparison symmetric. -/
theorem Cmp.symm {κ σ : Cardinal.{u}} {hκ : κ ∈ A.eligible} (hrev : A.revBound σ ≤ κ)
    {xs : α → Occurrence K S (A.asSystem hμ X)} {ys : α → Occurrence K S (A.asSystem hν Y)}
    (hw : #(Set.range xs) ≤ σ) (h : A.Cmp hκ X Y xs ys) : A.Cmp hκ Y X ys xs := by
  obtain ⟨X', Y', i, j, h, xs', hi, hj, hh, hx, hy⟩ := h
  have hw' : #(Set.range xs') ≤ σ := by
    obtain rfl : xs = fun a => i.occImage (xs' a) := funext hx
    rwa [mk_range_comp_inj i.occImage_injective xs'] at hw
  obtain ⟨g, hg, hgh⟩ := A.reverse hrev h hh xs' hw'
  refine ⟨Y', X', j, i, g, fun a => h.occImage (xs' a), hj, hi, hg, hy, fun a => ?_⟩
  rw [hx a, hgh a]

/-- The comparison at a level refines the comparison at a smaller level
(`AEC/Section5/text.md:130`: "there is consequently a projection from the γ comparison classes
to the κ comparison classes"). -/
theorem Cmp.down {κ γ : Cardinal.{u}} {hκ : κ ∈ A.eligible} {hγ : γ ∈ A.eligible}
    (hκγ : κ ≤ γ) {xs : α → Occurrence K S (A.asSystem hμ X)}
    {ys : α → Occurrence K S (A.asSystem hν Y)} (hw : #(Set.range xs) ≤ κ)
    (h : A.Cmp hγ X Y xs ys) : A.Cmp hκ X Y xs ys := by
  obtain ⟨X', Y', i, j, h, xs', hi, hj, hh, hx, hy⟩ := h
  have hw' : #(Set.range xs') ≤ κ := by
    obtain rfl : xs = fun a => i.occImage (xs' a) := funext hx
    rwa [mk_range_comp_inj i.occImage_injective xs'] at hw
  obtain ⟨X'', d, hd, hcov⟩ := A.down hγ hκ X' (Set.range xs') (fun o => o.1) hκγ hw'
  choose pre hpre using hcov
  refine ⟨X'', X'', SystemArrow.comp d i, SystemArrow.comp d (SystemArrow.comp h j),
    SystemArrow.refl _, fun a => pre ⟨xs' a, a, rfl⟩, A.comp d i hd hi,
    A.comp d _ hd (A.comp h j hh hj), A.permitted_refl _, fun a => ?_, fun a => ?_⟩
  · rw [hx a]
    exact congrArg i.occImage (hpre ⟨xs' a, a, rfl⟩)
  · rw [hy a]
    exact congrArg (fun o => j.occImage (h.occImage o)) (hpre ⟨xs' a, a, rfl⟩)

/-- The comparison is transitive: two sections of the middle object lie in a third, and
reversal carries the list back into the second section. -/
theorem Cmp.trans {κ σ : Cardinal.{u}} {hκ : κ ∈ A.eligible} (hrev : A.revBound σ ≤ κ)
    (hκν : κ ≤ ν) {xs : α → Occurrence K S (A.asSystem hμ X)}
    {ys : α → Occurrence K S (A.asSystem hν Y)} {zs : α → Occurrence K S (A.asSystem hρ Z)}
    (hw : #(Set.range ys) ≤ σ) (h₁ : A.Cmp hκ X Y xs ys) (h₂ : A.Cmp hκ Y Z ys zs) :
    A.Cmp hκ X Z xs zs := by
  obtain ⟨X', Y', i, j, h, xs', hi, hj, hh, hx, hy⟩ := h₁
  obtain ⟨Y'', Z'', j', k, h', ys', hj', hk, hh', hy', hz⟩ := h₂
  have hw' : #(Set.range ys') ≤ σ := by
    obtain rfl : ys = fun a => j'.occImage (ys' a) := funext hy'
    rwa [mk_range_comp_inj j'.occImage_injective ys'] at hw
  obtain ⟨Y₃, f₃, g₁, g₂, hf₃, hg₁, hg₂, hc₁, hc₂, -⟩ :=
    A.common_section hν hκ Y Y' Y'' j j' hj hj' PEmpty.{u + 1} (fun i => i.elim) hκν (by simp)
  obtain ⟨r, hr, hrg⟩ := A.reverse hrev g₂ hg₂ ys' hw'
  have hmeet : ∀ a, g₁.occImage (h.occImage (xs' a)) = g₂.occImage (ys' a) := by
    intro a
    apply f₃.occImage_injective
    have e₁ : f₃.occImage (g₁.occImage (h.occImage (xs' a))) = j.occImage (h.occImage (xs' a)) :=
      congrArg (fun q : SystemArrow K S _ _ => q.occImage (h.occImage (xs' a))) hc₁
    have e₂ : f₃.occImage (g₂.occImage (ys' a)) = j'.occImage (ys' a) :=
      congrArg (fun q : SystemArrow K S _ _ => q.occImage (ys' a)) hc₂
    rw [e₁, e₂, ← hy a, ← hy' a]
  refine ⟨X', Z'', i, k, SystemArrow.comp h (SystemArrow.comp g₁ (SystemArrow.comp r h')),
    xs', hi, hk, A.comp h _ hh (A.comp g₁ _ hg₁ (A.comp r h' hr hh')), hx, fun a => ?_⟩
  rw [hz a]
  change k.occImage (h'.occImage (ys' a)) =
    k.occImage (h'.occImage (r.occImage (g₁.occImage (h.occImage (xs' a)))))
  rw [hmeet a, hrg a]

/-- Empty lists are compared at every level below the two objects. -/
theorem Cmp.of_isEmpty {κ : Cardinal.{u}} (hκ : κ ∈ A.eligible) [IsEmpty α] (hκμ : κ ≤ μ)
    (hκν : κ ≤ ν) (xs : α → Occurrence K S (A.asSystem hμ X))
    (ys : α → Occurrence K S (A.asSystem hν Y)) : A.Cmp hκ X Y xs ys := by
  obtain ⟨X', i, hi, -⟩ := A.down hμ hκ X PEmpty.{u + 1} (fun i => i.elim) hκμ (by simp)
  obtain ⟨Y', j, hj, -⟩ := A.down hν hκ Y PEmpty.{u + 1} (fun i => i.elim) hκν (by simp)
  obtain ⟨h, hh⟩ := A.cat X' Y'
  exact ⟨X', Y', i, j, h, fun a => isEmptyElim a, hi, hj, hh, fun a => isEmptyElim a,
    fun a => isEmptyElim a⟩

end CmpLemmas

end RouteScheme

end
end AEC
end

/-! ### From infra_11_7_downward_order -/
section
/-!
- result: Proposition 11.7, mixed Löwenheim–Skolem closure, the order step (Stage B7)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:438-447
- excerpt: "In a presentation, close the supports of a prescribed small set under finitely many
  intermediate and exterior positions in every tile and buffer, repeat countably many times,
  and pad each order to the chosen smaller eligible size. The resulting dense endpoint-free
  suborders give a small presentation containing the set. The initial pointed order is
  retained in full."

`exists_dense_suborder` is the closure in one dense endpoint-free order: pad the prescribed set
to size `ν`, then close `ω` times under one chosen intermediate point for each pair and one
chosen exterior point on each side. `TiledOrders.exists_small_embedding` applies it in every
tile and buffer; the initial order is not changed (`TiledOrders.Embedding` is the identity on
it).
-/


namespace AEC
section

universe u

open Cardinal Set

/-- A dense endpoint-free order of size at least `ν` has, around any set of size at most `ν`,
a dense endpoint-free suborder of size exactly `ν`. -/
theorem exists_dense_suborder {I : Type u} [LinearOrder I] [DenselyOrdered I] [NoMinOrder I]
    [NoMaxOrder I] {ν : Cardinal.{u}} (hν : ℵ₀ ≤ ν) (hI : ν ≤ #I) (S : Set I) (hS : #S ≤ ν) :
    ∃ S' : Set I, S ⊆ S' ∧ #S' = ν ∧ DenselyOrdered S' ∧ NoMinOrder S' ∧ NoMaxOrder S' := by
  classical
  obtain ⟨P, hP⟩ := (Cardinal.le_mk_iff_exists_set).mp hI
  choose lo hlo using fun a : I => exists_lt a
  choose hi hhi using fun a : I => exists_gt a
  have hmid : ∀ p : I × I, ∃ c, p.1 < p.2 → p.1 < c ∧ c < p.2 := fun p => by
    by_cases h : p.1 < p.2
    · obtain ⟨c, hc⟩ := exists_between h
      exact ⟨c, fun _ => hc⟩
    · exact ⟨p.1, fun h' => (h h').elim⟩
  choose mid hmid using hmid
  let step : Set I → Set I := fun A => A ∪ lo '' A ∪ hi '' A ∪ mid '' (A ×ˢ A)
  let cl : ℕ → Set I := fun k => step^[k] (S ∪ P)
  have hsucc : ∀ k, cl (k + 1) = step (cl k) := fun k =>
    Function.iterate_succ_apply' step k _
  have hstep : ∀ A : Set I, A ⊆ step A := fun A x hx => Or.inl (Or.inl (Or.inl hx))
  have hmono : Monotone cl := monotone_nat_of_le_succ fun k => by
    rw [hsucc]
    exact hstep _
  have hcard : ∀ k, #(cl k) ≤ ν := by
    intro k
    induction k with
    | zero =>
      change #(S ∪ P : Set I) ≤ ν
      exact (mk_union_le S P).trans (Cardinal.add_le_of_le hν hS hP.le)
    | succ k ih =>
      rw [hsucc]
      have h1 : #(lo '' cl k) ≤ ν := mk_image_le.trans ih
      have h2 : #(hi '' cl k) ≤ ν := mk_image_le.trans ih
      have h3 : #(mid '' (cl k ×ˢ cl k)) ≤ ν := by
        refine mk_image_le.trans ?_
        rw [Cardinal.mk_setProd]
        exact Cardinal.mul_le_of_le hν ih ih
      exact (mk_union_le _ _).trans (Cardinal.add_le_of_le hν
        ((mk_union_le _ _).trans (Cardinal.add_le_of_le hν
          ((mk_union_le _ _).trans (Cardinal.add_le_of_le hν ih h1)) h2)) h3)
  have hin : ∀ {k} {x : I}, x ∈ cl k → x ∈ ⋃ k, cl k := fun {k} {x} hx =>
    Set.mem_iUnion.mpr ⟨k, hx⟩
  refine ⟨⋃ k, cl k, fun x hx => hin (k := 0) (Or.inl hx), le_antisymm ?_ ?_, ⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · have h := mk_iUnion_le_sum_mk_lift (f := cl)
    rw [Cardinal.lift_id'] at h
    refine h.trans ((Cardinal.sum_le_sum _ (fun _ => ν) hcard).trans ?_)
    rw [Cardinal.sum_const, Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_id']
    exact Cardinal.mul_le_of_le hν hν le_rfl
  · rw [← hP]
    exact mk_le_mk_of_subset fun x hx => hin (k := 0) (Or.inr hx)
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp ha
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hb
    have hlt : a < b := hab
    have hc := hmid (a, b) hlt
    refine ⟨⟨mid (a, b), hin (k := max k m + 1) ?_⟩, hc.1, hc.2⟩
    rw [hsucc]
    exact Or.inr ⟨(a, b), ⟨hmono (le_max_left k m) hk, hmono (le_max_right k m) hm⟩, rfl⟩
  · rintro ⟨a, ha⟩
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp ha
    refine ⟨⟨lo a, hin (k := k + 1) ?_⟩, hlo a⟩
    rw [hsucc]
    exact Or.inl (Or.inl (Or.inr ⟨a, hk, rfl⟩))
  · rintro ⟨a, ha⟩
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp ha
    refine ⟨⟨hi a, hin (k := k + 1) ?_⟩, hhi a⟩
    rw [hsucc]
    exact Or.inl (Or.inr ⟨a, hk, rfl⟩)

namespace TiledOrders

variable {J₀ : Type u} [LinearOrder J₀] {n : ℕ} {L : Set (Finset (Fin n))}
  {σ : ActiveLabel L ↪ ℕ}

/-- **Small tiled suborders** (`text.md:122`). Tiled orders at `μ` have, around any `ν`
prescribed positions, tiled suborders at `ν ≤ μ`: every tile and buffer is replaced by a dense
endpoint-free suborder of size `ν`, and the initial order is retained in full. -/
theorem exists_small_embedding {μ ν : Cardinal.{u}} (hν : ℵ₀ ≤ ν) (hνμ : ν ≤ μ)
    (d : TiledOrders J₀ σ) (hd : d.IsAt μ) {χ : Type u} (p : χ → d.Pos) (hχ : #χ ≤ ν) :
    ∃ (d' : TiledOrders J₀ σ) (e : Embedding d' d),
      d'.IsAt ν ∧ ∀ j, p j ∈ Set.range e.posMap := by
  classical
  have hbuf : ∀ i, ∃ S' : Set (d.buffer i), {b | ∃ j, p j = Pos.buf i b} ⊆ S' ∧ #S' = ν ∧
      DenselyOrdered S' ∧ NoMinOrder S' ∧ NoMaxOrder S' := by
    intro i
    obtain ⟨hdense, hmin, hmax, hcard⟩ := hd.2 i
    refine exists_dense_suborder hν (hcard ▸ hνμ) _ ?_
    have hsub : {b : d.buffer i | ∃ j, p j = Pos.buf i b} ⊆ Pos.buf i ⁻¹' Set.range p :=
      fun b ⟨j, hj⟩ => ⟨j, hj⟩
    exact (mk_le_mk_of_subset hsub).trans
      ((mk_preimage_of_injective _ _ (Pos.buf_injective i)).trans (mk_range_le.trans hχ))
  have htile : ∀ i, ∃ S' : Set (d.tile i), {x | ∃ j, p j = Pos.til i x} ⊆ S' ∧ #S' = ν ∧
      DenselyOrdered S' ∧ NoMinOrder S' ∧ NoMaxOrder S' := by
    intro i
    obtain ⟨hdense, hmin, hmax, hcard⟩ := hd.1 i
    refine exists_dense_suborder hν (hcard ▸ hνμ) _ ?_
    have hsub : {x : d.tile i | ∃ j, p j = Pos.til i x} ⊆ Pos.til i ⁻¹' Set.range p :=
      fun x ⟨j, hj⟩ => ⟨j, hj⟩
    exact (mk_le_mk_of_subset hsub).trans
      ((mk_preimage_of_injective _ _ (Pos.til_injective i)).trans (mk_range_le.trans hχ))
  choose B hB using hbuf
  choose Tl hTl using htile
  let d' : TiledOrders J₀ σ :=
    ⟨fun i => ↥(Tl i), fun i => ↥(B i), fun _ => inferInstance, fun _ => inferInstance⟩
  let e : Embedding d' d :=
    ⟨fun i => OrderEmbedding.subtype (· ∈ B i), fun i => OrderEmbedding.subtype (· ∈ Tl i)⟩
  refine ⟨d', e, ⟨fun i => ⟨(hTl i).2.2.1, (hTl i).2.2.2.1, (hTl i).2.2.2.2, (hTl i).2.1⟩,
    fun i => ⟨(hB i).2.2.1, (hB i).2.2.2.1, (hB i).2.2.2.2, (hB i).2.1⟩⟩, fun j => ?_⟩
  rcases hq : p j with j₀ | ⟨i, b | t⟩
  · exact ⟨Pos.init j₀, rfl⟩
  · exact ⟨Pos.buf i ⟨b, (hB i).1 ⟨j, hq⟩⟩, rfl⟩
  · exact ⟨Pos.til i ⟨t, (hTl i).1 ⟨j, hq⟩⟩, rfl⟩

end TiledOrders

end
end AEC
end

/-! ### From infra_11_7_orbit_bound -/
section
/-!
- result: Proposition 11.7, uniform system-orbit bound (Stage B4)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:397-408

The bound is the cardinality of a fixed `Type u` of joint records. It depends only on the
arity, finite shape and chosen template, not on the receiving level. Categoricity transfers
the bound from a Hausdorff-order presentation to every pointed uniform system, including
systems whose named pieces are not those of the presentation.
-/


namespace AEC
section

universe u
open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {D : MinimalTypeData K}
  {n : ℕ} {L : Set (Finset (Fin n))} {ι : Type u}

/-- Pull back an orbit identification along an actual system isomorphism. -/
theorem SamePointedSystemOrbit.of_iso {μ : Cardinal.{u}}
    (hc : Lemma115Comp D n L μ) {X Y : GeometricSystem K n L}
    {PX : X.IsPointed D} {PY : Y.IsPointed D}
    (hX : X.UniformAt μ) (hY : Y.UniformAt μ)
    (f : PointedSystemMap PX PY) (g : PointedSystemMap PY PX)
    (hgf : ∀ t x, g.onVertex t (f.onVertex t x) = x)
    (hfg : ∀ t y, f.onVertex t (g.onVertex t y) = y)
    (xs ys : ι → Σ t, (X.vertex t).carrier)
    (h : SamePointedSystemOrbit PY
      (fun i => ⟨(xs i).1, f.onVertex (xs i).1 (xs i).2⟩)
      (fun i => ⟨(ys i).1, f.onVertex (ys i).1 (ys i).2⟩)) :
    SamePointedSystemOrbit PX xs ys := by
  obtain ⟨a, b, hba, hab, hmatch⟩ := h
  obtain ⟨fa, hfa⟩ := hc _ _ _ _ _ _ hX f a
  obtain ⟨fag, hfag⟩ := hc _ _ _ _ _ _ hX fa g
  obtain ⟨fb, hfb⟩ := hc _ _ _ _ _ _ hX f b
  obtain ⟨fbg, hfbg⟩ := hc _ _ _ _ _ _ hX fb g
  have hfag' t x : fag.onVertex t x = g.onVertex t (a.onVertex t (f.onVertex t x)) := by
    rw [hfag, hfa]; rfl
  have hfbg' t x : fbg.onVertex t x = g.onVertex t (b.onVertex t (f.onVertex t x)) := by
    rw [hfbg, hfb]; rfl
  refine ⟨fag, fbg, ?_, ?_, ?_⟩
  · intro t x
    rw [hfbg', hfag', hfg, hba, hgf]
  · intro t x
    rw [hfag', hfbg', hfg, hab, hgf]
  · intro i
    have hi := congrArg (fun z : Σ t, (Y.vertex t).carrier =>
      (⟨z.1, g.onVertex z.1 z.2⟩ : Σ t, (X.vertex t).carrier)) (hmatch i)
    simpa only [hfag', hgf] using hi

/-- At any fixed arity, all sufficiently large categorical levels have one set-sized orbit
bound. In particular this does not restrict eligible cardinals to regular ones. -/
theorem infra_11_7_orbit_bound (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls : lsNumber K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L) (ι : Type u) :
    ∃ b B : Cardinal.{u}, ∀ μ, b ≤ μ → GLCategoricalAt D n L μ →
      ∀ (X : GeometricSystem K n L) (PX : X.IsPointed D), X.UniformAt μ →
        ∀ {κ : Type u} (xs : κ → ι → Σ t, (X.vertex t).carrier),
          (∀ i j, i ≠ j → ¬ SamePointedSystemOrbit PX (xs i) (xs j)) → #κ ≤ B := by
  obtain ⟨T, b, hT, hmaps⟩ := proposition_11_6 K D hD hD0 hls hL
  obtain ⟨c, hc⟩ := infra_11_5_comp K D hD hls hL
  obtain ⟨labels, hlabels⟩ := Countable.exists_injective_nat (ActiveLabel L)
  let σ : ActiveLabel L ↪ ℕ := ⟨labels, hlabels⟩
  let θ : Cardinal.{u} := ℵ₀ ⊔ #ι
  have hθ : ℵ₀ ≤ θ := le_sup_left
  have hι : #ι ≤ θ := le_sup_right
  refine ⟨b ⊔ c ⊔ D.lam0 ⊔ Order.succ θ, #(TiledRecordCode T σ ι), ?_⟩
  intro μ hμ cat X PX hX κ xs hsep
  simp only [sup_le_iff] at hμ
  have hinf : ℵ₀ ≤ μ := hθ.trans ((Order.le_succ θ).trans hμ.2)
  let δ := categoricityOrdinal μ θ
  have hδcard : δ.card = μ := categoricityOrdinal_card hinf hμ.2
  have hδlim : Order.IsSuccLimit δ := categoricityOrdinal_isSuccLimit hθ
  have hcf : θ < Ordinal.cof δ := by
    rw [categoricityOrdinal_cof hθ]
    exact Order.lt_succ θ
  obtain ⟨I, linI, nonI, e, hI⟩ := horderSmallCopy hδlim hδcard
  have dense : DenselyOrdered I := ⟨fun a b hab => by
    obtain ⟨z, ha, hb⟩ := HOrder.dense (e.symm a) (e.symm b) (e.symm.lt_iff_lt.mpr hab)
    exact ⟨e z, by simpa using e.strictMono ha, by simpa using e.strictMono hb⟩⟩
  have noMin : NoMinOrder I := ⟨fun a => by
    obtain ⟨z, hz⟩ := HOrder.noBot (e.symm a)
    exact ⟨e z, by simpa using e.strictMono hz⟩⟩
  have noMax : NoMaxOrder I := ⟨fun a => by
    obtain ⟨z, hz⟩ := HOrder.noTop (e.symm a)
    exact ⟨e z, by simpa using e.strictMono hz⟩⟩
  let d : TiledOrders T.J₀ σ := ⟨fun _ => I, fun _ => I, fun _ => linI, fun _ => linI⟩
  have hd : d.IsAt μ := ⟨fun _ => ⟨dense, noMin, noMax, hI⟩,
    fun _ => ⟨dense, noMin, noMax, hI⟩⟩
  obtain ⟨Y, PY, hY, _, ⟨pY⟩⟩ := (hT μ hμ.1.1.1 hinf).1 σ d hd
  obtain ⟨f, bij⟩ := cat X Y PX PY hX hY
  obtain ⟨g, hgf, hfg⟩ := f.exists_inverse hD hls (hX.largeVertices hμ.1.2) bij
  apply tiled_system_orbit_bound pY
    (hmaps μ μ hμ.1.1.1 hinf hμ.1.1.1 hinf) hd δ θ hδlim hθ hcf hι
    (fun _ => e) (fun _ => e)
    (fun i j => ⟨(xs i j).1, f.onVertex (xs i j).1 (xs i j).2⟩)
  intro i j hij horb
  exact hsep i j hij (horb.of_iso (hc μ hμ.1.1.2) hX hY f g hgf hfg (xs i) (xs j))

end
end AEC
end

/-! ### From infra_11_7_prescheme -/
section
/-!
- result: Proposition 11.7, object and arrow construction (Stage B1)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:390-395
- excerpt: "The structural conditions are Lemma 11.5. ... By the assumed categoricity, every
  object at an input level is isomorphic to its presentation."
-/


namespace AEC
section

universe u
open FirstOrder Cardinal

theorem infra_11_7_prescheme (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls : lsNumber K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L)
    (E T : Set Cardinal.{u}) (hT : EligibleSubclass E T)
    (hcat : ∀ μ ∈ T, GLCategoricalAt D n L μ) :
    ∃ P : GLPreScheme D n L, EligibleSubclass T P.eligible := by
  obtain ⟨a, ha⟩ := GLObjectCode.exists_objects hD hD0 hls hL
  obtain ⟨b, hb⟩ := infra_11_5_comp K D hD hls hL
  obtain ⟨c, hc⟩ := infra_11_5_coherence K D hD hls hL
  let cutoff := a ⊔ b ⊔ c ⊔ ℵ₀
  let U := eligibleTail T cutoff
  have hU : EligibleSubclass T U :=
    (show EligibleSubclass T T from ⟨Set.Subset.rfl, hT.2⟩).tail cutoff
  have hinf (μ) (hμ : μ ∈ U) : ℵ₀ ≤ μ := le_sup_right.trans hμ.2
  have hab (μ) (hμ : μ ∈ U) : a ≤ μ ∧ b ≤ μ ∧ c ≤ μ := by
    have h := hμ.2
    change a ⊔ b ⊔ c ⊔ ℵ₀ ≤ μ at h
    simp only [sup_le_iff] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩
  choose Obj face point hnonempty hface hrealize using
    fun μ (hμ : μ ∈ U) => ha μ (hab μ hμ).1 (hinf μ hμ) (hcat μ hμ.1)
  exact ⟨{
    eligible := U
    eligible_unbounded := hU.2.1
    eligible_infinite := hinf
    Object := Obj
    face := fun {μ} hμ => face μ hμ
    point := fun {μ} hμ => point μ hμ
    nonempty := hnonempty
    uniform := fun {μ} hμ X => (hface μ hμ X).1
    vertex_card := fun {μ} hμ X => (hface μ hμ X).2
    realize := hrealize
    composition := fun μ hμ => hb μ (hab μ hμ).2.1
    coherence := fun μ hμ => hc μ (hab μ hμ).2.2 }, hU⟩

end
end AEC
end

/-! ### From infra_11_7_profile_recur -/
section
/-!
- result: Proposition 11.7, repeated profiles (Stage B6, the cardinal pigeonhole)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:410-422
- excerpt: "This is again a bounded palette. If reversal fails unboundedly often, choose repeated
  profiles at eligible levels a < µ exactly as in Theorem 3.11, with a^θ ≤ µ and the required
  large cofinalities for the orders."

The choice in Theorem 3.11 (`AEC/Section3/text.md:178`–`184`) uses nothing about models: a
palette of set size, a profile attached to each pair (level, ordinal), and an unbounded class
of levels. It is stated here in that generality, so that it applies to system profiles. The
class `S` is only assumed unbounded; no closure of `S` is used.
-/


namespace AEC
section

universe u

open Cardinal

/-- The palette value `F` is the profile of cofinally many additively indecomposable ordinals
`δ < κ⁺` of cardinality `κ` and cofinality `τ` (Lemma 3.10). -/
def ProfileRecurs {Pal : Type u} (prof : Cardinal.{u} → Ordinal.{u} → Pal)
    (κ τ : Cardinal.{u}) (F : Pal) : Prop :=
  ∀ η : Ordinal.{u}, η < (Order.succ κ).ord →
    ∃ δ : Ordinal.{u}, η ≤ δ ∧ δ < (Order.succ κ).ord ∧
      AdditivelyIndecomposable δ ∧ δ.card = κ ∧ Ordinal.cof δ = τ ∧ prof κ δ = F

/-- `AEC/Section3/text.md:184`: "One profile occurs cofinally often among them: otherwise the
supremum of at most `P < κ⁺` bounded fibers would be below the regular cardinal `κ⁺`." -/
theorem exists_profileRecurs {Pal : Type u} (prof : Cardinal.{u} → Ordinal.{u} → Pal)
    (κ τ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) (hτ : ℵ₀ ≤ τ) (hreg : Cardinal.IsRegular τ)
    (hle : τ ≤ κ) (hP : #Pal < κ) : ∃ F, ProfileRecurs prof κ τ F := by
  classical
  by_contra hno
  have hno' : ∀ F : Pal, ∃ η : Ordinal.{u}, η < (Order.succ κ).ord ∧
      ∀ δ : Ordinal.{u}, η ≤ δ → δ < (Order.succ κ).ord →
        AdditivelyIndecomposable δ → δ.card = κ → Ordinal.cof δ = τ → prof κ δ ≠ F := by
    intro F
    by_contra hF
    apply hno
    refine ⟨F, fun η hη => ?_⟩
    by_contra hη'
    exact hF ⟨η, hη, fun δ h1 h2 h3 h4 h5 h6 => hη' ⟨δ, h1, h2, h3, h4, h5, h6⟩⟩
  choose η hη hbad using hno'
  have hcof : Ordinal.cof (Order.succ κ).ord = Order.succ κ := (isRegular_succ hκ).cof_ord
  have hsup : (⨆ F, η F) < (Order.succ κ).ord := by
    apply Ordinal.iSup_lt_of_lt_cof _ hη
    rw [hcof]
    exact hP.trans (Order.lt_succ κ)
  obtain ⟨δ, hδge, hδlt, hind, hcard, hcofδ⟩ :=
    indecomposable_cofinal κ τ hκ hτ hreg hle _ hsup
  exact hbad (prof κ δ) δ ((Ordinal.le_iSup η _).trans hδge) hδlt hind hcard hcofδ rfl

/-- `AEC/Section3/text.md:182`: "first bound the set of preceding cardinals and their powers,
then choose ... a failing cardinal beyond all of them. This is a set-sized recursion." -/
theorem exists_dominating_sequence {I : Type u} [LinearOrder I] [WellFoundedLT I]
    (S : Set Cardinal.{u}) (hS : ∀ B : Cardinal.{u}, ∃ κ ∈ S, B < κ)
    (g : Cardinal.{u} → Cardinal.{u}) (m : Cardinal.{u}) :
    ∃ seq : I → Cardinal.{u}, (∀ i, seq i ∈ S) ∧
      ∀ i, max m (Cardinal.sum fun j : {j : I // j < i} => g (seq j.1)) < seq i := by
  classical
  let step : ∀ i : I, (∀ j, j < i → Cardinal.{u}) → Cardinal.{u} := fun i rec =>
    Classical.choose (hS (max m (Cardinal.sum fun j : {j : I // j < i} => g (rec j.1 j.2))))
  let seq : I → Cardinal.{u} := WellFounded.fix (wellFounded_lt (α := I)) step
  have hseq : ∀ i, seq i = step i (fun j _ => seq j) := fun i => WellFounded.fix_eq _ _ i
  refine ⟨seq, fun i => ?_, fun i => ?_⟩
  · rw [hseq]
    exact (Classical.choose_spec
      (hS (max m (Cardinal.sum fun j : {j : I // j < i} => g (seq j.1))))).1
  · exact lt_of_lt_of_eq (Classical.choose_spec
      (hS (max m (Cardinal.sum fun j : {j : I // j < i} => g (seq j.1))))).2 (hseq i).symm

/-- A `P⁺`-indexed family of values in a palette of size at most `P` repeats a value. -/
theorem exists_pair_eq_of_mk_le {Pal : Type u} {P : Cardinal.{u}} (hP : ℵ₀ ≤ P)
    (hPal : #Pal ≤ P) (f : Below (Order.succ P) → Pal) : ∃ i j, i < j ∧ f i = f j := by
  classical
  let Idx := Below (Order.succ P)
  have hIdx : #Idx = Order.succ P := mk_ord_toType _
  have hIdxinf : ℵ₀ ≤ #Idx := by
    rw [hIdx]; exact hP.trans (Order.le_succ P)
  have hcod : #Pal < (#Idx).ord.cof := by
    rw [hIdx, (isRegular_succ hP).cof_ord]
    exact lt_of_le_of_lt hPal (Order.lt_succ P)
  obtain ⟨Φ, hfiber⟩ := infinite_pigeonhole f hIdxinf hcod
  have h2 : (2 : Cardinal.{u}) ≤ #(f ⁻¹' {Φ}) := by
    rw [hfiber, hIdx]
    exact (le_of_lt (Nat.cast_lt.mpr (by decide : 2 < 3))).trans
      ((natCast_le_aleph0 (n := 3)).trans (hP.trans (Order.le_succ P)))
  have hnontriv : Nontrivial (f ⁻¹' {Φ}) :=
    Cardinal.one_lt_iff_nontrivial.mp (lt_of_lt_of_le one_lt_two h2)
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (f ⁻¹' {Φ})
  have hfx : f x.1 = Φ := x.2
  have hfy : f y.1 = Φ := y.2
  have hne : x.1 ≠ y.1 := fun heq => hxy (Subtype.ext heq)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨x.1, y.1, hlt, hfx.trans hfy.symm⟩
  · exact ⟨y.1, x.1, hgt, hfy.trans hfx.symm⟩

/-- **Repeated profiles** (`AEC/Section11/text.md:118`, `AEC/Section3/text.md:178`–`184`).
For any set-sized palette and any unbounded class `S` of levels there are levels `a < μ` in
`S`, above a prescribed bound `m`, with `a^θ ≤ μ`, and regular cofinalities `τ_a > θ`,
`τ_μ > a`, such that one palette value is the profile of cofinally many of the ordinals of
Lemma 3.10 at both levels. -/
theorem exists_common_recurring_profile {Pal : Type u}
    (prof : Cardinal.{u} → Ordinal.{u} → Pal) (θ m : Cardinal.{u})
    (S : Set Cardinal.{u}) (hS : ∀ B : Cardinal.{u}, ∃ κ ∈ S, B < κ) :
    ∃ a ∈ S, ∃ μ ∈ S, ∃ (τa τμ : Cardinal.{u}) (F : Pal),
      m < a ∧ a < μ ∧ a ^ θ ≤ μ ∧ θ < τa ∧ a < τμ ∧
      ProfileRecurs prof a τa F ∧ ProfileRecurs prof μ τμ F := by
  classical
  let P : Cardinal.{u} := max ℵ₀ #Pal
  let g : Cardinal.{u} → Cardinal.{u} := fun κ => max κ (κ ^ θ)
  let m' : Cardinal.{u} := max (max m P) θ
  obtain ⟨seq, hmem, hlt⟩ :=
    exists_dominating_sequence (I := Below (Order.succ P)) S hS g m'
  let B : Below (Order.succ P) → Cardinal.{u} := fun i =>
    max m' (Cardinal.sum fun j : {j : Below (Order.succ P) // j < i} => g (seq j.1))
  have hm'B : ∀ i, m' ≤ B i := fun i => le_max_left _ _
  have hPB : ∀ i, P ≤ B i := fun i =>
    ((le_max_right m P).trans (le_max_left _ θ)).trans (hm'B i)
  have hinfB : ∀ i, ℵ₀ ≤ B i := fun i => (le_max_left ℵ₀ #Pal).trans (hPB i)
  have hrec : ∀ i, ∃ F, ProfileRecurs prof (seq i) (Order.succ (B i)) F := fun i =>
    exists_profileRecurs prof (seq i) (Order.succ (B i))
      ((hinfB i).trans (hlt i).le) ((hinfB i).trans (Order.le_succ _))
      (isRegular_succ (hinfB i)) (Order.succ_le_of_lt (hlt i))
      (((le_max_right ℵ₀ #Pal).trans (hPB i)).trans_lt (hlt i))
  choose F hF using hrec
  obtain ⟨i, j, hij, hFij⟩ :=
    exists_pair_eq_of_mk_le (P := P) (le_max_left _ _) (le_max_right _ _) F
  have hgle : g (seq i) ≤ B j :=
    (Cardinal.le_sum (fun k : {k : Below (Order.succ P) // k < j} => g (seq k.1))
      ⟨i, hij⟩).trans (le_max_right _ _)
  refine ⟨seq i, hmem i, seq j, hmem j, Order.succ (B i), Order.succ (B j), F i,
    ?_, ?_, ?_, ?_, ?_, hF i, hFij ▸ hF j⟩
  · exact (((le_max_left m P).trans (le_max_left _ θ)).trans (hm'B i)).trans_lt (hlt i)
  · exact ((le_max_left _ _).trans hgle).trans_lt (hlt j)
  · exact ((le_max_right _ _).trans hgle).trans (hlt j).le
  · exact ((le_max_right _ θ).trans (hm'B i)).trans_lt (Order.lt_succ _)
  · exact ((le_max_left _ _).trans hgle).trans_lt (Order.lt_succ _)

end
end AEC
end

/-! ### From infra_11_7_reversal_chain -/
section
/-!
- result: Proposition 11.7, the processing chain of the two-union argument (Stage B6)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:424-436
- excerpt: "Repeatedly choose aligned small copies, each containing the previous one, and
  process their at most a^θ tuples in the large level. Whenever a tuple can still be sent to
  p, send it onward to r. From that point it cannot reach p."

The transfinite chain of Theorem 3.11 (`AEC/Section3/text.md:188`–`192`,
`AEC/Section3/RenamingKill.lean`) uses only an associative composition on the self-arrows of
one object, and the fact that a coherent chain of self-arrows can be continued through its
union. Both are stated here for an arbitrary associative operation, so that the same recursion
serves the arrows of `G_L`. The unions themselves are supplied by the caller
(`HasChainBases`): for systems they are Lemma 11.5 followed by categoricity.
-/


namespace AEC
section

universe u

open Cardinal

variable {S : Type u}

/-- The family `e β γ` (`γ < β < δ`) is a coherent chain for the composition `mul`
(`mul f g` is "`f` after `g`"). -/
def MulChainGood (mul : S → S → S) (δ : Ordinal.{u}) (e : Ordinal.{u} → Ordinal.{u} → S) :
    Prop :=
  ∀ β, β < δ → ∀ γ, γ < β → ∀ ε, ε < γ → mul (e β γ) (e γ ε) = e β ε

/-- Every coherent chain of nonzero length of cardinality at most `κ` has a compatible family
of maps from its stages back into the object ("unions exist and are again copies"). -/
def HasChainBases (mul : S → S → S) (κ : Cardinal.{u}) : Prop :=
  ∀ δ : Ordinal.{u}, δ ≠ 0 → δ.card ≤ κ → ∀ e : Ordinal.{u} → Ordinal.{u} → S,
    MulChainGood mul δ e →
    ∃ b : Ordinal.{u} → S, ∀ β, β < δ → ∀ γ, γ < β → mul (b β) (e β γ) = b γ

/-- One stage of the recursion: continue the earlier stages through their union by maps `b β`
and then apply the step `k α (b 0)`. -/
noncomputable def mulChainStep (mul : S → S → S) (one : S) (k : Ordinal.{u} → S → S)
    (α : Ordinal.{u}) (e : Ordinal.{u} → Ordinal.{u} → S) : Ordinal.{u} → S := by
  classical
  exact
    if h : ∃ b : Ordinal.{u} → S, ∀ β, β < α → ∀ γ, γ < β → mul (b β) (e β γ) = b γ then
      fun β => mul (k α (Classical.choose h 0)) (Classical.choose h β)
    else fun _ => one

theorem mulChainStep_pos (mul : S → S → S) (one : S) (k : Ordinal.{u} → S → S)
    (α : Ordinal.{u}) (e : Ordinal.{u} → Ordinal.{u} → S)
    (h : ∃ b : Ordinal.{u} → S, ∀ β, β < α → ∀ γ, γ < β → mul (b β) (e β γ) = b γ)
    (β : Ordinal.{u}) :
    mulChainStep mul one k α e β =
      mul (k α (Classical.choose h 0)) (Classical.choose h β) := by
  unfold mulChainStep
  rw [dite_eq_left h]

/-- The transfinite chain driven by the steps `k`: `mulChainRec mul one k α β` is the
transition from stage `β` to stage `α > β`. -/
noncomputable def mulChainRec (mul : S → S → S) (one : S) (k : Ordinal.{u} → S → S) :
    Ordinal.{u} → Ordinal.{u} → S := by
  classical
  exact WellFounded.fix (C := fun _ => Ordinal.{u} → S) (wellFounded_lt (α := Ordinal.{u}))
    (fun α rec => mulChainStep mul one k α
      (fun β => if h : β < α then rec β h else fun _ => one))

theorem mulChainRec_eq (mul : S → S → S) (one : S) (k : Ordinal.{u} → S → S)
    (α : Ordinal.{u}) :
    mulChainRec mul one k α = mulChainStep mul one k α
      (fun β => if β < α then mulChainRec mul one k β else fun _ => one) := by
  classical
  unfold mulChainRec
  rw [WellFounded.fix_eq]
  rfl

/-- The chain is coherent at every stage of cardinality at most `κ`, and each transition into
a nonzero stage `α` is the step `k α (b 0)` after a map `b β` from stage `β`. -/
theorem mulChainRec_spec {mul : S → S → S} (hassoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (one : S) {κ : Cardinal.{u}} (hS : HasChainBases mul κ) (k : Ordinal.{u} → S → S)
    (α : Ordinal.{u}) (hα : α.card ≤ κ) :
    (∀ γ, γ < α → ∀ ε, ε < γ →
      mul (mulChainRec mul one k α γ) (mulChainRec mul one k γ ε) =
        mulChainRec mul one k α ε) ∧
    (α ≠ 0 → ∃ b : Ordinal.{u} → S, ∀ β, β < α →
      mulChainRec mul one k α β = mul (k α (b 0)) (b β)) := by
  classical
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    by_cases h0 : α = 0
    · subst h0
      exact ⟨fun γ hγ => absurd hγ not_lt_zero, fun h => absurd rfl h⟩
    · have hcard : ∀ β, β < α → β.card ≤ κ := fun β hβ =>
        (Ordinal.card_le_card hβ.le).trans hα
      have he : ∀ β, β < α →
          (if β < α then mulChainRec mul one k β else fun _ => one) =
            mulChainRec mul one k β :=
        fun β hβ => ite_eq_left hβ
      have hgood : MulChainGood mul α
          (fun β => if β < α then mulChainRec mul one k β else fun _ => one) := by
        intro β hβ γ hγ ε hε
        simp only [he β hβ, he γ (hγ.trans hβ)]
        exact (ih β hβ (hcard β hβ)).1 γ hγ ε hε
      have hex := hS α h0 hα _ hgood
      have hF : ∀ β, mulChainRec mul one k α β =
          mul (k α (Classical.choose hex 0)) (Classical.choose hex β) := by
        intro β
        rw [mulChainRec_eq]
        exact mulChainStep_pos mul one k α _ hex β
      have hb2 := Classical.choose_spec hex
      refine ⟨fun γ hγ ε hε => ?_, fun _ => ⟨Classical.choose hex, fun β _ => hF β⟩⟩
      rw [hF γ, hF ε, hassoc]
      have h2 := hb2 γ hγ ε hε
      rw [he γ hγ] at h2
      rw [h2]

/-- **Processing a family of tuples** (`AEC/Section3/text.md:190`–`192`). Let the self-arrows
act on tuples, and let `Dead` be a property of tuples which is preserved by every arrow and
can be reached from every tuple by some arrow. If chains of length of cardinality at most `κ`
can be continued through their unions, then one arrow makes a whole family of at most `κ`
tuples dead: process the tuples one per stage; a processed tuple stays dead at all later
stages. -/
theorem exists_dead_of_chainBases {mul : S → S → S}
    (hassoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)) (one : S)
    {Tup : Type u} (act : S → Tup → Tup)
    (hact : ∀ s s' x, act (mul s s') x = act s (act s' x))
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hS : HasChainBases mul κ)
    (Dead : Tup → Prop) (hpers : ∀ s x, Dead x → Dead (act s x))
    (hkill : ∀ x, ∃ s : S, Dead (act s x))
    {T : Type u} (hT : #T ≤ κ) (tup : T → Tup) : ∃ g : S, ∀ t, Dead (act g (tup t)) := by
  classical
  let σ : T → Ordinal.{u} := fun t =>
    Order.succ (Ordinal.typein (WellOrderingRel (α := T)) t)
  let Λ : Ordinal.{u} := Order.succ (Ordinal.type (WellOrderingRel (α := T)))
  have hσinj : Function.Injective σ := fun t t' h =>
    Ordinal.typein_injective _ (Order.succ_injective h)
  have hσlt : ∀ t, σ t < Λ := fun t =>
    Order.succ_lt_succ_iff.2 (Ordinal.typein_lt_type _ t)
  have hσpos : ∀ t, 0 < σ t := fun t => zero_le.trans_lt (Order.lt_succ _)
  have hΛ : Λ.card ≤ κ := by
    have hΛeq : Λ.card = #T + 1 := by
      change (Order.succ (Ordinal.type (WellOrderingRel (α := T)))).card = _
      rw [Order.succ_eq_add_one, Ordinal.card_add, Ordinal.card_type, Ordinal.card_one]
    rw [hΛeq]
    exact add_le_of_le hκ hT (one_le_aleph0.trans hκ)
  let pick : Ordinal.{u} → Option T := fun α =>
    if h : ∃ t, σ t = α then some (Classical.choose h) else none
  have hpick : ∀ t, pick (σ t) = some t := by
    intro t
    have hex : ∃ t', σ t' = σ t := ⟨t, rfl⟩
    change (if h : ∃ t', σ t' = σ t then some (Classical.choose h) else none) = some t
    rw [dite_eq_left hex]
    exact congrArg some (hσinj (Classical.choose_spec hex))
  choose dm hdm using hkill
  let k : Ordinal.{u} → S → S := fun α b =>
    (pick α).elim one (fun t => dm (act b (tup t)))
  have hkσ : ∀ t b, k (σ t) b = dm (act b (tup t)) := by
    intro t b
    change (pick (σ t)).elim one (fun t => dm (act b (tup t))) = _
    rw [hpick t]
    rfl
  have hspec := fun α hα => mulChainRec_spec hassoc one hS k α hα
  refine ⟨mulChainRec mul one k Λ 0, fun t => ?_⟩
  have hαc : (σ t).card ≤ κ := (Ordinal.card_le_card (hσlt t).le).trans hΛ
  obtain ⟨b, hFb⟩ := (hspec (σ t) hαc).2 (hσpos t).ne'
  have hdead : Dead (act (mulChainRec mul one k (σ t) 0) (tup t)) := by
    rw [hFb 0 (hσpos t), hkσ t (b 0), hact]
    exact hdm (act (b 0) (tup t))
  have hcomp : mul (mulChainRec mul one k Λ (σ t)) (mulChainRec mul one k (σ t) 0) =
      mulChainRec mul one k Λ 0 := (hspec Λ hΛ).1 (σ t) (hσlt t) 0 (hσpos t)
  rw [← hcomp, hact]
  exact hpers _ _ hdead

end
end AEC
end

/-! ### From infra_11_7_template_fs -/
section
/-!
- result: Proposition 11.7, term presentations (Stage B3): pattern clauses from substitution
- source: source/openai-tex/build/sections/05-working-schemes.tex:61-65
- source: source/openai-tex/build/sections/11-geometric-systems.tex:480-481

For a term template `F`, labels realized surjectively and compatibly with substitution along
order embeddings (`realize_map`) already determine the two pattern clauses of
`TermTemplate.FiniteSupport`: two position lists with the same order and equality pattern are
identified by two order embeddings into an amalgam (`exists_amalgam_of_pattern`), and the vertex
maps of `F` on these embeddings are `K.τ`-embeddings commuting with the specified maps.
-/


namespace AEC
section

universe u

open FirstOrder Cardinal

/-- **Order amalgamation of a pattern.** Two families of positions of a linear order with the
same order and equality pattern are identified by two order embeddings into one linear order. -/
theorem exists_amalgam_of_pattern {I J : Type u} [LinearOrder I] [LinearOrder J] {ι : Type*}
    (p : ι → I) (q : ι → J) (hlt : ∀ i j, p i < p j ↔ q i < q j) :
    ∃ (Lo : Type u) (_ : LinearOrder Lo) (F : I ↪o Lo) (H : J ↪o Lo), ∀ i, F (p i) = H (q i) := by
  classical
  have heq : ∀ i j, p i = p j → q i = q j := fun i j h => by
    rcases lt_trichotomy (q i) (q j) with h' | h' | h'
    · exact absurd ((hlt i j).mpr h') (by rw [h]; exact lt_irrefl _)
    · exact h'
    · exact absurd ((hlt j i).mpr h') (by rw [h]; exact lt_irrefl _)
  let X : Type u := ↥(Set.range p)
  have hsel : ∀ x : X, ∃ i, p i = x.1 := fun x => x.2
  have hq : ∀ (x : X) i, p i = x.1 → q (Classical.choose (hsel x)) = q i := fun x i hi =>
    heq _ _ ((Classical.choose_spec (hsel x)).trans hi.symm)
  let f : X ↪o J := OrderEmbedding.ofStrictMono (fun x => q (Classical.choose (hsel x))) (by
    intro x y hxy
    change q _ < q _
    rw [← hlt, Classical.choose_spec (hsel x), Classical.choose_spec (hsel y)]
    exact hxy)
  obtain ⟨Lo, lin, F, H, hFH⟩ :=
    exists_linearOrder_amalgam (OrderEmbedding.subtype (fun x : I => x ∈ Set.range p)) f
  refine ⟨Lo, lin, F, H, fun i => ?_⟩
  have h := hFH ⟨p i, i, rfl⟩
  have h2 : f ⟨p i, i, rfl⟩ = q i := hq ⟨p i, i, rfl⟩ i rfl
  rw [h2] at h
  exact h

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **Finite-support term data from substitution** (Definition 5.2(2)). Labels realized
surjectively and naturally under substitution along order embeddings evaluate equality, the
symbols and the specified maps from the labels and the order and equality pattern of the
positions used: the two position lists are amalgamated, and `F` of the two embeddings are
`K.τ`-embeddings commuting with the specified maps. -/
def TermTemplate.FiniteSupport.ofSubstitution (F : TermTemplate K S)
    (Lab : S.Vertex → Type u) (arity : ∀ v, Lab v → ℕ)
    (realize : ∀ {I : Type u} [LinearOrder I] [Nonempty I] (v : S.Vertex),
      EMTerm (Lab v) (arity v) I → ((F.present I).obj v).carrier)
    (realize_surjective : ∀ {I : Type u} [LinearOrder I] [Nonempty I] (v : S.Vertex),
      Function.Surjective (realize (I := I) v))
    (realize_map : ∀ {I J : Type u} [LinearOrder I] [LinearOrder J] [Nonempty I] [Nonempty J]
      (f : I ↪o J) (v : S.Vertex) (t : EMTerm (Lab v) (arity v) I),
      (F.onOrder f).onVertex v (realize v t) =
        realize v ⟨t.label, f ∘ t.pos, f.strictMono.comp t.increasing⟩) :
    F.FiniteSupport where
  Lab := Lab
  arity := arity
  realize := realize
  realize_surjective := realize_surjective
  realize_map := realize_map
  pattern_vertex := by
    intro I _ _ v n t s hlabel heq hlt
    obtain ⟨Lo, lin, A, B, hAB⟩ := exists_amalgam_of_pattern
      (ι := Σ i : Fin n, Fin (arity v (t i).label))
      (fun x => (t x.1).pos x.2)
      (fun x => (s x.1).pos (Fin.cast (congrArg (arity v) (hlabel x.1)) x.2))
      (fun x y => hlt x.1 y.1 x.2 y.2)
    haveI : Nonempty Lo := ⟨A (Classical.arbitrary I)⟩
    let φ := (F.onOrder A).onVertex v
    let ψ := (F.onOrder B).onVertex v
    have key : ∀ i, φ (realize v (t i)) = ψ (realize v (s i)) := by
      intro i
      change (F.onOrder A).onVertex v (realize v (t i)) = (F.onOrder B).onVertex v (realize v (s i))
      rw [realize_map, realize_map]
      congr 1
      exact EMTerm.ext_of_label_eq (hlabel i) (fun a => hAB ⟨i, a⟩)
    have hφf : ∀ {k} (f : K.τ.Functions k) (x : Fin k → ((F.present I).obj v).carrier),
        φ (Language.Structure.funMap f x) = Language.Structure.funMap f (fun a => φ (x a)) :=
      fun f x => φ.map_fun f x
    have hψf : ∀ {k} (f : K.τ.Functions k) (x : Fin k → ((F.present I).obj v).carrier),
        ψ (Language.Structure.funMap f x) = Language.Structure.funMap f (fun a => ψ (x a)) :=
      fun f x => ψ.map_fun f x
    refine ⟨fun i j => ?_, fun f idx j => ?_, fun f₁ f₂ idx₁ idx₂ => ?_, fun r idx => ?_⟩
    · rw [← φ.injective.eq_iff, ← ψ.injective.eq_iff (a := realize v (s i)), key, key]
    · rw [← φ.injective.eq_iff, ← ψ.injective.eq_iff (b := realize v (s j)), hφf, hψf, key]
      simp only [key]
    · rw [← φ.injective.eq_iff, ← ψ.injective.eq_iff
        (a := Language.Structure.funMap f₁ fun a => realize v (s (idx₁ a))), hφf, hφf, hψf, hψf]
      simp only [key]
    · rw [← φ.map_rel r, ← ψ.map_rel r]
      simp only [Function.comp_def, key]
  pattern_edge := by
    intro I _ _ i j h a b p p' q q' hp hp' hq hq' hpat
    obtain ⟨Lo, lin, A, B, hAB⟩ := exists_amalgam_of_pattern
      (ι := Fin (arity i a) ⊕ Fin (arity j b)) (Sum.elim p q) (Sum.elim p' q') (by
        rintro (x | x) (y | y)
        · simp only [Sum.elim_inl]
          rw [hp.lt_iff_lt, hp'.lt_iff_lt]
        · exact (hpat x y).2.1
        · exact (hpat y x).2.2
        · simp only [Sum.elim_inr]
          rw [hq.lt_iff_lt, hq'.lt_iff_lt])
    haveI : Nonempty Lo := ⟨A (Classical.arbitrary I)⟩
    have h1 : ∀ (c : Lab i) (r : Fin (arity i c) → I) (hr : StrictMono r)
        (d : Lab j) (r' : Fin (arity j d) → I) (hr' : StrictMono r') (C : I ↪o Lo),
        ((F.present I).edge h (realize i ⟨c, r, hr⟩) = realize j ⟨d, r', hr'⟩ ↔
          (F.present Lo).edge h (realize i ⟨c, C ∘ r, C.strictMono.comp hr⟩) =
            realize j ⟨d, C ∘ r', C.strictMono.comp hr'⟩) := by
      intro c r hr d r' hr' C
      rw [← ((F.onOrder C).onVertex j).injective.eq_iff, realize_map]
      have hc := DFunLike.congr_fun ((F.onOrder C).comm h) (realize i ⟨c, r, hr⟩)
      simp only [Language.Embedding.comp_apply] at hc
      rw [hc, realize_map]
    rw [h1 a p hp b q hq A, h1 a p' hp' b q' hq' B]
    have e1 : (⟨a, A ∘ p, A.strictMono.comp hp⟩ : EMTerm (Lab i) (arity i) Lo) =
        ⟨a, B ∘ p', B.strictMono.comp hp'⟩ :=
      EMTerm.ext_of_label_eq rfl (fun x => hAB (Sum.inl x))
    have e2 : (⟨b, A ∘ q, A.strictMono.comp hq⟩ : EMTerm (Lab j) (arity j) Lo) =
        ⟨b, B ∘ q', B.strictMono.comp hq'⟩ :=
      EMTerm.ext_of_label_eq rfl (fun x => hAB (Sum.inr x))
    rw [e1, e2]

end
end AEC
end

/-! ### From infra_11_7_template_orders -/
section
/-!
- result: Proposition 11.7, term presentations (Stage B3): the tiled orders of an index order
- source: source/openai-tex/build/sections/11-geometric-systems.tex:233-236
- source: source/openai-tex/build/sections/05-working-schemes.tex:60-61

For an index order `I`, every tile and buffer is the lexicographic product `I ×ₗ ℚ`
(`glTiled`). It is dense without endpoints, of size `#I` when `I` is infinite (`glTiled_isAt`),
and an order embedding `I ↪o J` induces an embedding of tiled orders (`glTiledEmb`),
functorially (`glTiledEmb_vertexMap_refl`, `glTiledEmb_vertexMap_trans`). Finitely many positions
of `glTiled I` use finitely many elements of `I`, so they lie in the image of the tiled order of
a finite order (`glTiled_exists_factor`).
-/


namespace AEC
section

universe u

open Cardinal

/-- The universe-`u` copy of the finite linear order `Fin m`. -/
abbrev FinU (m : ℕ) : Type u := ULift.{u} (Fin m)

/-- A strictly increasing list of positions as an order embedding of the finite order. -/
def finUEmb {I : Type u} [LinearOrder I] {m : ℕ} (p : Fin m → I) (hp : StrictMono p) :
    FinU.{u} m ↪o I :=
  OrderEmbedding.ofStrictMono (fun a => p a.down) (fun _ _ h => hp h)


theorem finUEmb_trans {I J : Type u} [LinearOrder I] [LinearOrder J] {m : ℕ} (p : Fin m → I)
    (hp : StrictMono p) (f : I ↪o J) :
    (finUEmb p hp).trans f = finUEmb (f ∘ p) (f.strictMono.comp hp) := by
  ext a
  rfl

/-- The slot embedding `I ×ₗ ℚ ↪o J ×ₗ ℚ` of an order embedding `I ↪o J`. -/
def slotEmb {I J : Type u} [LinearOrder I] [LinearOrder J] (f : I ↪o J) : I ×ₗ ℚ ↪o J ×ₗ ℚ :=
  OrderEmbedding.ofStrictMono (fun x => toLex (f (ofLex x).1, (ofLex x).2)) (by
    intro a b h
    rw [Prod.Lex.lt_iff] at h
    rw [Prod.Lex.toLex_lt_toLex]
    rcases h with h | ⟨h1, h2⟩
    · exact Or.inl (f.strictMono h)
    · exact Or.inr ⟨congrArg f h1, h2⟩)

@[simp]
theorem slotEmb_apply {I J : Type u} [LinearOrder I] [LinearOrder J] (f : I ↪o J) (i : I)
    (q : ℚ) : slotEmb f (toLex (i, q)) = toLex (f i, q) := rfl


theorem mk_slot {I : Type u} (hI : ℵ₀ ≤ #I) : #(I ×ₗ ℚ) = #I := by
  change #(I × ℚ) = #I
  rw [mk_prod, lift_uzero, Cardinal.mkRat, lift_aleph0, mul_eq_left hI hI aleph0_ne_zero]

variable {J₀ : Type u} [LinearOrder J₀] {n : ℕ} {L : Set (Finset (Fin n))}

/-- **The tiled orders of an index order** (Proposition 11.6; `text.md:108` "one can use
`H × Q`"): every tile and buffer is `I ×ₗ ℚ`. -/
def glTiled (J₀ : Type u) (σ : ActiveLabel L ↪ ℕ) (I : Type u) [LinearOrder I] :
    TiledOrders J₀ σ where
  tile _ := I ×ₗ ℚ
  buffer _ := I ×ₗ ℚ
  tileOrder _ := inferInstance
  bufferOrder _ := inferInstance

/-- Every tile and buffer of `glTiled I` is dense without endpoints, of size `#I`. -/
theorem glTiled_isAt (σ : ActiveLabel L ↪ ℕ) (I : Type u) [LinearOrder I] {μ : Cardinal.{u}}
    (hI : #I = μ) (hμ : ℵ₀ ≤ μ) : (glTiled J₀ σ I).IsAt μ := by
  have h : DenselyOrdered (I ×ₗ ℚ) ∧ NoMinOrder (I ×ₗ ℚ) ∧ NoMaxOrder (I ×ₗ ℚ) ∧
      #(I ×ₗ ℚ) = μ :=
    ⟨inferInstance, inferInstance, inferInstance, (mk_slot (hI ▸ hμ)).trans hI⟩
  exact ⟨fun _ => h, fun _ => h⟩

/-- **Substitution of positions** (Proposition 11.6(2)): an order embedding of index orders
induces an embedding of the tiled orders. -/
def glTiledEmb (J₀ : Type u) [LinearOrder J₀] (σ : ActiveLabel L ↪ ℕ) {I J : Type u}
    [LinearOrder I] [LinearOrder J] (f : I ↪o J) :
    TiledOrders.Embedding (glTiled J₀ σ I) (glTiled J₀ σ J) where
  onBuffer _ := slotEmb f
  onTile _ := slotEmb f

theorem glTiledEmb_posMap_refl (σ : ActiveLabel L ↪ ℕ) {I : Type u} [LinearOrder I]
    (p : (glTiled J₀ σ I).Pos) :
    (glTiledEmb J₀ σ (OrderIso.refl I).toOrderEmbedding).posMap p = p := by
  rcases TiledOrders.Pos.cases' p with ⟨j, rfl⟩ | ⟨i, b, rfl⟩ | ⟨i, x, rfl⟩ <;> rfl

theorem glTiledEmb_posMap_trans (σ : ActiveLabel L ↪ ℕ) {I J P : Type u} [LinearOrder I]
    [LinearOrder J] [LinearOrder P] (f : I ↪o J) (g : J ↪o P) (p : (glTiled J₀ σ I).Pos) :
    (glTiledEmb J₀ σ (f.trans g)).posMap p =
      (glTiledEmb J₀ σ g).posMap ((glTiledEmb J₀ σ f).posMap p) := by
  rcases TiledOrders.Pos.cases' p with ⟨j, rfl⟩ | ⟨i, b, rfl⟩ | ⟨i, x, rfl⟩ <;> rfl

theorem glTiledEmb_vertexMap_refl (σ : ActiveLabel L ↪ ℕ) {I : Type u} [LinearOrder I]
    (s : Finset (Fin n)) :
    (glTiledEmb J₀ σ (OrderIso.refl I).toOrderEmbedding).vertexMap s =
      (OrderIso.refl ((glTiled J₀ σ I).Vertex s)).toOrderEmbedding := by
  ext p
  exact Subtype.ext (glTiledEmb_posMap_refl σ p.1)

theorem glTiledEmb_vertexMap_trans (σ : ActiveLabel L ↪ ℕ) {I J P : Type u} [LinearOrder I]
    [LinearOrder J] [LinearOrder P] (f : I ↪o J) (g : J ↪o P) (s : Finset (Fin n)) :
    (glTiledEmb J₀ σ (f.trans g)).vertexMap s =
      ((glTiledEmb J₀ σ f).vertexMap s).trans ((glTiledEmb J₀ σ g).vertexMap s) := by
  ext p
  exact Subtype.ext (glTiledEmb_posMap_trans σ f g p.1)

/-- An element of a slot `I ×ₗ ℚ` lies in the image of every slot embedding whose range contains
its `I`-coordinate. -/
theorem slotEmb_exists_preimage {I' I : Type u} [LinearOrder I'] [LinearOrder I] (g : I' ↪o I)
    (b : I ×ₗ ℚ) (h : (ofLex b).1 ∈ Set.range g) : ∃ b', slotEmb g b' = b := by
  obtain ⟨i', hi'⟩ := h
  refine ⟨toLex (i', (ofLex b).2), ?_⟩
  rw [slotEmb_apply, hi']
  rfl

/-- A position of `glTiled I` uses at most one element of `I`: it lies in the image of every
embedding whose range contains that element. -/
theorem glTiled_exists_support (σ : ActiveLabel L ↪ ℕ) {I : Type u} [LinearOrder I]
    (p : (glTiled J₀ σ I).Pos) :
    ∃ A : Finset I, ∀ {I' : Type u} [LinearOrder I'] (g : I' ↪o I), (↑A : Set I) ⊆ Set.range g →
      ∃ p', (glTiledEmb J₀ σ g).posMap p' = p := by
  classical
  rcases TiledOrders.Pos.cases' p with ⟨j, rfl⟩ | ⟨i, b, rfl⟩ | ⟨i, x, rfl⟩
  · exact ⟨∅, fun g _ => ⟨TiledOrders.Pos.init j, rfl⟩⟩
  · let b0 : I ×ₗ ℚ := b
    refine ⟨{(ofLex b0).1}, fun {I'} _ g hA => ?_⟩
    obtain ⟨b', hb'⟩ := slotEmb_exists_preimage g b0
      (hA (Finset.mem_coe.mpr (Finset.mem_singleton_self _)))
    exact ⟨TiledOrders.Pos.buf i b', congrArg (TiledOrders.Pos.buf i) hb'⟩
  · let x0 : I ×ₗ ℚ := x
    refine ⟨{(ofLex x0).1}, fun {I'} _ g hA => ?_⟩
    obtain ⟨x', hx'⟩ := slotEmb_exists_preimage g x0
      (hA (Finset.mem_coe.mpr (Finset.mem_singleton_self _)))
    exact ⟨TiledOrders.Pos.til i x', congrArg (TiledOrders.Pos.til i) hx'⟩

/-- **Finite supports** (Definition 5.2(2) "labels applied to finite increasing lists from
`I`"). Finitely many positions retained at a vertex of `glTiled I` are the images of positions of
the tiled order of a finite order, under the substitution of a strictly increasing list. -/
theorem glTiled_exists_factor (σ : ActiveLabel L ↪ ℕ) {I : Type u} [LinearOrder I]
    (s : Finset (Fin n)) {k : ℕ} (q : Fin k → (glTiled J₀ σ I).Vertex s) :
    ∃ (m : ℕ) (p : Fin m → I) (hp : StrictMono p)
      (q' : Fin k → (glTiled J₀ σ (FinU.{u} m)).Vertex s),
      ∀ a, (glTiledEmb J₀ σ (finUEmb p hp)).vertexMap s (q' a) = q a := by
  classical
  choose A hA using fun a => glTiled_exists_support σ (q a).1
  let B : Finset I := Finset.univ.biUnion A
  let p : Fin B.card → I := B.orderEmbOfFin rfl
  have hp : StrictMono p := (B.orderEmbOfFin rfl).strictMono
  have hrange : (↑B : Set I) ⊆ Set.range (finUEmb p hp) := by
    intro x hx
    have hx' : x ∈ Set.range (B.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hx
    obtain ⟨a, rfl⟩ := hx'
    exact ⟨⟨a⟩, rfl⟩
  have hsub : ∀ a, (↑(A a) : Set I) ⊆ Set.range (finUEmb p hp) := fun a x hx =>
    hrange (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, hx⟩))
  choose q0 hq0 using fun a => hA a (finUEmb p hp) (hsub a)
  have hret : ∀ a, (glTiled J₀ σ (FinU.{u} B.card)).Retained s (q0 a) := by
    intro a i hi
    rw [← TiledOrders.Embedding.tileOf_posMap (glTiledEmb J₀ σ (finUEmb p hp)), hq0 a] at hi
    exact (q a).2 i hi
  exact ⟨B.card, p, hp, fun a => ⟨q0 a, hret a⟩, fun a => Subtype.ext (hq0 a)⟩

/-- **Amalgamation of well-orders.** Two well-orders extending a common suborder embed into one
well-order, of cardinality the larger of the two, by maps that agree on the suborder
(`text.md:128` "Order embeddings and order amalgamation"). -/
theorem exists_wellOrder_amalgam_card {X I J : Type u} [LinearOrder X] [LinearOrder I]
    [LinearOrder J] [WellFoundedLT I] [WellFoundedLT J] [Nonempty I] (e : X ↪o I) (f : X ↪o J)
    (hI : ℵ₀ ≤ #I) :
    ∃ (Lw : Type u) (_ : LinearOrder Lw) (_ : WellFoundedLT Lw) (_ : Nonempty Lw)
      (F : I ↪o Lw) (H : J ↪o Lw), #Lw = max #I #J ∧ ∀ x, F (e x) = H (f x) := by
  obtain ⟨L0, lin, F0, H0, hFH⟩ := exists_linearOrder_amalgam e f
  let Ls : Set L0 := Set.range F0 ∪ Set.range H0
  have hwf : ∀ {A : Type u} [LinearOrder A] [WellFoundedLT A] (G : A ↪o L0),
      (Set.range G).IsWF := by
    intro A _ _ G
    have h1 : (Set.univ : Set A).IsPWO := (Set.isWF_univ_iff.mpr inferInstance).isPWO
    have h2 := h1.image_of_monotone G.monotone
    rw [Set.image_univ] at h2
    exact h2.isWF
  have hLs : Ls.IsWF := (hwf F0).union (hwf H0)
  let F : I ↪o ↥Ls :=
    OrderEmbedding.ofStrictMono (fun x => ⟨F0 x, Or.inl ⟨x, rfl⟩⟩) (fun _ _ h => F0.strictMono h)
  let H : J ↪o ↥Ls :=
    OrderEmbedding.ofStrictMono (fun x => ⟨H0 x, Or.inr ⟨x, rfl⟩⟩) (fun _ _ h => H0.strictMono h)
  have hwfL : WellFoundedLT ↥Ls := ⟨hLs.apply⟩
  refine ⟨↥Ls, inferInstance, hwfL, ⟨F (Classical.arbitrary I)⟩, F, H, ?_,
    fun x => Subtype.ext (hFH x)⟩
  apply le_antisymm
  · calc #↥Ls ≤ #I + #J := (mk_union_le _ _).trans (add_le_add mk_range_le mk_range_le)
      _ = max #I #J := Cardinal.add_eq_max hI
  · exact max_le (Cardinal.mk_le_of_injective F.injective)
      (Cardinal.mk_le_of_injective H.injective)

end
end AEC
end

/-! ### From infra_11_7_union_coded -/
section
/-
- result: Proposition 11.7, coding coherent chain unions
- source: source/openai-tex/build/sections/11-geometric-systems.tex:390-395
- excerpt: "The structural conditions are Lemma 11.5."
-/


namespace AEC
section

universe u

open FirstOrder Cardinal

/-- Convert a pointed geometric isomorphism to a Definition 11.1 arrow. -/
def GeometricArrow.toPointedMap {K : AbstractElementaryClass.{u}} {D : MinimalTypeData K}
    {n : ℕ} {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L}
    {PX : X.IsPointed D} {PY : Y.IsPointed D}
    (f : GeometricArrow K X Y) (hf : f.IsPointed PX PY) : PointedSystemMap PX PY where
  onVertex := f.onVertex
  onVertex_strong := f.onVertex_strong
  comm := f.comm
  pointed := hf
  extends_witness := ⟨X.piece, Y.piece, PX.piece_witnessing, PY.piece_witnessing,
    f.extends_piece⟩

/-- A chain with a coherent family of witnessing partitions has a coded union object.

The coherence of the witnessing partitions is explicit: `PointedSystemMap` only asserts that
some witnessing partition extends for each arrow, and does not provide a globally compatible
choice by itself. -/
theorem GLPreScheme.exists_coded_union
    {K : AbstractElementaryClass.{u}} [CategoricalInUnboundedlyMany K] {D : MinimalTypeData K}
    {n : ℕ} {L : Set (Finset (Fin n))} (P : GLPreScheme D n L)
    (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) (hL : Admissible n L)
    {μ : Cardinal.{u}}
    (hμ : μ ∈ P.eligible) (hμ0 : D.lam0 ≤ μ)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (obj : ∀ i, P.Object μ hμ)
    (f : ∀ {i j : I}, i ≤ j → PointedSystemMap (P.point hμ (obj i)) (P.point hμ (obj j)))
    (hf : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) t,
      (f (hij.trans hjk)).onVertex t =
        ((f hjk).onVertex t).comp ((f hij).onVertex t))
    (hsize : #I ≤ μ ∨ ∀ t, ∃ A : Set (Σ i, ((P.face hμ (obj i)).vertex t).carrier),
      #A ≤ μ ∧ ∀ i (x : ((P.face hμ (obj i)).vertex t).carrier),
        ∃ p, p ∈ A ∧ ∃ (k : I) (hik : i ≤ k) (hpk : p.1 ≤ k),
          (f hik).onVertex t x = (f hpk).onVertex t p.2)
    (R : ∀ i s, s ∈ L → Set ((P.face hμ (obj i)).vertex s).carrier)
    (hR : ∀ i, (P.face hμ (obj i)).IsWitnessingPartition (R i))
    (hRf : ∀ {i j : I} (hij : i ≤ j) s (hs : s ∈ L),
      (f hij).onVertex s '' R i s hs ⊆ R j s hs) :
    ∃ U : P.Object μ hμ,
      ∃ incl : (i : I) →
        SystemArrow K (glShape n) (P.asSystem hμ (obj i)) (P.asSystem hμ U),
        (∀ i, P.permitted (obj i) U (incl i)) ∧
        (∀ i j (h : i ≤ j), SystemArrow.comp
          (f h).toSystemArrow (incl j) = incl i) ∧
        (∀ v (x : ((P.asSystem hμ U).obj v).carrier),
          ∃ i y, (incl i).onVertex v y = x) ∧
        ∀ {ν : Cardinal.{u}} (hν : ν ∈ P.eligible) (Z : P.Object ν hν)
          (toZ : ∀ i, PointedSystemMap (P.point hμ (obj i)) (P.point hν Z)),
          (∀ {i j : I} (hij : i ≤ j) t,
            ((toZ j).onVertex t).comp ((f hij).onVertex t) = (toZ i).onVertex t) →
          μ ≤ ν →
          ∃ toU : PointedSystemMap (P.point hμ U) (P.point hν Z),
            ∀ i t, (toU.onVertex t).comp
              ((incl i).onVertex (⟨t⟩ : (glShape n).Vertex)) =
              (toZ i).onVertex t := by
  classical
  let X : I → GeometricSystem K n L := fun i => P.face hμ (obj i)
  let PX : ∀ i, (X i).IsPointed D := fun i => P.point hμ (obj i)
  obtain ⟨V, PV, g, hV, hgcocone, hcover, hpiece⟩ :=
    infra_11_5_union_system K D hD hls0 hL μ hμ0 I X PX
      (fun i => P.uniform hμ (obj i)) (fun {i j} hij => f hij) hf hsize R hR hRf
  obtain ⟨U, φ, hφ, hbij, hpieces⟩ := P.realize μ hμ V PV hV
  let φm : PointedSystemMap PV (P.point hμ U) := φ.toPointedMap hφ
  have hcomp : ∀ i, ∃ q : PointedSystemMap (PX i) (P.point hμ U),
      ∀ t, q.onVertex t = (φ.onVertex t).comp ((g i).onVertex t) := by
    intro i
    exact P.composition μ hμ (X i) V (P.face hμ U) (PX i) PV (P.point hμ U)
      (P.uniform hμ (obj i)) (g i) φm
  choose q hq using hcomp
  choose incl hincl hinclMap using fun i => P.arrow_exists (q i)
  refine ⟨U, incl, hincl, ?_, ?_, ?_⟩
  · intro i j hij
    apply SystemArrow.ext
    intro v
    cases v with
    | up t =>
      ext x
      change (incl j).onVertex ⟨t⟩ ((f hij).onVertex t x) =
        (incl i).onVertex ⟨t⟩ x
      rw [hinclMap j t, hinclMap i t]
      change (q j).onVertex t ((f hij).onVertex t x) = (q i).onVertex t x
      rw [hq j, hq i]
      exact congrArg (φ.onVertex t) (DFunLike.congr_fun (hgcocone hij t) x)
  · intro v x
    cases v with
    | up t =>
      let e := Equiv.ofBijective (φ.onVertex t) (hbij t)
      obtain ⟨i, y, hy⟩ := hcover t (e.symm x)
      refine ⟨i, y, ?_⟩
      have he : (φ.onVertex t) ((g i).onVertex t y) = x := by
        rw [hy]
        change e (e.symm x) = x
        exact e.apply_symm_apply x
      change (incl i).onVertex ⟨t⟩ y = x
      rw [hinclMap i t, hq i]
      exact he
  · intro ν hν Z toZ htoZ hμν
    let Y := P.face hν Z
    let PY : Y.IsPointed D := P.point hν Z
    have hupper :
        ∃ v : PointedSystemMap PV PY, ∀ i t,
          (v.onVertex t).comp ((g i).onVertex t) = (toZ i).onVertex t :=
        infra_11_5_union_upper K D hD hls0 hL μ hμ0 I
          X PX (fun i => P.uniform hμ (obj i)) (fun {i j} hij => f hij) hf R hR hRf
        V PV g hV hgcocone hcover hpiece ν hμν Y PY (P.uniform hν Z) toZ htoZ
    obtain ⟨v, hv⟩ := hupper
    obtain ⟨ψ, hψbij, hψpieces, hψφ, hφψ⟩ :=
      φ.exists_inverse hbij hpieces
    have hψ := GeometricArrow.isPointed_of_leftInverse hφ hψφ
    obtain ⟨toU, htoU⟩ :=
      PointedSystemMap.exists_iso_comp ψ hψ hψbij hψpieces v
    refine ⟨toU, ?_⟩
    intro i t
    ext x
    change (toU.onVertex t)
      ((incl i).onVertex (⟨t⟩ : (glShape n).Vertex) x) =
      (toZ i).onVertex t x
    rw [hinclMap i t, hq i, htoU]
    change (v.onVertex t) ((ψ.onVertex t) ((φ.onVertex t) ((g i).onVertex t x))) =
      (toZ i).onVertex t x
    rw [hψφ t ((g i).onVertex t x)]
    exact DFunLike.congr_fun (hv i t) x


/-- The chain-union clause under its total-cardinality hypothesis: a bounded set of representatives
at every vertex, rather than a bound on the number of chain stages. -/
theorem GLPreScheme.chain_union_of_cover
    {K : AbstractElementaryClass.{u}} [CategoricalInUnboundedlyMany K] {D : MinimalTypeData K}
    {n : ℕ} {L : Set (Finset (Fin n))} (P : GLPreScheme D n L)
    (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) (hL : Admissible n L)
    {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible) (hμ0 : D.lam0 ≤ μ)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (obj : ∀ i, P.Object μ hμ)
    (f : ∀ {i j : I}, i ≤ j → PointedSystemMap (P.point hμ (obj i)) (P.point hμ (obj j)))
    (hf : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) t,
      (f (hij.trans hjk)).onVertex t =
        ((f hjk).onVertex t).comp ((f hij).onVertex t))
    (hcover : ∀ t, ∃ A : Set (Σ i, ((P.face hμ (obj i)).vertex t).carrier), #A ≤ μ ∧
      ∀ i (x : ((P.face hμ (obj i)).vertex t).carrier), ∃ p, p ∈ A ∧
        ∃ (k : I) (hik : i ≤ k) (hpk : p.1 ≤ k),
          (f hik).onVertex t x = (f hpk).onVertex t p.2) :
    ∃ U : P.Object μ hμ,
      ∃ incl : (i : I) →
        SystemArrow K (glShape n) (P.asSystem hμ (obj i)) (P.asSystem hμ U),
        (∀ i, P.permitted (obj i) U (incl i)) ∧
        (∀ i j (h : i ≤ j), SystemArrow.comp
          (f h).toSystemArrow (incl j) = incl i) ∧
        (∀ v (x : ((P.asSystem hμ U).obj v).carrier),
          ∃ i y, (incl i).onVertex v y = x) ∧
        ∀ {ν : Cardinal.{u}} (hν : ν ∈ P.eligible) (Z : P.Object ν hν)
          (toZ : ∀ i, PointedSystemMap (P.point hμ (obj i)) (P.point hν Z)),
          (∀ {i j : I} (hij : i ≤ j) t,
            ((toZ j).onVertex t).comp ((f hij).onVertex t) = (toZ i).onVertex t) →
          μ ≤ ν →
          ∃ toU : PointedSystemMap (P.point hμ U) (P.point hν Z),
            ∀ i t, (toU.onVertex t).comp
              ((incl i).onVertex (⟨t⟩ : (glShape n).Vertex)) =
              (toZ i).onVertex t := by
  let X : I → GeometricSystem K n L := fun i => P.face hμ (obj i)
  let PX : ∀ i, (X i).IsPointed D := fun i => P.point hμ (obj i)
  obtain ⟨R, hR, hRf⟩ := infra_11_5_union_pieces K D hD hls0 hL μ hμ0 I X PX
    (fun i => P.uniform hμ (obj i)) f hf
  exact P.exists_coded_union hD hls0 hL hμ hμ0 I obj f hf (Or.inr hcover) R hR hRf

/-- The chain-union construction with the system-arrow interface used by Definition 5.2.
This is stated for well-founded index orders; the package clause itself has no such restriction. -/
theorem GLPreScheme.chain_union_arrows_of_cover
    {K : AbstractElementaryClass.{u}} [CategoricalInUnboundedlyMany K] {D : MinimalTypeData K}
    {n : ℕ} {L : Set (Finset (Fin n))} (P : GLPreScheme D n L)
    (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) (hL : Admissible n L)
    {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible) (hμ0 : D.lam0 ≤ μ)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (obj : ∀ i, P.Object μ hμ)
    (le : ∀ i j, i ≤ j →
      SystemArrow K (glShape n) (P.asSystem hμ (obj i)) (P.asSystem hμ (obj j)))
    (hle : ∀ i j h, P.permitted (obj i) (obj j) (le i j h))
    (hrefl : ∀ i, le i i le_rfl = SystemArrow.refl _)
    (htrans : ∀ i j k (hij : i ≤ j) (hjk : j ≤ k),
      SystemArrow.comp (le i j hij) (le j k hjk) = le i k (hij.trans hjk))
    (hcover : ∀ v, ∃ A : Set (Σ i, ((P.asSystem hμ (obj i)).obj v).carrier),
      #A ≤ μ ∧ ∀ i (x : ((P.asSystem hμ (obj i)).obj v).carrier),
        ∃ p, p ∈ A ∧ ∃ (k : I) (hik : i ≤ k) (hpk : p.1 ≤ k),
          (le i k hik).onVertex v x = (le p.1 k hpk).onVertex v p.2) :
    ∃ U : P.Object μ hμ,
      ∃ incl : (i : I) →
        SystemArrow K (glShape n) (P.asSystem hμ (obj i)) (P.asSystem hμ U),
        (∀ i, P.permitted (obj i) U (incl i)) ∧
        (∀ i j (h : i ≤ j), SystemArrow.comp (le i j h) (incl j) = incl i) ∧
        (∀ v (x : ((P.asSystem hμ U).obj v).carrier),
          ∃ i y, (incl i).onVertex v y = x) ∧
        ∀ {ν : Cardinal.{u}} (hν : ν ∈ P.eligible) (Z : P.Object ν hν)
          (toZ : (i : I) →
            SystemArrow K (glShape n) (P.asSystem hμ (obj i)) (P.asSystem hν Z)),
          (∀ i, P.permitted (obj i) Z (toZ i)) →
          (∀ i j (h : i ≤ j), SystemArrow.comp (le i j h) (toZ j) = toZ i) →
          μ ≤ ν →
          ∃ toU : SystemArrow K (glShape n) (P.asSystem hμ U) (P.asSystem hν Z),
            P.permitted U Z toU ∧
            ∀ i, SystemArrow.comp (incl i) toU = toZ i := by
  classical
  let permittedMaps {i j : I} (h : i ≤ j) :=
    (P.permitted_iff (obj i) (obj j) (le i j h)).mp (hle i j h)
  let f {i j : I} (h : i ≤ j) : PointedSystemMap (P.point hμ (obj i)) (P.point hμ (obj j)) :=
    Classical.choose (permittedMaps h)
  have hf_arrow {i j : I} (h : i ≤ j) t :
      (f h).onVertex t = (le i j h).onVertex ⟨t⟩ :=
    Classical.choose_spec (permittedMaps h) t
  have hf {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) t :
      (f (hij.trans hjk)).onVertex t =
        ((f hjk).onVertex t).comp ((f hij).onVertex t) := by
    ext x
    rw [hf_arrow (hij.trans hjk) t, hf_arrow hjk t, hf_arrow hij t]
    exact congrArg (fun a => (a.onVertex ⟨t⟩) x) (htrans i j k hij hjk).symm
  have hcover' : ∀ t, ∃ A : Set (Σ i, ((P.face hμ (obj i)).vertex t).carrier),
      #A ≤ μ ∧ ∀ i (x : ((P.face hμ (obj i)).vertex t).carrier),
        ∃ p, p ∈ A ∧ ∃ (k : I) (hik : i ≤ k) (hpk : p.1 ≤ k),
          (f hik).onVertex t x = (f hpk).onVertex t p.2 := by
    intro t
    obtain ⟨A, hA, hAcover⟩ := hcover ⟨t⟩
    refine ⟨A, hA, ?_⟩
    intro i x
    obtain ⟨p, hp, k, hik, hpk, heq⟩ := hAcover i x
    refine ⟨p, hp, k, hik, hpk, ?_⟩
    rw [hf_arrow hik t, hf_arrow hpk t]
    exact heq
  obtain ⟨U, incl, hincl, hcone, hjoint, hfactor⟩ :=
    P.chain_union_of_cover hD hls0 hL hμ hμ0 I obj f hf hcover'
  refine ⟨U, incl, hincl, ?_, hjoint, ?_⟩
  · intro i j h
    apply SystemArrow.ext
    intro v
    cases v with
    | up t =>
      ext x
      have hc := congrArg (fun a => (a.onVertex ⟨t⟩) x) (hcone i j h)
      change (incl j).onVertex ⟨t⟩ ((f h).onVertex t x) =
        (incl i).onVertex ⟨t⟩ x at hc
      rw [congrArg (fun g => g x) (hf_arrow h t)] at hc
      exact hc
  · intro ν hν Z toZ htoZ hcompat hμν
    let g (i : I) : PointedSystemMap (P.point hμ (obj i)) (P.point hν Z) :=
      Classical.choose ((P.permitted_iff (obj i) Z (toZ i)).mp (htoZ i))
    have hg_arrow (i : I) t :
        (g i).onVertex t = (toZ i).onVertex ⟨t⟩ :=
      Classical.choose_spec ((P.permitted_iff (obj i) Z (toZ i)).mp (htoZ i)) t
    have hgcompat {i j : I} (h : i ≤ j) t :
        ((g j).onVertex t).comp ((f h).onVertex t) = (g i).onVertex t := by
      ext x
      rw [hg_arrow j t, hf_arrow h t, hg_arrow i t]
      exact congrArg (fun a => (a.onVertex ⟨t⟩) x) (hcompat i j h)
    obtain ⟨u, hu⟩ := hfactor hν Z g hgcompat hμν
    obtain ⟨toU, htoU, htoUmap⟩ := P.arrow_exists u
    refine ⟨toU, htoU, ?_⟩
    intro i
    apply SystemArrow.ext
    intro v
    cases v with
    | up t =>
      ext x
      have h := DFunLike.congr_fun (hu i t) x
      change toU.onVertex ⟨t⟩ ((incl i).onVertex ⟨t⟩ x) =
        (toZ i).onVertex ⟨t⟩ x
      rw [htoUmap t, ← hg_arrow i t]
      change u.onVertex t ((incl i).onVertex ⟨t⟩ x) = (g i).onVertex t x
      exact h

end
end AEC
end

/-! ### From infra_11_7_diagrams_stab -/
section
/-!
- result: Proposition 5.8, first route (used for Proposition 11.7, Stage B8): stabilization of
  the level comparisons
- source: source/openai-tex/build/sections/11-geometric-systems.tex:464-466
- excerpt: "If γ ≥ κ is another sufficiently large eligible cardinal, there is consequently a
  projection from the γ comparison classes to the κ comparison classes. This projection is
  onto: an object at level κ embeds into one at level γ by identifying it with a chart and
  using an order arrow. The projections compose. Let b bound the numbers of classes. If strict
  refinement continued arbitrarily high, recursively choose b⁺ many successive strict
  refinements and then an eligible cardinal above all the chosen levels. At each strict
  refinement some pair of classes at this final level has equal images before the refinement
  and unequal images after it. A fixed pair can witness this only once, since unequal images
  cannot merge in a refinement. There are at most b² = b pairs, a contradiction. Thus the
  comparisons stabilize."

**Organisation.**
- `RouteScheme.Jump`: one strict refinement above a prescribed cardinal: levels `κ ≤ γ` and two
  lists in objects of level `γ` compared at `κ` and not at `γ`.
- `RouteScheme.Jump.false`: there are not strict refinements arbitrarily high. The `b⁺` many
  successive refinements are chosen by recursion along the well-order `(b⁺).ord`; the lists are
  moved to a common final level by `RouteScheme.exists_up`, and two refinements with the same
  pair of classes at the final level contradict each other.
- `RouteScheme.exists_stab`: the stabilization threshold for lists with at most `σ` entries.
- `RouteScheme.Theta`: a monotone threshold above which reversal and stabilization hold.

**Fidelity.** "an object at level κ embeds into one at level γ by identifying it with a chart
and using an order arrow" is replaced by `RouteScheme.exists_up`, which uses categoricity at
`κ` and a level-`κ` section of an object of level `γ` (mixed downward closure) instead of the
chart; no hypothesis is added.
-/


namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

namespace RouteScheme

variable (A : RouteScheme K S)

/-- A strict refinement above `θ`, for lists indexed by `ι₀`. -/
structure Jump (ι₀ : Type u) (θ : Cardinal.{u}) where
  κ : Cardinal.{u}
  γ : Cardinal.{u}
  hκ : κ ∈ A.eligible
  hγ : γ ∈ A.eligible
  le₁ : θ ≤ κ
  le₂ : κ ≤ γ
  X : A.Object γ hγ
  Y : A.Object γ hγ
  xs : ι₀ → Occurrence K S (A.asSystem hγ X)
  ys : ι₀ → Occurrence K S (A.asSystem hγ Y)
  low : A.Cmp hκ X Y xs ys
  high : ¬ A.Cmp hγ X Y xs ys

/-- Strict refinements do not continue arbitrarily high. -/
theorem Jump.false (ι₀ : Type u) (J : ∀ θ : Cardinal.{u}, A.Jump ι₀ θ) : False := by
  classical
  obtain ⟨b, B, hB⟩ := A.orb ι₀
  let σ₀ : Cardinal.{u} := #ι₀
  let θb : Cardinal.{u} := σ₀ ⊔ A.revBound σ₀ ⊔ b
  let B' : Cardinal.{u} := B ⊔ ℵ₀
  let Ω : Type u := (Order.succ B').ord.ToType
  have hΩ : #Ω = Order.succ B' := Cardinal.mk_ord_toType _
  haveI : Nonempty Ω := by
    rw [← Cardinal.mk_ne_zero_iff, hΩ]
    exact (pos_of_gt (Order.lt_succ B')).ne'
  let t : Ω → Cardinal.{u} := wellFounded_lt.fix
    (fun ξ rec => θb ⊔ ⨆ η : {η : Ω // η < ξ}, (J (rec η.1 η.2)).γ)
  have ht : ∀ ξ, t ξ = θb ⊔ ⨆ η : {η : Ω // η < ξ}, (J (t η.1)).γ :=
    fun ξ => wellFounded_lt.fix_eq _ ξ
  have hθt : ∀ ξ, θb ≤ t ξ := fun ξ => by
    rw [ht ξ]
    exact le_sup_left
  have hchain : ∀ η ξ : Ω, η < ξ → (J (t η)).γ ≤ t ξ := by
    intro η ξ h
    rw [ht ξ]
    exact le_trans (le_ciSup (f := fun η : {η : Ω // η < ξ} => (J (t η.1)).γ)
      bddAbove_of_small ⟨η, h⟩) le_sup_right
  let Jx : ∀ ξ : Ω, A.Jump ι₀ (t ξ) := fun ξ => J (t ξ)
  obtain ⟨lam, hlam, hlamE⟩ := A.eligible_unbounded (⨆ ξ : Ω, (Jx ξ).γ)
  have hγlam : ∀ ξ, (Jx ξ).γ ≤ lam := fun ξ =>
    le_trans (le_ciSup (f := fun ξ : Ω => (Jx ξ).γ) bddAbove_of_small ξ) hlam
  have hθκ : ∀ ξ, θb ≤ (Jx ξ).κ := fun ξ => (hθt ξ).trans (Jx ξ).le₁
  have hθγ : ∀ ξ, θb ≤ (Jx ξ).γ := fun ξ => (hθκ ξ).trans (Jx ξ).le₂
  have hθlam : θb ≤ lam := (hθγ (Classical.arbitrary Ω)).trans (hγlam _)
  have hσθ : σ₀ ≤ θb := le_sup_left.trans le_sup_left
  have hrevθ : A.revBound σ₀ ≤ θb := le_sup_right.trans le_sup_left
  have hbθ : b ≤ θb := le_sup_right
  choose Zx ux hux using fun ξ => A.exists_up (Jx ξ).hγ hlamE (hγlam ξ) (Jx ξ).X
  choose Zy uy huy using fun ξ => A.exists_up (Jx ξ).hγ hlamE (hγlam ξ) (Jx ξ).Y
  let xh : ∀ ξ, ι₀ → Occurrence K S (A.asSystem hlamE (Zx ξ)) :=
    fun ξ a => (ux ξ).occImage ((Jx ξ).xs a)
  let yh : ∀ ξ, ι₀ → Occurrence K S (A.asSystem hlamE (Zy ξ)) :=
    fun ξ a => (uy ξ).occImage ((Jx ξ).ys a)
  have width : ∀ {μ : Cardinal.{u}} {hμ : μ ∈ A.eligible} {X : A.Object μ hμ}
      (zs : ι₀ → Occurrence K S (A.asSystem hμ X)), #(Set.range zs) ≤ σ₀ :=
    fun zs => Cardinal.mk_range_le
  let r₁ : Ω → Ω → Prop := fun ξ ξ' => A.Cmp hlamE (Zx ξ) (Zx ξ') (xh ξ) (xh ξ')
  let r₂ : Ω → Ω → Prop := fun ξ ξ' => A.Cmp hlamE (Zy ξ) (Zy ξ') (yh ξ) (yh ξ')
  have hrevlam : A.revBound σ₀ ≤ lam := hrevθ.trans hθlam
  have e₁ : Equivalence r₁ :=
    ⟨fun ξ => Cmp.refl _, fun h => Cmp.symm hrevlam (width _) h,
      fun h h' => Cmp.trans hrevlam le_rfl (width _) h h'⟩
  have e₂ : Equivalence r₂ :=
    ⟨fun ξ => Cmp.refl _, fun h => Cmp.symm hrevlam (width _) h,
      fun h h' => Cmp.trans hrevlam le_rfl (width _) h h'⟩
  let s₁ : Setoid Ω := ⟨r₁, e₁⟩
  let s₂ : Setoid Ω := ⟨r₂, e₂⟩
  have hQ₁ : #(Quotient s₁) ≤ B := by
    refine hB hlamE (hbθ.trans hθlam) (fun q : Quotient s₁ => Zx q.out)
      (fun q => xh q.out) ?_
    rintro q q' hne ⟨f, hf, hfz⟩
    apply hne
    have hc : r₁ q.out q'.out := by
      have h0 : A.Cmp hlamE (Zx q.out) (Zx q'.out) (xh q.out)
          (fun a => f.occImage (xh q.out a)) := Cmp.of_arrow f hf (xh q.out)
      have he : (fun a => f.occImage (xh q.out a)) = xh q'.out := funext fun a => (hfz a).symm
      rw [he] at h0
      exact h0
    rw [← Quotient.out_eq q, ← Quotient.out_eq q']
    exact Quotient.sound hc
  have hQ₂ : #(Quotient s₂) ≤ B := by
    refine hB hlamE (hbθ.trans hθlam) (fun q : Quotient s₂ => Zy q.out)
      (fun q => yh q.out) ?_
    rintro q q' hne ⟨f, hf, hfz⟩
    apply hne
    have hc : r₂ q.out q'.out := by
      have h0 : A.Cmp hlamE (Zy q.out) (Zy q'.out) (yh q.out)
          (fun a => f.occImage (yh q.out a)) := Cmp.of_arrow f hf (yh q.out)
      have he : (fun a => f.occImage (yh q.out a)) = yh q'.out := funext fun a => (hfz a).symm
      rw [he] at h0
      exact h0
    rw [← Quotient.out_eq q, ← Quotient.out_eq q']
    exact Quotient.sound hc
  have hnotinj : ¬ Function.Injective
      (fun ξ : Ω => ((Quotient.mk s₁ ξ, Quotient.mk s₂ ξ) : Quotient s₁ × Quotient s₂)) := by
    intro hinj
    have h1 : #Ω ≤ #(Quotient s₁ × Quotient s₂) := Cardinal.mk_le_of_injective hinj
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, hΩ] at h1
    have h2 : #(Quotient s₁) * #(Quotient s₂) ≤ B' :=
      (mul_le_mul' (hQ₁.trans le_sup_left) (hQ₂.trans le_sup_left)).trans
        (Cardinal.mul_eq_self le_sup_right).le
    exact absurd (h1.trans h2) (not_le.mpr (Order.lt_succ B'))
  have key : ∀ ξ ξ' : Ω, ξ < ξ' → r₁ ξ ξ' → r₂ ξ ξ' → False := by
    intro ξ ξ' hlt h₁ h₂
    have hγκ : (Jx ξ).γ ≤ (Jx ξ').κ := (hchain ξ ξ' hlt).trans (Jx ξ').le₁
    have hrevκ' : A.revBound σ₀ ≤ (Jx ξ').κ := hrevθ.trans (hθκ ξ')
    have hσκ' : σ₀ ≤ (Jx ξ').κ := hσθ.trans (hθκ ξ')
    have hκ'lam : (Jx ξ').κ ≤ lam := (Jx ξ').le₂.trans (hγlam ξ')
    have c2a : A.Cmp (Jx ξ').hκ (Zx ξ') (Jx ξ').X (xh ξ') (Jx ξ').xs :=
      (Cmp.of_arrow' (ux ξ') (hux ξ') (Jx ξ').xs).down (Jx ξ').le₂ ((width _).trans hσκ')
    have c2b : A.Cmp (Jx ξ').hκ (Jx ξ').Y (Zy ξ') (Jx ξ').ys (yh ξ') :=
      (Cmp.of_arrow (uy ξ') (huy ξ') (Jx ξ').ys).down (Jx ξ').le₂ ((width _).trans hσκ')
    have c2 : A.Cmp (Jx ξ').hκ (Zx ξ') (Zy ξ') (xh ξ') (yh ξ') :=
      Cmp.trans hrevκ' (Jx ξ').le₂ (width _)
        (Cmp.trans hrevκ' (Jx ξ').le₂ (width _) c2a (Jx ξ').low) c2b
    have c3a : A.Cmp (Jx ξ').hκ (Zx ξ) (Zx ξ') (xh ξ) (xh ξ') :=
      Cmp.down hκ'lam ((width _).trans hσκ') h₁
    have c3b : A.Cmp (Jx ξ').hκ (Zy ξ') (Zy ξ) (yh ξ') (yh ξ) :=
      Cmp.down hκ'lam ((width _).trans hσκ') (e₂.symm h₂)
    have c3 : A.Cmp (Jx ξ').hκ (Zx ξ) (Zy ξ) (xh ξ) (yh ξ) :=
      Cmp.trans hrevκ' hκ'lam (width _) (Cmp.trans hrevκ' hκ'lam (width _) c3a c2) c3b
    have c4 : A.Cmp (Jx ξ).hγ (Zx ξ) (Zy ξ) (xh ξ) (yh ξ) :=
      Cmp.down hγκ ((width _).trans (hσθ.trans (hθγ ξ))) c3
    have hrevγ : A.revBound σ₀ ≤ (Jx ξ).γ := hrevθ.trans (hθγ ξ)
    have c5 : A.Cmp (Jx ξ).hγ (Jx ξ).X (Jx ξ).Y (Jx ξ).xs (Jx ξ).ys :=
      Cmp.trans hrevγ (hγlam ξ) (width _)
        (Cmp.trans hrevγ (hγlam ξ) (width _) (Cmp.of_arrow (ux ξ) (hux ξ) (Jx ξ).xs) c4)
        (Cmp.of_arrow' (uy ξ) (huy ξ) (Jx ξ).ys)
    exact (Jx ξ).high c5
  simp only [Function.Injective, not_forall] at hnotinj
  obtain ⟨ξ, ξ', heq, hne⟩ := hnotinj
  have hr₁ : r₁ ξ ξ' := Quotient.exact (congrArg Prod.fst heq)
  have hr₂ : r₂ ξ ξ' := Quotient.exact (congrArg Prod.snd heq)
  rcases lt_or_gt_of_ne hne with h | h
  · exact key ξ ξ' h hr₁ hr₂
  · exact key ξ' ξ h (e₁.symm hr₁) (e₂.symm hr₂)

/-- Stabilization for lists indexed by a fixed type, in objects of the upper level. -/
theorem exists_stab_core (ι₀ : Type u) :
    ∃ θ : Cardinal.{u}, ∀ {κ γ : Cardinal.{u}} (hκ : κ ∈ A.eligible) (hγ : γ ∈ A.eligible),
      θ ≤ κ → κ ≤ γ → ∀ (X Y : A.Object γ hγ)
        (xs : ι₀ → Occurrence K S (A.asSystem hγ X))
        (ys : ι₀ → Occurrence K S (A.asSystem hγ Y)),
        A.Cmp hκ X Y xs ys → A.Cmp hγ X Y xs ys := by
  by_contra hno
  have hJ : ∀ θ : Cardinal.{u}, Nonempty (A.Jump ι₀ θ) := by
    intro θ
    by_contra hθ
    apply hno
    refine ⟨θ, fun {κ γ} hκ hγ h₁ h₂ X Y xs ys hlow => ?_⟩
    by_contra hhigh
    exact hθ ⟨⟨κ, γ, hκ, hγ, h₁, h₂, X, Y, xs, ys, hlow, hhigh⟩⟩
  exact Jump.false A ι₀ (fun θ => Classical.choice (hJ θ))

/-- Stabilization for lists indexed by a fixed type, in objects of any levels above the upper
level: the two lists are first put into subobjects of the upper level. -/
theorem exists_stab_index (ι₀ : Type u) :
    ∃ θ : Cardinal.{u}, ∀ {κ γ : Cardinal.{u}} (hκ : κ ∈ A.eligible) (hγ : γ ∈ A.eligible),
      θ ≤ κ → κ ≤ γ → ∀ {μ ν : Cardinal.{u}} {hμ : μ ∈ A.eligible} {hν : ν ∈ A.eligible}
        (X : A.Object μ hμ) (Y : A.Object ν hν)
        (xs : ι₀ → Occurrence K S (A.asSystem hμ X))
        (ys : ι₀ → Occurrence K S (A.asSystem hν Y)), γ ≤ μ → γ ≤ ν →
        A.Cmp hκ X Y xs ys → A.Cmp hγ X Y xs ys := by
  obtain ⟨θ₀, h₀⟩ := A.exists_stab_core ι₀
  refine ⟨θ₀ ⊔ #ι₀ ⊔ A.revBound #ι₀,
    fun {κ γ} hκ hγ hθ hκγ {μ ν hμ hν} X Y xs ys hγμ hγν hc => ?_⟩
  have hθ₀ : θ₀ ≤ κ := (le_sup_left.trans le_sup_left).trans hθ
  have hσ : #ι₀ ≤ κ := (le_sup_right.trans le_sup_left).trans hθ
  have hrev : A.revBound #ι₀ ≤ κ := le_sup_right.trans hθ
  have width : ∀ {μ : Cardinal.{u}} {hμ : μ ∈ A.eligible} {X : A.Object μ hμ}
      (zs : ι₀ → Occurrence K S (A.asSystem hμ X)), #(Set.range zs) ≤ #ι₀ :=
    fun zs => Cardinal.mk_range_le
  obtain ⟨X₁, d, hd, hcovx⟩ := A.down hμ hγ X ι₀ xs hγμ (hσ.trans hκγ)
  obtain ⟨Y₁, e, he, hcovy⟩ := A.down hν hγ Y ι₀ ys hγν (hσ.trans hκγ)
  choose x₁ hx₁ using hcovx
  choose y₁ hy₁ using hcovy
  obtain rfl : xs = fun a => d.occImage (x₁ a) := funext hx₁
  obtain rfl : ys = fun a => e.occImage (y₁ a) := funext hy₁
  have c1 : A.Cmp hκ X₁ X x₁ (fun a => d.occImage (x₁ a)) :=
    (Cmp.of_arrow d hd x₁).down hκγ ((width _).trans hσ)
  have c2 : A.Cmp hκ Y Y₁ (fun a => e.occImage (y₁ a)) y₁ :=
    (Cmp.of_arrow' e he y₁).down hκγ ((width _).trans hσ)
  have c3 : A.Cmp hκ X₁ Y₁ x₁ y₁ :=
    Cmp.trans hrev (hκγ.trans hγν) (width _)
      (Cmp.trans hrev (hκγ.trans hγμ) (width _) c1 hc) c2
  have c4 : A.Cmp hγ X₁ Y₁ x₁ y₁ := h₀ hκ hγ hθ₀ hκγ X₁ Y₁ x₁ y₁ c3
  have hrevγ : A.revBound #ι₀ ≤ γ := hrev.trans hκγ
  exact Cmp.trans hrevγ le_rfl (width _)
    (Cmp.trans hrevγ le_rfl (width _) (Cmp.of_arrow' d hd x₁) c4) (Cmp.of_arrow e he y₁)

/-- **Stabilization** (`AEC/Section5/text.md:130`: "Thus the comparisons stabilize"). Above a
threshold depending only on `σ`, the comparisons at two input levels `κ ≤ γ` agree on lists
with at most `σ` entries in objects of levels at least `γ`. -/
theorem exists_stab (σ : Cardinal.{u}) :
    ∃ θ : Cardinal.{u}, ∀ {κ γ : Cardinal.{u}} (hκ : κ ∈ A.eligible) (hγ : γ ∈ A.eligible),
      θ ≤ κ → κ ≤ γ → ∀ {μ ν : Cardinal.{u}} {hμ : μ ∈ A.eligible} {hν : ν ∈ A.eligible}
        (X : A.Object μ hμ) (Y : A.Object ν hν) {α : Type u}
        (xs : α → Occurrence K S (A.asSystem hμ X))
        (ys : α → Occurrence K S (A.asSystem hν Y)), γ ≤ μ → γ ≤ ν →
        #(Set.range xs) ≤ σ → A.Cmp hκ X Y xs ys → A.Cmp hγ X Y xs ys := by
  let ι₀ : Type u := Option (Quotient.out σ)
  obtain ⟨θ, hθ⟩ := A.exists_stab_index ι₀
  refine ⟨θ, fun {κ γ} hκ hγ h₁ h₂ {μ ν hμ hν} X Y {α} xs ys hγμ hγν hw hc => ?_⟩
  rcases isEmpty_or_nonempty α with hα | hα
  · exact Cmp.of_isEmpty hγ hγμ hγν xs ys
  · have hle : #(Set.range xs) ≤ #ι₀ := by
      refine hw.trans ?_
      change σ ≤ #(Option (Quotient.out σ))
      rw [Cardinal.mk_option, Cardinal.mk_out]
      exact le_self_add
    obtain ⟨inj⟩ := (Cardinal.le_def _ _).mp hle
    haveI : Nonempty (Set.range xs) := ⟨⟨xs (Classical.arbitrary α), _, rfl⟩⟩
    have hsurj : Function.Surjective (Function.invFun inj) :=
      Function.invFun_surjective inj.injective
    choose s hs using fun k : ι₀ => (Function.invFun inj k).2
    choose q hq using fun a : α => hsurj ⟨xs a, a, rfl⟩
    have hxq : ∀ a, xs (s (q a)) = xs a := fun a => by rw [hs, hq]
    have hyq : ∀ a, ys (s (q a)) = ys a := fun a => (hc.ker _ _).mp (hxq a)
    have c1 := hθ hκ hγ h₁ h₂ X Y (fun k => xs (s k)) (fun k => ys (s k)) hγμ hγν
      (hc.reindex s)
    have c2 : A.Cmp hγ X Y (fun a => xs (s (q a))) (fun a => ys (s (q a))) := c1.reindex q
    have ex : (fun a => xs (s (q a))) = xs := funext hxq
    have ey : (fun a => ys (s (q a))) = ys := funext hyq
    rw [ex, ey] at c2
    exact c2

/-- The stabilization threshold for lists with at most `σ` entries. -/
noncomputable def stabBound (σ : Cardinal.{u}) : Cardinal.{u} :=
  Classical.choose (A.exists_stab σ)

theorem stab {σ κ γ : Cardinal.{u}} (hκ : κ ∈ A.eligible) (hγ : γ ∈ A.eligible)
    (h₁ : A.stabBound σ ≤ κ) (h₂ : κ ≤ γ) {μ ν : Cardinal.{u}} {hμ : μ ∈ A.eligible}
    {hν : ν ∈ A.eligible} (X : A.Object μ hμ) (Y : A.Object ν hν) {α : Type u}
    (xs : α → Occurrence K S (A.asSystem hμ X)) (ys : α → Occurrence K S (A.asSystem hν Y))
    (hγμ : γ ≤ μ) (hγν : γ ≤ ν) (hw : #(Set.range xs) ≤ σ) (hc : A.Cmp hκ X Y xs ys) :
    A.Cmp hγ X Y xs ys :=
  Classical.choose_spec (A.exists_stab σ) hκ hγ h₁ h₂ X Y xs ys hγμ hγν hw hc

/-- The threshold at `σ`: the list size, the reversal bound and the stabilization bound. -/
noncomputable def theta1 (σ : Cardinal.{u}) : Cardinal.{u} :=
  σ ⊔ A.revBound σ ⊔ A.stabBound σ

/-- **The stabilization bound** (`AEC/Section5/text.md:122`: "take stabilization bounds"),
made monotone: the supremum of the thresholds at all sizes up to `σ`. -/
noncomputable def Theta (σ : Cardinal.{u}) : Cardinal.{u} :=
  ⨆ τ : Set.Iic σ, A.theta1 τ.1

theorem theta1_le_Theta {τ σ : Cardinal.{u}} (h : τ ≤ σ) : A.theta1 τ ≤ A.Theta σ :=
  le_ciSup (f := fun τ : Set.Iic σ => A.theta1 τ.1) bddAbove_of_small ⟨τ, h⟩

theorem Theta_mono : Monotone A.Theta := by
  intro σ σ' h
  haveI : Nonempty (Set.Iic σ) := ⟨⟨σ, Set.mem_Iic.mpr le_rfl⟩⟩
  exact ciSup_le fun τ => A.theta1_le_Theta (le_trans τ.2 h)

theorem le_Theta (σ : Cardinal.{u}) : σ ≤ A.Theta σ :=
  (le_sup_left.trans le_sup_left).trans (A.theta1_le_Theta le_rfl)

theorem revBound_le_Theta {τ σ : Cardinal.{u}} (h : τ ≤ σ) : A.revBound τ ≤ A.Theta σ :=
  (le_sup_right.trans le_sup_left).trans (A.theta1_le_Theta h)

theorem stabBound_le_Theta {τ σ : Cardinal.{u}} (h : τ ≤ σ) : A.stabBound τ ≤ A.Theta σ :=
  le_sup_right.trans (A.theta1_le_Theta h)

end RouteScheme

end
end AEC
end

/-! ### From infra_11_7_profile -/
section
/-!
- result: Proposition 11.7, system profiles and their recurrence (Stage B6, first half)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:410-422
- excerpt: "Number these orbits and record the arrows between them, together with the partial
  map from support records to orbit names. This is again a bounded palette. If reversal fails
  unboundedly often, choose repeated profiles at eligible levels a < µ exactly as in
  Theorem 3.11, with a^θ ≤ µ and the required large cofinalities for the orders."

**Reading of the text.**
- *Orbit* (`SameSystemOrbitType`): at a categorical level the system is unique up to
  isomorphism, so an orbit of `θ`-tuples is an isomorphism class of (system, tuple). Inside one
  system this is `SamePointedSystemOrbit`.
- *Number these orbits* (`SystemNaming`, `SystemNaming.NumbersAt`): any function to a fixed name
  set which is injective on the orbits of a level. `recordNaming` is one such numbering, with
  name set `Set (TiledRecordCode T σ ι)`, at every sufficiently large categorical level
  (`recordNaming_numbersAt`); it is built from the record palette of `infra_11_7_orbit_bound`
  (`TiledRecordCode.exists_realizing`, `TiledRecordCode.same_orbit`), so the name set depends
  only on the arity, the finite shape and the template.
- *The arrows between them* (`NamedSystemArrow`): `p → r` when an arrow of `G_L` between objects
  of the level sends a tuple named `p` to a tuple named `r`.
- *The partial map from support records to orbit names* (`systemAssign`): for the presentations
  whose tiles and buffers are copies of `H(δ)` (`HPresentation`), a realized record goes to the
  name of its realizations. `systemAssign_of_realizes` proves that this does not depend on the
  presentation or on the realization, using only Proposition 11.6(2), Theorem 3.5 (through
  `TiledRecordCode.same_orbit`) and composition of arrows (Lemma 11.5).
- *Bounded palette* (`SystemProfile`, `infra_11_7_names_bound`): a fixed `Type u`, not
  mentioning the level; by `infra_11_7_orbit_bound` any numbering uses at most `B` names at a
  level, with `B` depending only on the arity, the finite shape and the template.
- *Repeated profiles* (`infra_11_7_profile_recurrence`, `infra_11_7_common_profile`): the
  pigeonhole of Theorem 3.11. It produces the profile ordinals `Deltas` and the large ordinal
  `β` in exactly the form consumed by `infra_11_7_aligned`.

**Hypotheses.** The recurrence uses only that the class `S` of levels is unbounded. No closure
property of `S`, and no recurrence or reversal hypothesis, is assumed; categoricity enters only
through `SystemNaming.NumbersAt`.
-/


namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {D : MinimalTypeData K}
  {n : ℕ} {L : Set (Finset (Fin n))} {ι Name : Type u}

/-! ### Arrows of `G_L`: identity, composition, images of tuples -/

section Maps

variable {X Y Z : GeometricSystem K n L}
  {PX : X.IsPointed D} {PY : Y.IsPointed D} {PZ : Z.IsPointed D}

theorem PointedSystemMap.ext_onVertex {f g : PointedSystemMap PX PY}
    (h : ∀ t, f.onVertex t = g.onVertex t) : f = g := by
  rcases f with ⟨f1, _, _, _, _⟩
  rcases g with ⟨g1, _, _, _, _⟩
  have h' : f1 = g1 := funext h
  subst h'
  rfl

/-- The identity arrow. -/
def PointedSystemMap.refl (PX : X.IsPointed D) : PointedSystemMap PX PX where
  onVertex t := Language.Embedding.refl K.τ (X.vertex t).carrier
  onVertex_strong t := K.strong_refl _ (X.inK t)
  comm _ := by ext; rfl
  pointed _ := by ext; rfl
  extends_witness := ⟨X.piece, X.piece, PX.piece_witnessing, PX.piece_witnessing,
    fun _ _ => by rintro _ ⟨x, hx, rfl⟩; exact hx⟩

/-- Composition of arrows (Lemma 11.5, "Arrows compose"). -/
noncomputable def PointedSystemMap.compAt {μ : Cardinal.{u}} (hc : Lemma115Comp D n L μ)
    (hX : X.UniformAt μ) (f : PointedSystemMap PX PY) (g : PointedSystemMap PY PZ) :
    PointedSystemMap PX PZ :=
  Classical.choose (hc X Y Z PX PY PZ hX f g)

theorem PointedSystemMap.compAt_onVertex {μ : Cardinal.{u}} (hc : Lemma115Comp D n L μ)
    (hX : X.UniformAt μ) (f : PointedSystemMap PX PY) (g : PointedSystemMap PY PZ)
    (t : Finset (Fin n)) :
    (PointedSystemMap.compAt hc hX f g).onVertex t = (g.onVertex t).comp (f.onVertex t) :=
  Classical.choose_spec (hc X Y Z PX PY PZ hX f g) t

theorem PointedSystemMap.compAt_apply {μ : Cardinal.{u}} (hc : Lemma115Comp D n L μ)
    (hX : X.UniformAt μ) (f : PointedSystemMap PX PY) (g : PointedSystemMap PY PZ)
    (t : Finset (Fin n)) (x : (X.vertex t).carrier) :
    (PointedSystemMap.compAt hc hX f g).onVertex t x = g.onVertex t (f.onVertex t x) := by
  rw [PointedSystemMap.compAt_onVertex]
  rfl

theorem PointedSystemMap.compAt_bijective {μ : Cardinal.{u}} (hc : Lemma115Comp D n L μ)
    (hX : X.UniformAt μ) {f : PointedSystemMap PX PY} {g : PointedSystemMap PY PZ}
    (hf : ∀ t, Function.Bijective (f.onVertex t)) (hg : ∀ t, Function.Bijective (g.onVertex t))
    (t : Finset (Fin n)) :
    Function.Bijective ((PointedSystemMap.compAt hc hX f g).onVertex t) := by
  have h : ⇑((PointedSystemMap.compAt hc hX f g).onVertex t) =
      ⇑(g.onVertex t) ∘ ⇑(f.onVertex t) :=
    funext fun x => PointedSystemMap.compAt_apply hc hX f g t x
  rw [h]
  exact (hg t).comp (hf t)

/-- The image of a labeled tuple under an arrow. -/
def PointedSystemMap.mapTuple (f : PointedSystemMap PX PY)
    (xs : ι → Σ t, (X.vertex t).carrier) : ι → Σ t, (Y.vertex t).carrier :=
  fun j => ⟨(xs j).1, f.onVertex (xs j).1 (xs j).2⟩


theorem PointedSystemMap.mapTuple_of_apply {f : PointedSystemMap PX PY}
    {g : PointedSystemMap PY PZ} {h : PointedSystemMap PX PZ}
    (hh : ∀ t x, h.onVertex t x = g.onVertex t (f.onVertex t x))
    (xs : ι → Σ t, (X.vertex t).carrier) :
    h.mapTuple xs = g.mapTuple (f.mapTuple xs) :=
  funext fun j => congrArg (Sigma.mk (xs j).1) (hh (xs j).1 (xs j).2)

theorem PointedSystemMap.mapTuple_compAt {μ : Cardinal.{u}} (hc : Lemma115Comp D n L μ)
    (hX : X.UniformAt μ) (f : PointedSystemMap PX PY) (g : PointedSystemMap PY PZ)
    (xs : ι → Σ t, (X.vertex t).carrier) :
    (PointedSystemMap.compAt hc hX f g).mapTuple xs = g.mapTuple (f.mapTuple xs) :=
  PointedSystemMap.mapTuple_of_apply (PointedSystemMap.compAt_apply hc hX f g) xs

theorem PointedSystemMap.mapTuple_inverse {f : PointedSystemMap PX PY}
    {g : PointedSystemMap PY PX} (hgf : ∀ t x, g.onVertex t (f.onVertex t x) = x)
    (xs : ι → Σ t, (X.vertex t).carrier) : g.mapTuple (f.mapTuple xs) = xs :=
  funext fun j => congrArg (Sigma.mk (xs j).1) (hgf (xs j).1 (xs j).2)

/-- A vertexwise bijective arrow has an inverse arrow, which is again vertexwise bijective. -/
theorem PointedSystemMap.exists_inverse_iso [CategoricalInUnboundedlyMany K] (hD : D.ProductAxioms)
    (hls : lsNumber K ≤ D.lam0) (large : X.LargeVertices D) (f : PointedSystemMap PX PY)
    (bij : ∀ t, Function.Bijective (f.onVertex t)) :
    ∃ g : PointedSystemMap PY PX, (∀ t, Function.Bijective (g.onVertex t)) ∧
      (∀ t x, g.onVertex t (f.onVertex t x) = x) ∧
      (∀ t y, f.onVertex t (g.onVertex t y) = y) := by
  obtain ⟨g, hgf, hfg⟩ := f.exists_inverse hD hls large bij
  exact ⟨g, fun t => Function.bijective_iff_has_inverse.mpr ⟨f.onVertex t, hfg t, hgf t⟩,
    hgf, hfg⟩

/-! ### Orbits at a categorical level -/

/-- The two labeled tuples have the same orbit type: an isomorphism of `G_L` carries one to
the other. At a categorical level these classes are the system orbits of the text. -/
def SameSystemOrbitType (PX : X.IsPointed D) (PY : Y.IsPointed D)
    (xs : ι → Σ t, (X.vertex t).carrier) (ys : ι → Σ t, (Y.vertex t).carrier) : Prop :=
  ∃ f : PointedSystemMap PX PY, (∀ t, Function.Bijective (f.onVertex t)) ∧ f.mapTuple xs = ys


theorem SameSystemOrbitType.symm [CategoricalInUnboundedlyMany K] (hD : D.ProductAxioms)
    (hls : lsNumber K ≤ D.lam0) (large : X.LargeVertices D)
    {xs : ι → Σ t, (X.vertex t).carrier} {ys : ι → Σ t, (Y.vertex t).carrier}
    (h : SameSystemOrbitType PX PY xs ys) : SameSystemOrbitType PY PX ys xs := by
  obtain ⟨f, bij, rfl⟩ := h
  obtain ⟨g, hg, hgf, -⟩ := f.exists_inverse_iso hD hls large bij
  exact ⟨g, hg, PointedSystemMap.mapTuple_inverse hgf xs⟩

theorem SameSystemOrbitType.trans {μ : Cardinal.{u}} (hc : Lemma115Comp D n L μ)
    (hX : X.UniformAt μ) {xs : ι → Σ t, (X.vertex t).carrier}
    {ys : ι → Σ t, (Y.vertex t).carrier} {zs : ι → Σ t, (Z.vertex t).carrier}
    (h₁ : SameSystemOrbitType PX PY xs ys) (h₂ : SameSystemOrbitType PY PZ ys zs) :
    SameSystemOrbitType PX PZ xs zs := by
  obtain ⟨f, hf, rfl⟩ := h₁
  obtain ⟨g, hg, rfl⟩ := h₂
  exact ⟨PointedSystemMap.compAt hc hX f g, PointedSystemMap.compAt_bijective hc hX hf hg,
    PointedSystemMap.mapTuple_compAt hc hX f g xs⟩

theorem SamePointedSystemOrbit.toOrbitType {xs ys : ι → Σ t, (X.vertex t).carrier}
    (h : SamePointedSystemOrbit PX xs ys) : SameSystemOrbitType PX PX xs ys := by
  obtain ⟨f, g, hgf, hfg, hm⟩ := h
  exact ⟨f, fun t => Function.bijective_iff_has_inverse.mpr ⟨g.onVertex t, hgf t, hfg t⟩,
    funext hm⟩

end Maps

/-! ### Numberings of the orbits -/

/-- A name for every labeled `ι`-tuple of every pointed system (`text.md:118`, "Number these
orbits"). The requirement that it numbers the orbits of a level is `NumbersAt`. -/
structure SystemNaming (D : MinimalTypeData K) (n : ℕ) (L : Set (Finset (Fin n)))
    (ι Name : Type u) where
  name : ∀ {X : GeometricSystem K n L} (_PX : X.IsPointed D),
    (ι → Σ t, (X.vertex t).carrier) → Name

/-- `N` numbers the orbits of level `μ`: two tuples of objects of the level have the same name
exactly when an isomorphism of `G_L` carries one to the other. -/
def SystemNaming.NumbersAt (N : SystemNaming D n L ι Name) (μ : Cardinal.{u}) : Prop :=
  ∀ {X Y : GeometricSystem K n L} (PX : X.IsPointed D) (PY : Y.IsPointed D),
    X.UniformAt μ → Y.UniformAt μ →
    ∀ (xs : ι → Σ t, (X.vertex t).carrier) (ys : ι → Σ t, (Y.vertex t).carrier),
      N.name PX xs = N.name PY ys ↔ SameSystemOrbitType PX PY xs ys

/-- The named arrow relation of a level (`text.md:118`, "record the arrows between them"):
some arrow of `G_L` between objects of the level sends a tuple named `p` to a tuple named `r`. -/
def NamedSystemArrow (N : SystemNaming D n L ι Name) (κ : Cardinal.{u}) (p r : Name) : Prop :=
  ∃ (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
    X.UniformAt κ ∧ Y.UniformAt κ ∧
    ∃ (f : PointedSystemMap PX PY) (xs : ι → Σ t, (X.vertex t).carrier),
      N.name PX xs = p ∧ N.name PY (f.mapTuple xs) = r

theorem namedSystemArrow_of_map (N : SystemNaming D n L ι Name) {κ : Cardinal.{u}}
    {X Y : GeometricSystem K n L} {PX : X.IsPointed D} {PY : Y.IsPointed D}
    (hX : X.UniformAt κ) (hY : Y.UniformAt κ) (f : PointedSystemMap PX PY)
    (xs : ι → Σ t, (X.vertex t).carrier) :
    NamedSystemArrow N κ (N.name PX xs) (N.name PY (f.mapTuple xs)) :=
  ⟨X, Y, PX, PY, hX, hY, f, xs, rfl, rfl⟩

/-! ### Presentations over one Hausdorff order -/

/-- A tiled presentation at level `κ` all of whose tiles and buffers are copies of `H(δ)`
(`text.md:116`, "In each tile and buffer use the order H(δ) from Theorem 3.5"). -/
structure HPresentation (T : PointedOrderTemplate D) (σ : ActiveLabel L ↪ ℕ)
    (κ : Cardinal.{u}) (δ : Ordinal.{u}) where
  d : TiledOrders T.J₀ σ
  eb : ∀ i, HOrder δ ≃o d.buffer i
  et : ∀ i, HOrder δ ≃o d.tile i
  X : GeometricSystem K n L
  PX : X.IsPointed D
  uniform : X.UniformAt κ
  pres : TiledPresentation T d PX

namespace HPresentation

variable {T : PointedOrderTemplate D} {σ : ActiveLabel L ↪ ℕ} {κ : Cardinal.{u}}
  {δ : Ordinal.{u}}

theorem isAt (R : HPresentation T σ κ δ) (hδ : Order.IsSuccLimit δ) (hcard : δ.card = κ) :
    R.d.IsAt κ :=
  ⟨fun i => by
      have h := TiledOrders.horderCopy_properties hδ (R.et i)
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans hcard⟩,
    fun i => by
      have h := TiledOrders.horderCopy_properties hδ (R.eb i)
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans hcard⟩⟩

theorem exists_of_presents (hpres : Prop116Presents T n L κ) (σ : ActiveLabel L ↪ ℕ)
    (hδ : Order.IsSuccLimit δ) (hcard : δ.card = κ) : Nonempty (HPresentation T σ κ δ) := by
  obtain ⟨I, linI, _, e, hI⟩ := horderSmallCopy hδ hcard
  let d : TiledOrders T.J₀ σ := ⟨fun _ => I, fun _ => I, fun _ => linI, fun _ => linI⟩
  have hprop := TiledOrders.horderCopy_properties hδ e
  have hd : d.IsAt κ := ⟨fun _ => ⟨hprop.1, hprop.2.1, hprop.2.2.1, hI⟩,
    fun _ => ⟨hprop.1, hprop.2.1, hprop.2.2.1, hI⟩⟩
  obtain ⟨X, PX, hX, _, ⟨pX⟩⟩ := hpres σ d hd
  exact ⟨⟨d, fun _ => e, fun _ => e, X, PX, hX, pX⟩⟩

/-- Realizations of one record in two presentations over the same `H(δ)`, `θ < cf(δ)`, have
the same orbit type (`text.md:116`: "equal records are carried to one another by order
automorphisms of the respective tiles and buffers. Their product fixes the initial data and
induces an automorphism of the whole system"). -/
theorem sameOrbitType_of_realizes {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) (hι : #ι ≤ θ)
    (hδ : Order.IsSuccLimit δ) (hcard : δ.card = κ) (hcf : θ < Ordinal.cof δ)
    (harr : Prop116Arrows T n L κ κ) (hc : Lemma115Comp D n L κ)
    (R R' : HPresentation T σ κ δ) (c : TiledRecordCode T σ ι)
    (xs : ι → Σ t, (R.X.vertex t).carrier) (xs' : ι → Σ t, (R'.X.vertex t).carrier)
    (hx : c.RealizesTuple R.pres xs) (hx' : c.RealizesTuple R'.pres xs') :
    SameSystemOrbitType R.PX R'.PX xs xs' := by
  have hd := R.isAt hδ hcard
  have hd' := R'.isAt hδ hcard
  let b : ∀ i, R.d.buffer i ≃o R'.d.buffer i := fun i => (R.eb i).symm.trans (R'.eb i)
  let t : ∀ i, R.d.tile i ≃o R'.d.tile i := fun i => (R.et i).symm.trans (R'.et i)
  obtain ⟨f, g, hgf, hfg, hf⟩ := R.pres.exists_inverse_arrows R'.pres harr harr hd hd' b t
  have he : (TiledOrders.Embedding.ofSlotIso b t).PreservesSmallOccupancy θ := by
    refine ⟨fun i ι' _ ys l h => ?_, fun i ι' _ ys l h => ?_⟩
    · have key := occupied_orderIso (b i) (ys '' l) (ys '' h)
      rw [Set.image_image, Set.image_image] at key
      exact key
    · have key := occupied_orderIso (t i) (ys '' l) (ys '' h)
      rw [Set.image_image, Set.image_image] at key
      exact key
  have hmap : c.RealizesTuple R'.pres (f.mapTuple xs) :=
    hx.map hθ R.pres R'.pres (TiledOrders.Embedding.ofSlotIso b t) he f hf hι c xs
  have horb : SamePointedSystemOrbit R'.PX (f.mapTuple xs) xs' :=
    c.same_orbit R'.pres harr hd' δ θ hδ hθ hcf hι R'.eb R'.et _ _ hmap hx'
  exact SameSystemOrbitType.trans hc R.uniform
    ⟨f, fun s => Function.bijective_iff_has_inverse.mpr ⟨g.onVertex s, hgf s, hfg s⟩, rfl⟩
    horb.toOrbitType

end HPresentation

/-! ### The record-to-name map and the profile -/

/-- The partial map `F_{κ,δ}` from support records to orbit names (`text.md:118`): a record
realized in a presentation over `H(δ)` at level `κ` is sent to the name of a realization. -/
noncomputable def systemAssign (N : SystemNaming D n L ι Name) (T : PointedOrderTemplate D)
    (σ : ActiveLabel L ↪ ℕ) (κ : Cardinal.{u}) (δ : Ordinal.{u})
    (c : TiledRecordCode T σ ι) : Option Name := by
  classical
  exact
    if h : ∃ (R : HPresentation T σ κ δ) (xs : ι → Σ t, (R.X.vertex t).carrier),
        c.RealizesTuple R.pres xs then
      some (N.name (Classical.choose h).PX (Classical.choose (Classical.choose_spec h)))
    else none

/-- `systemAssign` is the record-to-name map of every presentation over `H(δ)` and of every
realization: it does not depend on the choices in its definition. -/
theorem systemAssign_of_realizes (N : SystemNaming D n L ι Name) {T : PointedOrderTemplate D}
    {σ : ActiveLabel L ↪ ℕ} {κ θ : Cardinal.{u}} {δ : Ordinal.{u}} (hN : N.NumbersAt κ)
    (hθ : ℵ₀ ≤ θ) (hι : #ι ≤ θ) (hδ : Order.IsSuccLimit δ) (hcard : δ.card = κ)
    (hcf : θ < Ordinal.cof δ) (harr : Prop116Arrows T n L κ κ) (hc : Lemma115Comp D n L κ)
    (R : HPresentation T σ κ δ) (c : TiledRecordCode T σ ι)
    (xs : ι → Σ t, (R.X.vertex t).carrier) (hx : c.RealizesTuple R.pres xs) :
    systemAssign N T σ κ δ c = some (N.name R.PX xs) := by
  classical
  have h : ∃ (R : HPresentation T σ κ δ) (xs : ι → Σ t, (R.X.vertex t).carrier),
      c.RealizesTuple R.pres xs := ⟨R, xs, hx⟩
  unfold systemAssign
  rw [dite_eq_left h]
  exact congrArg some ((hN _ _ (Classical.choose h).uniform R.uniform _ _).mpr
    (HPresentation.sameOrbitType_of_realizes hθ hι hδ hcard hcf harr hc _ _ c _ _
      (Classical.choose_spec (Classical.choose_spec h)) hx))


/-- The palette of profiles (`text.md:118`, "This is again a bounded palette"): a named arrow
relation and a partial map from records to names. It is one type of the universe `u`, not
depending on the level or on the ordinal. -/
structure SystemProfile (T : PointedOrderTemplate D) (σ : ActiveLabel L ↪ ℕ)
    (ι Name : Type u) : Type u where
  arrow : Name → Name → Prop
  assign : TiledRecordCode T σ ι → Option Name

/-- The profile of the presentations over `H(δ)` at level `κ`. -/
noncomputable def systemProfile (N : SystemNaming D n L ι Name) (T : PointedOrderTemplate D)
    (σ : ActiveLabel L ↪ ℕ) (κ : Cardinal.{u}) (δ : Ordinal.{u}) : SystemProfile T σ ι Name :=
  ⟨NamedSystemArrow N κ, systemAssign N T σ κ δ⟩

/-! ### A numbering by records of a reference presentation -/

/-- The reference presentation of level `κ`, over `H(κ + θ⁺)`, when one exists. -/
noncomputable def refPresentation (T : PointedOrderTemplate D) (σ : ActiveLabel L ↪ ℕ)
    (θ κ : Cardinal.{u}) : Option (HPresentation T σ κ (categoricityOrdinal κ θ)) := by
  classical
  exact
    if h : Nonempty (HPresentation T σ κ (categoricityOrdinal κ θ)) then
      some (Classical.choice h)
    else none

/-- The records realized, in the reference presentation, by the images of a tuple under all
isomorphisms onto it. -/
def recordNameAt {T : PointedOrderTemplate D} {σ : ActiveLabel L ↪ ℕ} {κ : Cardinal.{u}}
    {δ : Ordinal.{u}} (R : Option (HPresentation T σ κ δ)) {X : GeometricSystem K n L}
    (PX : X.IsPointed D) (xs : ι → Σ t, (X.vertex t).carrier) :
    Set (TiledRecordCode T σ ι) :=
  {c | ∃ R' ∈ R, ∃ f : PointedSystemMap PX R'.PX,
    (∀ t, Function.Bijective (f.onVertex t)) ∧ c.RealizesTuple R'.pres (f.mapTuple xs)}

theorem mem_recordNameAt_some {T : PointedOrderTemplate D} {σ : ActiveLabel L ↪ ℕ}
    {κ : Cardinal.{u}} {δ : Ordinal.{u}} {R : HPresentation T σ κ δ}
    {X : GeometricSystem K n L} {PX : X.IsPointed D} {xs : ι → Σ t, (X.vertex t).carrier}
    {c : TiledRecordCode T σ ι} :
    c ∈ recordNameAt (some R) PX xs ↔ ∃ f : PointedSystemMap PX R.PX,
      (∀ t, Function.Bijective (f.onVertex t)) ∧ c.RealizesTuple R.pres (f.mapTuple xs) := by
  constructor
  · rintro ⟨R', hR', h⟩
    obtain rfl : R = R' := Option.some.inj (Option.mem_def.mp hR')
    exact h
  · intro h
    exact ⟨R, rfl, h⟩

/-- **A numbering of the orbits** (`text.md:118`, "Number these orbits"). The name of a tuple
is the set of records which its isomorphic images realize in the reference presentation of
its level. The name set `Set (TiledRecordCode T σ ι)` depends only on the arity, the finite
shape and the template. -/
noncomputable def recordNaming (T : PointedOrderTemplate D) (σ : ActiveLabel L ↪ ℕ)
    (ι : Type u) (θ : Cardinal.{u}) :
    SystemNaming D n L ι (Set (TiledRecordCode T σ ι)) where
  name {X} PX xs := recordNameAt (refPresentation T σ θ X.level) PX xs

theorem recordNaming_name_eq (T : PointedOrderTemplate D) (σ : ActiveLabel L ↪ ℕ)
    (θ : Cardinal.{u}) {μ : Cardinal.{u}} {X : GeometricSystem K n L} (PX : X.IsPointed D)
    (hX : X.level = μ) (xs : ι → Σ t, (X.vertex t).carrier) :
    (recordNaming T σ ι θ).name PX xs = recordNameAt (refPresentation T σ θ μ) PX xs := by
  subst hX
  rfl

/-- The Section 11 facts about a pointed template used by the reversal argument, above one
threshold: Proposition 11.6 (presentations and mixed arrows) and Lemma 11.5 (composition,
coherence, same-level unions). -/
structure TiledFacts (T : PointedOrderTemplate D) (n : ℕ) (L : Set (Finset (Fin n)))
    (b : Cardinal.{u}) : Prop where
  inf : ℵ₀ ≤ b
  lam : D.lam0 ≤ b
  presents : ∀ μ, b ≤ μ → Prop116Presents T n L μ
  arrows : ∀ μ ν, b ≤ μ → b ≤ ν → Prop116Arrows T n L μ ν
  comp : ∀ μ, b ≤ μ → Lemma115Comp D n L μ
  coherence : ∀ μ, b ≤ μ → Lemma115Coherence D n L μ
  union : ∀ μ, b ≤ μ → Lemma115Union D n L μ

theorem exists_tiledFacts (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls : lsNumber K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ (T : PointedOrderTemplate D) (b : Cardinal.{u}), TiledFacts T n L b := by
  obtain ⟨T, b₀, hT, hmaps⟩ := proposition_11_6 K D hD hD0 hls hL
  obtain ⟨c₁, hc₁⟩ := infra_11_5_comp K D hD hls hL
  obtain ⟨c₂, hc₂⟩ := infra_11_5_coherence K D hD hls hL
  obtain ⟨c₃, hc₃⟩ := infra_11_5_union K D hD hls hL
  refine ⟨T, b₀ ⊔ c₁ ⊔ c₂ ⊔ c₃ ⊔ D.lam0 ⊔ ℵ₀, ⟨le_sup_right,
    le_sup_of_le_left le_sup_right, fun μ hμ => ?_, fun μ ν hμ hν => ?_, fun μ hμ => ?_,
    fun μ hμ => ?_, fun μ hμ => ?_⟩⟩
  · simp only [sup_le_iff] at hμ
    exact (hT μ hμ.1.1.1.1.1 hμ.2).1
  · simp only [sup_le_iff] at hμ hν
    exact hmaps μ ν hμ.1.1.1.1.1 hμ.2 hν.1.1.1.1.1 hν.2
  · simp only [sup_le_iff] at hμ
    exact hc₁ μ hμ.1.1.1.1.2
  · simp only [sup_le_iff] at hμ
    exact hc₂ μ hμ.1.1.1.2
  · simp only [sup_le_iff] at hμ
    exact hc₃ μ hμ.1.1.2

/-- `recordNaming` numbers the orbits of every sufficiently large categorical level. This is
the uniform orbit bound of `text.md:116` in the form of an injection of the orbits into one
set of names. -/
theorem recordNaming_numbersAt [CategoricalInUnboundedlyMany K] (hD : D.ProductAxioms)
    (hls : lsNumber K ≤ D.lam0) {T : PointedOrderTemplate D} {b : Cardinal.{u}}
    (hT : TiledFacts T n L b) (σ : ActiveLabel L ↪ ℕ) {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ)
    (hι : #ι ≤ θ) {μ : Cardinal.{u}} (hb : b ≤ μ) (hθμ : Order.succ θ ≤ μ)
    (cat : GLCategoricalAt D n L μ) : (recordNaming T σ ι θ).NumbersAt μ := by
  classical
  have hinf : ℵ₀ ≤ μ := hT.inf.trans hb
  have hlam : D.lam0 ≤ μ := hT.lam.trans hb
  have hc := hT.comp μ hb
  have harr := hT.arrows μ μ hb hb
  have hδlim : Order.IsSuccLimit (categoricityOrdinal μ θ) := categoricityOrdinal_isSuccLimit hθ
  have hδcard : (categoricityOrdinal μ θ).card = μ := categoricityOrdinal_card hinf hθμ
  have hδcf : θ < Ordinal.cof (categoricityOrdinal μ θ) := by
    rw [categoricityOrdinal_cof hθ]
    exact Order.lt_succ θ
  have hne : Nonempty (HPresentation T σ μ (categoricityOrdinal μ θ)) :=
    HPresentation.exists_of_presents (hT.presents μ hb) σ hδlim hδcard
  obtain ⟨R, hR⟩ : ∃ R, refPresentation T σ θ μ = some R :=
    ⟨Classical.choice hne, by unfold refPresentation; rw [dite_eq_left hne]⟩
  have hd := R.isAt hδlim hδcard
  intro X Y PX PY hX hY xs ys
  rw [recordNaming_name_eq T σ θ PX hX.1, recordNaming_name_eq T σ θ PY hY.1, hR]
  constructor
  · intro hname
    obtain ⟨f, hf⟩ := cat X R.X PX R.PX hX R.uniform
    obtain ⟨c, hcx⟩ := TiledRecordCode.exists_realizing (σ := σ) R.pres (f.mapTuple xs)
    have hmem : c ∈ recordNameAt (some R) PY ys := by
      rw [← hname]
      exact mem_recordNameAt_some.mpr ⟨f, hf, hcx⟩
    obtain ⟨g, hg, hcy⟩ := mem_recordNameAt_some.mp hmem
    have horb : SamePointedSystemOrbit R.PX (f.mapTuple xs) (g.mapTuple ys) :=
      c.same_orbit R.pres harr hd _ θ hδlim hθ hδcf hι R.eb R.et _ _ hcx hcy
    have h1 : SameSystemOrbitType PX R.PX xs (g.mapTuple ys) :=
      SameSystemOrbitType.trans hc hX ⟨f, hf, rfl⟩ horb.toOrbitType
    have h2 : SameSystemOrbitType R.PX PY (g.mapTuple ys) ys :=
      SameSystemOrbitType.symm hD hls (hY.largeVertices hlam) ⟨g, hg, rfl⟩
    exact SameSystemOrbitType.trans hc hX h1 h2
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨k', hk', hk'k, -⟩ := k.exists_inverse_iso hD hls (hX.largeVertices hlam) hk
    ext c
    rw [mem_recordNameAt_some, mem_recordNameAt_some]
    constructor
    · rintro ⟨f, hf, hcx⟩
      refine ⟨PointedSystemMap.compAt hc hY k' f,
        PointedSystemMap.compAt_bijective hc hY hk' hf, ?_⟩
      rw [PointedSystemMap.mapTuple_compAt, PointedSystemMap.mapTuple_inverse hk'k]
      exact hcx
    · rintro ⟨g, hg, hcy⟩
      refine ⟨PointedSystemMap.compAt hc hX k g,
        PointedSystemMap.compAt_bijective hc hX hk hg, ?_⟩
      rw [PointedSystemMap.mapTuple_compAt]
      exact hcy

/-! ### The uniform bound on the names in use -/


/-! ### Repeated profiles -/

/-- **Repeated profiles, the pigeonhole** (`text.md:118`). For any naming and any unbounded
class `S` of levels there are levels `a < μ` in `S` with `a^θ ≤ μ`, an additively
indecomposable `β` of cardinality `μ` and cofinality above `a`, and a set `Deltas` of
additively indecomposable ordinals of cardinality `a` and cofinality above `θ`, cofinal in
`a⁺`, all with one common profile. `Deltas` and `β` have the form required by
`infra_11_7_aligned`. -/
theorem infra_11_7_profile_recurrence (N : SystemNaming D n L ι Name)
    (T : PointedOrderTemplate D) (σ : ActiveLabel L ↪ ℕ) (θ m : Cardinal.{u})
    (S : Set Cardinal.{u}) (hS : ∀ B : Cardinal.{u}, ∃ κ ∈ S, B < κ) :
    ∃ a ∈ S, ∃ μ ∈ S, m < a ∧ a < μ ∧ a ^ θ ≤ μ ∧
      ∃ (β : Ordinal.{u}) (Deltas : Set Ordinal.{u}) (Φ : SystemProfile T σ ι Name),
        AdditivelyIndecomposable β ∧ β.card = μ ∧ a < Ordinal.cof β ∧
        (∀ δ ∈ Deltas, AdditivelyIndecomposable δ ∧ δ.card = a ∧
          θ < Ordinal.cof δ ∧ δ < (Order.succ a).ord) ∧
        (∀ η : Ordinal.{u}, η < (Order.succ a).ord → ∃ δ ∈ Deltas, η ≤ δ) ∧
        (∀ δ ∈ Deltas, systemProfile N T σ a δ = Φ) ∧ systemProfile N T σ μ β = Φ := by
  obtain ⟨a, haS, μ, hμS, τa, τμ, Φ, hma, haμ, hpow, hθτ, haτ, hra, hrμ⟩ :=
    exists_common_recurring_profile (fun κ δ => systemProfile N T σ κ δ) θ m S hS
  have h0 : (0 : Ordinal.{u}) < (Order.succ μ).ord :=
    Cardinal.lt_ord.mpr (by
      rw [Ordinal.card_zero]
      exact lt_of_le_of_lt zero_le (Order.lt_succ μ))
  obtain ⟨β, -, -, hβind, hβcard, hβcof, hβΦ⟩ := hrμ 0 h0
  refine ⟨a, haS, μ, hμS, hma, haμ, hpow, β,
    {δ | δ < (Order.succ a).ord ∧ AdditivelyIndecomposable δ ∧ δ.card = a ∧
      Ordinal.cof δ = τa ∧ systemProfile N T σ a δ = Φ}, Φ, hβind, hβcard,
    by rw [hβcof]; exact haτ, ?_, ?_, ?_, hβΦ⟩
  · rintro δ ⟨hlt, hind, hcard, hcof, -⟩
    exact ⟨hind, hcard, by rw [hcof]; exact hθτ, hlt⟩
  · intro η hη
    obtain ⟨δ, hge, hlt, hind, hcard, hcof, hF⟩ := hra η hη
    exact ⟨δ, ⟨hlt, hind, hcard, hcof, hF⟩, hge⟩
  · rintro δ ⟨-, -, -, -, h⟩
    exact h

/-- **Repeated profiles** (`text.md:118`), in the form used by the alignment and the two-union
argument. If `N` numbers the orbits at the levels of an unbounded class `S`, there are levels
`a < μ` in `S` with `a^θ ≤ μ`, profile ordinals `Deltas` and `β` as in `infra_11_7_aligned`,
one named arrow relation at both levels, and one map `F` which sends every record realized in
a presentation over `H(δ)`, `δ ∈ Deltas`, at level `a`, and every record realized in a
presentation over `H(β)` at level `μ`, to the name of its realizations. -/
theorem infra_11_7_common_profile {T : PointedOrderTemplate D} {b : Cardinal.{u}}
    (hT : TiledFacts T n L b) (σ : ActiveLabel L ↪ ℕ) {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ)
    (hι : #ι ≤ θ) (N : SystemNaming D n L ι Name) (S : Set Cardinal.{u})
    (hS : ∀ B : Cardinal.{u}, ∃ κ ∈ S, B < κ) (hN : ∀ κ ∈ S, b ≤ κ → N.NumbersAt κ)
    (m : Cardinal.{u}) :
    ∃ a ∈ S, ∃ μ ∈ S, m < a ∧ b ≤ a ∧ Order.succ θ ≤ a ∧ a < μ ∧ a ^ θ ≤ μ ∧
      ∃ (β : Ordinal.{u}) (Deltas : Set Ordinal.{u})
        (F : TiledRecordCode T σ ι → Option Name),
        AdditivelyIndecomposable β ∧ β.card = μ ∧ a < Ordinal.cof β ∧
        (∀ δ ∈ Deltas, AdditivelyIndecomposable δ ∧ δ.card = a ∧
          θ < Ordinal.cof δ ∧ δ < (Order.succ a).ord) ∧
        (∀ η : Ordinal.{u}, η < (Order.succ a).ord → ∃ δ ∈ Deltas, η ≤ δ) ∧
        (∀ p r, NamedSystemArrow N a p r ↔ NamedSystemArrow N μ p r) ∧
        (∀ δ ∈ Deltas, ∀ (R : HPresentation T σ a δ) (c : TiledRecordCode T σ ι)
          (xs : ι → Σ t, (R.X.vertex t).carrier), c.RealizesTuple R.pres xs →
            F c = some (N.name R.PX xs)) ∧
        ∀ (R : HPresentation T σ μ β) (c : TiledRecordCode T σ ι)
          (xs : ι → Σ t, (R.X.vertex t).carrier), c.RealizesTuple R.pres xs →
            F c = some (N.name R.PX xs) := by
  obtain ⟨a, haS, μ, hμS, hma, haμ, hpow, β, Deltas, Φ, hβind, hβcard, hβcof, hspec,
      hcofinal, hΦa, hΦμ⟩ :=
    infra_11_7_profile_recurrence N T σ θ (max m (max b (Order.succ θ))) S hS
  have hba : b ≤ a := ((le_max_left _ _).trans (le_max_right m _)).trans hma.le
  have hθa : Order.succ θ ≤ a := ((le_max_right _ _).trans (le_max_right m _)).trans hma.le
  have hbμ : b ≤ μ := hba.trans haμ.le
  have hθlt : θ < a := (Order.lt_succ θ).trans_le hθa
  have hlim : ∀ δ : Ordinal.{u}, θ < Ordinal.cof δ → Order.IsSuccLimit δ := fun δ h =>
    Ordinal.one_lt_cof_iff.1 ((one_le_aleph0.trans hθ).trans_lt h)
  have h0 : (0 : Ordinal.{u}) < (Order.succ a).ord :=
    Cardinal.lt_ord.mpr (by
      rw [Ordinal.card_zero]
      exact lt_of_le_of_lt zero_le (Order.lt_succ a))
  obtain ⟨δ₀, hδ₀, -⟩ := hcofinal 0 h0
  refine ⟨a, haS, μ, hμS, (le_max_left _ _).trans_lt hma, hba, hθa, haμ, hpow, β, Deltas,
    Φ.assign, hβind, hβcard, hβcof, hspec, hcofinal, fun p r => ?_, ?_, ?_⟩
  · have h1 : NamedSystemArrow N a = Φ.arrow := congrArg SystemProfile.arrow (hΦa δ₀ hδ₀)
    have h2 : NamedSystemArrow N μ = Φ.arrow := congrArg SystemProfile.arrow hΦμ
    rw [h1, h2]
  · intro δ hδ R c xs hx
    obtain ⟨-, hcard, hcof, -⟩ := hspec δ hδ
    have h1 : systemAssign N T σ a δ = Φ.assign := congrArg SystemProfile.assign (hΦa δ hδ)
    rw [← h1]
    exact systemAssign_of_realizes N (hN a haS hba) hθ hι (hlim δ hcof) hcard hcof
      (hT.arrows a a hba hba) (hT.comp a hba) R c xs hx
  · intro R c xs hx
    have hcof : θ < Ordinal.cof β := hθlt.trans hβcof
    have h1 : systemAssign N T σ μ β = Φ.assign := congrArg SystemProfile.assign hΦμ
    rw [← h1]
    exact systemAssign_of_realizes N (hN μ hμS hbμ) hθ hι (hlim β hcof) hβcard hcof
      (hT.arrows μ μ hbμ hbμ) (hT.comp μ hbμ) R c xs hx

end
end AEC
end

/-! ### From infra_11_7_template_def -/
section
/-!
- result: Proposition 11.7, term presentations (Stage B3): the term template of `G_L`
- source: source/openai-tex/build/sections/11-geometric-systems.tex:392-393
- source: source/openai-tex/build/sections/11-geometric-systems.tex:230-235
- source: source/openai-tex/build/sections/05-working-schemes.tex:58-66

`glTemplate T σ` is the term template on the shape `glShape n`: for an index order `I`, the vertex
`s` is `E(I_s)` for the suborder `I_s` of the tiled order `glTiled I` retained at `s`, the
specified maps are `E(I_s ⊆ I_t)`, and an order embedding `f : I ↪o J` acts by `E` of the induced
embeddings of the retained suborders.

`glFiniteSupport T σ` is its finite-support term data. A label at vertex `s` of arity `m` is an
element of `E` of the suborder retained at `s` in the tiled order of the finite order `Fin m`;
applied to an increasing list `p : Fin m → I` it is the image of that element under `E` of the
substitution `p`. Every element of `E(I_s)` is such a value, since an `E`-term uses finitely many
positions and each position of `glTiled I` uses at most one element of `I`.
-/


namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {D : MinimalTypeData K} {n : ℕ}
  {L : Set (Finset (Fin n))}

/-- **The term template of `G_L`** (Proposition 11.6, Definition 5.2(2)): `F(I)_s = E(I_s)` for
the tiled order of `I`, with `E` of the inclusions and of the substitutions. -/
def glTemplate (T : PointedOrderTemplate D) (σ : ActiveLabel L ↪ ℕ) :
    TermTemplate K (glShape n) where
  present I _ _ :=
    { obj := fun v => T.E.obj ((glTiled T.J₀ σ I).Vertex v.down)
      inK := fun v => orderPresentation_obj_mem T.E _
      edge := fun {i j} h => T.E.map ((glTiled T.J₀ σ I).incl h)
      edge_strong := fun h => T.E.map_strong _ }
  onOrder {I J} _ _ _ _ f :=
    { onVertex := fun v => T.E.map ((glTiledEmb T.J₀ σ f).vertexMap v.down)
      onVertex_strong := fun v => T.E.map_strong _
      comm := fun {i j} h =>
        ((T.E.map_comp ((glTiled T.J₀ σ I).incl h)
            ((glTiledEmb T.J₀ σ f).vertexMap j.down)).symm.trans
          (congrArg (fun e => T.E.map e) ((glTiledEmb T.J₀ σ f).vertexMap_incl h))).trans
          (T.E.map_comp ((glTiledEmb T.J₀ σ f).vertexMap i.down) ((glTiled T.J₀ σ J).incl h)) }
  onOrder_id := fun {I} _ _ v x =>
    (congrArg (fun e => T.E.map e x) (glTiledEmb_vertexMap_refl σ v.down)).trans
      (congrArg (fun e : Language.Embedding K.τ _ _ => e x) T.E.map_id)
  onOrder_comp := fun {I J P} _ _ _ _ _ _ f g v x =>
    (congrArg (fun e => T.E.map e x) (glTiledEmb_vertexMap_trans σ f g v.down)).trans
      (congrArg (fun e : Language.Embedding K.τ _ _ => e x)
        (T.E.map_comp ((glTiledEmb T.J₀ σ f).vertexMap v.down)
          ((glTiledEmb T.J₀ σ g).vertexMap v.down)))


/-- **Labels** (Definition 5.2(2)): a label of arity `m` at vertex `s` is an element of `E` of
the suborder retained at `s` in the tiled order of the finite order `Fin m`. -/
def glLab (T : PointedOrderTemplate D) (σ : ActiveLabel L ↪ ℕ) (v : (glShape.{u} n).Vertex) :
    Type u :=
  Σ m : ℕ, (T.E.obj ((glTiled T.J₀ σ (FinU.{u} m)).Vertex v.down)).carrier

/-- The arity of a label. -/
def glArity (T : PointedOrderTemplate D) (σ : ActiveLabel L ↪ ℕ) (v : (glShape.{u} n).Vertex) :
    glLab T σ v → ℕ := fun l => l.1

/-- **A label applied to a finite increasing list** (Definition 5.2(2)): the image of the label
under `E` of the substitution of the list. -/
def glRealize (T : PointedOrderTemplate D) (σ : ActiveLabel L ↪ ℕ) {I : Type u} [LinearOrder I]
    [Nonempty I] (v : (glShape.{u} n).Vertex)
    (t : EMTerm (glLab T σ v) (glArity T σ v) I) :
    (((glTemplate T σ).present I).obj v).carrier :=
  T.E.map ((glTiledEmb T.J₀ σ (finUEmb (m := t.label.1) t.pos t.increasing)).vertexMap v.down)
    t.label.2

/-- Every element of `F(I)_s` is a label applied to a finite increasing list from `I`. -/
theorem glRealize_surjective (T : PointedOrderTemplate D) (σ : ActiveLabel L ↪ ℕ) {I : Type u}
    [LinearOrder I] [Nonempty I] (v : (glShape.{u} n).Vertex) :
    Function.Surjective (glRealize T σ (I := I) v) := by
  intro y
  obtain ⟨⟨ℓ, q, hq⟩, hy⟩ := T.E.realize_surjective (I := (glTiled T.J₀ σ I).Vertex v.down) y
  obtain ⟨m, p, hp, q', hq'⟩ := glTiled_exists_factor (J₀ := T.J₀) σ v.down q
  have hmono : StrictMono q' := by
    intro a b hab
    have h := hq hab
    rw [← hq' a, ← hq' b] at h
    exact ((glTiledEmb T.J₀ σ (finUEmb p hp)).vertexMap v.down).lt_iff_lt.mp h
  refine ⟨⟨⟨m, T.E.realize ⟨ℓ, q', hmono⟩⟩, p, hp⟩, ?_⟩
  rw [← hy]
  change T.E.map ((glTiledEmb T.J₀ σ (finUEmb p hp)).vertexMap v.down)
    (T.E.realize ⟨ℓ, q', hmono⟩) = _
  rw [T.E.realize_map]
  congr 1
  exact EMTerm.ext_of_label_eq rfl (fun a => hq' a)

/-- Substitution of positions along an order embedding is `F(f)`. -/
theorem glRealize_map (T : PointedOrderTemplate D) (σ : ActiveLabel L ↪ ℕ) {I J : Type u}
    [LinearOrder I] [LinearOrder J] [Nonempty I] [Nonempty J] (f : I ↪o J)
    (v : (glShape.{u} n).Vertex) (t : EMTerm (glLab T σ v) (glArity T σ v) I) :
    ((glTemplate T σ).onOrder f).onVertex v (glRealize T σ v t) =
      glRealize T σ v ⟨t.label, f ∘ t.pos, f.strictMono.comp t.increasing⟩ := by
  have h1 := congrArg
    (fun e : FinU.{u} t.label.1 ↪o J => T.E.map ((glTiledEmb T.J₀ σ e).vertexMap v.down) t.label.2)
    (finUEmb_trans (m := t.label.1) t.pos t.increasing f)
  have h2 := congrArg (fun e => T.E.map e t.label.2)
    (glTiledEmb_vertexMap_trans σ (finUEmb (m := t.label.1) t.pos t.increasing) f v.down)
  have h3 := congrArg (fun e : Language.Embedding K.τ _ _ => e t.label.2)
    (T.E.map_comp
      ((glTiledEmb T.J₀ σ (finUEmb (m := t.label.1) t.pos t.increasing)).vertexMap v.down)
      ((glTiledEmb T.J₀ σ f).vertexMap v.down))
  exact (h1.symm.trans (h2.trans h3)).symm

/-- **The finite-support term data of the template of `G_L`** (Definition 5.2(2)). The pattern
clauses follow from substitution and order amalgamation
(`TermTemplate.FiniteSupport.ofSubstitution`). -/
def glFiniteSupport (T : PointedOrderTemplate D) (σ : ActiveLabel L ↪ ℕ) :
    (glTemplate (n := n) T σ).FiniteSupport :=
  TermTemplate.FiniteSupport.ofSubstitution (glTemplate T σ) (glLab T σ) (glArity T σ)
    (fun v t => glRealize T σ v t) (fun v => glRealize_surjective T σ v)
    (fun f v t => glRealize_map T σ f v t)

end
end AEC
end

/-! ### From infra_11_7_union_linear -/
section
/-!
# Proposition 11.7, chain unions over arbitrary linear orders

`GLPreScheme.chain_union_arrows_of_cover` builds the coded union of a chain indexed by a
well-founded linear order. Definition 5.2(1) indexes its chains by an arbitrary nonempty linear
order, so this file removes the well-foundedness hypothesis.

Every linear order has a cofinal subset on which the order is well-founded
(`exists_cofinal_wellFoundedLT`). The chain is restricted to that subset, the well-founded
construction is applied there, and the inclusions of the remaining stages are obtained by first
mapping up into the cofinal subchain. No hypothesis is added to the chain-union clause.
-/


namespace AEC
section

universe u

open FirstOrder Cardinal

/-- Every linear order has a cofinal subset on which the order is well-founded.

Fix a well-ordering `r` of the underlying type and keep the points lying strictly above all of
their `r`-predecessors. On such points `<` implies `r`, and the `r`-least point above a given
`i` is one of them. -/
theorem exists_cofinal_wellFoundedLT (I : Type u) [LinearOrder I] :
    ∃ S : Set I, (∀ i, ∃ x ∈ S, i ≤ x) ∧ WellFoundedLT {x : I // x ∈ S} := by
  classical
  let r : I → I → Prop := WellOrderingRel
  have hwf : WellFounded r := (WellOrderingRel.isWellOrder (α := I)).wf
  refine ⟨{x | ∀ y, r y x → y < x}, ?_, ?_⟩
  · intro i
    have hne : ({x | i ≤ x} : Set I).Nonempty := ⟨i, le_rfl⟩
    refine ⟨hwf.min _ hne, ?_, hwf.min_mem _ hne⟩
    intro y hy
    have hiy : ¬ i ≤ y := fun h => hwf.not_lt_min {x | i ≤ x} (x := y) h hy
    exact lt_of_lt_of_le (not_le.mp hiy) (hwf.min_mem _ hne)
  · refine Subrelation.wf (r := fun a b : {x : I // ∀ y, r y x → y < x} => r a.1 b.1) ?_
      (InvImage.wf (fun a : {x : I // ∀ y, r y x → y < x} => a.1) hwf)
    intro a b hab
    have hab' : a.1 < b.1 := hab
    rcases trichotomous_of r a.1 b.1 with h | h | h
    · exact h
    · exact absurd hab' (h ▸ lt_irrefl _)
    · exact absurd (a.2 b.1 h) (not_lt.mpr hab'.le)

/-- The chain-union construction with the system-arrow interface used by Definition 5.2, for a
chain indexed by an arbitrary nonempty linear order.

The chain is restricted to a cofinal well-founded subchain `J`, where
`GLPreScheme.chain_union_arrows_of_cover` applies. The representative cover is pushed into the
subchain, and the inclusion of a stage `i` is the chain map into a chosen stage `up i` of `J`
followed by the inclusion of that stage. -/
theorem GLPreScheme.chain_union_arrows_linear
    {K : AbstractElementaryClass.{u}} [CategoricalInUnboundedlyMany K] {D : MinimalTypeData K}
    {n : ℕ} {L : Set (Finset (Fin n))} (P : GLPreScheme D n L)
    (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) (hL : Admissible n L)
    {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible) (hμ0 : D.lam0 ≤ μ)
    (I : Type u) [LinearOrder I] [Nonempty I]
    (obj : ∀ i, P.Object μ hμ)
    (le : ∀ i j, i ≤ j →
      SystemArrow K (glShape n) (P.asSystem hμ (obj i)) (P.asSystem hμ (obj j)))
    (hle : ∀ i j h, P.permitted (obj i) (obj j) (le i j h))
    (hrefl : ∀ i, le i i le_rfl = SystemArrow.refl _)
    (htrans : ∀ i j k (hij : i ≤ j) (hjk : j ≤ k),
      SystemArrow.comp (le i j hij) (le j k hjk) = le i k (hij.trans hjk))
    (hcover : ∀ v, ∃ A : Set (Σ i, ((P.asSystem hμ (obj i)).obj v).carrier),
      #A ≤ μ ∧ ∀ i (x : ((P.asSystem hμ (obj i)).obj v).carrier),
        ∃ p, p ∈ A ∧ ∃ (k : I) (hik : i ≤ k) (hpk : p.1 ≤ k),
          (le i k hik).onVertex v x = (le p.1 k hpk).onVertex v p.2) :
    ∃ U : P.Object μ hμ,
      ∃ incl : (i : I) →
        SystemArrow K (glShape n) (P.asSystem hμ (obj i)) (P.asSystem hμ U),
        (∀ i, P.permitted (obj i) U (incl i)) ∧
        (∀ i j (h : i ≤ j), SystemArrow.comp (le i j h) (incl j) = incl i) ∧
        (∀ v (x : ((P.asSystem hμ U).obj v).carrier),
          ∃ i y, (incl i).onVertex v y = x) ∧
        ∀ {ν : Cardinal.{u}} (hν : ν ∈ P.eligible) (Z : P.Object ν hν)
          (toZ : (i : I) →
            SystemArrow K (glShape n) (P.asSystem hμ (obj i)) (P.asSystem hν Z)),
          (∀ i, P.permitted (obj i) Z (toZ i)) →
          (∀ i j (h : i ≤ j), SystemArrow.comp (le i j h) (toZ j) = toZ i) →
          μ ≤ ν →
          ∃ toU : SystemArrow K (glShape n) (P.asSystem hμ U) (P.asSystem hν Z),
            P.permitted U Z toU ∧
            ∀ i, SystemArrow.comp (incl i) toU = toZ i := by
  classical
  obtain ⟨S, hScof, hSwf⟩ := exists_cofinal_wellFoundedLT I
  let J : Type u := {x : I // x ∈ S}
  haveI : WellFoundedLT J := hSwf
  have hupJ : ∀ i : I, ∃ j : J, i ≤ j.1 := fun i =>
    let ⟨x, hx, hix⟩ := hScof i
    ⟨⟨x, hx⟩, hix⟩
  choose up hup using hupJ
  haveI : Nonempty J := ⟨up (Classical.arbitrary I)⟩
  have hassoc : ∀ {W X Y Z : SystemObject K (glShape n)}
      (a : SystemArrow K (glShape n) W X) (b : SystemArrow K (glShape n) X Y)
      (c : SystemArrow K (glShape n) Y Z),
      SystemArrow.comp (SystemArrow.comp a b) c =
        SystemArrow.comp a (SystemArrow.comp b c) :=
    fun _ _ _ => SystemArrow.ext fun _ => rfl
  have happ : ∀ (i j k : I) (hij : i ≤ j) (hjk : j ≤ k) v
      (x : ((P.asSystem hμ (obj i)).obj v).carrier),
      (le j k hjk).onVertex v ((le i j hij).onVertex v x) =
        (le i k (hij.trans hjk)).onVertex v x :=
    fun i j k hij hjk v x => congrArg (fun a => a.onVertex v x) (htrans i j k hij hjk)
  have hcoverJ : ∀ v, ∃ A : Set (Σ j : J, ((P.asSystem hμ (obj j.1)).obj v).carrier),
      #A ≤ μ ∧ ∀ (j : J) (x : ((P.asSystem hμ (obj j.1)).obj v).carrier),
        ∃ p, p ∈ A ∧ ∃ (k : J) (hjk : j ≤ k) (hpk : p.1 ≤ k),
          (le j.1 k.1 hjk).onVertex v x = (le p.1.1 k.1 hpk).onVertex v p.2 := by
    intro v
    obtain ⟨A, hA, hAcover⟩ := hcover v
    let φ : (Σ i, ((P.asSystem hμ (obj i)).obj v).carrier) →
        (Σ j : J, ((P.asSystem hμ (obj j.1)).obj v).carrier) :=
      fun p => ⟨up p.1, (le p.1 (up p.1).1 (hup p.1)).onVertex v p.2⟩
    refine ⟨φ '' A, Cardinal.mk_image_le.trans hA, ?_⟩
    intro j x
    obtain ⟨p, hp, k, hik, hpk, heq⟩ := hAcover j.1 x
    let k' : J := max (up k) (up p.1)
    have hkk' : k ≤ k'.1 := (hup k).trans (le_max_left (up k) (up p.1))
    have hpk' : up p.1 ≤ k' := le_max_right (up k) (up p.1)
    have hjk' : j ≤ k' := hik.trans hkk'
    refine ⟨φ p, Set.mem_image_of_mem φ hp, k', hjk', hpk', ?_⟩
    change (le j.1 k'.1 hjk').onVertex v x =
      (le (up p.1).1 k'.1 hpk').onVertex v ((le p.1 (up p.1).1 (hup p.1)).onVertex v p.2)
    exact (happ j.1 k k'.1 hik hkk' v x).symm.trans
      ((congrArg (fun y => (le k k'.1 hkk').onVertex v y) heq).trans
        ((happ p.1 k k'.1 hpk hkk' v p.2).trans
          (happ p.1 (up p.1).1 k'.1 (hup p.1) hpk' v p.2).symm))
  obtain ⟨U, inclJ, hinclJ, hconeJ, hjointJ, hfactorJ⟩ :=
    P.chain_union_arrows_of_cover hD hls0 hL hμ hμ0 J (fun j => obj j.1)
      (fun j k h => le j.1 k.1 h) (fun j k h => hle j.1 k.1 h) (fun j => hrefl j.1)
      (fun i j k hij hjk => htrans i.1 j.1 k.1 hij hjk) hcoverJ
  let incl : (i : I) → SystemArrow K (glShape n) (P.asSystem hμ (obj i)) (P.asSystem hμ U) :=
    fun i => SystemArrow.comp (le i (up i).1 (hup i)) (inclJ (up i))
  have hincl_eq : ∀ (i : I) (j : J) (h : i ≤ j.1),
      incl i = SystemArrow.comp (le i j.1 h) (inclJ j) := by
    intro i j h
    let k : J := max (up i) j
    have hik : up i ≤ k := le_max_left (up i) j
    have hjk : j ≤ k := le_max_right (up i) j
    have h1 : incl i = SystemArrow.comp (le i k.1 ((hup i).trans hik)) (inclJ k) :=
      (congrArg (SystemArrow.comp (le i (up i).1 (hup i))) (hconeJ (up i) k hik).symm).trans
        ((hassoc _ _ _).symm.trans
          (congrArg (fun a => SystemArrow.comp a (inclJ k))
            (htrans i (up i).1 k.1 (hup i) hik)))
    have h2 : SystemArrow.comp (le i j.1 h) (inclJ j) =
        SystemArrow.comp (le i k.1 (h.trans hjk)) (inclJ k) :=
      (congrArg (SystemArrow.comp (le i j.1 h)) (hconeJ j k hjk).symm).trans
        ((hassoc _ _ _).symm.trans
          (congrArg (fun a => SystemArrow.comp a (inclJ k)) (htrans i j.1 k.1 h hjk)))
    exact h1.trans h2.symm
  refine ⟨U, incl, ?_, ?_, ?_, ?_⟩
  · intro i
    exact P.comp _ _ (hle i (up i).1 (hup i)) (hinclJ (up i))
  · intro i j h
    exact ((hassoc _ _ _).symm.trans
      (congrArg (fun a => SystemArrow.comp a (inclJ (up j)))
        (htrans i j (up j).1 h (hup j)))).trans
      (hincl_eq i (up j) (h.trans (hup j))).symm
  · intro v x
    obtain ⟨j, y, hy⟩ := hjointJ v x
    refine ⟨j.1, y, ?_⟩
    have hj : incl j.1 = inclJ j := hconeJ j (up j.1) (hup j.1)
    exact (congrArg (fun a => a.onVertex v y) hj).trans hy
  · intro ν hν Z toZ htoZ hcompat hμν
    obtain ⟨toU, htoU, hfac⟩ := hfactorJ hν Z (fun j => toZ j.1) (fun j => htoZ j.1)
      (fun j k h => hcompat j.1 k.1 h) hμν
    refine ⟨toU, htoU, ?_⟩
    intro i
    exact (hassoc _ _ _).trans
      ((congrArg (SystemArrow.comp (le i (up i).1 (hup i))) (hfac (up i))).trans
        (hcompat i (up i).1 (hup i)))

end
end AEC
end

/-! ### From infra_11_7_diagrams_iso -/
section
/-!
- result: Proposition 5.8, first route (used for Proposition 11.7, Stage B8): the stabilized
  comparison and homogeneity at a receiving level
- source: source/openai-tex/build/sections/05-working-schemes.tex:508-534
- excerpt: "At a receiving level µ of countable cofinality, close below µ under these
  thresholds and under choices of a sufficiently large smaller eligible cardinal for each
  arity. Enumerate each of two objects by countably many nested bounded lists. To extend a
  match, choose a smaller eligible cardinal containing all the old and newly requested entries
  and above their stabilization thresholds. Put the data into subobjects at that cardinal and
  implement the equal stabilized diagrams by an arrow in the desired direction. Alternate the
  direction of extension and include the next enumeration list on each side. The union is a
  bijection preserving and reflecting every atomic formula, hence an isomorphism of systems.
  Starting with a given equal-diagram tuple makes it part of that isomorphism."

**Organisation.**
- `RouteScheme.SCmp`: the stabilized comparison, i.e. the comparison at some input level above
  the threshold `Theta` of the list and below both objects; `SCmp.cmp` says that it is then the
  comparison at every such level (stabilization).
- `RouteScheme.Match`: a bounded partial match (a set of pairs of occurrences whose two
  coordinate lists have equal stabilized diagrams).
- `Match.forth`, `Match.back`: "To extend a match ...".
- `exists_matching_chain`: "Alternate the direction of extension and include the next
  enumeration list on each side."
- `exists_iso_of_match`: "The union is a bijection preserving and reflecting every atomic
  formula, hence an isomorphism of systems." That the union is an arrow is the finite character
  of the arrow condition (`RouteScheme.loc`).
-/


namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- A type of cardinality at most `μ`, with `cf μ = ℵ₀`, is a countable union of sets of
cardinality below `μ`. -/
theorem RouteScheme.exists_small_exhaustion {α : Type u} {μ : Cardinal.{u}} (hα : #α ≤ μ)
    (hinf : ℵ₀ ≤ μ) (hcof : Ordinal.cof μ.ord = ℵ₀) :
    ∃ A : ℕ → Set α, (∀ n, #(A n) < μ) ∧ ∀ x, ∃ n, x ∈ A n := by
  rcases lt_or_eq_of_le hα with hlt | heq
  · refine ⟨fun _ => Set.univ, fun _ => ?_, fun x => ⟨0, Set.mem_univ x⟩⟩
    rw [Cardinal.mk_univ]
    exact hlt
  · obtain ⟨A, hA, -, hcov⟩ := exists_countable_set_exhaustion (X := α) heq hinf hcof
    exact ⟨A, hA, hcov⟩

namespace RouteScheme

variable {A : RouteScheme K S}

/-- **The stabilized comparison** of two lists: they are compared at an input level above the
threshold of the list and below both objects. -/
def SCmp (A : RouteScheme K S) {α : Type u} {μ ν : Cardinal.{u}} {hμ : μ ∈ A.eligible}
    {hν : ν ∈ A.eligible} (X : A.Object μ hμ) (Y : A.Object ν hν)
    (xs : α → Occurrence K S (A.asSystem hμ X))
    (ys : α → Occurrence K S (A.asSystem hν Y)) : Prop :=
  ∃ (κ : Cardinal.{u}) (hκ : κ ∈ A.eligible), A.Theta #(Set.range xs) ≤ κ ∧ κ ≤ μ ∧ κ ≤ ν ∧
    A.Cmp hκ X Y xs ys

section SCmpLemmas

variable {μ ν ρ : Cardinal.{u}} {hμ : μ ∈ A.eligible} {hν : ν ∈ A.eligible}
  {hρ : ρ ∈ A.eligible} {X : A.Object μ hμ} {Y : A.Object ν hν} {Z : A.Object ρ hρ}
  {α : Type u} {xs : α → Occurrence K S (A.asSystem hμ X)}
  {ys : α → Occurrence K S (A.asSystem hν Y)} {zs : α → Occurrence K S (A.asSystem hρ Z)}

theorem SCmp.mk_range_eq (h : A.SCmp X Y xs ys) : #(Set.range xs) = #(Set.range ys) := by
  obtain ⟨κ, hκ, -, -, -, hc⟩ := h
  exact hc.mk_range_eq

theorem SCmp.symm (h : A.SCmp X Y xs ys) : A.SCmp Y X ys xs := by
  obtain ⟨κ, hκ, hθ, h₁, h₂, hc⟩ := h
  refine ⟨κ, hκ, ?_, h₂, h₁, Cmp.symm ((A.revBound_le_Theta le_rfl).trans hθ) le_rfl hc⟩
  rw [← hc.mk_range_eq]
  exact hθ

theorem SCmp.trans (h₁ : A.SCmp X Y xs ys) (h₂ : A.SCmp Y Z ys zs) : A.SCmp X Z xs zs := by
  obtain ⟨κ₁, hκ₁, hθ₁, a₁, b₁, c₁⟩ := h₁
  obtain ⟨κ₂, hκ₂, hθ₂, a₂, b₂, c₂⟩ := h₂
  have hw : #(Set.range xs) = #(Set.range ys) := c₁.mk_range_eq
  rw [← hw] at hθ₂
  rcases le_total κ₁ κ₂ with h | h
  · have c₂' : A.Cmp hκ₁ Y Z ys zs := c₂.down h (hw.ge.trans ((A.le_Theta _).trans hθ₁))
    exact ⟨κ₁, hκ₁, hθ₁, a₁, h.trans b₂,
      Cmp.trans ((A.revBound_le_Theta le_rfl).trans hθ₁) b₁ hw.ge c₁ c₂'⟩
  · have c₁' : A.Cmp hκ₂ X Y xs ys := c₁.down h ((A.le_Theta _).trans hθ₂)
    exact ⟨κ₂, hκ₂, hθ₂, h.trans a₁, b₂,
      Cmp.trans ((A.revBound_le_Theta le_rfl).trans hθ₂) a₂ hw.ge c₁' c₂⟩

/-- **Stabilization**: equal stabilized diagrams are compared at every input level above the
threshold of the list and below both objects. -/
theorem SCmp.cmp (h : A.SCmp X Y xs ys) {γ : Cardinal.{u}} (hγ : γ ∈ A.eligible)
    (hθ : A.Theta #(Set.range xs) ≤ γ) (hγμ : γ ≤ μ) (hγν : γ ≤ ν) : A.Cmp hγ X Y xs ys := by
  obtain ⟨κ, hκ, hθκ, -, -, hc⟩ := h
  rcases le_total γ κ with hle | hle
  · exact hc.down hle ((A.le_Theta _).trans hθ)
  · exact A.stab hκ hγ ((A.stabBound_le_Theta le_rfl).trans hθκ) hle X Y xs ys hγμ hγν le_rfl hc

/-- Arrows preserve the stabilized diagram of a list below the threshold of its source. -/
theorem SCmp.of_arrow (f : SystemArrow K S (A.asSystem hμ X) (A.asSystem hν Y))
    (hf : A.permitted X Y f) (xs : α → Occurrence K S (A.asSystem hμ X))
    (hθ : A.Theta #(Set.range xs) ≤ μ) : A.SCmp X Y xs (fun a => f.occImage (xs a)) :=
  ⟨μ, hμ, hθ, le_rfl, A.level_le f, Cmp.of_arrow f hf xs⟩

theorem SCmp.reindex (h : A.SCmp X Y xs ys) {β : Type u} (r : β → α) :
    A.SCmp X Y (fun b => xs (r b)) (fun b => ys (r b)) := by
  obtain ⟨κ, hκ, hθ, h₁, h₂, hc⟩ := h
  refine ⟨κ, hκ, (A.Theta_mono ?_).trans hθ, h₁, h₂, hc.reindex r⟩
  refine Cardinal.mk_le_mk_of_subset ?_
  rintro _ ⟨b, rfl⟩
  exact ⟨r b, rfl⟩

end SCmpLemmas

/-! ### Bounded partial matches at a receiving level -/

section Matching

variable {μ : Cardinal.{u}} {hμ : μ ∈ A.eligible}

/-- A bounded partial match between two objects of a level: fewer than `μ` pairs of
occurrences whose coordinate lists have equal stabilized diagrams. -/
def Match (A : RouteScheme K S) {μ : Cardinal.{u}} {hμ : μ ∈ A.eligible} (X Y : A.Object μ hμ)
    (M : Set (Occurrence K S (A.asSystem hμ X) × Occurrence K S (A.asSystem hμ Y))) : Prop :=
  #M < μ ∧ A.SCmp X Y (fun p : M => p.1.1) (fun p : M => p.1.2)

/-- The opposite match. -/
theorem Match.swap {X Y : A.Object μ hμ}
    {M : Set (Occurrence K S (A.asSystem hμ X) × Occurrence K S (A.asSystem hμ Y))}
    (hM : A.Match X Y M) : A.Match Y X (Prod.swap ⁻¹' M) := by
  let r : ↥(Prod.swap ⁻¹' M) → ↥M := fun p => ⟨p.1.swap, p.2⟩
  have hr : Function.Injective r := by
    intro p q h
    apply Subtype.ext
    have h' : p.1.swap = q.1.swap := congrArg Subtype.val h
    exact Prod.swap_injective h'
  exact ⟨(Cardinal.mk_le_of_injective hr).trans_lt hM.1, hM.2.symm.reindex r⟩

/-- **Extending a match** (`AEC/Section5/text.md:134`: "To extend a match, choose a smaller
eligible cardinal containing all the old and newly requested entries and above their
stabilization thresholds. Put the data into subobjects at that cardinal and implement the
equal stabilized diagrams by an arrow in the desired direction."). -/
theorem Match.forth
    (hmid : ∀ σ < μ, ∃ κ, ∃ _ : κ ∈ A.eligible, A.Theta σ ≤ κ ∧ κ < μ)
    {X Y : A.Object μ hμ}
    {M : Set (Occurrence K S (A.asSystem hμ X) × Occurrence K S (A.asSystem hμ Y))}
    (hM : A.Match X Y M) (B : Set (Occurrence K S (A.asSystem hμ X))) (hB : #B < μ) :
    ∃ M' : Set (Occurrence K S (A.asSystem hμ X) × Occurrence K S (A.asSystem hμ Y)),
      M ⊆ M' ∧ A.Match X Y M' ∧ ∀ o ∈ B, ∃ p ∈ M', p.1 = o := by
  have hinf : ℵ₀ ≤ μ := A.eligible_infinite μ hμ
  let σ : Cardinal.{u} := #M + #B
  have hσ : σ < μ := Cardinal.add_lt_of_lt hinf hM.1 hB
  obtain ⟨κ, hκ, hθκ, hκμ⟩ := hmid σ hσ
  have hσκ : σ ≤ κ := (A.le_Theta σ).trans hθκ
  have hrev : A.revBound σ ≤ κ := (A.revBound_le_Theta le_rfl).trans hθκ
  have hwM : #(Set.range (fun p : M => p.1.1)) ≤ σ :=
    Cardinal.mk_range_le.trans (self_le_add_right _ _)
  obtain ⟨X', Y', i, j, h, xs', hi, hj, hh, hx, hy⟩ :=
    hM.2.cmp hκ ((A.Theta_mono hwM).trans hθκ) hκμ.le hκμ.le
  obtain ⟨X'', i'', g, -, hi'', hg, -, hgi, -, hcov⟩ :=
    A.common_section hμ hκ X X' X' i i hi hi B (fun o => o.1) hκμ.le
      ((self_le_add_left _ _).trans hσκ)
  choose c hc using hcov
  have hw' : #(Set.range xs') ≤ σ := Cardinal.mk_range_le.trans (self_le_add_right _ _)
  obtain ⟨r, hr, hrg⟩ := A.reverse hrev g hg xs' hw'
  let H : SystemArrow K S (A.asSystem hκ X'') (A.asSystem hκ Y') := SystemArrow.comp r h
  let fx : M ⊕ B → Occurrence K S (A.asSystem hμ X) :=
    Sum.elim (fun p => p.1.1) (fun o => o.1)
  let zs : M ⊕ B → Occurrence K S (A.asSystem hκ X'') :=
    Sum.elim (fun p => g.occImage (xs' p)) c
  let fy : M ⊕ B → Occurrence K S (A.asSystem hμ Y) := fun k => j.occImage (H.occImage (zs k))
  have hfx : ∀ k, fx k = i''.occImage (zs k) := by
    rintro (p | o)
    · change p.1.1 = i''.occImage (g.occImage (xs' p))
      exact (hx p).trans
        (congrArg (fun q : SystemArrow K S _ _ => q.occImage (xs' p)) hgi).symm
    · exact hc o
  have hfyM : ∀ p : M, fy (Sum.inl p) = p.1.2 := by
    intro p
    change j.occImage (h.occImage (r.occImage (g.occImage (xs' p)))) = p.1.2
    rw [hrg p]
    exact (hy p).symm
  have cNew : A.Cmp hκ X Y fx fy :=
    ⟨X'', Y', i'', j, H, zs, hi'', hj, A.comp r h hr hh, hfx, fun _ => rfl⟩
  let M' : Set (Occurrence K S (A.asSystem hμ X) × Occurrence K S (A.asSystem hμ Y)) :=
    Set.range (fun k => (fx k, fy k))
  have hM'card : #M' ≤ σ := by
    refine Cardinal.mk_range_le.trans ?_
    change #(M ⊕ B) ≤ #M + #B
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
  refine ⟨M', ?_, ⟨hM'card.trans_lt hσ, ?_⟩, ?_⟩
  · intro p hp
    exact ⟨Sum.inl ⟨p, hp⟩, Prod.ext rfl (hfyM ⟨p, hp⟩)⟩
  · choose sec hsec using fun p : M' => p.2
    have c' : A.Cmp hκ X Y (fun p : M' => fx (sec p)) (fun p : M' => fy (sec p)) :=
      cNew.reindex sec
    have e1 : (fun p : M' => fx (sec p)) = fun p : M' => p.1.1 :=
      funext fun p => congrArg Prod.fst (hsec p)
    have e2 : (fun p : M' => fy (sec p)) = fun p : M' => p.1.2 :=
      funext fun p => congrArg Prod.snd (hsec p)
    rw [e1, e2] at c'
    exact ⟨κ, hκ, (A.Theta_mono (Cardinal.mk_range_le.trans hM'card)).trans hθκ, hκμ.le,
      hκμ.le, c'⟩
  · intro o ho
    exact ⟨(fx (Sum.inr ⟨o, ho⟩), fy (Sum.inr ⟨o, ho⟩)), ⟨Sum.inr ⟨o, ho⟩, rfl⟩, rfl⟩

/-- Extending a match in the other direction. -/
theorem Match.back
    (hmid : ∀ σ < μ, ∃ κ, ∃ _ : κ ∈ A.eligible, A.Theta σ ≤ κ ∧ κ < μ)
    {X Y : A.Object μ hμ}
    {M : Set (Occurrence K S (A.asSystem hμ X) × Occurrence K S (A.asSystem hμ Y))}
    (hM : A.Match X Y M) (B : Set (Occurrence K S (A.asSystem hμ Y))) (hB : #B < μ) :
    ∃ M' : Set (Occurrence K S (A.asSystem hμ X) × Occurrence K S (A.asSystem hμ Y)),
      M ⊆ M' ∧ A.Match X Y M' ∧ ∀ o ∈ B, ∃ p ∈ M', p.2 = o := by
  obtain ⟨N, hN, hNm, hcov⟩ := hM.swap.forth hmid B hB
  refine ⟨Prod.swap ⁻¹' N, fun p hp => ?_, hNm.swap, fun o ho => ?_⟩
  · exact hN (show p.swap ∈ Prod.swap ⁻¹' M from by simpa using hp)
  · obtain ⟨p, hp, e⟩ := hcov o ho
    exact ⟨p.swap, by simpa using hp, e⟩

/-- **The alternating chain of matches** (`AEC/Section5/text.md:134`: "Alternate the direction
of extension and include the next enumeration list on each side."). -/
theorem exists_matching_chain (hcof : Ordinal.cof μ.ord = ℵ₀)
    (hmid : ∀ σ < μ, ∃ κ, ∃ _ : κ ∈ A.eligible, A.Theta σ ≤ κ ∧ κ < μ)
    {X Y : A.Object μ hμ}
    {M₀ : Set (Occurrence K S (A.asSystem hμ X) × Occurrence K S (A.asSystem hμ Y))}
    (hM₀ : A.Match X Y M₀) :
    ∃ Ms : ℕ → Set (Occurrence K S (A.asSystem hμ X) × Occurrence K S (A.asSystem hμ Y)),
      Ms 0 = M₀ ∧ (∀ n, Ms n ⊆ Ms (n + 1)) ∧ (∀ n, A.Match X Y (Ms n)) ∧
      (∀ o : Occurrence K S (A.asSystem hμ X), ∃ n, ∃ p ∈ Ms n, p.1 = o) ∧
      ∀ o : Occurrence K S (A.asSystem hμ Y), ∃ n, ∃ p ∈ Ms n, p.2 = o := by
  have hinf : ℵ₀ ≤ μ := A.eligible_infinite μ hμ
  obtain ⟨AX, hAX, hcovX⟩ := exists_small_exhaustion (A.mk_occurrence_le hμ X) hinf hcof
  obtain ⟨AY, hAY, hcovY⟩ := exists_small_exhaustion (A.mk_occurrence_le hμ Y) hinf hcof
  have hstep : ∀ (n : ℕ) (M : {M // A.Match X Y M}), ∃ M' : {M // A.Match X Y M},
      M.1 ⊆ M'.1 ∧ (∀ o ∈ AX n, ∃ p ∈ M'.1, p.1 = o) ∧ ∀ o ∈ AY n, ∃ p ∈ M'.1, p.2 = o := by
    rintro n ⟨M, hM⟩
    obtain ⟨M₁, h₁, hM₁, hc₁⟩ := hM.forth hmid (AX n) (hAX n)
    obtain ⟨M₂, h₂, hM₂, hc₂⟩ := hM₁.back hmid (AY n) (hAY n)
    refine ⟨⟨M₂, hM₂⟩, h₁.trans h₂, fun o ho => ?_, hc₂⟩
    obtain ⟨p, hp, e⟩ := hc₁ o ho
    exact ⟨p, h₂ hp, e⟩
  choose step hstep using hstep
  let seq : ℕ → {M // A.Match X Y M} := fun n => Nat.rec ⟨M₀, hM₀⟩ (fun n prev => step n prev) n
  refine ⟨fun n => (seq n).1, rfl, fun n => (hstep n (seq n)).1, fun n => (seq n).2,
    fun o => ?_, fun o => ?_⟩
  · obtain ⟨n, hn⟩ := hcovX o
    exact ⟨n + 1, (hstep n (seq n)).2.1 o hn⟩
  · obtain ⟨n, hn⟩ := hcovY o
    exact ⟨n + 1, (hstep n (seq n)).2.2 o hn⟩

/-- **Homogeneity at a receiving level** (`AEC/Section5/text.md:134`: "The union is a bijection
preserving and reflecting every atomic formula, hence an isomorphism of systems. Starting with
a given equal-diagram tuple makes it part of that isomorphism."). A bounded partial match
between two objects of a receiving level extends to an arrow that is bijective at every
vertex. -/
theorem exists_iso_of_match (hcof : Ordinal.cof μ.ord = ℵ₀)
    (hmid : ∀ σ < μ, ∃ κ, ∃ _ : κ ∈ A.eligible, A.Theta σ ≤ κ ∧ κ < μ)
    {X Y : A.Object μ hμ}
    {M₀ : Set (Occurrence K S (A.asSystem hμ X) × Occurrence K S (A.asSystem hμ Y))}
    (hM₀ : A.Match X Y M₀) :
    ∃ F : SystemArrow K S (A.asSystem hμ X) (A.asSystem hμ Y), A.permitted X Y F ∧
      (∀ v, Function.Bijective (F.onVertex v)) ∧ ∀ p ∈ M₀, F.occImage p.1 = p.2 := by
  classical
  obtain ⟨Ms, hMs0, hMsucc, hMs, hcovX, hcovY⟩ := exists_matching_chain hcof hmid hM₀
  have hmono : ∀ m n, m ≤ n → Ms m ⊆ Ms n := fun m n h =>
    monotone_nat_of_le_succ (f := Ms) hMsucc h
  -- the atomic content of a match
  have hker : ∀ n p q, p ∈ Ms n → q ∈ Ms n → (p.1 = q.1 ↔ p.2 = q.2) := by
    intro n p q hp hq
    obtain ⟨κ, hκ, -, -, -, hc⟩ := (hMs n).2
    exact hc.ker ⟨p, hp⟩ ⟨q, hq⟩
  have hvert : ∀ n p, p ∈ Ms n → p.1.1 = p.2.1 := by
    intro n p hp
    obtain ⟨κ, hκ, -, -, -, hc⟩ := (hMs n).2
    exact hc.vertex_eq ⟨p, hp⟩
  -- every stage is implemented by arrows through small sections
  have hloc : ∀ n, ∃ (κ : Cardinal.{u}) (hκ : κ ∈ A.eligible) (X' Y' : A.Object κ hκ)
      (i : SystemArrow K S (A.asSystem hκ X') (A.asSystem hμ X))
      (j : SystemArrow K S (A.asSystem hκ Y') (A.asSystem hμ Y))
      (h : SystemArrow K S (A.asSystem hκ X') (A.asSystem hκ Y')),
      A.permitted X' X i ∧ A.permitted Y' Y j ∧ A.permitted X' Y' h ∧
      ∀ p ∈ Ms n, ∃ o' : Occurrence K S (A.asSystem hκ X'),
        i.occImage o' = p.1 ∧ j.occImage (h.occImage o') = p.2 := by
    intro n
    obtain ⟨κ, hκ, -, -, -, X', Y', i, j, h, xs', hi, hj, hh, hx, hy⟩ := (hMs n).2
    exact ⟨κ, hκ, X', Y', i, j, h, hi, hj, hh, fun p hp =>
      ⟨xs' ⟨p, hp⟩, (hx ⟨p, hp⟩).symm, (hy ⟨p, hp⟩).symm⟩⟩
  -- the union is the graph of a vertexwise map
  have hex : ∀ v (x : ((A.asSystem hμ X).obj v).carrier),
      ∃ y : ((A.asSystem hμ Y).obj v).carrier, ∃ n,
        ((⟨v, x⟩ : Occurrence K S (A.asSystem hμ X)),
          (⟨v, y⟩ : Occurrence K S (A.asSystem hμ Y))) ∈ Ms n := by
    intro v x
    obtain ⟨n, ⟨o₁, ⟨w, y⟩⟩, hp, rfl⟩ := hcovX ⟨v, x⟩
    obtain rfl : v = w := hvert n _ hp
    exact ⟨y, n, hp⟩
  choose Fv hFv using hex
  have huniq : ∀ v (x : ((A.asSystem hμ X).obj v).carrier)
      (y : ((A.asSystem hμ Y).obj v).carrier) n,
      ((⟨v, x⟩ : Occurrence K S (A.asSystem hμ X)),
        (⟨v, y⟩ : Occurrence K S (A.asSystem hμ Y))) ∈ Ms n → y = Fv v x := by
    intro v x y n hp
    obtain ⟨m, hq⟩ := hFv v x
    have h := (hker (max n m) _ _ (hmono n _ (le_max_left n m) hp)
      (hmono m _ (le_max_right n m) hq)).mp rfl
    exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
  have hinjv : ∀ v (x x' : ((A.asSystem hμ X).obj v).carrier), Fv v x = Fv v x' → x = x' := by
    intro v x x' e
    obtain ⟨n, hp⟩ := hFv v x
    obtain ⟨m, hq⟩ := hFv v x'
    have h := (hker (max n m) _ _ (hmono n _ (le_max_left n m) hp)
      (hmono m _ (le_max_right n m) hq)).mpr (by rw [e])
    exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
  -- finitely many points lie in one stage, with a vertexwise implementation
  have hfin : ∀ s : Finset (Occurrence K S (A.asSystem hμ X)),
      ∃ (κ : Cardinal.{u}) (hκ : κ ∈ A.eligible) (X' Y' : A.Object κ hκ)
        (i : SystemArrow K S (A.asSystem hκ X') (A.asSystem hμ X))
        (j : SystemArrow K S (A.asSystem hκ Y') (A.asSystem hμ Y))
        (h : SystemArrow K S (A.asSystem hκ X') (A.asSystem hκ Y')),
        A.permitted X' X i ∧ A.permitted Y' Y j ∧ A.permitted X' Y' h ∧
        ∀ v (x : ((A.asSystem hμ X).obj v).carrier),
          (⟨v, x⟩ : Occurrence K S (A.asSystem hμ X)) ∈ s →
          ∃ x' : ((A.asSystem hκ X').obj v).carrier,
            i.onVertex v x' = x ∧ j.onVertex v (h.onVertex v x') = Fv v x := by
    intro s
    choose N hN using fun o : Occurrence K S (A.asSystem hμ X) => hFv o.1 o.2
    obtain ⟨κ, hκ, X', Y', i, j, h, hi, hj, hh, himp⟩ := hloc (s.sup N)
    refine ⟨κ, hκ, X', Y', i, j, h, hi, hj, hh, fun v x hx => ?_⟩
    have hmem := hmono _ _ (Finset.le_sup hx) (hN ⟨v, x⟩)
    obtain ⟨⟨w, x'⟩, e₁, e₂⟩ := himp _ hmem
    obtain ⟨rfl, e₁⟩ := Sigma.mk.inj_iff.mp e₁
    exact ⟨x', eq_of_heq e₁, eq_of_heq (Sigma.mk.inj_iff.mp e₂).2⟩
  -- the vertex maps are embeddings of structures
  let emb : ∀ v, Language.Embedding K.τ ((A.asSystem hμ X).obj v).carrier
      ((A.asSystem hμ Y).obj v).carrier := fun v =>
    { toFun := Fv v
      inj' := hinjv v
      map_fun' := by
        intro k f xs
        obtain ⟨κ, hκ, X', Y', i, j, h, -, -, -, himp⟩ := hfin
          (insert (⟨v, Language.Structure.funMap f xs⟩ : Occurrence K S (A.asSystem hμ X))
            (Finset.univ.image (fun l : Fin k =>
              (⟨v, xs l⟩ : Occurrence K S (A.asSystem hμ X)))))
        choose x' hx₁ hx₂ using fun l : Fin k => himp v (xs l)
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ l)))
        obtain ⟨c', hc₁, hc₂⟩ := himp v (Language.Structure.funMap f xs)
          (Finset.mem_insert_self _ _)
        have hc : c' = Language.Structure.funMap f x' := by
          apply (i.onVertex v).injective
          rw [hc₁, (i.onVertex v).map_fun]
          exact congrArg (Language.Structure.funMap f) (funext fun l => (hx₁ l).symm)
        change Fv v (Language.Structure.funMap f xs) =
          Language.Structure.funMap f (fun l => Fv v (xs l))
        rw [← hc₂, hc, (h.onVertex v).map_fun, (j.onVertex v).map_fun]
        exact congrArg (Language.Structure.funMap f) (funext fun l => hx₂ l)
      map_rel' := by
        intro k r xs
        obtain ⟨κ, hκ, X', Y', i, j, h, -, -, -, himp⟩ := hfin
          (Finset.univ.image (fun l : Fin k =>
            (⟨v, xs l⟩ : Occurrence K S (A.asSystem hμ X))))
        choose x' hx₁ hx₂ using fun l : Fin k => himp v (xs l)
          (Finset.mem_image_of_mem _ (Finset.mem_univ l))
        have e₁ : xs = fun l => i.onVertex v (x' l) := funext fun l => (hx₁ l).symm
        have e₂ : (fun l => Fv v (xs l)) = fun l => j.onVertex v (h.onVertex v (x' l)) :=
          funext fun l => (hx₂ l).symm
        change Language.Structure.RelMap r (fun l => Fv v (xs l)) ↔
          Language.Structure.RelMap r xs
        rw [e₂, e₁]
        exact ((j.onVertex v).map_rel r _).trans
          (((h.onVertex v).map_rel r x').trans ((i.onVertex v).map_rel r x').symm) }
  have hsurj : ∀ v, Function.Surjective (emb v) := by
    intro v y
    obtain ⟨n, ⟨⟨w, x⟩, o₂⟩, hp, rfl⟩ := hcovY ⟨v, y⟩
    obtain rfl : w = v := hvert n _ hp
    exact ⟨x, (huniq w x y n hp).symm⟩
  let F : SystemArrow K S (A.asSystem hμ X) (A.asSystem hμ Y) :=
    { onVertex := emb
      onVertex_strong := fun v => by
        have hs := strong_of_equiv K (embeddingEquivOfSurjective (emb v) (hsurj v))
          ((A.asSystem hμ X).inK v)
        have he : (embeddingEquivOfSurjective (emb v) (hsurj v)).toEmbedding = emb v := by
          ext x
          rfl
        rwa [he] at hs
      comm := by
        intro v w hvw
        ext x
        obtain ⟨κ, hκ, X', Y', i, j, h, -, -, -, himp⟩ := hfin
          {(⟨v, x⟩ : Occurrence K S (A.asSystem hμ X)),
            (⟨w, (A.asSystem hμ X).edge hvw x⟩ : Occurrence K S (A.asSystem hμ X))}
        obtain ⟨x', hx₁, hx₂⟩ := himp v x (by simp)
        obtain ⟨c', hc₁, hc₂⟩ := himp w ((A.asSystem hμ X).edge hvw x) (by simp)
        have hc : c' = (A.asSystem hκ X').edge hvw x' := by
          apply (i.onVertex w).injective
          rw [hc₁, ← hx₁]
          exact (DFunLike.congr_fun (i.comm hvw) x').symm
        change Fv w ((A.asSystem hμ X).edge hvw x) = (A.asSystem hμ Y).edge hvw (Fv v x)
        rw [← hc₂, hc, ← hx₂]
        have e₁ := DFunLike.congr_fun (h.comm hvw) x'
        have e₂ := DFunLike.congr_fun (j.comm hvw) (h.onVertex v x')
        simp only [Language.Embedding.comp_apply] at e₁ e₂
        rw [e₁, e₂] }
  have hFmem : ∀ p, (∃ n, p ∈ Ms n) → F.occImage p.1 = p.2 := by
    rintro ⟨⟨v, x⟩, ⟨w, y⟩⟩ ⟨n, hp⟩
    obtain rfl : v = w := hvert n _ hp
    exact congrArg (Sigma.mk v) (huniq v x y n hp).symm
  refine ⟨F, A.loc X Y F fun s => ?_, fun v => ⟨hinjv v, hsurj v⟩,
    fun p hp => hFmem p ⟨0, hMs0 ▸ hp⟩⟩
  obtain ⟨κ, hκ, X', Y', i, j, h, hi, hj, hh, himp⟩ := hfin s
  refine ⟨κ, hκ, X', Y', i, j, h, hi, hj, hh, ?_⟩
  rintro ⟨v, x⟩ ho
  obtain ⟨x', e₁, e₂⟩ := himp v x ho
  exact ⟨⟨v, x'⟩, congrArg (Sigma.mk v) e₁, congrArg (Sigma.mk v) e₂⟩

end Matching

end RouteScheme

end
end AEC
end
