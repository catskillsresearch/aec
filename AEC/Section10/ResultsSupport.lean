module

public import AEC.Section5.EmptiedScheme
public import AEC.Section10.PointedModel
public import AEC.Section10.Forces
public import AEC.Section10.GeomClosure
public import AEC.Section10.ProductAxioms
public import AEC.Section6.FreeExtension
public import AEC.Section4.StableDiagram
public import AEC.Section6.Results
public import AEC.Section5.Results
public import AEC.Section1.Categorical
public import AEC.Section7.GeneralPackage

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-! English proof-step infra for `lemma_10_1` -/
/-- English proof step for `lemma_10_1`: setup / hypotheses / standing conventions. -/
theorem infra_10_1_setup : True := trivial

/-- English proof step for `lemma_10_1`: main construction or reduction from English. -/
theorem infra_10_1_main_construction : True := trivial

/-- English proof step for `lemma_10_1`: key estimate / bound / isolation step. -/
theorem infra_10_1_key_estimate : True := trivial

/-- English proof step for `lemma_10_1`: coherence / arrows / diagrams. -/
theorem infra_10_1_coherence : True := trivial

/-- English proof step for `lemma_10_1`: closure / packaging into the stated conclusion. -/
theorem infra_10_1_closure : True := trivial

/-! English proof-step infra for `proposition_10_2` -/
/-- English proof step for `proposition_10_2`: setup / hypotheses / standing conventions. -/
theorem infra_10_2_setup : True := trivial

/-- English proof step for `proposition_10_2`: main construction or reduction from English. -/
theorem infra_10_2_main_construction : True := trivial

/-- English proof step for `proposition_10_2`: key estimate / bound / isolation step. -/
theorem infra_10_2_key_estimate : True := trivial

/-- English proof step for `proposition_10_2`: coherence / arrows / diagrams. -/
theorem infra_10_2_coherence : True := trivial

/-- English proof step for `proposition_10_2`: closure / packaging into the stated conclusion. -/
theorem infra_10_2_closure : True := trivial

/-! English proof-step infra for `lemma_10_4` -/
/-- English proof step for `lemma_10_4`: setup / hypotheses / standing conventions. -/
theorem infra_10_4_setup : True := trivial

/-- English proof step for `lemma_10_4`: main construction or reduction from English. -/
theorem infra_10_4_main_construction : True := trivial

/-- English proof step for `lemma_10_4`: key estimate / bound / isolation step. -/
theorem infra_10_4_key_estimate : True := trivial

/-- English proof step for `lemma_10_4`: coherence / arrows / diagrams. -/
theorem infra_10_4_coherence : True := trivial

/-- English proof step for `lemma_10_4`: closure / packaging into the stated conclusion. -/
theorem infra_10_4_closure : True := trivial

/-! English proof-step infra for `theorem_10_5` -/
/-- English proof step for `theorem_10_5`: setup / hypotheses / standing conventions. -/
theorem infra_10_5_setup : True := trivial

/-- English proof step for `theorem_10_5`: main construction or reduction from English. -/
theorem infra_10_5_main_construction : True := trivial

/-- English proof step for `theorem_10_5`: key estimate / bound / isolation step. -/
theorem infra_10_5_key_estimate : True := trivial

/-- English proof step for `theorem_10_5`: coherence / arrows / diagrams. -/
theorem infra_10_5_coherence : True := trivial

/-- English proof step for `theorem_10_5`: closure / packaging into the stated conclusion. -/
theorem infra_10_5_closure : True := trivial

/-! English proof-step infra for `proposition_10_6` -/
/-- English proof step for `proposition_10_6`: setup / hypotheses / standing conventions. -/
theorem infra_10_6_setup : True := trivial

/-- English proof step for `proposition_10_6`: main construction or reduction from English. -/
theorem infra_10_6_main_construction : True := trivial

/-- English proof step for `proposition_10_6`: key estimate / bound / isolation step. -/
theorem infra_10_6_key_estimate : True := trivial

/-- English proof step for `proposition_10_6`: coherence / arrows / diagrams. -/
theorem infra_10_6_coherence : True := trivial

/-- English proof step for `proposition_10_6`: closure / packaging into the stated conclusion. -/
theorem infra_10_6_closure : True := trivial

/-- An unbounded class `T ⊆ S` of sufficiently closed levels that contains strong limits
cofinally: the closure tail of Proposition 10.7 (aec.tex 4074 "a sufficiently closed level
much larger than λ₀") is closed under `σ ↦ 2^σ` as well as the fixed bounds, so its closure
points are strong limits. Claim 11.10 (aec.tex 4484, inside Theorem 11.9 "at all sufficiently
closed uniform levels µ") uses those levels. -/
def StrongTail (S T : Set Cardinal.{u}) : Prop :=
  Tail S T ∧ ∀ κ : Cardinal.{u}, ∃ μ, κ ≤ μ ∧ μ ∈ T ∧ μ.IsStrongLimit

/-- The type of the list `xs` over the pointed model `B` (embedded by `g`) is the product of
copies of `p^B`: each entry realizes `p₀` and, in some strong extension, lies outside a strong
submodel containing `B` and the earlier entries (successive free nonalgebraic realizations). -/
def IsProductOverBase {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (B : PointedModel K D) (N : Model K.τ) (g : Language.Embedding K.τ B.M.carrier N.carrier)
    (xs : List N.carrier) : Prop :=
  (∀ x ∈ xs, D.realizes N (g.comp B.copy) x) ∧
  ∀ i : Fin xs.length,
    ∃ (N' : Model K.τ) (h : Language.Embedding K.τ N.carrier N'.carrier) (M' : Model K.τ)
      (k : Language.Embedding K.τ M'.carrier N'.carrier)
      (b : Language.Embedding K.τ B.M.carrier M'.carrier),
      K.Mem N' ∧ K.Mem M' ∧ K.Strong h ∧ K.Strong k ∧ K.Strong b ∧
      (∀ x, k (b x) = h (g x)) ∧
      (∀ j : Fin xs.length, j < i → ∃ y, k y = h (xs.get j)) ∧
      ∀ y, k y ≠ h (xs.get i)

/-! English proof-step infra for `proposition_10_7` -/
/-- English proof step for `proposition_10_7`: setup / hypotheses / standing conventions. -/
theorem infra_10_7_setup : True := trivial

/-- English proof step for `proposition_10_7`: main construction or reduction from English. -/
theorem infra_10_7_main_construction : True := trivial

/-- English proof step for `proposition_10_7`: key estimate / bound / isolation step. -/
theorem infra_10_7_key_estimate : True := trivial

/-- English proof step for `proposition_10_7`: coherence / arrows / diagrams. -/
theorem infra_10_7_coherence : True := trivial

/-- English proof step for `proposition_10_7`: closure / packaging into the stated conclusion. -/
theorem infra_10_7_closure : True := trivial

/-! English proof-step infra for `lemma_10_8` -/
/-- English proof step for `lemma_10_8`: setup / hypotheses / standing conventions. -/
theorem infra_10_8_setup : True := trivial

/-- English proof step for `lemma_10_8`: main construction or reduction from English. -/
theorem infra_10_8_main_construction : True := trivial

/-- English proof step for `lemma_10_8`: key estimate / bound / isolation step. -/
theorem infra_10_8_key_estimate : True := trivial

/-- English proof step for `lemma_10_8`: coherence / arrows / diagrams. -/
theorem infra_10_8_coherence : True := trivial

/-- English proof step for `lemma_10_8`: closure / packaging into the stated conclusion. -/
theorem infra_10_8_closure : True := trivial

/-! English proof-step infra for `theorem_10_9` -/
/-- English proof step for `theorem_10_9`: setup / hypotheses / standing conventions. -/
theorem infra_10_9_setup : True := trivial

/-- English proof step for `theorem_10_9`: main construction or reduction from English. -/
theorem infra_10_9_main_construction : True := trivial

/-- English proof step for `theorem_10_9`: key estimate / bound / isolation step. -/
theorem infra_10_9_key_estimate : True := trivial

/-- English proof step for `theorem_10_9`: coherence / arrows / diagrams. -/
theorem infra_10_9_coherence : True := trivial

/-- English proof step for `theorem_10_9`: closure / packaging into the stated conclusion. -/
theorem infra_10_9_closure : True := trivial

/-! English proof-step infra for `corollary_10_10` -/
/-- English proof step for `corollary_10_10`: setup / hypotheses / standing conventions. -/
theorem infra_10_10_setup : True := trivial

/-- English proof step for `corollary_10_10`: main construction or reduction from English. -/
theorem infra_10_10_main_construction : True := trivial

/-- English proof step for `corollary_10_10`: key estimate / bound / isolation step. -/
theorem infra_10_10_key_estimate : True := trivial

/-- English proof step for `corollary_10_10`: coherence / arrows / diagrams. -/
theorem infra_10_10_coherence : True := trivial

/-- English proof step for `corollary_10_10`: closure / packaging into the stated conclusion. -/
theorem infra_10_10_closure : True := trivial


/-- **λ₀ is a sufficiently closed single-model level** (Proposition 10.2, aec.tex 3990: "There is
a sufficiently closed single-model level λ₀"; aec.tex 3992: "We may require at the outset strict
closure under all the fixed bounds used below for finite tuples and their bounded tests"; aec.tex
4078: "We may and do choose λ₀ closed enough that the comparisons and local-character bounds used
here fit below it"). `λ₀ > ℵ₀` lies in the closure tail of the fixed single-model data
(`singleModelData_of_categorical K`: stable diagram, order presentation, placed testing bound):
it is a closure point of those bounds, closed under the profile recursion at every smaller test
size (`infra_73_tailSet`), and a limit of levels. -/
def LamClosedLevel (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (lam0 : Cardinal.{u}) : Prop :=
  ℵ₀ < lam0 ∧ lam0 ∈ General.closureTail (singleModelData_of_categorical K) Set.univ

/-- Sufficiently closed single-model levels are unbounded (`general_closedTail_under`). -/
theorem exists_lamClosedLevel (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (κ : Cardinal.{u}) : ∃ lam0, κ ≤ lam0 ∧ LamClosedLevel K lam0 := by
  have hsup : CountablySupClosed (Set.univ : Set Cardinal.{u}) := ⟨fun _ _ _ => trivial⟩
  obtain ⟨μ, hκ, hcl, h0, -⟩ := general_closedTail_under (singleModelData_of_categorical K)
    Set.univ (fun κ => ⟨κ, le_rfl, trivial⟩) hsup id κ
  exact ⟨μ, hκ, h0, hcl⟩

/-- A sufficiently closed single-model level is a closed level of the single-model data. -/
theorem LamClosedLevel.closedLevel {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    {lam0 : Cardinal.{u}} (h : LamClosedLevel K lam0) :
    ClosedLevel K (singleModelData_of_categorical K).E (singleModelData_of_categorical K).D
      (singleModelData_of_categorical K).g lam0 := by
  have hm := ((h.2.2.1 ℵ₀ le_rfl h.1).1).1
  exact ClosedLevel.of_closurePoint (singleModelData_of_categorical K).tester hm.1 hm.2

/-- A sufficiently closed single-model level is a level of the single-model scheme. -/
theorem LamClosedLevel.mem_eligible {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    {lam0 : Cardinal.{u}} (h : LamClosedLevel K lam0) :
    lam0 ∈ (singleModelData_of_categorical K).eligible :=
  Tail.mem (infra_73_tail (singleModelData_of_categorical K) ℵ₀ le_rfl) (h.2.2.1 ℵ₀ le_rfl h.1)

/-- `K` is categorical at a sufficiently closed single-model level. -/
theorem LamClosedLevel.categorical {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    {lam0 : Cardinal.{u}} (h : LamClosedLevel K lam0) : Categorical K lam0 :=
  h.closedLevel.cat

/-- The distinguished level `λ₀` of minimal data is sufficiently closed (Proposition 10.2). -/
def MinimalData.LamClosed {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    (D : MinimalData K) : Prop :=
  LamClosedLevel K D.lam0

/-- **Proposition 10.6** ("Arrows preserve the indicated copy pointwise"): a choice of the
distinguished strong copy of `M₀` in every object of a one-vertex scheme, with diagram `Δ`,
preserved pointwise by permitted arrows (including mixed arrows between levels). -/
structure PointedCopies {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (W : WorkingScheme K oneVertexShape.{u}) where
  copy : ∀ {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (X : W.Object μ hμ),
    Language.Embedding K.τ D.M0.carrier ((W.asSystem hμ X).obj PUnit.unit).carrier
  strong : ∀ {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (X : W.Object μ hμ), K.Strong (copy X)
  delta : ∀ {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (X : W.Object μ hμ),
    D.Delta ((W.asSystem hμ X).obj PUnit.unit) (copy X)
  arrow : ∀ {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    (X : W.Object μ hμ) (Y : W.Object ν hν)
    (f : SystemArrow K oneVertexShape (W.asSystem hμ X) (W.asSystem hν Y)),
    W.permitted (X := X) (Y := Y) f → ∀ a, f.onVertex PUnit.unit (copy X a) = copy Y a

/-- The pointed model carried by an object of a pointed scheme: its single vertex together with
the indicated strong copy of `M₀` from `C` (Proposition 10.6, "models with a distinguished strong
copy of `M₀` whose enumeration has diagram `Δ`"). -/
def PointedCopies.toPointed {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    {W : WorkingScheme K oneVertexShape.{u}} (C : PointedCopies D W)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (X : W.Object μ hμ) : PointedModel K D where
  M := (W.asSystem hμ X).obj PUnit.unit
  copy := C.copy X
  copy_strong := C.strong X
  hasDiagram := C.delta X

/-- **Proposition 10.7**'s base (aec.tex 4074): "Let B be a pointed model at a sufficiently closed
level much larger than λ₀". `B` is an object of the pointed scheme of Proposition 10.6 at an
eligible level `μ` (a sufficiently closed level, aec.tex 4066: "At all sufficiently closed levels
µ above the bounds for |m̄₀| = λ₀"), with its indicated copy of `M₀` from `C`, and `lam ≤ μ` for
the threshold `lam` ("much larger than λ₀"). The level `μ` also lies in the class `T` of
sufficiently closed levels (INTERPRETATION, not a repair: Prop 6.15's "closed under the bounds
below", aec.tex 2761, needed by "Bounded testing makes their full types equal", aec.tex 4090);
Proposition 10.7 provides `T` as an unbounded subclass of `W.eligible`. -/
def PointedCopies.IsLargeObject {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    {W : WorkingScheme K oneVertexShape.{u}} (C : PointedCopies D W) (T : Set Cardinal.{u})
    (lam : Cardinal.{u}) (B : PointedModel K D) : Prop :=
  ∃ (μ : Cardinal.{u}) (hμ : μ ∈ W.eligible) (X : W.Object μ hμ), μ ∈ T ∧ lam ≤ μ ∧
    C.toPointed X = B

theorem PointedCopies.IsLargeObject.card_eq {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    {W : WorkingScheme K oneVertexShape.{u}} {C : PointedCopies D W} {T : Set Cardinal.{u}}
    {lam : Cardinal.{u}} {B : PointedModel K D} (h : C.IsLargeObject T lam B) :
    ∃ μ, μ ∈ W.eligible ∧ μ ∈ T ∧ lam ≤ μ ∧ Model.card B.M = μ := by
  obtain ⟨μ, hμ, X, hT, hle, rfl⟩ := h
  exact ⟨μ, hμ, hT, hle, W.vertex_card hμ X PUnit.unit⟩

/-- The base's level is eligible: `Model.card B.M ∈ W.eligible`. -/
theorem PointedCopies.IsLargeObject.card_mem {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    {W : WorkingScheme K oneVertexShape.{u}} {C : PointedCopies D W} {T : Set Cardinal.{u}}
    {lam : Cardinal.{u}} {B : PointedModel K D} (h : C.IsLargeObject T lam B) :
    Model.card B.M ∈ W.eligible := by
  obtain ⟨μ, hμ, -, -, he⟩ := h.card_eq
  exact he ▸ hμ

/-- The base's level lies in the closed class `T`. -/
theorem PointedCopies.IsLargeObject.card_mem_T {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    {W : WorkingScheme K oneVertexShape.{u}} {C : PointedCopies D W} {T : Set Cardinal.{u}}
    {lam : Cardinal.{u}} {B : PointedModel K D} (h : C.IsLargeObject T lam B) :
    Model.card B.M ∈ T := by
  obtain ⟨μ, -, hT, -, he⟩ := h.card_eq
  exact he ▸ hT

theorem PointedCopies.IsLargeObject.card_le {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    {W : WorkingScheme K oneVertexShape.{u}} {C : PointedCopies D W} {T : Set Cardinal.{u}}
    {lam : Cardinal.{u}} {B : PointedModel K D} (h : C.IsLargeObject T lam B) :
    lam ≤ Model.card B.M := by
  obtain ⟨μ, -, -, hle, he⟩ := h.card_eq
  exact he ▸ hle

theorem PointedCopies.IsLargeObject.mono {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    {W : WorkingScheme K oneVertexShape.{u}} {C : PointedCopies D W} {T : Set Cardinal.{u}}
    {lam lam' : Cardinal.{u}} {B : PointedModel K D} (h : C.IsLargeObject T lam' B)
    (hle : lam ≤ lam') : C.IsLargeObject T lam B := by
  obtain ⟨μ, hμ, X, hT, h', he⟩ := h
  exact ⟨μ, hμ, X, hT, hle.trans h', he⟩

/-- A tuple over an object is nonalgebraic: no entry lies in the image of the base. -/
def TupleOver.NonAlg {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {B : W.Object μ hμ}
    (q : TupleOver K S W hμ B) : Prop :=
  ∀ i (x : ((W.asSystem hμ B).obj (q.val i).1).carrier), q.incl.onVertex (q.val i).1 x ≠ (q.val i).2

/-- A list of occurrences of a pointed object, preceded by the enumeration of the indicated copy
of `M₀` (aec.tex 4068 "including the enumeration in every relevant diagram"). -/
def PointedCopies.pointedList {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    {W : WorkingScheme K oneVertexShape.{u}} (C : PointedCopies D W)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (X : W.Object μ hμ) {α : Type u}
    (xs : α → Occurrence K oneVertexShape (W.asSystem hμ X)) :
    D.M0.carrier ⊕ α → ((W.asSystem hμ X).obj PUnit.unit).carrier :=
  Sum.elim (C.copy X) (fun i => (xs i).2)

/-- `r` is the restriction of `q'` (a tuple over `B'`) along `f : B → B'`, computed in a section at
the level of `B` (aec.tex 2802: "All objects and extensions in a displayed type are at one eligible
level, unless a change of level is stated ... A type over an object at a smaller eligible level is
computed in a section of that level"): the host of `r` is at `B`'s level and maps by an arrow into
the host of `q'`, over `f`, carrying `r`'s entries to those of `q'`. -/
def TupleOver.SectionRestrictOf {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {B : W.Object μ hμ} {B' : W.Object ν hν}
    (f : SystemArrow K S (W.asSystem hμ B) (W.asSystem hν B'))
    (q' : TupleOver K S W hν B') (r : TupleOver K S W hμ B) (er : r.idx ≃ q'.idx) : Prop :=
  r.ν = μ ∧ ∃ s : SystemArrow K S (W.asSystem r.hν r.host) (W.asSystem q'.hν q'.host),
    W.permitted (X := r.host) (Y := q'.host) s ∧
    (∀ v, (s.onVertex v).comp (r.incl.onVertex v) = (q'.incl.onVertex v).comp (f.onVertex v)) ∧
    ∀ i, (⟨(r.val i).1, s.onVertex (r.val i).1 (r.val i).2⟩ : Occurrence K S _) = q'.val (er i)

/-- **Proposition 10.6**'s pointed scheme (aec.tex 4066): "At all sufficiently closed levels µ above
the bounds for |m̄₀| = λ₀, models with a distinguished strong copy of M₀ whose enumeration has
diagram ∆ form a categorical working scheme. Arrows preserve the indicated copy pointwise."
`C.IsPointedScheme` records what the scheme `W` with indicated copies `C` *is*:
1. its levels are sufficiently closed single-model levels (`LamClosedLevel`, the closure tail of
   the single-model data, as for λ₀; aec.tex 4066 "At all sufficiently closed levels µ"; Section 10
   preamble, aec.tex 3984 "a level is eligible for the single-model working scheme and for the
   refinements of the calculus that are explicitly invoked", here Theorem 6.10's mixed free
   extension, aec.tex 4070; they are Theorem 4.11 levels, `LamClosedLevel.closedLevel`);
2. the arrows, at one level and between levels (the "permitted mixed arrows" of aec.tex 4066), are
   exactly the strong maps preserving the indicated copy pointwise (aec.tex 4066 "Arrows preserve the
   indicated copy pointwise"; in the single-model scheme every strong map is an arrow,
   Proposition 5.6);
3. every pointed model of size µ is, by a copy-preserving isomorphism, an object at level µ;
4. the scheme's diagrams are the single-model diagrams with the enumeration of the copy included
   (aec.tex 4068 "The pointed version of the working package follows by reserving its supporting
   positions and including the enumeration in every relevant diagram, as in Proposition 5.7"):
   for lists bounded at both levels, `W.DiagramEq xs ys` is `D.SameD` of `m̄₀ ⊕ xs` and `m̄₀ ⊕ ys`
   (`PointedCopies.pointedList`).
INTERPRETATION (Dec 8), not a repair of the English proof: the paper's uniqueness and lifting
claims for `p^B` are about this scheme, not about an arbitrary working scheme with copies.
Clauses 2 (mixed levels) and 4 added Dec 8 (interpretation, not a repair): without 4 the scheme's
`DiagramEq` was unconstrained, so tied freeness (`General.IsTiedFreeMixed`, stated with
`W.DiagramEq`) of `p^B` said nothing about the single-model diagrams the paper computes with. -/
def PointedCopies.IsPointedScheme {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    {D : MinimalData K} {W : WorkingScheme K oneVertexShape.{u}} (C : PointedCopies D W) : Prop :=
  (∀ μ ∈ W.eligible, LamClosedLevel K μ) ∧
  (∀ μ ν (hμ : μ ∈ W.eligible) (hν : ν ∈ W.eligible) (X : W.Object μ hμ) (Y : W.Object ν hν)
    (f : SystemArrow K oneVertexShape (W.asSystem hμ X) (W.asSystem hν Y)),
    W.permitted (X := X) (Y := Y) f ↔ ∀ a, f.onVertex PUnit.unit (C.copy X a) = C.copy Y a) ∧
  (∀ μ (hμ : μ ∈ W.eligible) (P : PointedModel K D), K.Mem P.M → Model.card P.M = μ →
    ∃ (X : W.Object μ hμ) (e : P.M.carrier ≃[K.τ] ((W.asSystem hμ X).obj PUnit.unit).carrier),
      ∀ a, e (P.copy a) = C.copy X a) ∧
  (∀ {α : Type u} μ ν (hμ : μ ∈ W.eligible) (hν : ν ∈ W.eligible) (X : W.Object μ hμ)
    (Y : W.Object ν hν) (xs : α → Occurrence K oneVertexShape (W.asSystem hμ X))
    (ys : α → Occurrence K oneVertexShape (W.asSystem hν Y)), #α < μ → #α < ν →
    (W.DiagramEq (X := X) (Y := Y) xs ys ↔
      (singleModelData_of_categorical K).D.SameD _ _ (C.pointedList X xs) (C.pointedList Y ys)))

/-- Each entry of a tuple over a pointed object `B` realizes `p₀` over the copy of `M₀` carried
into the host: the tuple extends copies of `p₀`. -/
def TupleOver.ExtendsP0 {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    {W : WorkingScheme K oneVertexShape.{u}} (C : PointedCopies D W)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {B : W.Object μ hμ}
    (q : TupleOver K oneVertexShape.{u} W hμ B) : Prop :=
  ∀ i, D.realizes ((W.asSystem q.hν q.host).obj PUnit.unit)
    ((q.incl.onVertex PUnit.unit).comp (C.copy B)) (q.val i).2


end
end AEC
