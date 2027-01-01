module

public import AEC.Section7.ListChain
public import AEC.Section6.ProductTied

/-!
# Tied list-linked witnessing chains (Definition 7.10, tied form)

`ListWitnessingChain` (in `ListChain.lean`) records "`tp(bᵢ/Mᵢ)` is the free lift of
`tp(bᵢ/A)`" with the untied `IsFreeFrom`, which is vacuous
(`AEC/Audit/FreeFromVacuous.lean`).  `TiedListWitnessingChain L` is the same configuration over
`SingleModelData`, with that clause read as tied freeness:
`IsTiedFree (A → Mᵢ) tp(bᵢ/A) tp(bᵢ/Mᵢ)`, i.e. `tp(bᵢ/Mᵢ) = tp(bᵢ/A)^fr_{Mᵢ}` (Theorem 6.10's
free lift).  Everything else (stages `M_j`, `j ≤ δ`, `M_0 = A`, continuity at limits, marks
coupled with the list `L` in one ambient) is as in `ListWitnessingChain`.
-/

@[expose] public section

namespace AEC
noncomputable section

universe u

open Cardinal

variable {K : AbstractElementaryClass.{u}} {P : SingleModelData K}
  {μ : Cardinal.{u}} {hμ : μ ∈ P.eligible} {A : P.scheme.Object μ hμ}

/-- A tied list witnessing chain without its freeness field (Definition 7.10 minus
`tp(bᵢ/Mᵢ) = tp(bᵢ/A)^fr`). General over any `WorkingScheme K S`. -/
structure TiedListPreChain {S : SystemShape.{u}} {W : WorkingScheme K S}
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    (L : TupleList W hμ A) [LinearOrder L.δ] where
  stage : WithTop L.δ → W.Object μ hμ
  into : ∀ j, SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ (stage j))
  into_arrow : ∀ j, W.permitted (X := A) (Y := stage j) (into j)
  step : ∀ {i j : WithTop L.δ}, i ≤ j →
    SystemArrow K S (W.asSystem hμ (stage i)) (W.asSystem hμ (stage j))
  step_arrow : ∀ {i j : WithTop L.δ} (h : i ≤ j),
    W.permitted (X := stage i) (Y := stage j) (step h)
  step_comp : ∀ {i j k : WithTop L.δ} (hij : i ≤ j) (hjk : j ≤ k) (v : S.Vertex),
    ((step hjk).onVertex v).comp ((step hij).onVertex v) = (step (hij.trans hjk)).onVertex v
  into_step : ∀ {i j : WithTop L.δ} (h : i ≤ j) (v : S.Vertex),
    ((step h).onVertex v).comp ((into i).onVertex v) = (into j).onVertex v
  /-- `M_0 = A`: the first stage is `A` itself. -/
  first : ∀ i, (∀ k, i ≤ k) → ∀ v, Function.Bijective ((into i).onVertex v)
  /-- Continuity: at a stage that is neither first nor a successor, `M_j = ⋃_{i<j} M_i`. -/
  continuous : ∀ j, (∀ i, ¬ i ⋖ j) → (∃ i, i < j) →
    ∀ v (x : ((W.asSystem hμ (stage j)).obj v).carrier),
      ∃ i, ∃ h : i < j, ∃ y, (step h.le).onVertex v y = x
  /-- The ambient coupling the whole chain with the list. -/
  top : W.Object μ hμ
  toTop : SystemArrow K S (W.asSystem hμ (stage ⊤)) (W.asSystem hμ top)
  toTop_arrow : W.permitted (X := stage ⊤) (Y := top) toTop
  listToTop : SystemArrow K S (W.asSystem hμ L.host) (W.asSystem hμ top)
  listToTop_arrow : W.permitted (X := L.host) (Y := top) listToTop
  comm_A : ∀ v, (toTop.onVertex v).comp ((into ⊤).onVertex v) =
    (listToTop.onVertex v).comp (L.incl.onVertex v)
  /-- `bᵢ` lies in every stage `M_j`, `j > i`. -/
  mark : ∀ (i : L.δ) (j : WithTop L.δ), (i : WithTop L.δ) < j →
    L.indexAt i → Occurrence K S (W.asSystem hμ (stage j))
  mark_step : ∀ (i : L.δ) {j k : WithTop L.δ} (hj : (i : WithTop L.δ) < j) (hjk : j ≤ k)
    (a : L.indexAt i), (step hjk).mapOcc (mark i j hj a) = mark i k (lt_of_lt_of_le hj hjk) a
  /-- The mark is the list entry, in the common ambient. -/
  mark_spec : ∀ (i : L.δ) (a : L.indexAt i),
    toTop.mapOcc (mark i ⊤ (WithTop.coe_lt_top i) a) = listToTop.mapOcc (L.val i a)

/-- **Definition 7.10 (list-linked, tied).** A witnessing chain for the list `L = (bᵢ)_{i<δ}`
over `A`: a `TiedListPreChain` together with tied freeness `tp(bᵢ/Mᵢ) = tp(bᵢ/A)^fr_{Mᵢ}`. -/
structure TiedListWitnessingChain {S : SystemShape.{u}} {W : WorkingScheme K S}
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    (L : TupleList W hμ A) [LinearOrder L.δ] extends TiedListPreChain L where
  /-- `tp(bᵢ/Mᵢ) = tp(bᵢ/A)^fr_{Mᵢ}`, tied (Theorem 6.10's free lift). -/
  free : ∀ i : L.δ,
    IsTiedFree (into (i : WithTop L.δ))
      ((asTuple (step (le_top : (i : WithTop L.δ) ≤ ⊤)) (step_arrow _)
          (mark i ⊤ (WithTop.coe_lt_top i))).restrict (into (i : WithTop L.δ)) (into_arrow _))
      (asTuple (step (le_top : (i : WithTop L.δ) ≤ ⊤)) (step_arrow _)
        (mark i ⊤ (WithTop.coe_lt_top i)))
      (Equiv.refl _)

namespace TiedListPreChain

variable {S : SystemShape.{u}} {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
  {A : W.Object μ hμ} {L : TupleList W hμ A} [LinearOrder L.δ]

/-- All-dominated increments (Definition 7.10). -/
def AllDominatedIncrement (C : TiedListPreChain L) : Prop :=
  ∀ (i : L.δ) (j : WithTop L.δ) (h : (i : WithTop L.δ) ⋖ j),
    AllDominated (C.step h.le) (C.step_arrow h.le) (L.indexAt i) (C.mark i j h.lt)

/-- The freeness field of Definition 7.10 at `i`: `tp(bᵢ/Mᵢ) = tp(bᵢ/A)^fr_{Mᵢ}` (tied). -/
def FreeAt (C : TiedListPreChain L) (i : L.δ) : Prop :=
  IsTiedFree (C.into (i : WithTop L.δ))
    ((asTuple (C.step (le_top : (i : WithTop L.δ) ≤ ⊤)) (C.step_arrow _)
        (C.mark i ⊤ (WithTop.coe_lt_top i))).restrict (C.into (i : WithTop L.δ)) (C.into_arrow _))
    (asTuple (C.step (le_top : (i : WithTop L.δ) ≤ ⊤)) (C.step_arrow _)
      (C.mark i ⊤ (WithTop.coe_lt_top i)))
    (Equiv.refl _)

/-- A pre-chain whose marks are free is a tied witnessing chain. -/
def toChain (C : TiedListPreChain L) (hfree : ∀ i, C.FreeAt i) : TiedListWitnessingChain L :=
  { C with free := hfree }

end TiedListPreChain

/-- **Definition 7.10 (tied).** The list is product-independent over `A` when each finite
sublist (injective selection) has the tied product (`IsFiniteProductTied`, Proposition 6.12) of
its marginal types over `A`. -/
def ProductIndependentTied {S : SystemShape.{u}} {W : WorkingScheme K S}
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    (L : TupleList W hμ A) : Prop :=
  ∀ (n : ℕ) (ix : Fin n → L.δ), Function.Injective ix →
    ∃ (joint : GaloisTypeRep K S W hμ A)
      (E : (Σ i, (L.one (ix i)).idx) ≃ joint.idx),
      IsFiniteProductTied n (fun i => L.one (ix i)) joint E ∧
      SameGaloisType (L.subConcat n ix) joint E (Equiv.refl joint.idx)

namespace TiedListWitnessingChain

variable {S : SystemShape.{u}} {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
  {A : W.Object μ hμ} {L : TupleList W hμ A} [LinearOrder L.δ]

/-- **Definition 7.10.** All-dominated increments: `M_{i+1}` is all-dominated over `Mᵢ + bᵢ`. -/
abbrev AllDominatedIncrement (C : TiedListWitnessingChain L) : Prop :=
  C.toTiedListPreChain.AllDominatedIncrement

/-- The finite selection `(b_{ix s})_s` of marks, as a tuple over `A` hosted with a coupled
tuple `x` over `M_δ`. -/
def selectionOver (C : TiedListWitnessingChain L)
    (x : GaloisTypeRep K S W hμ (C.stage ⊤)) (n : ℕ)
    (ix : Fin n → L.δ) : GaloisTypeRep K S W hμ A where
  ν := x.ν
  hν := x.hν
  host := x.host
  incl := SystemArrow.comp (C.into ⊤) x.incl
  incl_arrow := W.comp (C.into ⊤) x.incl (C.into_arrow ⊤) x.incl_arrow
  idx := Σ s : Fin n, L.indexAt (ix s)
  val := fun p => x.incl.mapOcc (C.mark (ix p.1) ⊤ (WithTop.coe_lt_top _) p.2)

/-- Joint of a coupled tuple `x` with a finite selection of marks, over `A`. -/
def jointWith (C : TiedListWitnessingChain L)
    (x : GaloisTypeRep K S W hμ (C.stage ⊤)) (n : ℕ)
    (ix : Fin n → L.δ) : GaloisTypeRep K S W hμ A where
  ν := x.ν
  hν := x.hν
  host := x.host
  incl := SystemArrow.comp (C.into ⊤) x.incl
  incl_arrow := W.comp (C.into ⊤) x.incl (C.into_arrow ⊤) x.incl_arrow
  idx := x.idx ⊕ (Σ s : Fin n, L.indexAt (ix s))
  val := fun
    | Sum.inl k => x.val k
    | Sum.inr p => x.incl.mapOcc (C.mark (ix p.1) ⊤ (WithTop.coe_lt_top _) p.2)

end TiedListWitnessingChain

end
end AEC
