module

public import AEC.Section6.MajorityValue

@[expose] public section

namespace AEC
section

universe u

open Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}

/-- The same tuple, read over the source of an arrow `A → B` by composing inclusions. -/
def TupleOver.restrict {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {A : W.Object μ hμ} {B : W.Object ν hν}
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hν B))
    (hf : W.permitted (X := A) (Y := B) f)
    (q : TupleOver K S W hν B) : TupleOver K S W hμ A where
  ν := q.ν
  hν := q.hν
  host := q.host
  incl := SystemArrow.comp f q.incl
  incl_arrow := W.comp f q.incl hf q.incl_arrow
  idx := q.idx
  val := q.val

/-- Reindex a joint list along an identification of the tuple coordinates. -/
def reindexJoint {pIdx qIdx ι : Type u} {X : SystemObject K S}
    (e : pIdx ≃ qIdx) (xs : pIdx ⊕ ι → Occurrence K S X) :
    qIdx ⊕ ι → Occurrence K S X
  | Sum.inl i => xs (Sum.inl (e.symm i))
  | Sum.inr j => xs (Sum.inr j)

/-- **Theorem 6.10.** `q` over `B` is the free lift of `p` along `A → B` when some
approximation sequence for `p` has a majority value on every query from `B` of size at most
`I.τ`.

The majority answer is the Prop 4.9–reflected joint `eB ∘ qPres` (freeness with identical
params on the majority clause). Same Galois type is Thm 6.6 amalgam via the Lem 6.4 / Prop 4.9
placement root (`infra_610_place_z_as_free_lift`, chart-root tests). -/
def IsFreeLift {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {A : W.Object μ hμ} {B : W.Object ν hν}
    (p : TupleOver K S W hμ A) (q : TupleOver K S W hν B)
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hν B))
    (hf : W.permitted (X := A) (Y := B) f)
    (e : p.idx ≃ q.idx) : Prop :=
  SameGaloisType p (q.restrict f hf) e (Equiv.refl q.idx) ∧
  ∃ I : ApproximationSequence p,
    ∀ {ι : Type u} (Z : ι → Occurrence K S (W.asSystem hν B)),
      #ι ≤ I.τ →
      ∃ (Z0 : ι → Occurrence K S (W.asSystem hμ A))
        (xs : p.idx ⊕ ι → Occurrence K S (W.asSystem q.hν q.host)),
        IsMajorityValue I Z0 q.hν q.host xs

/-- An actual type over `B` is free from `A` when it is the free lift of its restriction to `A`. -/
def IsFreeFrom {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {A : W.Object μ hμ} {B : W.Object ν hν}
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hν B))
    (hf : W.permitted (X := A) (Y := B) f)
    (q : TupleOver K S W hν B) : Prop :=
  ∃ p : TupleOver K S W hμ A, ∃ e : p.idx ≃ q.idx, IsFreeLift p q f hf e

/-- Internal transport of a free lift along a Galois identification of the source tuple.
Not a paper statement. The approximation sequence moves with the type equality. The
conclusion is one `IsFreeLift`, not the marginal instance of Lemma 8.4. -/
theorem infra_freeLift_congr_src
    {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {A : W.Object μ hμ} {B : W.Object ν hν}
    {p p' : TupleOver K S W hμ A} {q : TupleOver K S W hν B}
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hν B))
    (hf : W.permitted (X := A) (Y := B) f)
    (e : p.idx ≃ q.idx) (e' : p.idx ≃ p'.idx)
    (h : IsFreeLift p q f hf e)
    (hs : SameGaloisType p p' e' (Equiv.refl p'.idx)) :
    IsFreeLift p' q f hf (e'.symm.trans e) := by
  sorry

/-- Internal transport of a free lift along a Galois identification of the target tuple,
over the same arrow `A → B`. Not a paper statement. The conclusion is one `IsFreeLift`,
not the marginal instance of Lemma 8.4. -/
theorem infra_freeLift_congr_tgt
    {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {A : W.Object μ hμ} {B : W.Object ν hν}
    {p : TupleOver K S W hμ A} {q q' : TupleOver K S W hν B}
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hν B))
    (hf : W.permitted (X := A) (Y := B) f)
    (e : p.idx ≃ q.idx) (e' : q.idx ≃ q'.idx)
    (h : IsFreeLift p q f hf e)
    (hs : SameGaloisType q q' e' (Equiv.refl q'.idx)) :
    IsFreeLift p q' f hf (e.trans e') := by
  sorry

end
end AEC
