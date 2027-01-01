module

public import AECAudit.AuditedDefs
public import AEC.Section7.RelativeIsolationTransfer
public import AEC.Section7.IsolationBound
public import AEC.Section7.Primness
public import AEC.Section7.AllDominated
public import AEC.Section7.PrescribedMatch
public import AEC.Section7.ProductIndependent
public import AEC.Section7.ListChain
public import AEC.Section7.TiedListChain
public import AEC.Section7.Lemma711Induction
public import AEC.Section7.Lemma711Successor
public import AEC.Section7.Lemma712Existence
public import AEC.Section7.Lemma712Recursion
public import AEC.Section7.Lemma712Products
public import AEC.Section7.Lemma712Uniqueness
public import AEC.Section7.ProductFreeLevel
public import AEC.Section7.GeneralLevel
public import AEC.Section7.Theorem79
public import AEC.Section7.Theorem79Existence
public import AEC.Section7.RetractionPair
public import AEC.Section7.MixedDescent
public import AEC.Section6.Results
public import AEC.Section7.TiedLocalCharacter
public import AEC.Section6.FreeExtension
public import AEC.Section7.Theorem713Products
public import AEC.Section7.MixedLevel

@[expose] public section

/-!
# Audit: the Lean `IsFreeFrom` / `IsFreeLift` majority clause is vacuous

`IsFreeLift p q f hf e` asks for `SameGaloisType p (q ↾ A)` and an approximation sequence `I`
for `p` such that for every query `Z` from `B` *some* `Z0` from `A` and *some* list `xs` form a
majority value of `I`. Neither `Z0` nor `xs` is tied to `Z` or to `q`, so `Z0 := a constant
query` and `xs := typeJoint Z0` (Definition 6.8's few-exceptions bound) always work.

Consequently `IsFreeFrom f hf q` holds for **every** tuple `q` over `B` as soon as its
restriction to `A` has one approximation sequence (Lemma 6.9 supplies one for small tuples):
`q` is "free from `A`" with witness `q ↾ A` itself. The English notion (`q` is *the* free lift,
the majority answer on each `Z` *is* `q`'s diagram on `Z`) is much stronger. Every Lean result
whose conclusion is only `IsFreeFrom` (e.g. Prop 6.13 local character `infra_613_local`,
`infra_613_continuity`, `infra_611_isFreeFrom`) is therefore weaker than its English statement,
and the Prop 7.8 local-character contradiction cannot be run on it: "free from an earlier stage"
carries no information. `isFreeLift_iff_sameGaloisType_restrict` shows the same for every
working scheme and across levels: with `τ = 0` and an empty index, `IsFreeLift` is equivalent to
its restriction clause. This file is sorry-free.
-/

namespace AEC
namespace Audit

universe u

open Cardinal

variable {K : AbstractElementaryClass.{u}}

/-- **`IsFreeFrom` is vacuous.** Any tuple whose restriction has an approximation sequence is
"free from" the base, along any permitted arrow. -/
theorem isFreeFrom_of_approximationSequence
    {P : SingleModelData K} {μ : Cardinal.{u}} {hμ : μ ∈ P.eligible}
    {A B : P.scheme.Object μ hμ}
    (f : SystemArrow K oneVertexShape (P.scheme.asSystem hμ A) (P.scheme.asSystem hμ B))
    (hf : P.scheme.permitted (X := A) (Y := B) f)
    (q : GaloisTypeRep K oneVertexShape P.scheme hμ B)
    (seq : ApproximationSequence (q.restrict f hf)) :
    IsFreeFrom f hf q := by
  classical
  have hne : Nonempty ((P.scheme.asSystem hμ A).obj PUnit.unit).carrier := by
    have hc : Model.card ((P.scheme.asSystem hμ A).obj PUnit.unit) = μ :=
      P.scheme.vertex_card hμ A PUnit.unit
    have hμ0 : μ ≠ 0 := (aleph0_pos.trans_le (P.aleph0_le hμ)).ne'
    rw [← Cardinal.mk_ne_zero_iff]
    rw [show #((P.scheme.asSystem hμ A).obj PUnit.unit).carrier =
        Model.card ((P.scheme.asSystem hμ A).obj PUnit.unit) from rfl, hc]
    exact hμ0
  refine ⟨q.restrict f hf, Equiv.refl _, SameGaloisType.refl _, seq, ?_⟩
  intro ι Z hι
  let Z0 : ι → Occurrence K oneVertexShape (P.scheme.asSystem hμ A) :=
    fun _ => ⟨PUnit.unit, Classical.choice hne⟩
  exact ⟨Z0, typeJoint (p := q.restrict f hf) Z0, infra_610_majority_eq_type seq Z0 hι⟩

/-- **`IsFreeLift` is only its restriction clause**, in any working scheme and across levels. An
approximation sequence with empty index and `τ = 0` meets the majority clause, which then only
quantifies over the empty query. Thus the former untied free-lift clause in Proposition 9.1 asserted
only that restrictions correspond; Proposition 9.1 now states restriction commutation separately
and uses the tied `General.IsTiedFreeMixed` for free lifts. -/
theorem isFreeLift_iff_sameGaloisType_restrict {S : SystemShape.{u}} {W : WorkingScheme K S}
    {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {A : W.Object μ hμ} {B : W.Object ν hν}
    (p : GaloisTypeRep K S W hμ A) (q : GaloisTypeRep K S W hν B)
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hν B))
    (hf : W.permitted (X := A) (Y := B) f) (e : p.idx ≃ q.idx) :
    IsFreeLift p q f hf e ↔ SameGaloisType p (q.restrict f hf) e (Equiv.refl q.idx) := by
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  have hμ0 : (0 : Cardinal.{u}) < μ := aleph0_pos.trans_le (W.eligible_infinite μ hμ)
  let I : ApproximationSequence p :=
    { τ := 0
      κIndex := PEmpty.{u + 1}
      family := fun i => i.elim
      concat_bounded := by simpa using hμ0
      few_exceptions := fun _ _ => by simp }
  refine ⟨I, fun {ι} Z hι => ?_⟩
  have hιe : IsEmpty ι := Cardinal.mk_eq_zero_iff.mp (nonpos_iff_eq_zero.mp hι)
  refine ⟨fun j => hιe.elim j, Sum.elim (fun i => q.val (e i)) (fun j => hιe.elim j), ?_⟩
  simp [IsMajorityValue, I]

end Audit
end AEC
