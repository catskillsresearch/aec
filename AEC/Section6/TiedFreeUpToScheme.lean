module

public import AEC.Section7.GeneralPackage

/-!
# Tied freeness up to a query bound (any working scheme)

Vocabulary for the any-scheme port of Proposition 6.13 (`infra_613s_local`): `General.IsTiedFree`
restricted to queries of size at most `τ₀` (port of the single-model `IsTiedFreeUpTo`,
`AEC/Section7/TiedLocalCharacter.lean`; body unchanged, `P.scheme ↦ W`).
-/

@[expose] public section

namespace AEC.General

universe u

open Cardinal

variable {K : AbstractElementaryClass.{u}}

/-- Tied freeness for queries of size at most `τ₀`. -/
def IsTiedFreeUpTo
    {S : SystemShape.{u}} {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {A B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
    (q : GaloisTypeRep K S W hμ A)
    (qB : GaloisTypeRep K S W hμ B)
    (eB : q.idx ≃ qB.idx) (τ₀ : Cardinal.{u}) : Prop :=
  ∀ (seq : ApproximationSequence q) {ι : Type u}
    (Z : ι → Occurrence K S (W.asSystem hμ B))
    (Z0 : ι → Occurrence K S (W.asSystem hμ A)),
    seq.τ + ℵ₀ < #(seq.κIndex) →
    #ι ≤ seq.τ → #ι < μ → #ι ≤ τ₀ →
    infra_73_isMove f seq Z Z0 →
    W.DiagramEq (X := q.host) (Y := qB.host)
      (typeJoint (p := q) Z0)
      (infra_612_anchored eB qB.incl qB.val Z)

end AEC.General
