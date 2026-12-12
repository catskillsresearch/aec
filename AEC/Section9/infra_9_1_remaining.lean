module

public import AEC.Section9.infra_9_1_above
public import AEC.Section9.infra_9_1_forward

/-!
# Hole tip `infra_9_1_remaining`

Proposition 9.1 on the tail of eligible levels above its threshold. The forward half of clause (1)
is `infra_9_1_forward` (every level); the rest is the open hole `infra_9_1_above`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_9_1_remaining {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K] {S S' : SystemShape.{u}}
    (C : WorkingScheme K S) (D : WorkingScheme K S')
    (hC : IsWorkingPackage C) (hD : IsWorkingPackage D)
    (P : SchemeProjection C D) (hP : P.Comparison) :
    ∃ T, ∃ hT : Tail C.eligible T,
      (∀ μ (hμ : μ ∈ T) (X : C.Object μ (Tail.mem hT hμ))
        (p q : P.RetainedOver (Tail.mem hT hμ) X) (e : p.idx ≃ q.idx), #q.idx < μ →
        (SameGaloisType p.toFull q.toFull e (Equiv.refl _) ↔
          SameGaloisType p.toProj q.toProj e (Equiv.refl _))) ∧
      (∀ μ (hμ : μ ∈ T) (X : C.Object μ (Tail.mem hT hμ))
        (q : TupleOver K S' D (P.levels (Tail.mem hT hμ)) (P.obj X)), #q.idx < μ →
        ∃ (p : P.RetainedOver (Tail.mem hT hμ) X) (e : p.idx ≃ q.idx),
          SameGaloisType p.toProj q e (Equiv.refl _)) ∧
      (∀ μ (hμ : μ ∈ T) ν (hν : ν ∈ T)
        (X : C.Object μ (Tail.mem hT hμ)) (Y : C.Object ν (Tail.mem hT hν))
        (f : SystemArrow K S (C.asSystem _ X) (C.asSystem _ Y))
        (hf : C.permitted (X := X) (Y := Y) f)
        (p : P.RetainedOver (Tail.mem hT hμ) X) (q : P.RetainedOver (Tail.mem hT hν) Y)
        (e : p.idx ≃ q.idx), #q.idx < min μ ν →
        (IsFreeLift p.toFull q.toFull f hf e ↔
          IsFreeLift p.toProj q.toProj (P.arr X Y f hf) (P.arr_permitted X Y f hf) e)) ∧
      (∀ μ (hμ : μ ∈ T) (X : C.Object μ (Tail.mem hT hμ))
        (p q joint : P.RetainedOver (Tail.mem hT hμ) X)
        (e : p.idx ⊕ q.idx ≃ joint.idx), #p.idx < μ → #q.idx < μ →
        (IsProduct p.toFull q.toFull joint.toFull e ↔
          IsProduct p.toProj q.toProj joint.toProj e)) := by
  obtain ⟨T, hT, h1, h2, h3, h4⟩ := infra_9_1_above C D hC hD P hP
  exact ⟨T, hT, fun μ hμ X p q e hq =>
    ⟨infra_9_1_forward P hP X p q e, h1 μ hμ X p q e hq⟩, h2, h3, h4⟩

end
end AEC
