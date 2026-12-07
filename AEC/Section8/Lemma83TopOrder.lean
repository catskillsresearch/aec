module

public import AEC.Section5.SingleModelScheme
public import AEC.Section5.SingleModelPackage
import Mathlib.Tactic.Linter.Style

@[expose] public section

/-!
# Lemma 8.3: a scheme object above any presentation `F(Jp)`

Paper (proof of Lemma 8.3, "Bounded horizontal arity"): "The host-order embedding identifies `u` with
`u_*`": both `Y_H` and the sample's `Y` map strongly into the one presentation `F(J + W)`, and Galois
types are compared there. `SameGaloisType` compares inside a *scheme object* at an eligible level, so the
presentation `F(Jp)` (whose order `Jp` is of arbitrary size) is first placed strongly into a scheme object
at an eligible level `ρ ≥ #Jp` (pad the order: `Jp + lvlOrder ρ`, of size `ρ`).
-/

universe u

open Cardinal FirstOrder

namespace AEC

variable {K : AbstractElementaryClass.{u}}

/-- **(cospan.1) A scheme object above `F(Jp)` (proved).** For every nonempty order `Jp` there are an
eligible level `ρ`, a scheme object `top` at `ρ` and a strong `τ`-embedding `F(Jp) → top`. -/
theorem infra_83_top_of_order (P : SingleModelData K) (Jp : Type u) [LinearOrder Jp] [Nonempty Jp] :
    ∃ (ρ : Cardinal.{u}) (hρ : ρ ∈ P.eligible) (top : P.scheme.Object ρ hρ)
      (φ : Language.Embedding K.τ (P.E.obj Jp).carrier
        ((P.scheme.asSystem hρ top).obj PUnit.unit).carrier), K.Strong φ := by
  obtain ⟨ρ, hge, hρ⟩ := P.exists_ge (#Jp)
  have h0 : ℵ₀ ≤ ρ := SingleModelData.aleph0_le hρ
  let Jp' : Type u := Jp ⊕ₗ lvlOrder ρ
  haveI : Nonempty Jp' := ⟨Sum.inlₗ (Classical.arbitrary Jp)⟩
  let ι : Jp ↪o Jp' := OrderEmbedding.ofStrictMono (fun x => Sum.inlₗ x) (fun a b h => Sum.Lex.inl_lt_inl_iff.2 h)
  have hcard : #Jp' = ρ := by
    show #(Jp ⊕ lvlOrder ρ) = ρ
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, mk_lvlOrder h0]
    exact Cardinal.add_eq_right h0 hge
  have hc : Model.card (P.E.obj Jp') = ρ := SingleModelData.card_obj_eq hρ Jp' hcard
  let top : SMObject K ρ := SMObject.ofModel (P.E.obj Jp') (P.hE _) hc
  let e : (P.E.obj Jp').carrier ≃[K.τ] top.model.carrier :=
    SMObject.ofModelEquiv (P.E.obj Jp') (P.hE _) hc
  refine ⟨ρ, hρ, top, e.toEmbedding.comp (P.E.map ι), ?_⟩
  exact K.strong_trans _ _ (P.E.map_strong ι) (strong_of_equiv K e (P.hE _))

end AEC
