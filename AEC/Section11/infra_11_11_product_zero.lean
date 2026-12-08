module

public import AEC.Section11.Claim1111

/-!
The empty jointly fresh tuple is the empty product: the identity arrow on the target identifies
the empty tuple with itself.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_11_product_zero (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) {n : ℕ} {L : Set (Finset (Fin n))}
    (T : Set Cardinal.{u}) (hT : Tail W.eligible T)
    (μ : Cardinal.{u}) (hμ : μ ∈ T) (X Y : W.Object μ (Tail.mem hT hμ))
    (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (hsf : W.permitted (X := X) (Y := Y) sf)
    (GX GY : GeometricSystem K n L) (geo : GeometricArrow K GX GY)
    (FX : SchemeFace W (Tail.mem hT hμ) X GX)
    (FY : SchemeFace W (Tail.mem hT hμ) Y GY)
    (k : ℕ) (hk : k = 0) (labs : Fin k → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
    (b : ∀ i, (GY.vertex (labs i)).carrier)
    (_hX : GX.level = μ) (_hY : GY.level = μ)
    (_hface : SchemeFacesAgree geo sf FX FY)
    (_hfr : JointlyFreshIndexed geo labs hlabs b) :
    ∃ (joint : TupleOver K S W (Tail.mem hT hμ) X)
      (E : (Σ i : Fin k, ((freshList sf hsf FY (fun j : ULift.{u} (Fin k) => labs j.down)
          (fun j => hlabs j.down) (fun j => b j.down)).one (ULift.up i)).idx) ≃ joint.idx),
      General.IsFiniteProductTied k (fun i => (freshList sf hsf FY
          (fun j : ULift.{u} (Fin k) => labs j.down) (fun j => hlabs j.down)
          (fun j => b j.down)).one (ULift.up i)) joint E ∧
      SameGaloisType ((freshList sf hsf FY (fun j : ULift.{u} (Fin k) => labs j.down)
          (fun j => hlabs j.down) (fun j => b j.down)).subConcat k ULift.up) joint E
        (Equiv.refl joint.idx) := by
  subst hk
  refine ⟨(freshList sf hsf FY (fun j : ULift.{u} (Fin 0) => labs j.down)
    (fun j => hlabs j.down) (fun j => b j.down)).subConcat 0 ULift.up, Equiv.refl _, ?_,
    SameGaloisType.refl _⟩
  exact ⟨fun p => p.1.elim0⟩

end
end AEC
