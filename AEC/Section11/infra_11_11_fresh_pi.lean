module

public import AEC.Section11.Claim1111

/-!
- result: Claim 11.11 (Free lifts preserve freshness)
- step: A bounded jointly fresh list is consequently product-independent in the sense of
  Theorem 7.13.
- excerpt: aec.tex 4520 "Claim 11.10 then says that every jointly fresh finite tuple has this
  product type. A bounded jointly fresh list is consequently product-independent in the sense of
  Theorem 7.13." Every finite injective sublist of a jointly fresh list is jointly fresh, so the
  finite clause gives it the product of its singleton types (Definition 7.10).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- A jointly fresh list is product-independent (Definition 7.10, tied) over the base. -/
theorem infra_11_11_fresh_pi (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) {n : ℕ} {L : Set (Finset (Fin n))}
    (T : Set Cardinal.{u}) (hT : Tail W.eligible T)
    (hprod : FiniteFreshProduct K S W (n := n) (L := L) T hT)
    (μ : Cardinal.{u}) (hμ : μ ∈ T) (X Y : W.Object μ (Tail.mem hT hμ))
    (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (hsf : W.permitted (X := X) (Y := Y) sf)
    (GX GY : GeometricSystem K n L) (geo : GeometricArrow K GX GY)
    (FX : SchemeFace W (Tail.mem hT hμ) X GX)
    (FY : SchemeFace W (Tail.mem hT hμ) Y GY) {ι : Type u}
    (labs : ι → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
    (b : ∀ i, (GY.vertex (labs i)).carrier)
    (hX : GX.level = μ) (hY : GY.level = μ)
    (hface : SchemeFacesAgree geo sf FX FY)
    (hfr : JointlyFreshIndexed geo labs hlabs b) :
    General.ProductIndependentTied (freshList sf hsf FY labs hlabs b) := by
  intro m ix hix
  obtain ⟨joint, E, hP, hS⟩ := hprod μ hμ X Y sf hsf GX GY geo FX FY m
    (fun i => labs (ix i)) (fun i => hlabs (ix i)) (fun i => b (ix i)) hX hY hface
    (hfr.comp ix hix)
  exact ⟨joint, E, hP, hS⟩

end
end AEC
