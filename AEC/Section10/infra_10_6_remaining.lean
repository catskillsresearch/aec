module

public import AEC.Section10.ResultsSupport
public import AEC.Section10.infra_10_6_scheme
public import AEC.Section10.infra_10_6_pB

/-!
# Proposition 10.6

The pointed working scheme, then the free-lift family `pᴮ` on that scheme.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Remaining hole extracted from `infra_10_6_assemble`. -/
theorem infra_10_6_remaining (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) :
    ∃ W : WorkingScheme K oneVertexShape.{u}, IsWorkingPackage W ∧
      (∀ μ ∈ W.eligible, D.lam0 < μ) ∧
      (∀ μ (hμ : μ ∈ W.eligible), Nonempty (W.Object μ hμ)) ∧
      (∀ μ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ),
        ∃ P : PointedModel K D, P.M = (W.asSystem hμ X).obj PUnit.unit) ∧
      (∀ μ (hμ : μ ∈ W.eligible) (P : PointedModel K D), Model.card P.M = μ →
        ∃ (X : W.Object μ hμ) (Q : PointedModel K D)
          (hQ : Q.M = (W.asSystem hμ X).obj PUnit.unit) (e : P.M.carrier ≃[K.τ] Q.M.carrier),
          ∀ a, e (P.copy a) = Q.copy a) ∧
      (∀ μ (hμ : μ ∈ W.eligible) (X Y : W.Object μ hμ),
        ∃ f : SystemArrow K oneVertexShape (W.asSystem hμ X) (W.asSystem hμ Y),
          W.IsStructIso (X := X) (Y := Y) f) ∧
      (∀ (B : PointedModel K D), (∃ μ, μ ∈ W.eligible ∧ Model.card B.M = μ) →
        ∀ (N1 N2 : Model K.τ) (g1 : Language.Embedding K.τ B.M.carrier N1.carrier)
          (g2 : Language.Embedding K.τ B.M.carrier N2.carrier) (a1 : N1.carrier)
          (a2 : N2.carrier),
          K.Mem N1 → K.Mem N2 → K.Strong g1 → K.Strong g2 →
          D.realizes N1 (g1.comp B.copy) a1 → D.realizes N2 (g2.comp B.copy) a2 →
          (∀ b, g1 b ≠ a1) → (∀ b, g2 b ≠ a2) →
          ∃ (N : Model K.τ) (h1 : Language.Embedding K.τ N1.carrier N.carrier)
            (h2 : Language.Embedding K.τ N2.carrier N.carrier),
            K.Mem N ∧ K.Strong h1 ∧ K.Strong h2 ∧ h1 a1 = h2 a2 ∧ ∀ x, h1 (g1 x) = h2 (g2 x)) ∧
      ∃ (μ₀ : Cardinal.{u}) (hμ₀ : μ₀ ∈ W.eligible) (X₀ : W.Object μ₀ hμ₀)
        (p₀ : TupleOver K oneVertexShape.{u} W hμ₀ X₀),
        Nonempty (p₀.idx ≃ PUnit.{u + 1}) ∧
        (∀ i (x : ((W.asSystem hμ₀ X₀).obj (p₀.val i).1).carrier),
          p₀.incl.onVertex (p₀.val i).1 x ≠ (p₀.val i).2) ∧
        (∀ μ (hμ : μ ∈ W.eligible) (B : W.Object μ hμ)
          (f : SystemArrow K oneVertexShape (W.asSystem hμ₀ X₀) (W.asSystem hμ B))
          (hf : W.permitted (X := X₀) (Y := B) f)
          (q : TupleOver K oneVertexShape.{u} W hμ B) (e : p₀.idx ≃ q.idx),
          (∀ j (y : ((W.asSystem hμ B).obj (q.val j).1).carrier),
            q.incl.onVertex (q.val j).1 y ≠ (q.val j).2) →
          IsFreeLift p₀ q f hf e) ∧
        (∀ μ ν (hμ : μ ∈ W.eligible) (hν : ν ∈ W.eligible)
          (B : W.Object μ hμ) (B' : W.Object ν hν)
          (f : SystemArrow K oneVertexShape (W.asSystem hμ B) (W.asSystem hν B'))
          (hf : W.permitted (X := B) (Y := B') f)
          (q : TupleOver K oneVertexShape.{u} W hμ B) (eB : p₀.idx ≃ q.idx)
          (fB : SystemArrow K oneVertexShape (W.asSystem hμ₀ X₀) (W.asSystem hμ B))
          (hfB : W.permitted (X := X₀) (Y := B) fB),
          IsFreeLift p₀ q fB hfB eB →
          ∃ (q' : TupleOver K oneVertexShape.{u} W hν B') (e : q.idx ≃ q'.idx),
            (∀ j (y : ((W.asSystem hν B').obj (q'.val j).1).carrier),
              q'.incl.onVertex (q'.val j).1 y ≠ (q'.val j).2) ∧
            IsFreeLift q q' f hf e) ∧
        (∀ μ (hμ : μ ∈ W.eligible) (B : W.Object μ hμ)
          (q₁ q₂ : TupleOver K oneVertexShape.{u} W hμ B) (e : q₁.idx ≃ q₂.idx),
          (∀ j (y : ((W.asSystem hμ B).obj (q₁.val j).1).carrier),
            q₁.incl.onVertex (q₁.val j).1 y ≠ (q₁.val j).2) →
          (∀ j (y : ((W.asSystem hμ B).obj (q₂.val j).1).carrier),
            q₂.incl.onVertex (q₂.val j).1 y ≠ (q₂.val j).2) →
          SameGaloisType q₁ q₂ e (Equiv.refl q₂.idx)) := by
  obtain ⟨W, hW, hlev, hne, hpt, hcat, hiso, hamalg⟩ := infra_10_6_scheme K D hD
  exact ⟨W, hW, hlev, hne, hpt, hcat, hiso, hamalg, infra_10_6_pB K D hD W hW⟩

end
end AEC
