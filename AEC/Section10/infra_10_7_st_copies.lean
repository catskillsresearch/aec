module

public import AEC.Section10.infra_10_7_st_defs

/-!
- result: Proposition 10.7 (Change of base for the geometry), converse
- source: aec.tex:4080
- step: Inside B choose lists x_i, i < θ ... Saturation realizes its joint diagram inside B.
- excerpt: Inside B choose lists $ x_{i}, i \textless$ θ, so that every $ D^{K} (x_{i},$ Z) equals $ D^{K}$ (x, Z) and all the $ x_{i}$ together are independent over $ M_{0}.$ To make the successor choice, include in the bounded match the entire enumeration of $ M_{0},$ Z, and all earlier copies. The original x, being independent over P (B), is independent from those earlier copies. Saturation realizes its joint diagram inside B. Diagram equality is witnessed by an isomorphism, so it preserves every finite independence comparison over $ M_{0}.$ The total parameters at every choice are bounded at the level of B.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Copies of `x` inside `B` by saturation: `θ` lists in `B` with the joint diagram of `x` with
`Z`, all together independent over `M₀`. `B` is an object of the pointed scheme at a closed level
above `λ₀`. -/
theorem infra_10_7_st_copies (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    (W : WorkingScheme K oneVertexShape.{u}) (hW : IsWorkingPackage W)
    (C : PointedCopies D W) (T : Set Cardinal.{u}) (lam : Cardinal.{u})
    (hT : ∀ μ ∈ T, ClosedLevel K (singleModelData_of_categorical K).E (singleModelData_of_categorical K).D (singleModelData_of_categorical K).g μ ∧ D.lam0 < μ) :
    ∀ (B : PointedModel K D) (N : Model K.τ) (g : Language.Embedding K.τ B.M.carrier N.carrier),
      C.IsLargeObject T lam B → K.Mem B.M → K.Mem N → K.Strong g →
      ∀ xs : List N.carrier, (∀ x ∈ xs, InPointSet D N (g.comp B.copy) x) →
        (∀ F : List B.M.carrier, FiniteIndependent D B.M B.copy F →
          FiniteIndependent D N (g.comp B.copy) (F.map g ++ xs)) →
      ∀ (β : Type u) (Z : β → B.M.carrier) (θ : Cardinal.{u}), θ.IsRegular → #β < θ →
        θ < D.lam0 →
        ∃ x : θ.ord.ToType → List B.M.carrier, ∃ hx : ∀ i, (x i).length = xs.length,
          (∀ i, JointAgree (singleModelData_of_categorical K).D (Model.card B.M) ((x i).get ∘ Fin.cast (hx i).symm)
            (xs.get) Z (g ∘ Z)) ∧
          ∀ l : List θ.ord.ToType, l.Nodup →
            FiniteIndependent D B.M B.copy (l.flatMap x) := by
  sorry

end
end AEC
