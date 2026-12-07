module

public import AEC.Section11.ResultsSupport

/-!
- result: Proposition 11.7 (Conditional working package)
- source: AEC/Section11/text.md:110
- step: On an unbounded further class of sufficiently closed levels, it satisfies the full working package of Definition 5.2, with its actual system isomorphisms and its arrows from Definition 11.1.
- excerpt: On an unbounded further class of sufficiently closed levels, it satisfies the full working package of Definition 5.2, with its actual system isomorphisms and its arrows from Definition 11.1. The resulting diagrams, saturation, and calculus include mixed arrows between eligible levels, and the output class retains the eligible-subclass hypothesis.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_7_arrows (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L)
    (S : SystemShape.{u}) (V : S.Vertex ≃ Finset (Fin n))
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) :
    ∀ μ ν (hμ : μ ∈ W.eligible) (hν : ν ∈ W.eligible) (X : W.Object μ hμ) (Y : W.Object ν hν)
      (GX GY : GeometricSystem K n L) (PX : GX.IsPointed D) (PY : GY.IsPointed D)
      (FX : SchemeFace W hμ X GX) (FY : SchemeFace W hν Y GY)
      (sf : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν Y)),
      W.permitted (X := X) (Y := Y) sf ↔
        ∃ f : GeometricArrow K GX GY, f.IsPointed PX PY ∧ SchemeFacesAgree f sf FX FY := by
  sorry

end
end AEC
