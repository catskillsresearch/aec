module

public import AEC.Section10.ResultsSupport
public import AEC.Section10.infra_10_5_pregeom_ext
public import AEC.Section10.infra_10_5_pregeom_idem
public import AEC.Section10.infra_10_5_exch_finite

/-!
On P(M), for every M₀ ≤_K M of size at least λ₀, the preceding finite independence is the independence relation of a finitary pregeometry.

Monotonicity is proved here. Extensivity, idempotence, and exchange are separate tips.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_5_pregeom_mono (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M) :
    ∀ F G : Set M.carrier, F ⊆ G → pointClosure D M incl F ⊆ pointClosure D M incl G := by
  intro F G hFG x hx
  have hx' : InPointSet D M incl x ∧ InClosure (pointIndep D M incl) F x := by
    simpa [pointClosure] using hx
  have hcl : InClosure (pointIndep D M incl) G x := InClosure.mono hFG hx'.2
  simpa [pointClosure] using And.intro hx'.1 hcl


end
end AEC
