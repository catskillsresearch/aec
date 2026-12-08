module

public import AEC.Section2.OrderPresentation
public import AEC.Section10.MinimalData

/-!
# The pointed order template (Proposition 11.6)

aec.tex 4388: "The order template E gives a presentation in G_L as follows. Choose a fixed initial
order carrying the whole enumeration of M_0."; 4406 "set X_s = E(I_s), using the literal
embeddings supplied by Theorem 2.6 ... The initial order was chosen to contain the supports of the
fixed enumeration of M_0. Its unchanged term pattern carries the same pointed model in every
vertex"; 4428 "the fixed pointed template".

`PointedOrderTemplate D`: an order presentation `E` (Theorem 2.6, `OrderPresentation`) with a fixed
nonempty initial order `J₀` and a pointed strong copy of `M₀` (with its diagram `Δ`) in `E(J₀)`.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder

/-- **The fixed pointed order template** (aec.tex 4388, 4406, 4428): the order template `E` of
Theorem 2.6 and a fixed initial order `J₀` whose presented model `E(J₀)` carries the whole
enumeration of `M₀` as a pointed strong copy. -/
structure PointedOrderTemplate {K : AbstractElementaryClass.{u}} (D : MinimalData K) where
  E : OrderPresentation K
  J₀ : Type u
  order : LinearOrder J₀
  nonempty : Nonempty J₀
  copy : Language.Embedding K.τ D.M0.carrier (@OrderPresentation.obj K E J₀ order nonempty).carrier
  copy_strong : K.Strong copy
  copy_delta : D.Delta _ copy

attribute [instance] PointedOrderTemplate.order PointedOrderTemplate.nonempty

end
end AEC
