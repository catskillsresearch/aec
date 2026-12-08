module

public import AEC.Section10.infra_10_7_st_uniq_support

/-!
- result: Proposition 10.7 (Change of base for the geometry), converse
- source: aec.tex:4084 (with Proposition 10.2, aec.tex 3988, and Definition 10.3, aec.tex 4048)
- step: In particular D^K(x_j, Z) is determined by p₀ and tp(Z/M₀).
- note: uniqueness of products over one λ₀-model: each entry realizes the unique nonalgebraic
  extension of p₀ over a model containing the base and the earlier entries (Proposition 10.2:
  "over every M₀ ≤_K A ∈ K of size λ₀, there is exactly one nonalgebraic extension of p₀";
  Definition 10.3: "independent if its type over M₀ ... is the product of the corresponding
  copies of p₀"). Two products of the same length over the same λ₀-model have the same type over
  it; computed in λ₀-sections, so amalgamation at the closed level λ₀ applies.
- excerpt: The base-change identity in Proposition 6.12 therefore says that $ x_{j}$ has product with Z over $ M_{0}.$ In particular $ D^{K} (x_{j},$ Z) is determined by $ p_{0}$ and $ tp(Z/M_{0}).$
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Two equally long products of copies of `p₀` over the same λ₀-model `A`, in λ₀-models `X`
and `Y`, amalgamate over `A` with one list sent to the other. -/
theorem infra_10_7_st_uniq_amalg (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    (A X Y : Model K.τ) (fa : Language.Embedding K.τ D.M0.carrier A.carrier)
    (a : Language.Embedding K.τ A.carrier X.carrier) (b : Language.Embedding K.τ A.carrier Y.carrier)
    (hA : K.Mem A) (hX : K.Mem X) (hY : K.Mem Y) (hfa : K.Strong fa) (ha : K.Strong a)
    (hb : K.Strong b) (hAc : Model.card A = D.lam0) (hXc : Model.card X = D.lam0)
    (hYc : Model.card Y = D.lam0) (u : List X.carrier) (w : List Y.carrier)
    (hlen : u.length = w.length) (hu : IsProductOverModel D fa a u)
    (hw : IsProductOverModel D fa b w) :
    ∃ (P : Model K.τ) (p : Language.Embedding K.τ X.carrier P.carrier)
      (q : Language.Embedding K.τ Y.carrier P.carrier),
      K.Mem P ∧ K.Strong p ∧ K.Strong q ∧ Model.card P = D.lam0 ∧ (∀ x, p (a x) = q (b x)) ∧
      u.map p = w.map q := by
  sorry

end
end AEC
