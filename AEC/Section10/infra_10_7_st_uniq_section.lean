module

public import AEC.Section10.infra_10_7_st_uniq_support

/-!
- result: Proposition 10.7 (Change of base for the geometry), converse
- source: aec.tex:4084 (types over M₀ computed in sections, Definition 10.3, aec.tex 4048–4054)
- step: In particular D^K(x_j, Z) is determined by p₀ and tp(Z/M₀).
- note: a product over a λ₀-model is already a product inside any λ₀-section containing the base,
  the list and the witnessing models (aec.tex 4054: "These definitions do not depend on the
  section. Two sections lie in a third section of size λ₀, by the Löwenheim--Skolem axiom and
  coherence. The embeddings into that section preserve their types over M₀").
- excerpt: The base-change identity in Proposition 6.12 therefore says that $ x_{j}$ has product with Z over $ M_{0}.$ In particular $ D^{K} (x_{j},$ Z) is determined by $ p_{0}$ and $ tp(Z/M_{0}).$
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- A product `u` over the λ₀-model `A` in `X` is a product inside a λ₀-section of `X`
containing `A`, `u`, and any further set `Ext` of size at most λ₀. -/
theorem infra_10_7_st_uniq_section (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    (A X : Model K.τ) (fa : Language.Embedding K.τ D.M0.carrier A.carrier)
    (a : Language.Embedding K.τ A.carrier X.carrier) (hA : K.Mem A) (hX : K.Mem X)
    (hfa : K.Strong fa) (ha : K.Strong a) (hAc : Model.card A = D.lam0)
    (u : List X.carrier) (hu : IsProductOverModel D fa a u) (Ext : Set X.carrier)
    (hExt : #Ext ≤ D.lam0) :
    ∃ (S : Model K.τ) (s : Language.Embedding K.τ S.carrier X.carrier)
      (a' : Language.Embedding K.τ A.carrier S.carrier) (u' : List S.carrier),
      K.Mem S ∧ K.Strong s ∧ K.Strong a' ∧ Model.card S = D.lam0 ∧ (∀ x, s (a' x) = a x) ∧
      u'.map s = u ∧ IsProductOverModel D fa a' u' ∧ ∀ y ∈ Ext, ∃ x, s x = y := by
  sorry

end
end AEC
