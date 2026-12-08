module

public import AEC.Section10.infra_10_7_st_defs

/-!
- result: Proposition 10.7 (Change of base for the geometry), converse
- source: aec.tex:4084
- step: local character applies to tp(Z/A_θ) ... x_j has product with Z over M₀.
- excerpt: Since cf(θ) \textgreater{} \textbar Z\textbar, local character applies to $ tp(Z/A_{θ}).$ It is free from some $ A_{i}.$ For a later j \textless{} θ, its restriction to $ A_{j+1}$ is free over $ A_{j},$ so Z and $ x_{j}$ have product over $ A_{j}.$ The type of $ x_{j}$ over $ A_{j}$ is free from $ M_{0}.$ The base-change identity in Proposition 6.12 therefore says that $ x_{j}$ has product with Z over $ M_{0}.$ In particular $ D^{K} (x_{j},$ Z) is determined by $ p_{0}$ and $ tp(Z/M_{0}).$
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Local character for `tp(Z/A_θ)` (`cf θ > |Z|`) and the base change of Proposition 6.12: some
copy `x_j` of the chain of `infra_10_7_st_chain` has product with `Z` over `M₀`. -/
theorem infra_10_7_st_local (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    (B : PointedModel K D) (hB : K.Mem B.M) (hcard : D.lam0 < Model.card B.M)
    (β : Type u) (Z : β → B.M.carrier) (θ : Cardinal.{u}) (hθ : θ.IsRegular) (hZ : #β < θ)
    (hθ0 : θ < D.lam0) (x : θ.ord.ToType → List B.M.carrier)
    (Ns : Model K.τ) (s : Language.Embedding K.τ Ns.carrier B.M.carrier)
    (fs : Language.Embedding K.τ D.M0.carrier Ns.carrier)
    (xN : θ.ord.ToType → List Ns.carrier)
    (A : θ.ord.ToType → Model K.τ) (a : ∀ i, Language.Embedding K.τ (A i).carrier Ns.carrier)
    (fa : ∀ i, Language.Embedding K.τ D.M0.carrier (A i).carrier)
    (Aθ : Model K.τ) (aθ : Language.Embedding K.τ Aθ.carrier Ns.carrier)
    (hNs : K.Mem Ns) (hs : K.Strong s) (hfs : K.Strong fs) (hNsc : Model.card Ns = D.lam0)
    (hsc : ∀ m, s (fs m) = B.copy m) (hsZ : ∀ z, ∃ y, s y = Z z) (hxN : ∀ i, (xN i).map s = x i)
    (hA : ∀ i, K.Mem (A i) ∧ K.Strong (a i) ∧ K.Strong (fa i) ∧ Model.card (A i) = D.lam0)
    (hac : ∀ i m, a i (fa i m) = fs m)
    (hbot : ∀ i, (∀ j, i ≤ j) → Set.range (a i) = Set.range fs)
    (hmono : ∀ i j, i ≤ j → Set.range (a i) ⊆ Set.range (a j))
    (hlim : ∀ j, (∃ i, i < j) → (∀ i, i < j → ∃ k, i < k ∧ k < j) →
      Set.range (a j) = {y | ∃ i, i < j ∧ y ∈ Set.range (a i)})
    (hAθ : K.Mem Aθ) (haθ : K.Strong aθ) (hAθr : Set.range aθ = {y | ∃ i, y ∈ Set.range (a i)})
    (hin : ∀ i j, i < j → ∀ y ∈ xN i, y ∈ Set.range (a j))
    (hfree : ∀ i, IsProductOverModel D (fa i) (a i) (xN i)) :
    ∃ j, HasProductWithOverM0 D B (Language.Embedding.refl K.τ B.M.carrier) (x j) Z := by
  sorry

end
end AEC
