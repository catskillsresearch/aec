module

public import AEC.Section10.infra_10_7_st_uniq_support

/-!
- result: Proposition 10.7 (Change of base for the geometry), converse
- source: aec.tex:4076 ("A product can be witnessed by successive free realizations in models containing all preceding entries"), with Proposition 10.2 (aec.tex 3988)
- step: In particular D^K(x_j, Z) is determined by p₀ and tp(Z/M₀).
- note: over any λ₀-model containing a copy of M₀ there is a product of n copies of p₀, built by
  n successive nonalgebraic extensions (Proposition 10.2 / `MinimalData.exists_ext`).
- excerpt: A product can be witnessed by successive free realizations in models containing all preceding entries.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Over a λ₀-model `P` with a copy of `M₀`, a product of `n` copies of `p₀` exists in a
λ₀-extension. -/
theorem infra_10_7_st_uniq_fresh (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    (P : Model K.τ) (fP : Language.Embedding K.τ D.M0.carrier P.carrier) (hP : K.Mem P)
    (hfP : K.Strong fP) (hPc : Model.card P = D.lam0) (n : ℕ) :
    ∃ (Q : Model K.τ) (e : Language.Embedding K.τ P.carrier Q.carrier) (w : List Q.carrier),
      K.Mem Q ∧ K.Strong e ∧ Model.card Q = D.lam0 ∧ w.length = n ∧
      IsProductOverModel D fP e w := by
  sorry

end
end AEC
