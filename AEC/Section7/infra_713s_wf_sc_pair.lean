module

public import AEC.Section7.infra_713s_wf_defs

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: Lemma 7.11, successor: the finite product rules for the tuple (x, b_i)
- excerpt: aec.tex 3060 "At a successor i + 1, the finite tuple (x, b_i) has product with every finite selection of earlier marks, by the finite product rules."
- note: piece of `infra_713s_wf_sc_prod`; general-scheme counterpart of `infra_711_succ_pair` (level-joint Proposition 6.12 symmetry/associativity: `infra_612s_symm`, `infra_612s_assoc`). Stub (Dec 8).
-/

@[expose] public section

namespace AEC
noncomputable section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- The pair `(x, bᵢ)` as a tuple over `M_δ` hosted with `x` (counterpart of `infra_711_pairUp`). -/
def infra_713s_pairUp {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {A : W.Object μ hμ} {L : TupleList W hμ A} [LinearOrder L.δ]
    (C : General.TiedListPreChain L) (x : TupleOver K S W hμ (C.stage ⊤)) (i0 : L.δ) :
    TupleOver K S W hμ (C.stage ⊤) where
  ν := x.ν
  hν := x.hν
  host := x.host
  incl := x.incl
  incl_arrow := x.incl_arrow
  idx := (C.jointWith x 1 (fun _ => i0)).idx
  val := (C.jointWith x 1 (fun _ => i0)).val

/-- **Lemma 7.11, successor: finite product rules (scheme).** -/
theorem infra_713s_wf_sc_pair (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ] (C : General.TiedListPreChain L),
        C.AllDominatedIncrement →
        ∀ (i0 : L.δ) (j : WithTop L.δ), (i0 : WithTop L.δ) ⋖ j → C.FreeAt i0 →
          ∀ x : TupleOver K S W hμ (C.stage ⊤), Finite x.idx → x.ν = μ → C.prodBelow x j →
            C.prodBelow (infra_713s_pairUp C x i0) (i0 : WithTop L.δ) := by
  sorry

end
end AEC
