module

public import AEC.Section7.GeneralPackage

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: each finite sublist of the mark stays tied free at the union of the chain
- excerpt: aec.tex 3077 "Each finite sublist of the fixed mark is a finite tuple. Its actual free evaluations at the proper stages persist at the union by local character and transitivity."
- note: piece of `infra_713s_continuity`; the chain, arrow and lift are those of Definition 7.7
  (`General.SatisfiesContinuityTied`), at every level of the closure tail.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Finite sublists of the mark are tied free over the union of a Definition 7.7 chain. -/
theorem infra_713s_cont_finite {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ],
        General.ProductIndependentTied L → #(Σ i, L.indexAt i) < μ →
      ∀ μ' (hμ' : μ' ∈ W.eligible), μ' ∈ Cl.tail → μ ≤ μ' →
      ∀ (C' : General.SameLevelChain W hμ')
        (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ' (C'.obj 0 C'.hlim.1)))
        (_hg : W.permitted (X := X) (Y := C'.obj 0 C'.hlim.1) g)
        (b : TupleOver K S W hμ' C'.unionObj) (e : L.whole.idx ≃ b.idx),
        b.ν = μ' →
        General.IsTiedFreeMixed g L.whole
          (b.restrict (C'.toUnion 0 C'.hlim.1) (C'.toUnion_arrow 0 C'.hlim.1)) e →
        (∀ (i : Ordinal.{u}) (hi : i < C'.δ),
          General.IsTiedFree (C'.le C'.hlim.1 hi (bot_le : (0 : Ordinal.{u}) ≤ i))
            (b.restrict (C'.toUnion 0 C'.hlim.1) (C'.toUnion_arrow 0 C'.hlim.1))
            (b.restrict (C'.toUnion i hi) (C'.toUnion_arrow i hi)) (Equiv.refl _)) →
        (∀ (ι : Type u) [Finite ι] (ix : ι → b.idx), Function.Injective ix →
          General.IsTiedFree (C'.toUnion 0 C'.hlim.1)
            ((b.restrict (C'.toUnion 0 C'.hlim.1) (C'.toUnion_arrow 0 C'.hlim.1)).reindex ix)
            (b.reindex ix) (Equiv.refl _)) := by
  sorry

end
end AEC
