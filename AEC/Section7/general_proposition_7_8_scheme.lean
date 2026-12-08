module

public import AEC.Section7.infra_78s_pair
public import AEC.Section7.infra_78s_rename_iso
public import AEC.Section7.infra_79s_mixed_76

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- source: aec.tex Proposition 7.8; Section 7 preamble (aec.tex 2802): "Throughout this section, C
  is a working scheme in the sense of Definition 5.2."
- excerpt: "Let λ be a sufficiently closed eligible level, let X be an object there, and let
  p = tp(b/X) be a finite-tuple type. For every infinite θ < λ there is a same-level extension
  X ≤ U containing a realization of p such that tp(b, c/X) is isolated relative to b for every
  c ∈ U with |c| ≤ θ. More generally the assertion holds for a bounded mark b satisfying
  Definition 7.7, with |b| ≤ θ."
- note: general-scheme version of `proposition_7_8` (single-model, `AEC/Section7/Results.lean`);
  "sufficiently closed" is an eligible subclass of the Convention 5.3 class `T5`, as for
  `general_theorem_7_9_scheme`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Proposition 7.8 (arbitrary working scheme).** -/
theorem general_proposition_7_8_scheme {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ) (p : TupleOver K S W hμ X)
        (θ : Cardinal.{u}), ℵ₀ ≤ θ → θ < μ →
        (Finite p.idx ∨ (#p.idx ≤ θ ∧ General.SatisfiesContinuityTied Cl p)) →
        ∃ (U : W.Object μ hμ)
          (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ U))
          (hf : W.permitted (X := X) (Y := U) f)
          (b : p.idx → Occurrence K S (W.asSystem hμ U)),
          SameGaloisType p (asTuple f hf b) (Equiv.refl _) (Equiv.refl _) ∧
          ∀ {J : Type u} (c : J → Occurrence K S (W.asSystem hμ U)), #J ≤ θ →
            IsRelativelyIsolated (uIdx := p.idx) (cIdx := J)
              (asTuple f hf (seqJoint b c)) (Equiv.refl (p.idx ⊕ J)) := by
  sorry

end
end AEC
