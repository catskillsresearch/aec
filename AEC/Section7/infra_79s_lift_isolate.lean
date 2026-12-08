module

public import AEC.Section7.GeneralPackage

/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- source: aec.tex:3217 (Theorem 7.9), proof aec.tex:3008–3011 ("Proof. Write ν for the desired level and fix sufficient bounded anchors I_p ⊆ X for the input marginal. Choose a much larger eligible λ > ν and lift the type to a level-λ base by a presentation arrow. Apply Proposition 7.8 at level λ with θ = ν.")
- step: We obtain a pair A ≤ U of level λ such that every tuple of length at most ν in U, jointly with b, has isolation relative to b over A. The original anchors may be retained in A throughout that construction.
- note: general-scheme version of `infra_79_lift_isolate` / `infra_79_lift_isolate_bounded`
  (single-model). Section 7 preamble (aec.tex 2802): "Throughout this section, C is a working
  scheme in the sense of Definition 5.2." The bounded case is "More generally this holds for a
  bounded marginal satisfying Definition 7.7."
- excerpt: Choose a much larger eligible λ > ν and lift the type to a level-λ base by a presentation arrow. Apply Proposition 7.8 at level λ with θ = ν. We obtain a pair A ≤ U of level λ such that every tuple of length at most ν in U, jointly with b, has isolation relative to b over A.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Theorem 7.9, lift and isolate (arbitrary scheme).** For `ν < λ` sufficiently closed and a
finite (or bounded, Definition 7.7) marginal `p` over `X` at `ν`: a presentation arrow
`ι : X → B` to level `λ`, a same-level extension `B ≤ U` and a realization `bU` of the lift of
`p`, tied-free over `ι[X]`, such that every `tp(bU, c/B)` with `|c| ≤ ν` is isolated relative to
`bU` (Proposition 7.8 at `λ` with `θ = ν`). -/
theorem infra_79s_lift_isolate {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν < l →
      ∀ (X : W.Object ν hν) (p : TupleOver K S W hν X),
        (Finite p.idx ∨ (#p.idx < ν ∧ General.SatisfiesContinuityTied Cl p)) →
        ∃ (B U : W.Object l hl)
          (ι : SystemArrow K S (W.asSystem hν X) (W.asSystem hl B))
          (hι : W.permitted (X := X) (Y := B) ι)
          (f : SystemArrow K S (W.asSystem hl B) (W.asSystem hl U))
          (hf : W.permitted (X := B) (Y := U) f)
          (bU : p.idx → Occurrence K S (W.asSystem hl U)),
          SameGaloisType p ((asTuple f hf bU).restrict ι hι) (Equiv.refl _) (Equiv.refl _) ∧
          General.IsTiedFreeMixed ι ((asTuple f hf bU).restrict ι hι) (asTuple f hf bU)
            (Equiv.refl _) ∧
          ∀ {J : Type u} (c : J → Occurrence K S (W.asSystem hl U)), #J ≤ ν →
            IsRelativelyIsolated (uIdx := p.idx) (cIdx := J)
              (asTuple f hf (seqJoint bU c)) (Equiv.refl (p.idx ⊕ J)) := by
  sorry

end
end AEC
