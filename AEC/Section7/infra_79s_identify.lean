module

public import AEC.Section7.infra_79s_anchor_transport
public import AEC.Section7.infra_79s_id_section
public import AEC.Section7.infra_79s_id_seq
public import AEC.Section7.infra_79s_id_testing
public import AEC.Section7.infra_79s_galois_trans

/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- source: aec.tex:3026 ("The retained anchors and bounded diagram homogeneity identify its marginal with the original p by an isomorphism A' ≃ X. Transport gives the required object over X.")
- step: The retained anchors and bounded diagram homogeneity identify its marginal with the original p by an isomorphism A' ≃ X.
- note: general-scheme version of `infra_79_identify` / `infra_79_identify_bounded`
  (single-model). The anchors are retained because `A'` contains the image of `X`
  (aec.tex 3015: "choose level-ν subobjects A' ≤ U' of A ≤ U which contain I_p, b in their
  indicated places").
- excerpt: The retained anchors and bounded diagram homogeneity identify its marginal with the original p by an isomorphism A' ≃ X. Transport gives the required object over X.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Theorem 7.9, identification (arbitrary scheme).** Let `bU` over `B` (level `λ`) realize
the tied-free lift along `ι : X → B` of a bounded `p` over `X` (level `ν ≤ λ`, sufficiently
closed), and let `A' ≤ U'` at level `ν` sit in `B ≤ U` with `A' ⊇ ι[X]` and the mark `b'` in
`U'`. Then a structural isomorphism `φ : X ≅ A'` carries `p` to `tp(b'/A')`. -/
theorem infra_79s_identify {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν ≤ l →
      ∀ (X : W.Object ν hν) (p : TupleOver K S W hν X), #p.idx < ν →
      ∀ {B U : W.Object l hl}
        (ι : SystemArrow K S (W.asSystem hν X) (W.asSystem hl B))
        (hι : W.permitted (X := X) (Y := B) ι)
        (f : SystemArrow K S (W.asSystem hl B) (W.asSystem hl U))
        (hf : W.permitted (X := B) (Y := U) f)
        (bU : p.idx → Occurrence K S (W.asSystem hl U)),
        SameGaloisType p ((asTuple f hf bU).restrict ι hι) (Equiv.refl _) (Equiv.refl _) →
        General.IsTiedFreeMixed ι ((asTuple f hf bU).restrict ι hι) (asTuple f hf bU)
          (Equiv.refl _) →
      ∀ {A' U' : W.Object ν hν}
        (toA : SystemArrow K S (W.asSystem hν A') (W.asSystem hl B))
        (toU : SystemArrow K S (W.asSystem hν U') (W.asSystem hl U))
        (incl' : SystemArrow K S (W.asSystem hν A') (W.asSystem hν U')),
        W.permitted (X := A') (Y := B) toA → W.permitted (X := U') (Y := U) toU →
        (hincl' : W.permitted (X := A') (Y := U') incl') →
        (∀ v, (f.onVertex v).comp (toA.onVertex v) = (toU.onVertex v).comp (incl'.onVertex v)) →
      ∀ (b' : p.idx → Occurrence K S (W.asSystem hν U')),
        (∀ k, bU k = ⟨(b' k).1, toU.onVertex (b' k).1 (b' k).2⟩) →
        (∀ v x, ∃ y, toA.onVertex v y = ι.onVertex v x) →
        ∃ (φ : SystemArrow K S (W.asSystem hν X) (W.asSystem hν A'))
          (hφ : W.IsStructIso (X := X) (Y := A') φ),
          SameGaloisType p
            (asTuple (SystemArrow.comp φ incl')
              (W.comp φ incl' (W.structural_iso X A' φ hφ) hincl') b')
            (Equiv.refl _) (Equiv.refl _) := by
  sorry

end
end AEC
