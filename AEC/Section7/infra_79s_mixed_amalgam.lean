module

public import AEC.Section7.GeneralPackage

/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- step: amalgamation across levels: a level-`a` base with extensions at levels `b, c` amalgamates at any larger level `l`
- excerpt: aec.tex 2643 "At sufficiently closed levels, C has amalgamation."; aec.tex 2916 "The type tp(w/A) is a small-level type, computed by taking a level-ν section containing A and w"; aec.tex 2904 "Type-identifying amalgamation brings W and the actual coupling into a common extension"
- note: piece of `infra_79s_id_testing`. Interpretation: Lean's `SameGaloisType` asks for an amalgam of the whole hosts, so a type over a level-ν base whose hosts sit at a larger level `l` is computed from level-ν sections (2916) only once a level-ν amalgam of the sections is carried back to the hosts. That is amalgamation of the class `C` with the base and the extensions at different sufficiently closed levels; the same-level case is `general_66_amalgamation`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Amalgamation with base and extensions at different sufficiently closed levels. -/
theorem infra_79s_mixed_amalgam {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ a b c l, a ∈ T → b ∈ T → c ∈ T → l ∈ T →
      ∀ (ha : a ∈ W.eligible) (hb : b ∈ W.eligible) (hc : c ∈ W.eligible) (hl : l ∈ W.eligible),
        a ≤ b → a ≤ c → b ≤ l → c ≤ l →
      ∀ (C : W.Object a ha) (B : W.Object b hb) (D : W.Object c hc)
        (f : SystemArrow K S (W.asSystem ha C) (W.asSystem hb B))
        (g : SystemArrow K S (W.asSystem ha C) (W.asSystem hc D)),
        W.permitted (X := C) (Y := B) f → W.permitted (X := C) (Y := D) g →
        ∃ (Z : W.Object l hl) (i : SystemArrow K S (W.asSystem hb B) (W.asSystem hl Z))
          (j : SystemArrow K S (W.asSystem hc D) (W.asSystem hl Z)),
          W.permitted (X := B) (Y := Z) i ∧ W.permitted (X := D) (Y := Z) j ∧
          f.comp i = g.comp j := by
  sorry

end
end AEC
