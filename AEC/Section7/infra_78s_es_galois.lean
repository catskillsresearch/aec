module

public import AEC.Section7.infra_72_differing_test
public import AEC.Section7.infra_713s_to_level
public import AEC.Section7.infra_79s_galois_trans
public import AEC.Section6.infra_67s_amalgam_at_mu

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the seed's mark realizes p — a tuple over `X` hosted at the larger level `κ` whose bounded
  diagrams over `X` are those of `p` has the Galois type of `p`
- excerpt: aec.tex 2942 "Extend X by a presentation arrow to a level-κ object X_0, and choose
  Y_0 ≥ X_0 containing a realization b of the free lift of p." and 2710 (Theorem 6.10) "There is a
  specified actual type p_B over B, called its free lift, extending p."
- proof (planned): a level-`λ` copy of the tuple (Definition 5.2(2), mixed downward closure,
  `infra_713s_level_copy`) has the bounded diagrams of `p`, hence its type (the testing theorem,
  `infra_72_differing_test`, aec.tex 2643); the witness of that identification is compressed to
  level `λ` (`infra_79s_compress`) and amalgamated with the large host over the copy at `κ`
  (Corollary 6.7 placement, `infra_67s_amalgam_at_mu`).
- note: piece of `infra_78s_en_seed`. Interpretation (not a repair): "a realization b of the free
  lift of p" is read as `tp(b/X) = p` (the free lift extends p) with `b` hosted at level κ.
  Stub (Dec 8).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Cross-level realization.** At levels `λ < κ` of an eligible subclass, a tuple `r` over a
level-`λ` object `X`, hosted at level `κ`, whose diagrams over queries of size `< λ` agree with
those of `p` (hosted at `λ`), has the Galois type of `p`. -/
theorem infra_78s_es_galois {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ κ, μ ∈ T → κ ∈ T → μ < κ → ∀ (hμ : μ ∈ W.eligible) {X : W.Object μ hμ}
        (p r : TupleOver K S W hμ X) (e : p.idx ≃ r.idx), p.ν = μ → r.ν = κ → #p.idx < μ →
        (∀ {β : Type u} (Z : β → Occurrence K S (W.asSystem hμ X)), #β < μ →
          W.DiagramEq (X := p.host) (Y := r.host) (typeJoint (p := p) Z)
            (alignJoint e.symm (typeJoint (p := r) Z))) →
        SameGaloisType p r e (Equiv.refl _) := by
  sorry

end
end AEC
