module

public import AEC.Section7.infra_72_testing_tail

/-!
- result: Corollary 6.7 (realization into a larger level), arbitrary working scheme, fresh strip at the source level
- step: at a sufficiently closed level `ν`, every same-level extension of a well-ordered presentation `G(J)` embeds over `G(J)` into `G(J ⊕ₗ F)`, where `F = ℕ ×ₗ ν` is a fresh convex strip appended after `J`
- excerpt: aec.tex 2761 (Proposition 6.15) "Put A = G(J). Insert into J a fresh convex strip of size µ with countably many disjoint convex substrips, each of size µ, and denote the resulting object by A⁺. Then every same-level extension of A embeds into A⁺ over A. In particular this applies to G = F and to well-ordered presentations."
- note: Interpretation (proof route of Corollary 6.7), not a repair: Proposition 6.15 at the source level `ν` for the strip appended at the end of `J` (the substrips are the fibres `{n} × ν`); used by `infra_67s_amalgam_at_mu` to amalgamate a level-`ν` extension with a presentation suborder of a chart of `N` and to keep that suborder fixed. Proof: `infra_615_stripTower_of_strip` and `general_615_tower_exhaust`, exactly as in the approximate-retraction tail `infra_72_testing_tail`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Well-ordered orders are padded, hence admissible for the padded presentation `F`. -/
instance infra_67s_padded_of_wf (J : Type u) [LinearOrder J] [WellFoundedLT J] :
    Fact (IsPadded J) := ⟨ret_padded J⟩

/-- The order `J` followed by a fresh strip `F`. -/
abbrev stripAppend (J F : Type u) [LinearOrder J] [LinearOrder F] : Type u := J ⊕ₗ F

instance stripAppend_nonempty (J F : Type u) [LinearOrder J] [LinearOrder F] [Nonempty J] :
    Nonempty (stripAppend J F) := ⟨toLex (Sum.inl (Classical.arbitrary J))⟩

/-- The left summand inclusion `J ↪o J ⊕ₗ F`. -/
def stripInl (J F : Type u) [LinearOrder J] [LinearOrder F] : J ↪o stripAppend J F :=
  OrderEmbedding.ofStrictMono (fun x => toLex (Sum.inl x)) (fun _ _ h => Sum.Lex.inl_lt_inl_iff.2 h)

/-- The right summand inclusion `F ↪o J ⊕ₗ F`. -/
def stripInr (J F : Type u) [LinearOrder J] [LinearOrder F] : F ↪o stripAppend J F :=
  OrderEmbedding.ofStrictMono (fun x => toLex (Sum.inr x)) (fun _ _ h => Sum.Lex.inr_lt_inr_iff.2 h)

/-- A level-`ν` order followed by the strip `ℕ ×ₗ ν` still has size `ν`. -/
theorem stripAppend_card {J : Type u} [LinearOrder J] {ν : Cardinal.{u}} (hν : ℵ₀ ≤ ν)
    (hJ : #J = ν) : #(stripAppend J (RetFiber ν)) = ν := by
  change #(J ⊕ RetFiber ν) = ν
  rw [mk_sum, lift_id, lift_id, hJ, freshOrder_card hν, add_eq_self hν]

/-- **Fresh strip at the source level (`infra_67s_strip_embed`).** Proposition 6.15 at a level
`ν` of the testing tail, for the strip `ℕ ×ₗ ν` appended after a well-ordered `J` of size `ν`:
every permitted extension `f : G(J) → B` at level `ν` has a permitted `g : B → G(J ⊕ₗ F)` with
`f ≫ g` the presentation arrow of `J ↪o J ⊕ₗ F`. -/
theorem infra_67s_strip_embed {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {T5 : Set Cardinal.{u}}
    (tail : Infra72TestingTail W T5) {ν : Cardinal.{u}} (hνT : ν ∈ tail.T)
    (hν : ν ∈ W.eligible) (J : Type u) [LinearOrder J] [Nonempty J] [WellFoundedLT J]
    (hJ : #J = ν) (hJp : #(stripAppend J (RetFiber ν)) = ν) (B : W.Object ν hν)
    (f : SystemArrow K S (W.asSystem hν (tail.N.pres hν J hJ)) (W.asSystem hν B))
    (hf : W.permitted (X := tail.N.pres hν J hJ) (Y := B) f) :
    ∃ g : SystemArrow K S (W.asSystem hν B)
        (W.asSystem hν (tail.N.pres hν (stripAppend J (RetFiber ν)) hJp)),
      W.permitted (X := B) (Y := tail.N.pres hν (stripAppend J (RetFiber ν)) hJp) g ∧
      ∀ v x, g.onVertex v (f.onVertex v (tail.N.e hν J hJ v x)) =
        tail.N.e hν (stripAppend J (RetFiber ν)) hJp v
          ((W.template.onOrder (stripInl J (RetFiber ν))).onVertex v x) := by
  sorry

end
end AEC
