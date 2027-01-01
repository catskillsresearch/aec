module

public import AEC.Section10.ResultsSupport
public import AEC.Section10.infra_10_10_remaining
public import AEC.Section10.infra_10_10_rank
public import AEC.Section10.infra_10_1_remaining
public import AEC.Section10.infra_10_2_base
public import AEC.Section10.infra_10_2_type
public import AEC.Section10.infra_10_2_product
public import AEC.Section10.infra_10_2_delta
public import AEC.Section10.infra_10_4_omit_to_indep
public import AEC.Section10.infra_10_5_omit_union
public import AEC.Section10.infra_10_5_pregeom
public import AEC.Section10.infra_10_5_forces
public import AEC.Section10.infra_10_5_card
public import AEC.Section10.infra_10_5_pres
public import AEC.Section10.infra_10_5_rel_closed
public import AEC.Section10.infra_10_6_scheme
public import AEC.Section10.infra_10_7_st_defs
public import AEC.Section10.infra_10_7_st_testing_level
public import AEC.Section10.infra_10_7_st_uniq_support
public import AEC.Section10.infra_10_6_pB_seed
public import AEC.Section10.infra_10_7_image
public import AEC.Section2.FiniteHull
public import AEC.Section4.StableDiagramConstruction
public import AEC.Section10.infra_10_7_known_product
public import AEC.Section10.infra_10_7_same_type
public import AEC.Section10.infra_10_8_prescription
public import AEC.Section10.infra_10_9_remaining

/-!
# Parent module (assemble + paper goals)

Hole tips are in separate `infra_*.lean` modules. Shared defs/setup live in
`ResultsSupport.lean`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_1_assemble {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f) (hνμ : ν ≤ μ)
    (p : TupleOver K S W hν A) (qB : TupleOver K S W hμ B) (e : p.idx ≃ qB.idx)
    (hsingle : Nonempty (p.idx ≃ PUnit.{u + 1}))
    (hp : ∀ i (x : ((W.asSystem hν A).obj (p.val i).1).carrier),
      p.incl.onVertex (p.val i).1 x ≠ (p.val i).2)
    (seq : ApproximationSequence p) (hlong : seq.τ + ℵ₀ < #seq.κIndex) (hτ : 1 ≤ seq.τ)
    (hfree : General.IsTiedFreeMixed f p qB e) :
    ∀ j (y : ((W.asSystem hμ B).obj (qB.val j).1).carrier),
      qB.incl.onVertex (qB.val j).1 y ≠ (qB.val j).2 := by
  exact infra_10_1_remaining W hW f hf hνμ p qB e hsingle hp seq hlong hτ hfree
/-- **Lemma 10.1** (Preservation of nonalgebraicity). Let `p` be a nonalgebraic singleton type
over an object `A` of a working scheme. Its free lift over an extension `B` is nonalgebraic. The
same holds for a mixed arrow whenever the input arity and the testing bounds lie below the
smaller level.

**Statement (restated Dec 8, interpretation, NOT a repair of the English proof):** `p` is a
singleton type over `A` (level `ν`) whose realization is not in the image of `A`; `qB` over `B`
(level `μ ≥ ν`; `ν = μ` is the one-level case) is its free lift in the sense of Theorem 6.10
(aec.tex 2710 "At every desired query size whose approximation and testing costs are bounded at
the originating level, it is computed by transporting sufficiently long approximations in A ... in
a mixed-level use the costs must remain below the level of A"): `General.IsTiedFreeMixed`
(queries below `ν`) together with a sufficiently long approximation sequence `seq` for `p` whose
query size admits the one test "equality with c" (3988 "Include equality with c among its
tests"). Conclusion: the realization of `qB` is not in the image of `B`. The former statement used
the untied `IsFreeLift`, which is vacuous (`AEC/Audit/FreeFromVacuous.lean`) and made the lemma
false. -/
theorem lemma_10_1 {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f) (hνμ : ν ≤ μ)
    (p : TupleOver K S W hν A) (qB : TupleOver K S W hμ B) (e : p.idx ≃ qB.idx)
    (hsingle : Nonempty (p.idx ≃ PUnit.{u + 1}))
    (hp : ∀ i (x : ((W.asSystem hν A).obj (p.val i).1).carrier),
      p.incl.onVertex (p.val i).1 x ≠ (p.val i).2)
    (seq : ApproximationSequence p) (hlong : seq.τ + ℵ₀ < #seq.κIndex) (hτ : 1 ≤ seq.τ)
    (hfree : General.IsTiedFreeMixed f p qB e) :
    ∀ j (y : ((W.asSystem hμ B).obj (qB.val j).1).carrier),
      qB.incl.onVertex (qB.val j).1 y ≠ (qB.val j).2 :=
  infra_10_1_assemble W hW f hf hνμ p qB e hsingle hp seq hlong hτ hfree
theorem infra_10_9_assemble (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) :
    ∃ lam : Cardinal.{u}, D.lam0 < lam ∧ ls K ≤ lam ∧
      ∀ (A B : PointedModel K D) (f : Language.Embedding K.τ A.M.carrier B.M.carrier),
        K.Strong f → f.comp A.copy = B.copy →
        Model.card A.M = lam → Model.card B.M = lam →
        (∀ y, InPointSet D B.M B.copy y ↔ ∃ x, InPointSet D A.M A.copy x ∧ f x = y) →
        Function.Surjective f := by
  exact infra_10_9_remaining K D hD hD0
/-- **Theorem 10.9** (No proper pair with unchanged points at one level). There is a cardinal
`λ > λ₀` at which no proper strong inclusion of pointed models of size `λ` preserves the
point set.

**Statement change:** the point-set hypothesis is now `P(B) = f[P(A)]`
(`∀ y, y ∈ P(B) ↔ ∃ x ∈ P(A), f x = y`). The original `∀ x, x ∈ P(A) ↔ f x ∈ P(B)` does not
say that the points are unchanged and is refuted in the AEC of all sets
(`AEC.Audit.theorem_10_9_original_false`, `AEC.Audit.corollary_10_10_original_false`).
**Standing hypotheses (grokbot_01):** `[CategoricalUnbounded K]` and the product clauses
`D.ProductAxioms` of Definition 10.3 are now explicit, as in the paper's Section 10 setting. -/
theorem theorem_10_9 (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) :
    ∃ lam : Cardinal.{u}, D.lam0 < lam ∧ ls K ≤ lam ∧
      ∀ (A B : PointedModel K D) (f : Language.Embedding K.τ A.M.carrier B.M.carrier),
        K.Strong f → f.comp A.copy = B.copy →
        Model.card A.M = lam → Model.card B.M = lam →
        (∀ y, InPointSet D B.M B.copy y ↔ ∃ x, InPointSet D A.M A.copy x ∧ f x = y) →
        Function.Surjective f :=
  infra_10_9_assemble K D hD hD0
theorem infra_10_10_assemble (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) :
    ∃ lam : Cardinal.{u}, D.lam0 < lam ∧
      (∀ (A B : PointedModel K D) (f : Language.Embedding K.τ A.M.carrier B.M.carrier),
        K.Strong f → f.comp A.copy = B.copy → lam ≤ Model.card A.M →
        (∀ y, InPointSet D B.M B.copy y ↔ ∃ x, InPointSet D A.M A.copy x ∧ f x = y) →
        Function.Bijective f) ∧
      (∀ M : PointedModel K D, lam < Model.card M.M →
        #{x | InPointSet D M.M M.copy x} = Model.card M.M) ∧
      -- rank clause: "|P(M)| = rk(P(M)) = ‖M‖" (aec.tex 4146)
      ∀ M : PointedModel K D, K.Mem M.M → lam < Model.card M.M → ∀ Q : Set M.M.carrier,
        (∀ F : Set M.M.carrier, F.Finite → F ⊆ Q → pointIndep D M.M M.copy F) →
        {x | InPointSet D M.M M.copy x} = PointClosureOf (pointIndep D M.M M.copy) Q →
        #Q = Model.card M.M := by
  obtain ⟨lam, hlam, h1, h2⟩ := infra_10_10_remaining K D hD hD0 hls0 D.diagramRestricts
  exact ⟨lam, hlam, h1, h2, infra_10_10_rank K D hD hls0 hlam h2⟩
/-- **Corollary 10.10** (No-growth and rank on the entire tail). Above a threshold, a strong
inclusion of pointed models with the same point set is an isomorphism, and a pointed model
larger than the threshold has point-set cardinality equal to its own cardinality.

**Statement change:** the point-set hypothesis is now `P(B) = f[P(A)]`
(`∀ y, y ∈ P(B) ↔ ∃ x ∈ P(A), f x = y`). The original `∀ x, x ∈ P(A) ↔ f x ∈ P(B)` does not
say that the points are unchanged and is refuted in the AEC of all sets
(`AEC.Audit.theorem_10_9_original_false`, `AEC.Audit.corollary_10_10_original_false`).
**Standing hypotheses (grokbot_01):** `[CategoricalUnbounded K]` and the product clauses
`D.ProductAxioms` of Definition 10.3 are now explicit, as in the paper's Section 10 setting.
The level `λ₀` is at least `LS(K)`, so a point in the image of a strong map has a section of
size `λ₀` inside the domain. -/
theorem corollary_10_10 (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) :
    ∃ lam : Cardinal.{u}, D.lam0 < lam ∧
      (∀ (A B : PointedModel K D) (f : Language.Embedding K.τ A.M.carrier B.M.carrier),
        K.Strong f → f.comp A.copy = B.copy → lam ≤ Model.card A.M →
        (∀ y, InPointSet D B.M B.copy y ↔ ∃ x, InPointSet D A.M A.copy x ∧ f x = y) →
        Function.Bijective f) ∧
      (∀ M : PointedModel K D, lam < Model.card M.M →
        #{x | InPointSet D M.M M.copy x} = Model.card M.M) ∧
      -- rank clause: "|P(M)| = rk(P(M)) = ‖M‖" (aec.tex 4146)
      ∀ M : PointedModel K D, K.Mem M.M → lam < Model.card M.M → ∀ Q : Set M.M.carrier,
        (∀ F : Set M.M.carrier, F.Finite → F ⊆ Q → pointIndep D M.M M.copy F) →
        {x | InPointSet D M.M M.copy x} = PointClosureOf (pointIndep D M.M M.copy) Q →
        #Q = Model.card M.M :=
  infra_10_10_assemble K D hD hD0 hls0

end
end AEC
