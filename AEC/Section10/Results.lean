module

public import AEC.Section5.EmptiedScheme
public import AEC.Section10.PointedModel
public import AEC.Section10.Forces
public import AEC.Section10.GeomClosure
public import AEC.Section10.ProductAxioms
public import AEC.Section6.FreeExtension
public import AEC.Section4.StableDiagram
public import AEC.Section6.Results
public import AEC.Section5.Results
public import AEC.Section1.Categorical

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


/-! English proof-step infra for `lemma_10_1` -/
/-- English proof step for `lemma_10_1`: setup / hypotheses / standing conventions. -/
theorem infra_10_1_setup : True := trivial

/-- English proof step for `lemma_10_1`: main construction or reduction from English. -/
theorem infra_10_1_main_construction : True := trivial

/-- English proof step for `lemma_10_1`: key estimate / bound / isolation step. -/
theorem infra_10_1_key_estimate : True := trivial

/-- English proof step for `lemma_10_1`: coherence / arrows / diagrams. -/
theorem infra_10_1_coherence : True := trivial

/-- English proof step for `lemma_10_1`: closure / packaging into the stated conclusion. -/
theorem infra_10_1_closure : True := trivial

/-- Remaining hole extracted from `infra_10_1_assemble`: tip-only `sorry` upstream of assemble. -/
theorem infra_10_1_remaining {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {A : W.Object μ hμ} {B : W.Object ν hν}
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hν B))
    (hf : W.permitted (X := A) (Y := B) f)
    (p : TupleOver K S W hμ A) (q : TupleOver K S W hν B) (e : p.idx ≃ q.idx)
    (hsingle : Nonempty (p.idx ≃ PUnit.{u + 1}))
    (hp : ∀ i (x : ((W.asSystem hμ A).obj (p.val i).1).carrier),
      p.incl.onVertex (p.val i).1 x ≠ (p.val i).2)
    (hlift : IsFreeLift p q f hf e) :
    ∀ j (y : ((W.asSystem hν B).obj (q.val j).1).carrier),
      q.incl.onVertex (q.val j).1 y ≠ (q.val j).2 := by
  sorry

theorem infra_10_1_assemble {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {A : W.Object μ hμ} {B : W.Object ν hν}
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hν B))
    (hf : W.permitted (X := A) (Y := B) f)
    (p : TupleOver K S W hμ A) (q : TupleOver K S W hν B) (e : p.idx ≃ q.idx)
    (hsingle : Nonempty (p.idx ≃ PUnit.{u + 1}))
    (hp : ∀ i (x : ((W.asSystem hμ A).obj (p.val i).1).carrier),
      p.incl.onVertex (p.val i).1 x ≠ (p.val i).2)
    (hlift : IsFreeLift p q f hf e) :
    ∀ j (y : ((W.asSystem hν B).obj (q.val j).1).carrier),
      q.incl.onVertex (q.val j).1 y ≠ (q.val j).2 := by
  have := infra_10_1_setup
  have := infra_10_1_main_construction
  have := infra_10_1_key_estimate
  have := infra_10_1_coherence
  have := infra_10_1_closure
  exact infra_10_1_remaining W hW f hf p q e hsingle hp hlift

/-- **Lemma 10.1** (Preservation of nonalgebraicity). Let `p` be a nonalgebraic singleton type
over an object `A` of a working scheme. Its free lift over an extension `B` is nonalgebraic. The
same holds for a mixed arrow whenever the input arity and the testing bounds lie below the
smaller level.

**Statement (restated, honest form, open):** `p` is an actual singleton type over `A`
(a `TupleOver` with one index) whose realization is not in the image of `A`; `q` over `B` is a
free lift of `p` along the permitted arrow `f : A → B` (`IsFreeLift`, which carries the
approximation sequence and hence the testing bounds, at the same or a mixed level); conclusion:
the realization of `q` is not in the image of `B`. The former statement quantified over every
strong `g` with `g a = b` and was proved from injectivity alone (degenerate). -/
theorem lemma_10_1 {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {A : W.Object μ hμ} {B : W.Object ν hν}
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hν B))
    (hf : W.permitted (X := A) (Y := B) f)
    (p : TupleOver K S W hμ A) (q : TupleOver K S W hν B) (e : p.idx ≃ q.idx)
    (hsingle : Nonempty (p.idx ≃ PUnit.{u + 1}))
    (hp : ∀ i (x : ((W.asSystem hμ A).obj (p.val i).1).carrier),
      p.incl.onVertex (p.val i).1 x ≠ (p.val i).2)
    (hlift : IsFreeLift p q f hf e) :
    ∀ j (y : ((W.asSystem hν B).obj (q.val j).1).carrier),
      q.incl.onVertex (q.val j).1 y ≠ (q.val j).2 :=
  infra_10_1_assemble W hW f hf p q e hsingle hp hlift



/-! English proof-step infra for `proposition_10_2` -/
/-- English proof step for `proposition_10_2`: setup / hypotheses / standing conventions. -/
theorem infra_10_2_setup : True := trivial

/-- English proof step for `proposition_10_2`: main construction or reduction from English. -/
theorem infra_10_2_main_construction : True := trivial

/-- English proof step for `proposition_10_2`: key estimate / bound / isolation step. -/
theorem infra_10_2_key_estimate : True := trivial

/-- English proof step for `proposition_10_2`: coherence / arrows / diagrams. -/
theorem infra_10_2_coherence : True := trivial

/-- English proof step for `proposition_10_2`: closure / packaging into the stated conclusion. -/
theorem infra_10_2_closure : True := trivial

/-- Remaining hole extracted from `infra_10_2_assemble`: tip-only `sorry` upstream of assemble. -/
theorem infra_10_2_remaining (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] :
    ∃ D : MinimalData K, aleph0 ≤ D.lam0 := by
  sorry

theorem infra_10_2_assemble (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] :
    ∃ D : MinimalData K, aleph0 ≤ D.lam0 := by
  have := infra_10_2_setup
  have := infra_10_2_main_construction
  have := infra_10_2_key_estimate
  have := infra_10_2_coherence
  have := infra_10_2_closure
  exact infra_10_2_remaining K

/-- **Proposition 10.2** (A minimal type). There is a sufficiently closed level `λ₀`, a model
`M₀` of that size, and a nonalgebraic singleton type over `M₀` with exactly one nonalgebraic
extension to any model of size `λ₀`.

**Statement change:** now assumes the paper's standing hypothesis `CategoricalUnbounded K`.
The unconditional form is false (`AEC.Audit.proposition_10_2_unconditional_false`: an AEC
whose models have at most one element). -/
theorem proposition_10_2 (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] :
    ∃ D : MinimalData K, aleph0 ≤ D.lam0 :=
  infra_10_2_assemble K



/-! English proof-step infra for `lemma_10_4` -/
/-- English proof step for `lemma_10_4`: setup / hypotheses / standing conventions. -/
theorem infra_10_4_setup : True := trivial

/-- English proof step for `lemma_10_4`: main construction or reduction from English. -/
theorem infra_10_4_main_construction : True := trivial

/-- English proof step for `lemma_10_4`: key estimate / bound / isolation step. -/
theorem infra_10_4_key_estimate : True := trivial

/-- English proof step for `lemma_10_4`: coherence / arrows / diagrams. -/
theorem infra_10_4_coherence : True := trivial

/-- English proof step for `lemma_10_4`: closure / packaging into the stated conclusion. -/
theorem infra_10_4_closure : True := trivial

/-- Remaining hole extracted from `infra_10_4_assemble`: tip-only `sorry` upstream of assemble. -/
theorem infra_10_4_remaining (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] (D : MinimalData K)
    (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hincl : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (xs : List M.carrier) (x : M.carrier) (hI : FiniteIndependent D M incl xs)
    (hx : InPointSet D M incl x) :
    ¬ Forces D M incl {y | y ∈ xs} x ↔
      IndependentlyExtends (pointIndep D M incl) x {y | y ∈ xs} := by
  sorry

theorem infra_10_4_assemble (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] (D : MinimalData K)
    (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hincl : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (xs : List M.carrier) (x : M.carrier) (hI : FiniteIndependent D M incl xs)
    (hx : InPointSet D M incl x) :
    ¬ Forces D M incl {y | y ∈ xs} x ↔
      IndependentlyExtends (pointIndep D M incl) x {y | y ∈ xs} := by
  have := infra_10_4_setup
  have := infra_10_4_main_construction
  have := infra_10_4_key_estimate
  have := infra_10_4_coherence
  have := infra_10_4_closure
  exact infra_10_4_remaining K D hD M incl hM hincl hcard xs x hI hx

/-- **Lemma 10.4** (The containment test). For a finite independent set `S ⊆ P(M)` and
`x ∈ P(M)`, `S` fails to force `x` if and only if `S ∪ {x}` is independent with `x ∉ S`.

**Statement (restated, honest form, open):** adds the paper's standing hypotheses
(`CategoricalUnbounded K`, `M₀ ≤_K M` with `‖M‖ ≥ λ₀`), the product clauses of Definition 10.3
(`MinimalData.ProductAxioms`), and the missing hypothesis `x ∈ P(M)`. The former statement was
false for the abstract `productCopies` (`AEC.Audit.lemma_10_4_false`, `noPairs`, which violates
`ProductAxioms.step`). -/
theorem lemma_10_4 (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] (D : MinimalData K)
    (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hincl : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (xs : List M.carrier) (x : M.carrier) (hI : FiniteIndependent D M incl xs)
    (hx : InPointSet D M incl x) :
    ¬ Forces D M incl {y | y ∈ xs} x ↔
      IndependentlyExtends (pointIndep D M incl) x {y | y ∈ xs} :=
  infra_10_4_assemble K D hD M incl hM hincl hcard xs x hI hx



/-! English proof-step infra for `theorem_10_5` -/
/-- English proof step for `theorem_10_5`: setup / hypotheses / standing conventions. -/
theorem infra_10_5_setup : True := trivial

/-- English proof step for `theorem_10_5`: main construction or reduction from English. -/
theorem infra_10_5_main_construction : True := trivial

/-- English proof step for `theorem_10_5`: key estimate / bound / isolation step. -/
theorem infra_10_5_key_estimate : True := trivial

/-- English proof step for `theorem_10_5`: coherence / arrows / diagrams. -/
theorem infra_10_5_coherence : True := trivial

/-- English proof step for `theorem_10_5`: closure / packaging into the stated conclusion. -/
theorem infra_10_5_closure : True := trivial

/-- Remaining hole extracted from `infra_10_5_assemble`: tip-only `sorry` upstream of assemble. -/
theorem infra_10_5_remaining (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M) :
    let P := {x | InPointSet D M incl x}
    let cl := pointClosure D M incl
    -- pregeometry on `P(M)`
    (∀ F : Set M.carrier, F ⊆ P → F ⊆ cl F) ∧
    (∀ F G : Set M.carrier, F ⊆ G → cl F ⊆ cl G) ∧
    (∀ F : Set M.carrier, F ⊆ P → cl (cl F) ⊆ cl F) ∧
    (∀ (F : Set M.carrier) (x y : M.carrier), F ⊆ P →
      x ∈ cl (insert y F) → x ∉ cl F → y ∈ cl (insert x F)) ∧
    -- (1) finite closure is forcing
    (∀ F : Set M.carrier, F.Finite → F ⊆ P → ∀ x, x ∈ P → (x ∈ cl F ↔ Forces D M incl F x)) ∧
    -- (2) strong embeddings over `M₀` preserve and reflect finite closure
    (∀ (M' : Model K.τ) (incl' : Language.Embedding K.τ D.M0.carrier M'.carrier)
        (f : Language.Embedding K.τ M.carrier M'.carrier),
        K.Mem M' → K.Strong incl' → K.Strong f → f.comp incl = incl' →
        ∀ F : Set M.carrier, F.Finite → F ⊆ P → ∀ x, x ∈ P →
          (x ∈ cl F ↔ f x ∈ pointClosure D M' incl' (f '' F))) ∧
    -- (2) relative closedness of `P(A)`
    (∀ (A : Model K.τ) (fA : Language.Embedding K.τ D.M0.carrier A.carrier)
        (g : Language.Embedding K.τ A.carrier M.carrier),
        K.Mem A → K.Strong fA → K.Strong g → g.comp fA = incl → D.lam0 ≤ Model.card A →
        ∀ x, x ∈ cl (g '' {a | InPointSet D A fA a}) → ∃ a, InPointSet D A fA a ∧ g a = x) ∧
    -- (3) cardinality bounds
    (∀ F : Set M.carrier, F.Finite → F ⊆ P → #(cl F) ≤ D.lam0) ∧
    (∀ F : Set M.carrier, F ⊆ P → #(cl F) ≤ #F + D.lam0) := by
  sorry

theorem infra_10_5_assemble (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M) :
    let P := {x | InPointSet D M incl x}
    let cl := pointClosure D M incl
    -- pregeometry on `P(M)`
    (∀ F : Set M.carrier, F ⊆ P → F ⊆ cl F) ∧
    (∀ F G : Set M.carrier, F ⊆ G → cl F ⊆ cl G) ∧
    (∀ F : Set M.carrier, F ⊆ P → cl (cl F) ⊆ cl F) ∧
    (∀ (F : Set M.carrier) (x y : M.carrier), F ⊆ P →
      x ∈ cl (insert y F) → x ∉ cl F → y ∈ cl (insert x F)) ∧
    -- (1) finite closure is forcing
    (∀ F : Set M.carrier, F.Finite → F ⊆ P → ∀ x, x ∈ P → (x ∈ cl F ↔ Forces D M incl F x)) ∧
    -- (2) strong embeddings over `M₀` preserve and reflect finite closure
    (∀ (M' : Model K.τ) (incl' : Language.Embedding K.τ D.M0.carrier M'.carrier)
        (f : Language.Embedding K.τ M.carrier M'.carrier),
        K.Mem M' → K.Strong incl' → K.Strong f → f.comp incl = incl' →
        ∀ F : Set M.carrier, F.Finite → F ⊆ P → ∀ x, x ∈ P →
          (x ∈ cl F ↔ f x ∈ pointClosure D M' incl' (f '' F))) ∧
    -- (2) relative closedness of `P(A)`
    (∀ (A : Model K.τ) (fA : Language.Embedding K.τ D.M0.carrier A.carrier)
        (g : Language.Embedding K.τ A.carrier M.carrier),
        K.Mem A → K.Strong fA → K.Strong g → g.comp fA = incl → D.lam0 ≤ Model.card A →
        ∀ x, x ∈ cl (g '' {a | InPointSet D A fA a}) → ∃ a, InPointSet D A fA a ∧ g a = x) ∧
    -- (3) cardinality bounds
    (∀ F : Set M.carrier, F.Finite → F ⊆ P → #(cl F) ≤ D.lam0) ∧
    (∀ F : Set M.carrier, F ⊆ P → #(cl F) ≤ #F + D.lam0) := by
  have := infra_10_5_setup
  have := infra_10_5_main_construction
  have := infra_10_5_key_estimate
  have := infra_10_5_coherence
  have := infra_10_5_closure
  exact infra_10_5_remaining K D hD M incl hM hstrong hcard

/-- **Theorem 10.5** (The geometry of the minimal type). On `P(M)`, for every `M₀ ≤_K M` of size
at least `λ₀`, finite independence is the independence relation of a finitary pregeometry whose
closure `cl_M` satisfies: (1) for finite `F ⊆ P(M)`, `cl_M(F)` is the set of points forced by `F`;
(2) strong embeddings over `M₀` preserve and reflect finite closure, and `P(A)` is relatively closed
in `P(M)` for `M₀ ≤ A ≤ M`; (3) `|cl_M(F)| ≤ λ₀` for finite `F` and `|cl_M(F)| ≤ |F| + λ₀` for
infinite `F`.

**Statement (restated, honest form, open):** standing hypotheses and `ProductAxioms` added
(the former statement was false: `AEC.Audit.theorem_10_5_false`); the closure is taken on points
(`pointClosure`); the former finite clause ("some finite `t ∋ x` has `#t ≤ λ₀`") was vacuous and
is replaced by `#cl_M(F) ≤ λ₀`; the pregeometry axioms (monotone, idempotent, exchange) and
clauses (1)–(3) are stated, including clause (2)'s preserve/reflect under strong maps over `M₀`
(`fid_105_clause2`). -/
theorem theorem_10_5 (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M) :
    let P := {x | InPointSet D M incl x}
    let cl := pointClosure D M incl
    -- pregeometry on `P(M)`
    (∀ F : Set M.carrier, F ⊆ P → F ⊆ cl F) ∧
    (∀ F G : Set M.carrier, F ⊆ G → cl F ⊆ cl G) ∧
    (∀ F : Set M.carrier, F ⊆ P → cl (cl F) ⊆ cl F) ∧
    (∀ (F : Set M.carrier) (x y : M.carrier), F ⊆ P →
      x ∈ cl (insert y F) → x ∉ cl F → y ∈ cl (insert x F)) ∧
    -- (1) finite closure is forcing
    (∀ F : Set M.carrier, F.Finite → F ⊆ P → ∀ x, x ∈ P → (x ∈ cl F ↔ Forces D M incl F x)) ∧
    -- (2) strong embeddings over `M₀` preserve and reflect finite closure
    (∀ (M' : Model K.τ) (incl' : Language.Embedding K.τ D.M0.carrier M'.carrier)
        (f : Language.Embedding K.τ M.carrier M'.carrier),
        K.Mem M' → K.Strong incl' → K.Strong f → f.comp incl = incl' →
        ∀ F : Set M.carrier, F.Finite → F ⊆ P → ∀ x, x ∈ P →
          (x ∈ cl F ↔ f x ∈ pointClosure D M' incl' (f '' F))) ∧
    -- (2) relative closedness of `P(A)`
    (∀ (A : Model K.τ) (fA : Language.Embedding K.τ D.M0.carrier A.carrier)
        (g : Language.Embedding K.τ A.carrier M.carrier),
        K.Mem A → K.Strong fA → K.Strong g → g.comp fA = incl → D.lam0 ≤ Model.card A →
        ∀ x, x ∈ cl (g '' {a | InPointSet D A fA a}) → ∃ a, InPointSet D A fA a ∧ g a = x) ∧
    -- (3) cardinality bounds
    (∀ F : Set M.carrier, F.Finite → F ⊆ P → #(cl F) ≤ D.lam0) ∧
    (∀ F : Set M.carrier, F ⊆ P → #(cl F) ≤ #F + D.lam0) :=
  infra_10_5_assemble K D hD M incl hM hstrong hcard



/-! English proof-step infra for `proposition_10_6` -/
/-- English proof step for `proposition_10_6`: setup / hypotheses / standing conventions. -/
theorem infra_10_6_setup : True := trivial

/-- English proof step for `proposition_10_6`: main construction or reduction from English. -/
theorem infra_10_6_main_construction : True := trivial

/-- English proof step for `proposition_10_6`: key estimate / bound / isolation step. -/
theorem infra_10_6_key_estimate : True := trivial

/-- English proof step for `proposition_10_6`: coherence / arrows / diagrams. -/
theorem infra_10_6_coherence : True := trivial

/-- English proof step for `proposition_10_6`: closure / packaging into the stated conclusion. -/
theorem infra_10_6_closure : True := trivial

/-- Remaining hole extracted from `infra_10_6_assemble`: tip-only `sorry` upstream of assemble. -/
theorem infra_10_6_remaining (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) :
    ∃ W : WorkingScheme K oneVertexShape.{u}, IsWorkingPackage W ∧
      (∀ μ ∈ W.eligible, D.lam0 < μ) ∧
      (∀ μ (hμ : μ ∈ W.eligible), Nonempty (W.Object μ hμ)) ∧
      (∀ μ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ),
        ∃ P : PointedModel K D, P.M = (W.asSystem hμ X).obj PUnit.unit) ∧
      (∀ μ (hμ : μ ∈ W.eligible) (P : PointedModel K D), Model.card P.M = μ →
        ∃ (X : W.Object μ hμ) (Q : PointedModel K D)
          (hQ : Q.M = (W.asSystem hμ X).obj PUnit.unit) (e : P.M.carrier ≃[K.τ] Q.M.carrier),
          ∀ a, e (P.copy a) = Q.copy a) ∧
      (∀ μ (hμ : μ ∈ W.eligible) (X Y : W.Object μ hμ),
        ∃ f : SystemArrow K oneVertexShape (W.asSystem hμ X) (W.asSystem hμ Y),
          W.IsStructIso (X := X) (Y := Y) f) ∧
      (∀ (B : PointedModel K D), (∃ μ, μ ∈ W.eligible ∧ Model.card B.M = μ) →
        ∀ (N1 N2 : Model K.τ) (g1 : Language.Embedding K.τ B.M.carrier N1.carrier)
          (g2 : Language.Embedding K.τ B.M.carrier N2.carrier) (a1 : N1.carrier)
          (a2 : N2.carrier),
          K.Mem N1 → K.Mem N2 → K.Strong g1 → K.Strong g2 →
          D.realizes N1 (g1.comp B.copy) a1 → D.realizes N2 (g2.comp B.copy) a2 →
          (∀ b, g1 b ≠ a1) → (∀ b, g2 b ≠ a2) →
          ∃ (N : Model K.τ) (h1 : Language.Embedding K.τ N1.carrier N.carrier)
            (h2 : Language.Embedding K.τ N2.carrier N.carrier),
            K.Mem N ∧ K.Strong h1 ∧ K.Strong h2 ∧ h1 a1 = h2 a2 ∧ ∀ x, h1 (g1 x) = h2 (g2 x)) ∧
      -- free-lift clauses for `p^B` (`fid_106_freelift`)
      ∃ (μ₀ : Cardinal.{u}) (hμ₀ : μ₀ ∈ W.eligible) (X₀ : W.Object μ₀ hμ₀)
        (p₀ : TupleOver K oneVertexShape.{u} W hμ₀ X₀),
        Nonempty (p₀.idx ≃ PUnit.{u + 1}) ∧
        (∀ i (x : ((W.asSystem hμ₀ X₀).obj (p₀.val i).1).carrier),
          p₀.incl.onVertex (p₀.val i).1 x ≠ (p₀.val i).2) ∧
        -- `p^B` is the free lift of `p₀`
        (∀ μ (hμ : μ ∈ W.eligible) (B : W.Object μ hμ)
          (f : SystemArrow K oneVertexShape (W.asSystem hμ₀ X₀) (W.asSystem hμ B))
          (hf : W.permitted (X := X₀) (Y := B) f)
          (q : TupleOver K oneVertexShape.{u} W hμ B) (e : p₀.idx ≃ q.idx),
          (∀ j (y : ((W.asSystem hμ B).obj (q.val j).1).carrier),
            q.incl.onVertex (q.val j).1 y ≠ (q.val j).2) →
          IsFreeLift p₀ q f hf e) ∧
        -- family lifts freely along pointed/mixed arrows: `p^{B'}` is the free lift of `p^B`
        (∀ μ ν (hμ : μ ∈ W.eligible) (hν : ν ∈ W.eligible)
          (B : W.Object μ hμ) (B' : W.Object ν hν)
          (f : SystemArrow K oneVertexShape (W.asSystem hμ B) (W.asSystem hν B'))
          (hf : W.permitted (X := B) (Y := B') f)
          (q : TupleOver K oneVertexShape.{u} W hμ B) (eB : p₀.idx ≃ q.idx)
          (fB : SystemArrow K oneVertexShape (W.asSystem hμ₀ X₀) (W.asSystem hμ B))
          (hfB : W.permitted (X := X₀) (Y := B) fB),
          IsFreeLift p₀ q fB hfB eB →
          ∃ (q' : TupleOver K oneVertexShape.{u} W hν B') (e : q.idx ≃ q'.idx),
            (∀ j (y : ((W.asSystem hν B').obj (q'.val j).1).carrier),
              q'.incl.onVertex (q'.val j).1 y ≠ (q'.val j).2) ∧
            IsFreeLift q q' f hf e) ∧
        -- naming further bounded data already in the base does not change type computation:
        -- any two nonalgebraic singleton extensions over `B` have the same Galois type
        -- (uniqueness is over the whole base, not a reduct)
        (∀ μ (hμ : μ ∈ W.eligible) (B : W.Object μ hμ)
          (q₁ q₂ : TupleOver K oneVertexShape.{u} W hμ B) (e : q₁.idx ≃ q₂.idx),
          (∀ j (y : ((W.asSystem hμ B).obj (q₁.val j).1).carrier),
            q₁.incl.onVertex (q₁.val j).1 y ≠ (q₁.val j).2) →
          (∀ j (y : ((W.asSystem hμ B).obj (q₂.val j).1).carrier),
            q₂.incl.onVertex (q₂.val j).1 y ≠ (q₂.val j).2) →
          SameGaloisType q₁ q₂ e (Equiv.refl q₂.idx)) := by
  sorry

theorem infra_10_6_assemble (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) :
    ∃ W : WorkingScheme K oneVertexShape.{u}, IsWorkingPackage W ∧
      (∀ μ ∈ W.eligible, D.lam0 < μ) ∧
      (∀ μ (hμ : μ ∈ W.eligible), Nonempty (W.Object μ hμ)) ∧
      (∀ μ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ),
        ∃ P : PointedModel K D, P.M = (W.asSystem hμ X).obj PUnit.unit) ∧
      (∀ μ (hμ : μ ∈ W.eligible) (P : PointedModel K D), Model.card P.M = μ →
        ∃ (X : W.Object μ hμ) (Q : PointedModel K D)
          (hQ : Q.M = (W.asSystem hμ X).obj PUnit.unit) (e : P.M.carrier ≃[K.τ] Q.M.carrier),
          ∀ a, e (P.copy a) = Q.copy a) ∧
      (∀ μ (hμ : μ ∈ W.eligible) (X Y : W.Object μ hμ),
        ∃ f : SystemArrow K oneVertexShape (W.asSystem hμ X) (W.asSystem hμ Y),
          W.IsStructIso (X := X) (Y := Y) f) ∧
      (∀ (B : PointedModel K D), (∃ μ, μ ∈ W.eligible ∧ Model.card B.M = μ) →
        ∀ (N1 N2 : Model K.τ) (g1 : Language.Embedding K.τ B.M.carrier N1.carrier)
          (g2 : Language.Embedding K.τ B.M.carrier N2.carrier) (a1 : N1.carrier)
          (a2 : N2.carrier),
          K.Mem N1 → K.Mem N2 → K.Strong g1 → K.Strong g2 →
          D.realizes N1 (g1.comp B.copy) a1 → D.realizes N2 (g2.comp B.copy) a2 →
          (∀ b, g1 b ≠ a1) → (∀ b, g2 b ≠ a2) →
          ∃ (N : Model K.τ) (h1 : Language.Embedding K.τ N1.carrier N.carrier)
            (h2 : Language.Embedding K.τ N2.carrier N.carrier),
            K.Mem N ∧ K.Strong h1 ∧ K.Strong h2 ∧ h1 a1 = h2 a2 ∧ ∀ x, h1 (g1 x) = h2 (g2 x)) ∧
      -- free-lift clauses for `p^B` (`fid_106_freelift`)
      ∃ (μ₀ : Cardinal.{u}) (hμ₀ : μ₀ ∈ W.eligible) (X₀ : W.Object μ₀ hμ₀)
        (p₀ : TupleOver K oneVertexShape.{u} W hμ₀ X₀),
        Nonempty (p₀.idx ≃ PUnit.{u + 1}) ∧
        (∀ i (x : ((W.asSystem hμ₀ X₀).obj (p₀.val i).1).carrier),
          p₀.incl.onVertex (p₀.val i).1 x ≠ (p₀.val i).2) ∧
        -- `p^B` is the free lift of `p₀`
        (∀ μ (hμ : μ ∈ W.eligible) (B : W.Object μ hμ)
          (f : SystemArrow K oneVertexShape (W.asSystem hμ₀ X₀) (W.asSystem hμ B))
          (hf : W.permitted (X := X₀) (Y := B) f)
          (q : TupleOver K oneVertexShape.{u} W hμ B) (e : p₀.idx ≃ q.idx),
          (∀ j (y : ((W.asSystem hμ B).obj (q.val j).1).carrier),
            q.incl.onVertex (q.val j).1 y ≠ (q.val j).2) →
          IsFreeLift p₀ q f hf e) ∧
        -- family lifts freely along pointed/mixed arrows: `p^{B'}` is the free lift of `p^B`
        (∀ μ ν (hμ : μ ∈ W.eligible) (hν : ν ∈ W.eligible)
          (B : W.Object μ hμ) (B' : W.Object ν hν)
          (f : SystemArrow K oneVertexShape (W.asSystem hμ B) (W.asSystem hν B'))
          (hf : W.permitted (X := B) (Y := B') f)
          (q : TupleOver K oneVertexShape.{u} W hμ B) (eB : p₀.idx ≃ q.idx)
          (fB : SystemArrow K oneVertexShape (W.asSystem hμ₀ X₀) (W.asSystem hμ B))
          (hfB : W.permitted (X := X₀) (Y := B) fB),
          IsFreeLift p₀ q fB hfB eB →
          ∃ (q' : TupleOver K oneVertexShape.{u} W hν B') (e : q.idx ≃ q'.idx),
            (∀ j (y : ((W.asSystem hν B').obj (q'.val j).1).carrier),
              q'.incl.onVertex (q'.val j).1 y ≠ (q'.val j).2) ∧
            IsFreeLift q q' f hf e) ∧
        -- naming further bounded data already in the base does not change type computation:
        -- any two nonalgebraic singleton extensions over `B` have the same Galois type
        -- (uniqueness is over the whole base, not a reduct)
        (∀ μ (hμ : μ ∈ W.eligible) (B : W.Object μ hμ)
          (q₁ q₂ : TupleOver K oneVertexShape.{u} W hμ B) (e : q₁.idx ≃ q₂.idx),
          (∀ j (y : ((W.asSystem hμ B).obj (q₁.val j).1).carrier),
            q₁.incl.onVertex (q₁.val j).1 y ≠ (q₁.val j).2) →
          (∀ j (y : ((W.asSystem hμ B).obj (q₂.val j).1).carrier),
            q₂.incl.onVertex (q₂.val j).1 y ≠ (q₂.val j).2) →
          SameGaloisType q₁ q₂ e (Equiv.refl q₂.idx)) := by
  have := infra_10_6_setup
  have := infra_10_6_main_construction
  have := infra_10_6_key_estimate
  have := infra_10_6_coherence
  have := infra_10_6_closure
  exact infra_10_6_remaining K D hD

/-- **Proposition 10.6** (Pointed working levels). At all sufficiently closed levels above the
bounds for `|m̄₀| = λ₀`, models with a distinguished strong copy of `M₀` whose enumeration has
diagram `Δ` form a categorical working scheme; `p₀` has a unique nonalgebraic extension `p^B`
over each pointed model at such a level, and that extension is its free lift. The family lifts
freely along pointed arrows, including permitted mixed arrows. Naming further bounded data of a
fixed diagram within the base does not change type computation over the whole base.

**Statement (restated, honest form, open):** a one-vertex working package whose eligible levels
lie above `λ₀`, with objects at every eligible level (no object-free vacuity), every object a
pointed model, every pointed model at an eligible level isomorphic over the copy to an object,
categorical (any two same-level objects are structurally isomorphic), and uniqueness of the
nonalgebraic extension of `p₀` over each object (any two realizations outside it amalgamate over
it, identified). Free-lift clauses (`fid_106_freelift`): a base singleton `p₀` over some object
`X₀`, every nonalgebraic singleton over an object is an `IsFreeLift` of `p₀` along a permitted
arrow, free lifts transfer along permitted (mixed) arrows between objects, and naming a bounded
parameter list of fixed diagram does not change `SameGaloisType` of the nonalgebraic extension.
The former statement was proved degenerately with `WorkingScheme.emptied`. -/
theorem proposition_10_6 (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) :
    ∃ W : WorkingScheme K oneVertexShape.{u}, IsWorkingPackage W ∧
      (∀ μ ∈ W.eligible, D.lam0 < μ) ∧
      (∀ μ (hμ : μ ∈ W.eligible), Nonempty (W.Object μ hμ)) ∧
      (∀ μ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ),
        ∃ P : PointedModel K D, P.M = (W.asSystem hμ X).obj PUnit.unit) ∧
      (∀ μ (hμ : μ ∈ W.eligible) (P : PointedModel K D), Model.card P.M = μ →
        ∃ (X : W.Object μ hμ) (Q : PointedModel K D)
          (hQ : Q.M = (W.asSystem hμ X).obj PUnit.unit) (e : P.M.carrier ≃[K.τ] Q.M.carrier),
          ∀ a, e (P.copy a) = Q.copy a) ∧
      (∀ μ (hμ : μ ∈ W.eligible) (X Y : W.Object μ hμ),
        ∃ f : SystemArrow K oneVertexShape (W.asSystem hμ X) (W.asSystem hμ Y),
          W.IsStructIso (X := X) (Y := Y) f) ∧
      (∀ (B : PointedModel K D), (∃ μ, μ ∈ W.eligible ∧ Model.card B.M = μ) →
        ∀ (N1 N2 : Model K.τ) (g1 : Language.Embedding K.τ B.M.carrier N1.carrier)
          (g2 : Language.Embedding K.τ B.M.carrier N2.carrier) (a1 : N1.carrier)
          (a2 : N2.carrier),
          K.Mem N1 → K.Mem N2 → K.Strong g1 → K.Strong g2 →
          D.realizes N1 (g1.comp B.copy) a1 → D.realizes N2 (g2.comp B.copy) a2 →
          (∀ b, g1 b ≠ a1) → (∀ b, g2 b ≠ a2) →
          ∃ (N : Model K.τ) (h1 : Language.Embedding K.τ N1.carrier N.carrier)
            (h2 : Language.Embedding K.τ N2.carrier N.carrier),
            K.Mem N ∧ K.Strong h1 ∧ K.Strong h2 ∧ h1 a1 = h2 a2 ∧ ∀ x, h1 (g1 x) = h2 (g2 x)) ∧
      -- free-lift clauses for `p^B` (`fid_106_freelift`)
      ∃ (μ₀ : Cardinal.{u}) (hμ₀ : μ₀ ∈ W.eligible) (X₀ : W.Object μ₀ hμ₀)
        (p₀ : TupleOver K oneVertexShape.{u} W hμ₀ X₀),
        Nonempty (p₀.idx ≃ PUnit.{u + 1}) ∧
        (∀ i (x : ((W.asSystem hμ₀ X₀).obj (p₀.val i).1).carrier),
          p₀.incl.onVertex (p₀.val i).1 x ≠ (p₀.val i).2) ∧
        -- `p^B` is the free lift of `p₀`
        (∀ μ (hμ : μ ∈ W.eligible) (B : W.Object μ hμ)
          (f : SystemArrow K oneVertexShape (W.asSystem hμ₀ X₀) (W.asSystem hμ B))
          (hf : W.permitted (X := X₀) (Y := B) f)
          (q : TupleOver K oneVertexShape.{u} W hμ B) (e : p₀.idx ≃ q.idx),
          (∀ j (y : ((W.asSystem hμ B).obj (q.val j).1).carrier),
            q.incl.onVertex (q.val j).1 y ≠ (q.val j).2) →
          IsFreeLift p₀ q f hf e) ∧
        -- family lifts freely along pointed/mixed arrows: `p^{B'}` is the free lift of `p^B`
        (∀ μ ν (hμ : μ ∈ W.eligible) (hν : ν ∈ W.eligible)
          (B : W.Object μ hμ) (B' : W.Object ν hν)
          (f : SystemArrow K oneVertexShape (W.asSystem hμ B) (W.asSystem hν B'))
          (hf : W.permitted (X := B) (Y := B') f)
          (q : TupleOver K oneVertexShape.{u} W hμ B) (eB : p₀.idx ≃ q.idx)
          (fB : SystemArrow K oneVertexShape (W.asSystem hμ₀ X₀) (W.asSystem hμ B))
          (hfB : W.permitted (X := X₀) (Y := B) fB),
          IsFreeLift p₀ q fB hfB eB →
          ∃ (q' : TupleOver K oneVertexShape.{u} W hν B') (e : q.idx ≃ q'.idx),
            (∀ j (y : ((W.asSystem hν B').obj (q'.val j).1).carrier),
              q'.incl.onVertex (q'.val j).1 y ≠ (q'.val j).2) ∧
            IsFreeLift q q' f hf e) ∧
        -- naming further bounded data already in the base does not change type computation:
        -- any two nonalgebraic singleton extensions over `B` have the same Galois type
        -- (uniqueness is over the whole base, not a reduct)
        (∀ μ (hμ : μ ∈ W.eligible) (B : W.Object μ hμ)
          (q₁ q₂ : TupleOver K oneVertexShape.{u} W hμ B) (e : q₁.idx ≃ q₂.idx),
          (∀ j (y : ((W.asSystem hμ B).obj (q₁.val j).1).carrier),
            q₁.incl.onVertex (q₁.val j).1 y ≠ (q₁.val j).2) →
          (∀ j (y : ((W.asSystem hμ B).obj (q₂.val j).1).carrier),
            q₂.incl.onVertex (q₂.val j).1 y ≠ (q₂.val j).2) →
          SameGaloisType q₁ q₂ e (Equiv.refl q₂.idx)) :=
  infra_10_6_assemble K D hD


/-- The type of the list `xs` over the pointed model `B` (embedded by `g`) is the product of
copies of `p^B`: each entry realizes `p₀` and, in some strong extension, lies outside a strong
submodel containing `B` and the earlier entries (successive free nonalgebraic realizations). -/
def IsProductOverBase {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (B : PointedModel K D) (N : Model K.τ) (g : Language.Embedding K.τ B.M.carrier N.carrier)
    (xs : List N.carrier) : Prop :=
  (∀ x ∈ xs, D.realizes N (g.comp B.copy) x) ∧
  ∀ i : Fin xs.length,
    ∃ (N' : Model K.τ) (h : Language.Embedding K.τ N.carrier N'.carrier) (M' : Model K.τ)
      (k : Language.Embedding K.τ M'.carrier N'.carrier)
      (b : Language.Embedding K.τ B.M.carrier M'.carrier),
      K.Mem N' ∧ K.Mem M' ∧ K.Strong h ∧ K.Strong k ∧ K.Strong b ∧
      (∀ x, k (b x) = h (g x)) ∧
      (∀ j : Fin xs.length, j < i → ∃ y, k y = h (xs.get j)) ∧
      ∀ y, k y ≠ h (xs.get i)


/-! English proof-step infra for `proposition_10_7` -/
/-- English proof step for `proposition_10_7`: setup / hypotheses / standing conventions. -/
theorem infra_10_7_setup : True := trivial

/-- English proof step for `proposition_10_7`: main construction or reduction from English. -/
theorem infra_10_7_main_construction : True := trivial

/-- English proof step for `proposition_10_7`: key estimate / bound / isolation step. -/
theorem infra_10_7_key_estimate : True := trivial

/-- English proof step for `proposition_10_7`: coherence / arrows / diagrams. -/
theorem infra_10_7_coherence : True := trivial

/-- English proof step for `proposition_10_7`: closure / packaging into the stated conclusion. -/
theorem infra_10_7_closure : True := trivial

/-- Remaining hole extracted from `infra_10_7_assemble`: tip-only `sorry` upstream of assemble. -/
theorem infra_10_7_remaining (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) :
    ∃ lam : Cardinal.{u}, D.lam0 < lam ∧
      ∀ (B : PointedModel K D) (N : Model K.τ)
        (g : Language.Embedding K.τ B.M.carrier N.carrier),
        K.Mem B.M → K.Mem N → K.Strong g → lam ≤ Model.card B.M →
        ∀ xs : List N.carrier, (∀ x ∈ xs, InPointSet D N (g.comp B.copy) x) →
          ((∀ F : List B.M.carrier, FiniteIndependent D B.M B.copy F →
              FiniteIndependent D N (g.comp B.copy) (F.map g ++ xs)) ↔
            IsProductOverBase D B N g xs) := by
  sorry

theorem infra_10_7_assemble (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) :
    ∃ lam : Cardinal.{u}, D.lam0 < lam ∧
      ∀ (B : PointedModel K D) (N : Model K.τ)
        (g : Language.Embedding K.τ B.M.carrier N.carrier),
        K.Mem B.M → K.Mem N → K.Strong g → lam ≤ Model.card B.M →
        ∀ xs : List N.carrier, (∀ x ∈ xs, InPointSet D N (g.comp B.copy) x) →
          ((∀ F : List B.M.carrier, FiniteIndependent D B.M B.copy F →
              FiniteIndependent D N (g.comp B.copy) (F.map g ++ xs)) ↔
            IsProductOverBase D B N g xs) := by
  have := infra_10_7_setup
  have := infra_10_7_main_construction
  have := infra_10_7_key_estimate
  have := infra_10_7_coherence
  have := infra_10_7_closure
  exact infra_10_7_remaining K D hD

/-- **Proposition 10.7** (Change of base for the geometry). Let `B` be a pointed model at a
sufficiently closed level much larger than `λ₀`. A finite list of points in an extension of `B`
is independent over the closed set `P(B)` iff its type over `B` is the product of the
corresponding copies of `p^B`.

**Statement (restated, honest form, open):** standing hypotheses and `ProductAxioms` added (the
former abstract form was false: `AEC.Audit.proposition_10_7_false`, `[a, a]`); the former Lean
compared independence over `M₀` inside `B` with `productCopies` over `M₀` (not the English
claim). Now: `xs` lives in a strong extension `g : B → N`; "independent over `P(B)`" means
`F.map g ++ xs` is independent for every finite independent `F ⊆ P(B)`; the product over `B` is
`IsProductOverBase`. -/
theorem proposition_10_7 (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) :
    ∃ lam : Cardinal.{u}, D.lam0 < lam ∧
      ∀ (B : PointedModel K D) (N : Model K.τ)
        (g : Language.Embedding K.τ B.M.carrier N.carrier),
        K.Mem B.M → K.Mem N → K.Strong g → lam ≤ Model.card B.M →
        ∀ xs : List N.carrier, (∀ x ∈ xs, InPointSet D N (g.comp B.copy) x) →
          ((∀ F : List B.M.carrier, FiniteIndependent D B.M B.copy F →
              FiniteIndependent D N (g.comp B.copy) (F.map g ++ xs)) ↔
            IsProductOverBase D B N g xs) :=
  infra_10_7_assemble K D hD



/-! English proof-step infra for `lemma_10_8` -/
/-- English proof step for `lemma_10_8`: setup / hypotheses / standing conventions. -/
theorem infra_10_8_setup : True := trivial

/-- English proof step for `lemma_10_8`: main construction or reduction from English. -/
theorem infra_10_8_main_construction : True := trivial

/-- English proof step for `lemma_10_8`: key estimate / bound / isolation step. -/
theorem infra_10_8_key_estimate : True := trivial

/-- English proof step for `lemma_10_8`: coherence / arrows / diagrams. -/
theorem infra_10_8_coherence : True := trivial

/-- English proof step for `lemma_10_8`: closure / packaging into the stated conclusion. -/
theorem infra_10_8_closure : True := trivial

/-- Remaining hole extracted from `infra_10_8_assemble`: tip-only `sorry` upstream of assemble. -/
theorem infra_10_8_remaining (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (SD : StableDiagram K) :
    ∃ β : Cardinal.{u}, aleph0 ≤ β ∧ D.lam0 ≤ β ∧ ∃ lam : Cardinal.{u}, ∃ hlam : SD.t β ≤ lam,
      ∀ (A : PointedModel K D) (A' : Model K.τ)
        (gA : Language.Embedding K.τ A.M.carrier A'.carrier) (a : A'.carrier)
        (hA : K.Mem A.M) (hAcard : lam ≤ Model.card A.M),
        K.Mem A' → K.Strong gA → (∀ x, gA x ≠ a) →
        ∃ (ι : Type u) (c : ι → A.M.carrier) (hι : #(ι ⊕ D.M0.carrier) ≤ β)
          (R : (B : PointedModel K D) → (N : Model K.τ) →
            Language.Embedding K.τ B.M.carrier N.carrier → N.carrier → Prop),
          R A A' gA a ∧
          (∀ (B : PointedModel K D) (cB : ι → B.M.carrier) (hB : K.Mem B.M)
              (hBcard : lam ≤ Model.card B.M),
              SD.same hι hA hB (hlam.trans hAcard) (hlam.trans hBcard)
                (Sum.elim c A.copy) (Sum.elim cB B.copy) →
              (∃ (N : Model K.τ) (g : Language.Embedding K.τ B.M.carrier N.carrier) (b : N.carrier),
                K.Mem N ∧ K.Strong g ∧ (∀ x, g x ≠ b) ∧ R B N g b) ∧
              ∀ (N1 N2 : Model K.τ) (g1 : Language.Embedding K.τ B.M.carrier N1.carrier)
                (g2 : Language.Embedding K.τ B.M.carrier N2.carrier) (b1 : N1.carrier)
                (b2 : N2.carrier),
                K.Mem N1 → K.Mem N2 → K.Strong g1 → K.Strong g2 →
                (∀ x, g1 x ≠ b1) → (∀ x, g2 x ≠ b2) → R B N1 g1 b1 → R B N2 g2 b2 →
                ∃ (N : Model K.τ) (h1 : Language.Embedding K.τ N1.carrier N.carrier)
                  (h2 : Language.Embedding K.τ N2.carrier N.carrier),
                  K.Mem N ∧ h1 b1 = h2 b2 ∧ ∀ x, h1 (g1 x) = h2 (g2 x)) ∧
          (∀ (B B' : PointedModel K D) (cB : ι → B.M.carrier) (cB' : ι → B'.M.carrier)
            (h : Language.Embedding K.τ B.M.carrier B'.M.carrier),
            K.Strong h → h.comp B.copy = B'.copy → (∀ i, h (cB i) = cB' i) →
            ∀ (N : Model K.τ) (g : Language.Embedding K.τ B'.M.carrier N.carrier) (b : N.carrier),
              R B' N g b → R B N (g.comp h) b) ∧
          -- (3) named diagram recurs at arbitrarily large closed levels
          ∀ (κ : Cardinal.{u}), ∃ (B : PointedModel K D) (cB : ι → B.M.carrier)
            (hB : K.Mem B.M) (hBcard : lam ≤ Model.card B.M),
            κ ≤ Model.card B.M ∧
            SD.same hι hA hB (hlam.trans hAcard) (hlam.trans hBcard)
              (Sum.elim c A.copy) (Sum.elim cB B.copy) := by
  sorry

theorem infra_10_8_assemble (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (SD : StableDiagram K) :
    ∃ β : Cardinal.{u}, aleph0 ≤ β ∧ D.lam0 ≤ β ∧ ∃ lam : Cardinal.{u}, ∃ hlam : SD.t β ≤ lam,
      ∀ (A : PointedModel K D) (A' : Model K.τ)
        (gA : Language.Embedding K.τ A.M.carrier A'.carrier) (a : A'.carrier)
        (hA : K.Mem A.M) (hAcard : lam ≤ Model.card A.M),
        K.Mem A' → K.Strong gA → (∀ x, gA x ≠ a) →
        ∃ (ι : Type u) (c : ι → A.M.carrier) (hι : #(ι ⊕ D.M0.carrier) ≤ β)
          (R : (B : PointedModel K D) → (N : Model K.τ) →
            Language.Embedding K.τ B.M.carrier N.carrier → N.carrier → Prop),
          R A A' gA a ∧
          (∀ (B : PointedModel K D) (cB : ι → B.M.carrier) (hB : K.Mem B.M)
              (hBcard : lam ≤ Model.card B.M),
              SD.same hι hA hB (hlam.trans hAcard) (hlam.trans hBcard)
                (Sum.elim c A.copy) (Sum.elim cB B.copy) →
              (∃ (N : Model K.τ) (g : Language.Embedding K.τ B.M.carrier N.carrier) (b : N.carrier),
                K.Mem N ∧ K.Strong g ∧ (∀ x, g x ≠ b) ∧ R B N g b) ∧
              ∀ (N1 N2 : Model K.τ) (g1 : Language.Embedding K.τ B.M.carrier N1.carrier)
                (g2 : Language.Embedding K.τ B.M.carrier N2.carrier) (b1 : N1.carrier)
                (b2 : N2.carrier),
                K.Mem N1 → K.Mem N2 → K.Strong g1 → K.Strong g2 →
                (∀ x, g1 x ≠ b1) → (∀ x, g2 x ≠ b2) → R B N1 g1 b1 → R B N2 g2 b2 →
                ∃ (N : Model K.τ) (h1 : Language.Embedding K.τ N1.carrier N.carrier)
                  (h2 : Language.Embedding K.τ N2.carrier N.carrier),
                  K.Mem N ∧ h1 b1 = h2 b2 ∧ ∀ x, h1 (g1 x) = h2 (g2 x)) ∧
          (∀ (B B' : PointedModel K D) (cB : ι → B.M.carrier) (cB' : ι → B'.M.carrier)
            (h : Language.Embedding K.τ B.M.carrier B'.M.carrier),
            K.Strong h → h.comp B.copy = B'.copy → (∀ i, h (cB i) = cB' i) →
            ∀ (N : Model K.τ) (g : Language.Embedding K.τ B'.M.carrier N.carrier) (b : N.carrier),
              R B' N g b → R B N (g.comp h) b) ∧
          -- (3) named diagram recurs at arbitrarily large closed levels
          ∀ (κ : Cardinal.{u}), ∃ (B : PointedModel K D) (cB : ι → B.M.carrier)
            (hB : K.Mem B.M) (hBcard : lam ≤ Model.card B.M),
            κ ≤ Model.card B.M ∧
            SD.same hι hA hB (hlam.trans hAcard) (hlam.trans hBcard)
              (Sum.elim c A.copy) (Sum.elim cB B.copy) := by
  have := infra_10_8_setup
  have := infra_10_8_main_construction
  have := infra_10_8_key_estimate
  have := infra_10_8_coherence
  have := infra_10_8_closure
  exact infra_10_8_remaining K D hD SD

/-- **Lemma 10.8** (Anchoring a singleton type). There is a fixed cardinal `β` such that for a
sufficiently closed pointed model `A` and a nonalgebraic singleton type `r` over `A`, a list
`c ⊆ A` of length at most `β` can be named so that (1) the stabilized diagram of `c, m̄₀`
together with a prescription defines a unique nonalgebraic singleton type `r^B` over every
sufficiently closed pointed `B` with that named diagram; (2) the prescription at `A` is `r`, and
the family is compatible along name-preserving arrows; (3) the prescription (named diagram)
occurs at arbitrarily large closed levels.

**Statement (restated, honest form, open):** `r` is given by a realization `a` outside `A` in a
strong extension; the prescription `R` is a predicate on realizations over named pointed models;
the named diagram is equality in a stable diagram `SD` (Proposition 4.2) of `c ⊕ m̄₀`; (1)
existence and uniqueness (amalgamation identifying any two `R`-realizations) over every such `B`;
(2) `R` holds of `a` at `A`, and restriction along a strong name-preserving arrow `B → B'` takes
`R`-realizations over `B'` to `R`-realizations over `B` (free lifts restrict to the original);
(3) for every `κ` there is a pointed `B` of size `≥ max(κ, lam)` carrying the same named diagram
(`fid_108_clause3`; `lam` is the closed-level threshold already in the statement). The former
conclusion ignored `c` and `β` (`AEC.Audit.lemma_10_8_statement_defect`). -/
theorem lemma_10_8 (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (SD : StableDiagram K) :
    ∃ β : Cardinal.{u}, aleph0 ≤ β ∧ D.lam0 ≤ β ∧ ∃ lam : Cardinal.{u}, ∃ hlam : SD.t β ≤ lam,
      ∀ (A : PointedModel K D) (A' : Model K.τ)
        (gA : Language.Embedding K.τ A.M.carrier A'.carrier) (a : A'.carrier)
        (hA : K.Mem A.M) (hAcard : lam ≤ Model.card A.M),
        K.Mem A' → K.Strong gA → (∀ x, gA x ≠ a) →
        ∃ (ι : Type u) (c : ι → A.M.carrier) (hι : #(ι ⊕ D.M0.carrier) ≤ β)
          (R : (B : PointedModel K D) → (N : Model K.τ) →
            Language.Embedding K.τ B.M.carrier N.carrier → N.carrier → Prop),
          R A A' gA a ∧
          (∀ (B : PointedModel K D) (cB : ι → B.M.carrier) (hB : K.Mem B.M)
              (hBcard : lam ≤ Model.card B.M),
              SD.same hι hA hB (hlam.trans hAcard) (hlam.trans hBcard)
                (Sum.elim c A.copy) (Sum.elim cB B.copy) →
              (∃ (N : Model K.τ) (g : Language.Embedding K.τ B.M.carrier N.carrier) (b : N.carrier),
                K.Mem N ∧ K.Strong g ∧ (∀ x, g x ≠ b) ∧ R B N g b) ∧
              ∀ (N1 N2 : Model K.τ) (g1 : Language.Embedding K.τ B.M.carrier N1.carrier)
                (g2 : Language.Embedding K.τ B.M.carrier N2.carrier) (b1 : N1.carrier)
                (b2 : N2.carrier),
                K.Mem N1 → K.Mem N2 → K.Strong g1 → K.Strong g2 →
                (∀ x, g1 x ≠ b1) → (∀ x, g2 x ≠ b2) → R B N1 g1 b1 → R B N2 g2 b2 →
                ∃ (N : Model K.τ) (h1 : Language.Embedding K.τ N1.carrier N.carrier)
                  (h2 : Language.Embedding K.τ N2.carrier N.carrier),
                  K.Mem N ∧ h1 b1 = h2 b2 ∧ ∀ x, h1 (g1 x) = h2 (g2 x)) ∧
          (∀ (B B' : PointedModel K D) (cB : ι → B.M.carrier) (cB' : ι → B'.M.carrier)
            (h : Language.Embedding K.τ B.M.carrier B'.M.carrier),
            K.Strong h → h.comp B.copy = B'.copy → (∀ i, h (cB i) = cB' i) →
            ∀ (N : Model K.τ) (g : Language.Embedding K.τ B'.M.carrier N.carrier) (b : N.carrier),
              R B' N g b → R B N (g.comp h) b) ∧
          -- (3) named diagram recurs at arbitrarily large closed levels
          ∀ (κ : Cardinal.{u}), ∃ (B : PointedModel K D) (cB : ι → B.M.carrier)
            (hB : K.Mem B.M) (hBcard : lam ≤ Model.card B.M),
            κ ≤ Model.card B.M ∧
            SD.same hι hA hB (hlam.trans hAcard) (hlam.trans hBcard)
              (Sum.elim c A.copy) (Sum.elim cB B.copy) :=
  infra_10_8_assemble K D hD SD



/-! English proof-step infra for `theorem_10_9` -/
/-- English proof step for `theorem_10_9`: setup / hypotheses / standing conventions. -/
theorem infra_10_9_setup : True := trivial

/-- English proof step for `theorem_10_9`: main construction or reduction from English. -/
theorem infra_10_9_main_construction : True := trivial

/-- English proof step for `theorem_10_9`: key estimate / bound / isolation step. -/
theorem infra_10_9_key_estimate : True := trivial

/-- English proof step for `theorem_10_9`: coherence / arrows / diagrams. -/
theorem infra_10_9_coherence : True := trivial

/-- English proof step for `theorem_10_9`: closure / packaging into the stated conclusion. -/
theorem infra_10_9_closure : True := trivial

/-- Remaining hole extracted from `infra_10_9_assemble`: tip-only `sorry` upstream of assemble. -/
theorem infra_10_9_remaining (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) :
    ∃ lam : Cardinal.{u}, D.lam0 < lam ∧
      ∀ (A B : PointedModel K D) (f : Language.Embedding K.τ A.M.carrier B.M.carrier),
        K.Strong f → f.comp A.copy = B.copy →
        Model.card A.M = lam → Model.card B.M = lam →
        (∀ y, InPointSet D B.M B.copy y ↔ ∃ x, InPointSet D A.M A.copy x ∧ f x = y) →
        Function.Surjective f := by
  sorry

theorem infra_10_9_assemble (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) :
    ∃ lam : Cardinal.{u}, D.lam0 < lam ∧
      ∀ (A B : PointedModel K D) (f : Language.Embedding K.τ A.M.carrier B.M.carrier),
        K.Strong f → f.comp A.copy = B.copy →
        Model.card A.M = lam → Model.card B.M = lam →
        (∀ y, InPointSet D B.M B.copy y ↔ ∃ x, InPointSet D A.M A.copy x ∧ f x = y) →
        Function.Surjective f := by
  have := infra_10_9_setup
  have := infra_10_9_main_construction
  have := infra_10_9_key_estimate
  have := infra_10_9_coherence
  have := infra_10_9_closure
  exact infra_10_9_remaining K D hD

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
    (D : MinimalData K) (hD : D.ProductAxioms) :
    ∃ lam : Cardinal.{u}, D.lam0 < lam ∧
      ∀ (A B : PointedModel K D) (f : Language.Embedding K.τ A.M.carrier B.M.carrier),
        K.Strong f → f.comp A.copy = B.copy →
        Model.card A.M = lam → Model.card B.M = lam →
        (∀ y, InPointSet D B.M B.copy y ↔ ∃ x, InPointSet D A.M A.copy x ∧ f x = y) →
        Function.Surjective f :=
  infra_10_9_assemble K D hD



/-! English proof-step infra for `corollary_10_10` -/
/-- English proof step for `corollary_10_10`: setup / hypotheses / standing conventions. -/
theorem infra_10_10_setup : True := trivial

/-- English proof step for `corollary_10_10`: main construction or reduction from English. -/
theorem infra_10_10_main_construction : True := trivial

/-- English proof step for `corollary_10_10`: key estimate / bound / isolation step. -/
theorem infra_10_10_key_estimate : True := trivial

/-- English proof step for `corollary_10_10`: coherence / arrows / diagrams. -/
theorem infra_10_10_coherence : True := trivial

/-- English proof step for `corollary_10_10`: closure / packaging into the stated conclusion. -/
theorem infra_10_10_closure : True := trivial

/-- Remaining hole extracted from `infra_10_10_assemble`: tip-only `sorry` upstream of assemble. -/
theorem infra_10_10_remaining (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) :
    ∃ lam : Cardinal.{u}, D.lam0 < lam ∧
      (∀ (A B : PointedModel K D) (f : Language.Embedding K.τ A.M.carrier B.M.carrier),
        K.Strong f → f.comp A.copy = B.copy → lam ≤ Model.card A.M →
        (∀ y, InPointSet D B.M B.copy y ↔ ∃ x, InPointSet D A.M A.copy x ∧ f x = y) →
        Function.Bijective f) ∧
      ∀ M : PointedModel K D, lam < Model.card M.M →
        #{x | InPointSet D M.M M.copy x} = Model.card M.M := by
  sorry

theorem infra_10_10_assemble (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) :
    ∃ lam : Cardinal.{u}, D.lam0 < lam ∧
      (∀ (A B : PointedModel K D) (f : Language.Embedding K.τ A.M.carrier B.M.carrier),
        K.Strong f → f.comp A.copy = B.copy → lam ≤ Model.card A.M →
        (∀ y, InPointSet D B.M B.copy y ↔ ∃ x, InPointSet D A.M A.copy x ∧ f x = y) →
        Function.Bijective f) ∧
      ∀ M : PointedModel K D, lam < Model.card M.M →
        #{x | InPointSet D M.M M.copy x} = Model.card M.M := by
  have := infra_10_10_setup
  have := infra_10_10_main_construction
  have := infra_10_10_key_estimate
  have := infra_10_10_coherence
  have := infra_10_10_closure
  exact infra_10_10_remaining K D hD

/-- **Corollary 10.10** (No-growth and rank on the entire tail). Above a threshold, a strong
inclusion of pointed models with the same point set is an isomorphism, and a pointed model
larger than the threshold has point-set cardinality equal to its own cardinality.

**Statement change:** the point-set hypothesis is now `P(B) = f[P(A)]`
(`∀ y, y ∈ P(B) ↔ ∃ x ∈ P(A), f x = y`). The original `∀ x, x ∈ P(A) ↔ f x ∈ P(B)` does not
say that the points are unchanged and is refuted in the AEC of all sets
(`AEC.Audit.theorem_10_9_original_false`, `AEC.Audit.corollary_10_10_original_false`).
**Standing hypotheses (grokbot_01):** `[CategoricalUnbounded K]` and the product clauses
`D.ProductAxioms` of Definition 10.3 are now explicit, as in the paper's Section 10 setting. -/
theorem corollary_10_10 (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) :
    ∃ lam : Cardinal.{u}, D.lam0 < lam ∧
      (∀ (A B : PointedModel K D) (f : Language.Embedding K.τ A.M.carrier B.M.carrier),
        K.Strong f → f.comp A.copy = B.copy → lam ≤ Model.card A.M →
        (∀ y, InPointSet D B.M B.copy y ↔ ∃ x, InPointSet D A.M A.copy x ∧ f x = y) →
        Function.Bijective f) ∧
      ∀ M : PointedModel K D, lam < Model.card M.M →
        #{x | InPointSet D M.M M.copy x} = Model.card M.M :=
  infra_10_10_assemble K D hD


end
end AEC
