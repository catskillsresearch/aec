/-
Standalone extract of one open hole from the Lean formalization of aec.tex.

  GitHub repo : catskillsresearch/aec  (https://github.com/catskillsresearch/aec)
  Target      : AEC.infra_10_8_prescription
  Original    : AEC/Section10/infra_10_8_prescription.lean, line 23
  Snapshot    : commit b8d1cbb43e

Imports only Mathlib. Everything below the import is copied verbatim from the repo,
in dependency order, with the original namespaces, `open`s, `variable`s and universes:
  * 14 repo definitions / structures / instances / abbrevs, with full bodies;
  * 0 repo lemmas, as statements only (proof replaced by `by admit`, marked
    `-- proved in repo: <file>`).
The target theorem is at the end, after the paper excerpt its sorry is about.
Fill the target's `sorry`; keep its statement and all definitions unchanged.
Results the paper's proof cites are included too; see "Cited results and their scope"
just above the target.
-/
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

-- from AEC/Section1/Language.lean
section
namespace AEC
section
universe u

/-- The paper's language `τ`: a set-sized finitary first-order language.
Symbols are mathlib's `FirstOrder.Language`. -/
abbrev Tau := FirstOrder.Language.{u, u}

end
end AEC
end

-- from AEC/Section1/Model.lean
section
namespace AEC
section
universe u
open FirstOrder Cardinal

/-- A `τ`-structure. The paper writes `|M|` for the universe of `M`. -/
structure Model (τ : Tau.{u}) where
  carrier : Type u
  str : τ.Structure carrier

instance (τ : Tau.{u}) (M : Model τ) : τ.Structure M.carrier := M.str

end
end AEC
end

-- from AEC/Section1/Model.lean
section
namespace AEC
section
universe u
open FirstOrder Cardinal
namespace Model
variable {τ : Tau.{u}}

/-- The cardinality `‖M‖`. -/
def card (M : Model τ) : Cardinal.{u} := #M.carrier

end Model
end
end AEC
end

-- from AEC/Section1/OrdinalChain.lean
section
namespace AEC
section
universe u
open FirstOrder

/-- An increasing chain `(Mᵢ : i < δ)` of `τ`-structures, indexed by a nonzero ordinal,
with a transition embedding whenever `i < j`. -/
structure OrdinalChain (τ : Tau.{u}) where
  δ : _root_.Ordinal.{u}
  nonzero : δ ≠ 0
  obj : (i : _root_.Ordinal.{u}) → i < δ → Model τ
  map : (i j : _root_.Ordinal.{u}) → (hi : i < δ) → (hj : j < δ) → i < j →
    Language.Embedding τ (obj i hi).carrier (obj j hj).carrier

/-- Transition embeddings compose along `i < j < k`. -/
def OrdinalChain.map_comp_prop (τ : Tau.{u}) (C : OrdinalChain τ) : Prop :=
  ∀ (i j k : _root_.Ordinal.{u}) (hi : i < C.δ) (hj : j < C.δ) (hk : k < C.δ)
    (hij : i < j) (hjk : j < k),
    Language.Embedding.comp (C.map j k hj hk hjk) (C.map i j hi hj hij) =
      C.map i k hi hk (hij.trans hjk)

end
end AEC
end

-- from AEC/Section1/ChainUnion.lean
section
namespace AEC
section
universe u
open FirstOrder

/-- A union of an ordinal chain: one `τ`-structure, a compatible embedding from each
stage, and a joint cover of the carrier. -/
structure ChainUnion {τ : Tau.{u}} (C : OrdinalChain τ) where
  obj : Model τ
  incl : (i : _root_.Ordinal.{u}) → (hi : i < C.δ) →
    Language.Embedding τ (C.obj i hi).carrier obj.carrier
  compat : ∀ (i j : _root_.Ordinal.{u}) (hi : i < C.δ) (hj : j < C.δ) (hij : i < j),
    Language.Embedding.comp (incl j hj) (C.map i j hi hj hij) = incl i hi
  covers : ∀ x : obj.carrier, ∃ i : _root_.Ordinal.{u}, ∃ hi : i < C.δ,
    ∃ y : (C.obj i hi).carrier, incl i hi y = x

end
end AEC
end

-- from AEC/Section1/AbstractElementaryClass.lean
section
namespace AEC
section
universe u
open FirstOrder Cardinal
open scoped FirstOrder

/-- **Definition 1.1.** An abstract elementary class `K = (𝒞, ≤K)` in a fixed language `τ`.

`Mem` is membership in `𝒞`. `Strong f` means that the `τ`-embedding `f` is a strong
inclusion `M ≤K N`. The fields are isomorphism closure, the partial-order laws,
coherence, ordinal chain unions with the common-upper-bound clause, and a
Löwenheim–Skolem bound. No intersection axiom is included. -/
structure AbstractElementaryClass where
  τ : Tau.{u}
  Mem : Model τ → Prop
  Strong : ∀ {M N : Model τ}, Language.Embedding τ M.carrier N.carrier → Prop
  strong_mem_dom : ∀ {M N : Model τ} (f : Language.Embedding τ M.carrier N.carrier),
    Strong f → Mem M
  strong_mem_cod : ∀ {M N : Model τ} (f : Language.Embedding τ M.carrier N.carrier),
    Strong f → Mem N
  /-- `≤K` is reflexive on `𝒞`. -/
  strong_refl : ∀ M : Model τ, Mem M → Strong (Language.Embedding.refl τ M.carrier)
  /-- `≤K` is transitive. -/
  strong_trans : ∀ {M N P : Model τ}
    (f : Language.Embedding τ M.carrier N.carrier)
    (g : Language.Embedding τ N.carrier P.carrier),
    Strong f → Strong g → Strong (g.comp f)
  /-- `≤K` is antisymmetric: mutually inverse strong embeddings are inverse `τ`-isomorphisms. -/
  strong_antisymm : ∀ {M N : Model τ}
    (f : Language.Embedding τ M.carrier N.carrier)
    (g : Language.Embedding τ N.carrier M.carrier),
    Strong f → Strong g →
    (∀ x, g (f x) = x) → (∀ y, f (g y) = y) →
    ∃ e : M.carrier ≃[τ] N.carrier, e.toEmbedding = f
  /-- `𝒞` is closed under isomorphism. -/
  iso_closed : ∀ {M N : Model τ}, Nonempty (M.carrier ≃[τ] N.carrier) → Mem M → Mem N
  /-- If `f : N ≅ N'` and `M ≤K N`, then `f[M] ≤K N'`. -/
  transport_strong : ∀ {M N N' : Model τ}
    (f : Language.Embedding τ M.carrier N.carrier)
    (e : N.carrier ≃[τ] N'.carrier),
    Strong f → Strong (e.toEmbedding.comp f)
  /-- Coherence: if `M₀ ⊆ M₁` as `τ`-structures and both are strong in `M₂` by commuting
  embeddings, then `M₀ ≤K M₁`. -/
  coherence : ∀ {M₀ M₁ M₂ : Model τ}
    (f₀₁ : Language.Embedding τ M₀.carrier M₁.carrier)
    (f₀₂ : Language.Embedding τ M₀.carrier M₂.carrier)
    (f₁₂ : Language.Embedding τ M₁.carrier M₂.carrier),
    Strong f₀₂ → Strong f₁₂ → f₁₂.comp f₀₁ = f₀₂ → Strong f₀₁
  /-- The union of a coherent strong chain lies in `𝒞`, and each stage is strong in the union. -/
  chain_union : ∀ (C : OrdinalChain τ), OrdinalChain.map_comp_prop τ C →
    (∀ i hi, Mem (C.obj i hi)) →
    (∀ i j hi hj hij, Strong (C.map i j hi hj hij)) →
    ∃ U : ChainUnion C, Mem U.obj ∧ ∀ i hi, Strong (U.incl i hi)
  /-- A strong chain that embeds strongly into `N` has its union strong in `N`. -/
  chain_upper : ∀ (C : OrdinalChain τ) (U : ChainUnion C) (N : Model τ)
    (g : ∀ i (hi : i < C.δ), Language.Embedding τ (C.obj i hi).carrier N.carrier),
    OrdinalChain.map_comp_prop τ C →
    (∀ i hi, Mem (C.obj i hi)) →
    (∀ i j hi hj hij, Strong (C.map i j hi hj hij)) →
    (∀ i hi, Strong (U.incl i hi)) →
    Mem N →
    (∀ i hi, Strong (g i hi)) →
    (∀ i j hi hj hij, (g j hj).comp (C.map i j hi hj hij) = g i hi) →
    ∃ f : Language.Embedding τ U.obj.carrier N.carrier,
      Strong f ∧ ∀ i hi, f.comp (U.incl i hi) = g i hi
  /-- Some Löwenheim–Skolem bound `ℓ ≥ |τ| + ℵ₀`. -/
  lsBound : Cardinal.{u}
  lsBound_infinite : aleph0 ≤ lsBound
  lsBound_language : τ.card + aleph0 ≤ lsBound
  ls_axiom : ∀ (M : Model τ), Mem M → ∀ A : Set M.carrier,
    ∃ N : Model τ, ∃ f : Language.Embedding τ N.carrier M.carrier,
      Mem N ∧ Strong f ∧ (∀ a ∈ A, ∃ n, f n = a) ∧
      Model.card N ≤ mk A + lsBound

end
end AEC
end

-- from AEC/Section1/Categorical.lean
section
namespace AEC
section
universe u
open FirstOrder Cardinal

/-- `K` is categorical in `κ` when it has a model of cardinality `κ` and any two
models of that cardinality are isomorphic. -/
class Categorical (K : AbstractElementaryClass.{u}) (κ : Cardinal.{u}) : Prop where
  exists_model : ∃ M : Model K.τ, K.Mem M ∧ Model.card M = κ
  unique_model : ∀ M N : Model K.τ, K.Mem M → K.Mem N →
    Model.card M = κ → Model.card N = κ → Nonempty (M.carrier ≃[K.τ] N.carrier)

end
end AEC
end

-- from AEC/Section1/UnboundedCategoricity.lean
section
namespace AEC
section
universe u
open Cardinal

/-- Categoricity in unboundedly many cardinals: above every cardinal there is a
larger categoricity cardinal. -/
class CategoricalUnbounded (K : AbstractElementaryClass.{u}) : Prop where
  unbounded : ∀ κ : Cardinal.{u}, ∃ μ : Cardinal.{u}, κ ≤ μ ∧ Categorical K μ

end
end AEC
end

-- from AEC/Section10/MinimalData.lean
section
namespace AEC
section
universe u
open FirstOrder Cardinal

/-- **Proposition 10.2** and **Definition 10.3.** The chosen minimal type: a model `M₀` of size
`λ₀` and a nonalgebraic singleton type `p₀` over it with exactly one nonalgebraic extension to
any model of size `λ₀`. `realizes` is membership in `P`, read in the model where the point lives.
`productCopies` is a finite product of copies of `p₀`. -/
structure MinimalData (K : AbstractElementaryClass.{u}) where
  lam0 : Cardinal.{u}
  M0 : Model K.τ
  inM0 : K.Mem M0
  card_eq : Model.card M0 = lam0
  realizes : (M : Model K.τ) → Language.Embedding K.τ M0.carrier M.carrier → M.carrier → Prop
  productCopies : (M : Model K.τ) → Language.Embedding K.τ M0.carrier M.carrier →
    List M.carrier → Prop
  nonalgebraic : ∀ a : M0.carrier, ¬ realizes M0 (Language.Embedding.refl K.τ M0.carrier) a
  singleton : ∀ (M : Model K.τ) (f : Language.Embedding K.τ M0.carrier M.carrier) (a : M.carrier),
    productCopies M f [a] ↔ realizes M f a
  empty : ∀ (M : Model K.τ) (f : Language.Embedding K.τ M0.carrier M.carrier),
    productCopies M f []
  exists_ext : ∀ (A : Model K.τ) (f : Language.Embedding K.τ M0.carrier A.carrier),
    K.Mem A → K.Strong f → Model.card A = lam0 →
    ∃ (N : Model K.τ) (g : Language.Embedding K.τ A.carrier N.carrier) (a : N.carrier),
      K.Mem N ∧ K.Strong g ∧ Model.card N = lam0 ∧ realizes N (g.comp f) a ∧ ∀ b, g b ≠ a
  unique_ext : ∀ (A : Model K.τ) (f : Language.Embedding K.τ M0.carrier A.carrier)
    (N1 N2 : Model K.τ)
    (g1 : Language.Embedding K.τ A.carrier N1.carrier)
    (g2 : Language.Embedding K.τ A.carrier N2.carrier)
    (a1 : N1.carrier) (a2 : N2.carrier),
    K.Mem A → K.Strong f → Model.card A = lam0 →
    K.Mem N1 → K.Mem N2 → K.Strong g1 → K.Strong g2 →
    realizes N1 (g1.comp f) a1 → realizes N2 (g2.comp f) a2 →
    (∀ b, g1 b ≠ a1) → (∀ b, g2 b ≠ a2) →
    ∃ (N : Model K.τ) (h1 : Language.Embedding K.τ N1.carrier N.carrier)
      (h2 : Language.Embedding K.τ N2.carrier N.carrier),
      K.Mem N ∧ K.Strong h1 ∧ K.Strong h2 ∧ h1 a1 = h2 a2 ∧ ∀ x, h1 (g1 x) = h2 (g2 x)
  /-- The stabilized diagram `Δ` of a fixed enumeration of `M₀`. -/
  Delta : (M : Model K.τ) → Language.Embedding K.τ M0.carrier M.carrier → Prop
  Delta_base : Delta M0 (Language.Embedding.refl K.τ M0.carrier)
  /-- `Δ` is a diagram of the enumeration, so strong embeddings retain it (aec.tex 4140: "The
  enumeration of its distinguished M₀ retains the fixed stabilized diagram ∆ under the strong
  colimit embeddings"; Proposition 10.6, aec.tex 4066: arrows of pointed models are strong
  embeddings preserving the copy). -/
  Delta_strong : ∀ (M N : Model K.τ) (c : Language.Embedding K.τ M0.carrier M.carrier)
    (g : Language.Embedding K.τ M.carrier N.carrier), K.Mem M → K.Mem N → K.Strong g →
    Delta M c → Delta N (g.comp c)
  /-- `Δ` restricts to strong submodels containing the copy: Corollary 10.10's proof, aec.tex
  4157 "The point diagram restricts correctly to them"; `Δ` is the stabilized diagram of the
  enumeration (4064), and stabilized diagrams have "restriction compatibility, and preservation
  under strong maps" (aec.tex 2190, Proposition 4.2). -/
  Delta_reflect : ∀ (N M : Model K.τ) (c : Language.Embedding K.τ M0.carrier N.carrier)
    (i : Language.Embedding K.τ N.carrier M.carrier), K.Strong i →
    Delta M (i.comp c) → Delta N c

end
end AEC
end

-- from AEC/Section10/ProductAxioms.lean
section
namespace AEC
section
universe u
open FirstOrder Cardinal

/-- **Definition 10.3, product clauses.** The paper defines `productCopies` semantically: a list
has, over `M₀`, the product type of the corresponding copies of `p₀`, i.e. each entry realizes
the unique nonalgebraic extension of `p₀` over a model containing `M₀` and the earlier entries.
`MinimalData.productCopies` is abstract, so these are the facts of that definition used in the
paper (Definition 10.3 and the remarks after it):

* `nodup`: a product of copies of a nonalgebraic type has distinct entries;
* `perm`: products are permutation invariant;
* `sublist`: a sublist of a product is a product (restriction of parameters);
* `map_strong`: strong embeddings over `M₀` preserve and reflect products (types over `M₀`);
* `step`: (singleton-to-pair extension, definition of the product) if `xs` is a product in a
  section `N` of size `λ₀` and, in a strong extension `N'` of `N`, the point `x` realizes `p₀`
  and lies outside `N`, then `xs ++ [x]` is a product in `N'` (its type over `N` is the unique
  nonalgebraic extension of `p₀`, Proposition 10.2);
* `tower`: conversely, a product `xs ++ [x]` is realized, up to an amalgam over `M₀`, by `x`
  outside a model of size `λ₀` containing `M₀` and `xs` (Proposition 6.12's construction of
  `p ⊗ q`). Without it, "duplicate-free realizations of `p₀`" satisfies the other clauses in
  any AEC, e.g. ℚ-vector spaces, where `[a, b]` would count as independent although `{a, b}`
  forces `a + b`, refuting Lemma 10.4.

They exclude the abstract counterexamples `AEC.Audit.lemma_10_4_false` / `theorem_10_5_false`
(`noPairs`, violates `step`) and `AEC.Audit.proposition_10_7_false` (violates `nodup`). -/
structure MinimalData.ProductAxioms {K : AbstractElementaryClass.{u}} (D : MinimalData K) :
    Prop where
  nodup : ∀ (M : Model K.τ) (f : Language.Embedding K.τ D.M0.carrier M.carrier)
    (xs : List M.carrier), D.productCopies M f xs → xs.Nodup
  perm : ∀ (M : Model K.τ) (f : Language.Embedding K.τ D.M0.carrier M.carrier)
    (xs ys : List M.carrier), xs.Perm ys → D.productCopies M f xs → D.productCopies M f ys
  sublist : ∀ (M : Model K.τ) (f : Language.Embedding K.τ D.M0.carrier M.carrier)
    (xs ys : List M.carrier), xs.Sublist ys → D.productCopies M f ys → D.productCopies M f xs
  map_strong : ∀ (M N : Model K.τ) (f : Language.Embedding K.τ D.M0.carrier M.carrier)
    (g : Language.Embedding K.τ M.carrier N.carrier) (xs : List M.carrier),
    K.Mem M → K.Mem N → K.Strong f → K.Strong g →
    (D.productCopies M f xs ↔ D.productCopies N (g.comp f) (xs.map g))
  step : ∀ (N N' : Model K.τ) (f : Language.Embedding K.τ D.M0.carrier N.carrier)
    (g : Language.Embedding K.τ N.carrier N'.carrier) (xs : List N.carrier) (x : N'.carrier),
    K.Mem N → K.Mem N' → K.Strong f → K.Strong g → Model.card N = D.lam0 →
    D.productCopies N f xs → D.realizes N' (g.comp f) x → (∀ y, g y ≠ x) →
    D.productCopies N' (g.comp f) (xs.map g ++ [x])
  /-- (the construction of a product, Proposition 6.12, aec.tex 2733: "For bounded types p(x),
  q(y) over A, realize p in an extension B ≥ A and then realize q^B in a further extension. The
  joint type of (x, y) over A, denoted p ⊗ q, is independent of all choices"; with
  `q = p₀` and `q^B` the free lift, the unique nonalgebraic extension of `p₀` over `B`,
  Proposition 10.2). A product `xs ++ [x]` in a section `N` of size `λ₀` is the type
  `tp(xs/M₀) ⊗ p₀`: up to an identification of copies of the type over `M₀`, witnessed in an
  amalgam `W` (Definition 10.3: "an identification of two copies of that type is witnessed in an
  amalgam"), the entries `xs` lie in a model `B` with `M₀ ≤_K B` of size `λ₀` and `x` lies
  outside `B`. Converse of `step`. -/
  tower : ∀ (N : Model K.τ) (f : Language.Embedding K.τ D.M0.carrier N.carrier)
    (xs : List N.carrier) (x : N.carrier),
    K.Mem N → K.Strong f → Model.card N = D.lam0 → D.productCopies N f (xs ++ [x]) →
    ∃ (W : Model K.τ) (h : Language.Embedding K.τ N.carrier W.carrier)
      (B : Model K.τ) (d0 : Language.Embedding K.τ D.M0.carrier B.carrier)
      (dW : Language.Embedding K.τ B.carrier W.carrier),
      K.Mem W ∧ K.Mem B ∧ K.Strong h ∧ K.Strong d0 ∧ K.Strong dW ∧
      Model.card W = D.lam0 ∧ Model.card B = D.lam0 ∧ h.comp f = dW.comp d0 ∧
      (∀ y ∈ xs, ∃ d, dW d = h y) ∧ ∀ d, dW d ≠ h x

end
end AEC
end

-- from AEC/Section10/PointedModel.lean
section
namespace AEC
section
universe u
open FirstOrder

/-- **Proposition 10.6.** A pointed model is a model with a distinguished strong copy of `M₀`
whose enumeration has the fixed diagram `Δ`. -/
structure PointedModel (K : AbstractElementaryClass.{u}) (D : MinimalData K) where
  M : Model K.τ
  copy : Language.Embedding K.τ D.M0.carrier M.carrier
  copy_strong : K.Strong copy
  hasDiagram : D.Delta M copy

end
end AEC
end

-- from AEC/Section4/StableDiagram.lean
section
namespace AEC
section
universe u
open FirstOrder Cardinal

/-- A stable-diagram function in the sense of Proposition 4.2. `t` is a nondecreasing
cardinal function, `t(σ)` is a categoricity cardinal above `ℓ + σ`, and `same σ xs ys`
is equality of the canonical diagrams `D(xs; M) = D(ys; N)` for tuples of length at most `σ`.

The operational clauses `of_strong`, `to_strong`, and `realize_joint` are Prop 4.2’s
Lean conjuncts (1)–(3); `to_strong` is the realize API needed by Prop 4.3
(`infra_stable_diagram_realize`). `trans` records that `same` is an equality of diagrams
(Prop 4.2 (2)); it does not follow from the other clauses, which relate models of different
sizes only through `of_strong`. -/
structure StableDiagram (K : AbstractElementaryClass.{u}) where
  t : Cardinal.{u} → Cardinal.{u}
  mono : ∀ σ τ, σ ≤ τ → t σ ≤ t τ
  above : ∀ σ, aleph0 ≤ σ → K.τ.card + σ < t σ
  categoricity : ∀ σ, aleph0 ≤ σ → Categorical K (t σ)
  same : ∀ {σ : Cardinal.{u}} {α : Type u} {M N : Model K.τ},
    #α ≤ σ → K.Mem M → K.Mem N → t σ ≤ Model.card M → t σ ≤ Model.card N →
    (α → M.carrier) → (α → N.carrier) → Prop
  refl : ∀ {σ α M} (hα : #α ≤ σ) (hM : K.Mem M) (hcard : t σ ≤ Model.card M)
    (xs : α → M.carrier), same hα hM hM hcard hcard xs xs
  symm : ∀ {σ α M N} (hα : #α ≤ σ) (hM : K.Mem M) (hN : K.Mem N)
    (hMcard : t σ ≤ Model.card M) (hNcard : t σ ≤ Model.card N)
    (xs : α → M.carrier) (ys : α → N.carrier),
    same hα hM hN hMcard hNcard xs ys → same hα hN hM hNcard hMcard ys xs
  /-- Diagram equality is an equality of canonical diagrams (Prop 4.2 (2)), hence transitive,
  also across ambient models of different sizes. Needed by Prop 4.3 to move a match between
  the `ζ`-models and their strong `t(σ)`-hulls. -/
  trans : ∀ {σ α M N P} (hα : #α ≤ σ) (hM : K.Mem M) (hN : K.Mem N) (hP : K.Mem P)
    (hMcard : t σ ≤ Model.card M) (hNcard : t σ ≤ Model.card N) (hPcard : t σ ≤ Model.card P)
    (xs : α → M.carrier) (ys : α → N.carrier) (zs : α → P.carrier),
    same hα hM hN hMcard hNcard xs ys → same hα hN hP hNcard hPcard ys zs →
    same hα hM hP hMcard hPcard xs zs
  preserves_atomic : ∀ {σ α M N} (hα : #α ≤ σ) (hM : K.Mem M) (hN : K.Mem N)
    (hMcard : t σ ≤ Model.card M) (hNcard : t σ ≤ Model.card N)
    (xs : α → M.carrier) (ys : α → N.carrier),
    same hα hM hN hMcard hNcard xs ys →
      ∀ i j, xs i = xs j ↔ ys i = ys j
  /-- Strong embeddings preserve diagram equality. -/
  of_strong : ∀ {σ : Cardinal.{u}} {α : Type u} {M N : Model K.τ} (hα : #α ≤ σ)
    (hM : K.Mem M) (hN : K.Mem N)
    (hMcard : t σ ≤ Model.card M) (hNcard : t σ ≤ Model.card N)
    (xs : α → M.carrier) (ys : α → N.carrier)
    (f : Language.Embedding K.τ M.carrier N.carrier),
    aleph0 ≤ σ → K.Strong f → (∀ i, f (xs i) = ys i) →
    same hα hM hN hMcard hNcard xs ys
  /-- **Infra: D.same ⇒ strong map.** At equal categoricity size, diagram equality is
  implemented by a strong embedding matching the tuples. -/
  to_strong : ∀ {σ : Cardinal.{u}} {α : Type u} {M N : Model K.τ} (hα : #α ≤ σ)
    (hM : K.Mem M) (hN : K.Mem N)
    (xs : α → M.carrier) (ys : α → N.carrier),
    aleph0 ≤ σ → Categorical K (Model.card M) →
    Model.card M = Model.card N →
    (hMcard : t σ ≤ Model.card M) → (hNcard : t σ ≤ Model.card N) →
    same hα hM hN hMcard hNcard xs ys →
    ∃ f : Language.Embedding K.τ M.carrier N.carrier,
      K.Strong f ∧ ∀ i, f (xs i) = ys i
  /-- A possible joint diagram `(a, c)` realizes over a matching parameter tuple. -/
  realize_joint : ∀ {σ : Cardinal.{u}} {α γ : Type u} {M N : Model K.τ}
    (hαγ : #(α ⊕ γ) ≤ σ) (hα : #α ≤ σ)
    (hM : K.Mem M) (hN : K.Mem N)
    (hMcard : t σ ≤ Model.card M) (hNcard : t σ ≤ Model.card N)
    (ac : α ⊕ γ → M.carrier) (a : α → N.carrier),
    aleph0 ≤ σ → Categorical K (Model.card N) →
    same hαγ hM hM hMcard hMcard ac ac →
    same hα hM hN hMcard hNcard (fun i => ac (Sum.inl i)) a →
    ∃ (Q : Model K.τ) (f : Language.Embedding K.τ N.carrier Q.carrier)
      (c : γ → Q.carrier) (hQ : K.Mem Q) (hQcard : t σ ≤ Model.card Q),
      K.Strong f ∧
      same hαγ hM hQ hMcard hQcard ac (Sum.elim (fun i => f (a i)) c)

end
end AEC
end

-- from AEC/Section10/infra_10_8_prescription.lean
section
namespace AEC
section
universe u
set_option linter.unusedVariables false
open FirstOrder Cardinal

-- ======================================================================
-- TARGET HOLE: AEC.infra_10_8_prescription
-- original file: AEC/Section10/infra_10_8_prescription.lean, line 23
-- ======================================================================

/-!
- result: Lemma 10.8 (Anchoring a singleton type)
- source: AEC/Section10/text.md:110
- step: If A is a sufficiently closed pointed model and r is a nonalgebraic singleton type over A, a list c ⊆ A of length at most β can be named so that:
- excerpt: If A is a sufficiently closed pointed model and r is a nonalgebraic singleton type over A, a list c ⊆ A of length at most β can be named so that:
-/

theorem infra_10_8_prescription (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (SD : StableDiagram K)
    {β lam : Cardinal.{u}} (hβ : aleph0 ≤ β) (hβ0 : D.lam0 ≤ β) (hlam : SD.t β ≤ lam) :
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
        ∀ (κ : Cardinal.{u}), ∃ (B : PointedModel K D) (cB : ι → B.M.carrier)
          (hB : K.Mem B.M) (hBcard : lam ≤ Model.card B.M),
          κ ≤ Model.card B.M ∧
          SD.same hι hA hB (hlam.trans hAcard) (hlam.trans hBcard)
            (Sum.elim c A.copy) (Sum.elim cB B.copy) := by
  sorry

end
end AEC
end
