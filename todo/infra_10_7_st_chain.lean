/-
Standalone extract of one open hole from the Lean formalization of aec.tex.

  GitHub repo : catskillsresearch/aec  (https://github.com/catskillsresearch/aec)
  Target      : AEC.infra_10_7_st_chain
  Original    : AEC/Section10/infra_10_7_st_chain.lean, line 23
  Snapshot    : commit 21cf6809a8

Imports only Mathlib. Everything below the import is copied verbatim from the repo,
in dependency order, with the original namespaces, `open`s, `variable`s and universes:
  * 133 repo definitions / structures / instances / abbrevs, with full bodies;
  * 29 repo lemmas, as statements only (proof replaced by `by admit`, marked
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

-- from AEC/Section1/LoewenheimSkolem.lean
section
namespace AEC
section
universe u
open FirstOrder Cardinal

/-- `ℓ` is a Löwenheim–Skolem bound for `K`: `ℓ ≥ |τ| + ℵ₀`, and every set `A` in a model
sits in a strong submodel of cardinality at most `|A| + ℓ`. -/
def isLSBound (K : AbstractElementaryClass.{u}) (ℓ : Cardinal.{u}) : Prop :=
  aleph0 ≤ ℓ ∧ K.τ.card + aleph0 ≤ ℓ ∧
    ∀ M : Model K.τ, K.Mem M → ∀ A : Set M.carrier,
      ∃ N : Model K.τ, ∃ f : Language.Embedding K.τ N.carrier M.carrier,
        K.Mem N ∧ K.Strong f ∧ (∀ a ∈ A, ∃ n, f n = a) ∧
        Model.card N ≤ mk A + ℓ

/-- The Löwenheim–Skolem number `LS(K)`, the least such bound. -/
noncomputable def ls (K : AbstractElementaryClass.{u}) : Cardinal.{u} :=
  sInf {ℓ | isLSBound K ℓ}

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

-- from AEC/Section10/PointSet.lean
section
namespace AEC
section
universe u
open FirstOrder Cardinal

/-- **Definition 10.3.** `a ∈ P(M)` when some strong section of size `λ₀`, containing `M₀` and
`a`, computes `tp(a/M₀) = p₀`. -/
def InPointSet {K : AbstractElementaryClass.{u}} (D : MinimalData K) (M : Model K.τ)
    (incl : Language.Embedding K.τ D.M0.carrier M.carrier) (a : M.carrier) : Prop :=
  ∃ (N : Model K.τ) (f : Language.Embedding K.τ D.M0.carrier N.carrier)
    (g : Language.Embedding K.τ N.carrier M.carrier) (b : N.carrier),
    K.Mem N ∧ K.Strong f ∧ K.Strong g ∧ Model.card N = D.lam0 ∧
    g.comp f = incl ∧ g b = a ∧ D.realizes N f b

/-- A finite ordered list of distinct points of `P(M)` is independent when, in a section of size
`λ₀`, its type over `M₀` is the product of the corresponding copies of `p₀`. -/
structure FiniteIndependent {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (xs : List M.carrier) : Prop where
  nodup : xs.Nodup
  inP : ∀ a, a ∈ xs → InPointSet D M incl a
  product : ∀ (N : Model K.τ) (f : Language.Embedding K.τ D.M0.carrier N.carrier)
    (g : Language.Embedding K.τ N.carrier M.carrier) (ys : List N.carrier),
    K.Mem N → K.Strong f → K.Strong g → Model.card N = D.lam0 → g.comp f = incl →
    ys.map g = xs → D.productCopies N f ys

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

-- from AEC/Section2/SupportTerm.lean
section
namespace AEC
section
universe u

/-- A term in an order presentation: one label of positive finite arity, applied to a
strictly increasing finite list of positions from the index order. -/
@[ext]
structure SupportTerm (lab : Type u) (arity : lab → ℕ) (I : Type u) [LinearOrder I] where
  label : lab
  pos : Fin (arity label) → I
  increasing : StrictMono pos

end
end AEC
end

-- from AEC/Section2/OrderPresentation.lean
section
namespace AEC
section
universe u
open FirstOrder Cardinal

/-- **Theorem 2.6.** An Ehrenfeucht–Mostowski order presentation for an AEC with
arbitrarily large models. `E` sends a nonempty linear order to a model, and an order
embedding to a strong map, by substituting indices in finitely supported labeled terms. -/
structure OrderPresentation (K : AbstractElementaryClass.{u}) where
  ell : Cardinal.{u}
  ell_eq : ell = ls K
  lab : Type u
  lab_small : #lab ≤ ell
  arity : lab → ℕ
  arity_pos : ∀ a, 0 < arity a
  obj : (I : Type u) → [LinearOrder I] → [Nonempty I] → Model K.τ
  map : ∀ {I J : Type u} [LinearOrder I] [LinearOrder J] [Nonempty I] [Nonempty J],
    (I ↪o J) → Language.Embedding K.τ (obj I).carrier (obj J).carrier
  map_strong : ∀ {I J : Type u} [LinearOrder I] [LinearOrder J] [Nonempty I] [Nonempty J]
    (f : I ↪o J), K.Strong (map f)
  map_id : ∀ {I : Type u} [LinearOrder I] [Nonempty I],
    map (OrderIso.refl I).toOrderEmbedding = Language.Embedding.refl K.τ (obj I).carrier
  map_comp : ∀ {I J P : Type u} [LinearOrder I] [LinearOrder J] [LinearOrder P]
    [Nonempty I] [Nonempty J] [Nonempty P] (f : I ↪o J) (g : J ↪o P),
    map (f.trans g) = (map g).comp (map f)
  realize : ∀ {I : Type u} [LinearOrder I] [Nonempty I],
    SupportTerm lab arity I → (obj I).carrier
  realize_surjective : ∀ {I : Type u} [LinearOrder I] [Nonempty I],
    Function.Surjective (realize (I := I))
  /-- Realization is natural in the index order: substituting along an order embedding
  commutes with the induced strong map of models. -/
  realize_map : ∀ {I J : Type u} [LinearOrder I] [LinearOrder J] [Nonempty I] [Nonempty J]
    (f : I ↪o J) (t : SupportTerm lab arity I),
    map f (realize t) =
      realize ⟨t.label, f ∘ t.pos, f.strictMono.comp t.increasing⟩
  /-- Equality of realized elements, and the value of every function and relation symbol
  on them, depends only on the labels and the order/equality pattern of the indices. -/
  pattern_determines : ∀ {I : Type u} [LinearOrder I] [Nonempty I] {n : ℕ}
    (t s : Fin n → SupportTerm lab arity I)
    (hlabel : ∀ i, (t i).label = (s i).label),
    (∀ i j (a : Fin (arity (t i).label)) (b : Fin (arity (t j).label)),
      (t i).pos a = (t j).pos b ↔
        (s i).pos (Fin.cast (congrArg arity (hlabel i)) a) =
          (s j).pos (Fin.cast (congrArg arity (hlabel j)) b)) →
    (∀ i j (a : Fin (arity (t i).label)) (b : Fin (arity (t j).label)),
      (t i).pos a < (t j).pos b ↔
        (s i).pos (Fin.cast (congrArg arity (hlabel i)) a) <
          (s j).pos (Fin.cast (congrArg arity (hlabel j)) b)) →
    (∀ i j, realize (t i) = realize (t j) ↔ realize (s i) = realize (s j)) ∧
    (∀ {k} (f : K.τ.Functions k) (idx : Fin k → Fin n) (j : Fin n),
      Language.Structure.funMap f (fun a => realize (t (idx a))) = realize (t j) ↔
        Language.Structure.funMap f (fun a => realize (s (idx a))) = realize (s j)) ∧
    (∀ {k₁ k₂ : ℕ} (f₁ : K.τ.Functions k₁) (f₂ : K.τ.Functions k₂)
      (idx₁ : Fin k₁ → Fin n) (idx₂ : Fin k₂ → Fin n),
      Language.Structure.funMap f₁ (fun a => realize (t (idx₁ a))) =
          Language.Structure.funMap f₂ (fun a => realize (t (idx₂ a))) ↔
        Language.Structure.funMap f₁ (fun a => realize (s (idx₁ a))) =
          Language.Structure.funMap f₂ (fun a => realize (s (idx₂ a)))) ∧
    (∀ {k} (r : K.τ.Relations k) (idx : Fin k → Fin n),
      Language.Structure.RelMap r (fun a => realize (t (idx a))) ↔
        Language.Structure.RelMap r (fun a => realize (s (idx a))))
  skeleton : ∀ {I : Type u} [LinearOrder I] [Nonempty I], I ↪ (obj I).carrier
  skeleton_natural : ∀ {I J : Type u} [LinearOrder I] [LinearOrder J]
    [Nonempty I] [Nonempty J] (f : I ↪o J) (i : I),
    map f (skeleton i) = skeleton (f i)
  sub : ∀ {I : Type u} [LinearOrder I] [Nonempty I], Finset I → Model K.τ
  sub_incl : ∀ {I : Type u} [LinearOrder I] [Nonempty I] (s : Finset I),
    s.Nonempty → Language.Embedding K.τ (sub s).carrier (obj I).carrier
  sub_strong : ∀ {I : Type u} [LinearOrder I] [Nonempty I] (s : Finset I) (hs : s.Nonempty),
    K.Strong (sub_incl s hs)
  sub_card : ∀ {I : Type u} [LinearOrder I] [Nonempty I] (s : Finset I),
    s.Nonempty → Model.card (sub s) ≤ ell
  sub_mono : ∀ {I : Type u} [LinearOrder I] [Nonempty I] (s t : Finset I)
    (hs : s.Nonempty) (ht : t.Nonempty), s ⊆ t →
    ∃ g : Language.Embedding K.τ (sub s).carrier (sub t).carrier,
      K.Strong g ∧ (sub_incl t ht).comp g = sub_incl s hs
  sub_cover : ∀ {I : Type u} [LinearOrder I] [Nonempty I] (x : (obj I).carrier),
    ∃ s : Finset I, ∃ hs : s.Nonempty, ∃ y : (sub s).carrier, sub_incl s hs y = x
  card_lower : ∀ {I : Type u} [LinearOrder I] [Nonempty I], #I ≤ Model.card (obj I)
  card_upper : ∀ {I : Type u} [LinearOrder I] [Nonempty I],
    Model.card (obj I) ≤ #I + ell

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

-- from AEC/Section2/DirectedLimit.lean
section
namespace AEC
section
universe u
open FirstOrder Cardinal
attribute [local instance] Classical.propDecidable

/-- A structure isomorphism out of a member of `K` is a strong embedding. -/
lemma strong_of_equiv (K : AbstractElementaryClass.{u}) {M N : Model K.τ}
    (e : M.carrier ≃[K.τ] N.carrier) (hM : K.Mem M) : K.Strong e.toEmbedding := by
  admit -- proved in repo: AEC/Section2/DirectedLimit.lean

end
end AEC
end

-- from AEC/Section4/NaturalDiagram.lean
section
namespace AEC
section
universe u
open FirstOrder Cardinal

/-- Push a support term along an order embedding by substituting positions. -/
def SupportTerm.along {lab : Type u} {arity : lab → ℕ} {I J : Type u}
    [LinearOrder I] [LinearOrder J] (f : I ↪o J) (t : SupportTerm lab arity I) :
    SupportTerm lab arity J where
  label := t.label
  pos := fun a => f (t.pos a)
  increasing := f.strictMono.comp t.increasing

/-- **Definition 4.4.** Two term lists have the same natural diagram when their
realizations have the same stable diagram in some common extension of the index orders
past the diagram threshold. -/
def SameNaturalDiagram (K : AbstractElementaryClass.{u}) (E : OrderPresentation K)
    (D : StableDiagram K) {I I' : Type u} [LinearOrder I] [LinearOrder I']
    [Nonempty I] [Nonempty I'] {α : Type u} (σ : Cardinal.{u}) (hσ : #α ≤ σ)
    (t : α → SupportTerm E.lab E.arity I) (s : α → SupportTerm E.lab E.arity I') : Prop :=
  ∃ (J : Type u) (_ : LinearOrder J) (_ : Nonempty J) (f : I ↪o J) (g : I' ↪o J)
    (hcard : D.t σ ≤ Model.card (E.obj J)) (hM : K.Mem (E.obj J)),
    D.same hσ (M := E.obj J) (N := E.obj J) hM hM hcard hcard
      (fun a => E.realize (SupportTerm.along f (t a)))
      (fun a => E.realize (SupportTerm.along g (s a)))

end
end AEC
end

-- from AEC/Section5/SystemShape.lean
section
namespace AEC
section
universe u

/-- Convention 5.1. A system shape has finitely many vertices and a specification of which
pairs of vertices carry a map. -/
structure SystemShape where
  Vertex : Type u
  vertexFinite : Finite Vertex
  specified : Vertex → Vertex → Prop

end
end AEC
end

-- from AEC/Section5/SystemObject.lean
section
namespace AEC
section
universe u
open FirstOrder

/-- A system of shape `S`: one `K`-model at each vertex, and a `τ`-embedding along each
specified pair of vertices. An element that occurs in two vertices is two occurrences, related
by the specified map when that map is present. -/
structure SystemObject (K : AbstractElementaryClass.{u}) (S : SystemShape.{u}) where
  obj : S.Vertex → Model K.τ
  inK : ∀ v, K.Mem (obj v)
  edge : ∀ {i j}, S.specified i j → Language.Embedding K.τ (obj i).carrier (obj j).carrier
  edge_strong : ∀ {i j} (h : S.specified i j), K.Strong (edge h)

end
end AEC
end

-- from AEC/Section5/SystemArrow.lean
section
namespace AEC
section
universe u
open FirstOrder

/-- A system embedding is a family of commuting embeddings of the vertices, one for each
vertex. An arrow is such an embedding whose vertex maps are strong. No condition on
intersections of images is part of this definition. -/
structure SystemArrow (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (X Y : SystemObject K S) where
  onVertex : ∀ v, Language.Embedding K.τ (X.obj v).carrier (Y.obj v).carrier
  onVertex_strong : ∀ v, K.Strong (onVertex v)
  comm : ∀ {i j} (h : S.specified i j),
    (onVertex j).comp (X.edge h) = (Y.edge h).comp (onVertex i)

/-- Occurrence of an element in a system: a vertex together with an element of that vertex. -/
abbrev Occurrence (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (X : SystemObject K S) :=
  Σ v : S.Vertex, (X.obj v).carrier

/-- Compose system embeddings: first `f`, then `g`. -/
def SystemArrow.comp {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {X Y Z : SystemObject K S} (f : SystemArrow K S X Y) (g : SystemArrow K S Y Z) :
    SystemArrow K S X Z where
  onVertex v := (g.onVertex v).comp (f.onVertex v)
  onVertex_strong v :=
    K.strong_trans (f.onVertex v) (g.onVertex v) (f.onVertex_strong v) (g.onVertex_strong v)
  comm := by
    intro i j h
    ext x
    have hf := DFunLike.congr_fun (f.comm h) x
    have hg := DFunLike.congr_fun (g.comm h) (f.onVertex i x)
    simp only [Language.Embedding.comp_apply] at hf hg ⊢
    rw [hf]
    exact hg

/-- The identity system arrow. -/
def SystemArrow.refl {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (X : SystemObject K S) : SystemArrow K S X X where
  onVertex v := Language.Embedding.refl K.τ (X.obj v).carrier
  onVertex_strong v := by
    have hmem : K.Mem (X.obj v) := X.inK v
    simpa using K.strong_refl (X.obj v) hmem
  comm := by
    intro i j h
    ext x
    simp [Language.Embedding.comp_apply, Language.Embedding.refl_apply]

end
end AEC
end

-- from AEC/Section5/TermTemplate.lean
section
namespace AEC
section
universe u
open FirstOrder

/-- A finite-support term template: a system for every nonempty linear order, and a system
arrow for every order embedding, by substitution of positions. -/
structure TermTemplate (K : AbstractElementaryClass.{u}) (S : SystemShape.{u}) where
  present : ∀ (I : Type u) [LinearOrder I] [Nonempty I], SystemObject K S
  onOrder : ∀ {I J : Type u} [LinearOrder I] [LinearOrder J] [Nonempty I] [Nonempty J],
    (I ↪o J) → SystemArrow K S (present I) (present J)
  onOrder_id : ∀ {I : Type u} [LinearOrder I] [Nonempty I] (v : S.Vertex)
    (x : ((present I).obj v).carrier),
    (onOrder (OrderIso.refl I).toOrderEmbedding).onVertex v x = x
  onOrder_comp : ∀ {I J P : Type u} [LinearOrder I] [LinearOrder J] [LinearOrder P]
    [Nonempty I] [Nonempty J] [Nonempty P] (f : I ↪o J) (g : J ↪o P) (v : S.Vertex)
    (x : ((present I).obj v).carrier),
    (onOrder (f.trans g)).onVertex v x =
      (onOrder g).onVertex v ((onOrder f).onVertex v x)

end
end AEC
end

-- from AEC/Section5/WorkingScheme.lean
section
namespace AEC
section
universe u
open FirstOrder Cardinal

/-- **Definition 5.2.** A working scheme on an eligible class `S`, a finite system shape, and a
term template. Objects at level `μ` have every vertex of cardinality `μ`. Arrows are the
permitted system arrows. `D`-diagrams are the equivalence `DiagramEq`.

`DiagramEq` is a relation on lists of every length, but Definition 5.2(3) speaks of lists of
bounded cardinality: preservation under arrows (`diagram_preserved`) and homogeneity
(`diagram_iso`) are asserted for lists bounded at the levels involved (`#α < μ`). Unbounded,
these two clauses would make every same-level arrow vertexwise bijective.

`IsStructIso` is the scheme-specific notion of structural isomorphism at one level. For ordinary
(single-model / unmarked) schemes this is vertexwise bijectivity. For named schemes it also
requires that the arrow preserve the fixed names. -/
structure WorkingScheme (K : AbstractElementaryClass.{u}) (S : SystemShape.{u}) where
  eligible : Set Cardinal.{u}
  eligible_unbounded : ∀ κ : Cardinal.{u}, ∃ μ, κ ≤ μ ∧ μ ∈ eligible
  /-- Convention 5.1 (aec.tex 2088): "An eligible level is an infinite cardinal". -/
  eligible_infinite : ∀ μ ∈ eligible, ℵ₀ ≤ μ
  Object : ∀ μ : Cardinal.{u}, μ ∈ eligible → Type u
  asSystem : ∀ {μ} (h : μ ∈ eligible), Object μ h → SystemObject K S
  vertex_card : ∀ {μ} (h : μ ∈ eligible) (X : Object μ h) (v : S.Vertex),
    Model.card ((asSystem h X).obj v) = μ
  template : TermTemplate K S
  permitted : ∀ {μ ν} {hμ : μ ∈ eligible} {hν : ν ∈ eligible}
    (X : Object μ hμ) (Y : Object ν hν),
    SystemArrow K S (asSystem hμ X) (asSystem hν Y) → Prop
  /-- Scheme-specific structural isomorphisms at one level. -/
  IsStructIso : ∀ {μ} {hμ : μ ∈ eligible} (X Y : Object μ hμ),
    SystemArrow K S (asSystem hμ X) (asSystem hμ Y) → Prop
  /-- Every structural isomorphism is vertexwise bijective. -/
  isStructIso_bijective : ∀ {μ} {hμ : μ ∈ eligible} (X Y : Object μ hμ)
    (f : SystemArrow K S (asSystem hμ X) (asSystem hμ Y)),
    IsStructIso (X := X) (Y := Y) f → ∀ v, Function.Bijective (f.onVertex v)
  /-- The identity arrow is a structural isomorphism. -/
  isStructIso_refl : ∀ {μ} {hμ : μ ∈ eligible} (X : Object μ hμ),
    IsStructIso (X := X) (Y := X) (SystemArrow.refl (asSystem hμ X))
  /-- Structural isomorphisms are permitted arrows. -/
  structural_iso : ∀ {μ} {hμ : μ ∈ eligible} (X Y : Object μ hμ)
    (f : SystemArrow K S (asSystem hμ X) (asSystem hμ Y)),
    IsStructIso (X := X) (Y := Y) f → permitted (X := X) (Y := Y) f
  /-- Arrows compose. -/
  comp : ∀ {μ ν ρ} {hμ : μ ∈ eligible} {hν : ν ∈ eligible} {hρ : ρ ∈ eligible}
    {X : Object μ hμ} {Y : Object ν hν} {Z : Object ρ hρ}
    (f : SystemArrow K S (asSystem hμ X) (asSystem hν Y))
    (g : SystemArrow K S (asSystem hν Y) (asSystem hρ Z)),
    permitted (X := X) (Y := Y) f → permitted (X := Y) (Y := Z) g →
      permitted (X := X) (Y := Z) (SystemArrow.comp f g)
  /-- If `X` sits in `Y` and both inclusions into `Z` are arrows, then `X → Y` is an arrow. -/
  coherent : ∀ {μ ν ρ} {hμ : μ ∈ eligible} {hν : ν ∈ eligible} {hρ : ρ ∈ eligible}
    {X : Object μ hμ} {Y : Object ν hν} {Z : Object ρ hρ}
    (xy : SystemArrow K S (asSystem hμ X) (asSystem hν Y))
    (xz : SystemArrow K S (asSystem hμ X) (asSystem hρ Z))
    (yz : SystemArrow K S (asSystem hν Y) (asSystem hρ Z)),
    permitted (X := X) (Y := Z) xz → permitted (X := Y) (Y := Z) yz →
    (∀ v, (yz.onVertex v).comp (xy.onVertex v) = xz.onVertex v) →
    permitted (X := X) (Y := Y) xy
  /-- Equality of `D`-diagrams of lists of occurrences. -/
  DiagramEq : ∀ {α : Type u} {μ ν} {hμ : μ ∈ eligible} {hν : ν ∈ eligible}
    (X : Object μ hμ) (Y : Object ν hν),
    (α → Occurrence K S (asSystem hμ X)) →
    (α → Occurrence K S (asSystem hν Y)) → Prop
  diagram_refl : ∀ {α μ} {hμ : μ ∈ eligible} (X : Object μ hμ)
    (xs : α → Occurrence K S (asSystem hμ X)),
    DiagramEq (X := X) (Y := X) xs xs
  diagram_symm : ∀ {α μ ν} {hμ : μ ∈ eligible} {hν : ν ∈ eligible}
    (X : Object μ hμ) (Y : Object ν hν)
    (xs : α → Occurrence K S (asSystem hμ X))
    (ys : α → Occurrence K S (asSystem hν Y)),
    DiagramEq (X := X) (Y := Y) xs ys → DiagramEq (X := Y) (Y := X) ys xs
  diagram_trans : ∀ {α μ ν ρ} {hμ : μ ∈ eligible} {hν : ν ∈ eligible} {hρ : ρ ∈ eligible}
    (X : Object μ hμ) (Y : Object ν hν) (Z : Object ρ hρ)
    (xs : α → Occurrence K S (asSystem hμ X))
    (ys : α → Occurrence K S (asSystem hν Y))
    (zs : α → Occurrence K S (asSystem hρ Z)),
    DiagramEq (X := X) (Y := Y) xs ys → DiagramEq (X := Y) (Y := Z) ys zs →
      DiagramEq (X := X) (Y := Z) xs zs
  /-- The empty list has a single diagram (Definition 5.2(3)). -/
  diagram_empty : ∀ {μ ν} {hμ : μ ∈ eligible} {hν : ν ∈ eligible}
    (X : Object μ hμ) (Y : Object ν hν),
    DiagramEq (X := X) (Y := Y)
      (fun i : PEmpty.{u + 1} => i.elim) (fun i : PEmpty.{u + 1} => i.elim)
  /-- Every permitted arrow preserves the diagram of every list bounded at both levels
  (Definition 5.2(3): diagrams compare bounded lists in objects large enough for the index
  set). The bound is necessary: for a list enumerating a whole vertex, preservation at one level
  together with `diagram_iso` would force every same-level arrow to be surjective. -/
  diagram_preserved : ∀ {α : Type u} {μ ν} {hμ : μ ∈ eligible} {hν : ν ∈ eligible}
    (X : Object μ hμ) (Y : Object ν hν)
    (f : SystemArrow K S (asSystem hμ X) (asSystem hν Y))
    (hf : permitted (X := X) (Y := Y) f)
    (xs : α → Occurrence K S (asSystem hμ X)),
    #α < μ → #α < ν →
    DiagramEq (X := X) (Y := Y) xs
      (fun i => ⟨(xs i).1, f.onVertex (xs i).1 (xs i).2⟩)
  /-- Diagram equality respects reindexing along an equivalence (Definition 5.2(3)). -/
  diagram_reindex : ∀ {α β : Type u} {μ ν} {hμ : μ ∈ eligible} {hν : ν ∈ eligible}
    (X : Object μ hμ) (Y : Object ν hν) (e : α ≃ β)
    (xs : α → Occurrence K S (asSystem hμ X))
    (ys : α → Occurrence K S (asSystem hν Y)),
    DiagramEq (X := X) (Y := Y) xs ys ↔
      DiagramEq (X := X) (Y := Y) (fun b => xs (e.symm b)) (fun b => ys (e.symm b))
  /-- Diagram equality respects restrictions to summands (Definition 5.2(3)). -/
  diagram_restrict : ∀ {α β : Type u} {μ ν} {hμ : μ ∈ eligible} {hν : ν ∈ eligible}
    (X : Object μ hμ) (Y : Object ν hν)
    (xs : α → Occurrence K S (asSystem hμ X))
    (ys : α → Occurrence K S (asSystem hν Y))
    (xs' : β → Occurrence K S (asSystem hμ X))
    (ys' : β → Occurrence K S (asSystem hν Y)),
    DiagramEq (X := X) (Y := Y) (Sum.elim xs xs') (Sum.elim ys ys') →
      DiagramEq (X := X) (Y := Y) xs ys ∧ DiagramEq (X := X) (Y := Y) xs' ys'
  /-- At one level, two lists bounded at that level have equal diagrams exactly when a
  structural isomorphism matches them (Definition 5.2(3): "two bounded lists"). -/
  diagram_iso : ∀ {α : Type u} {μ} {hμ : μ ∈ eligible} (X Y : Object μ hμ)
    (xs : α → Occurrence K S (asSystem hμ X))
    (ys : α → Occurrence K S (asSystem hμ Y)),
    #α < μ →
    (DiagramEq (X := X) (Y := Y) xs ys ↔
      ∃ f : SystemArrow K S (asSystem hμ X) (asSystem hμ Y),
        IsStructIso (X := X) (Y := Y) f ∧
        ∀ i, ys i = ⟨(xs i).1, f.onVertex (xs i).1 (xs i).2⟩)
  /-- Definition 5.2(3): "The number of diagrams at a fixed arity has a set-sized bound
  independent of the level." For each arity `α` there is a cardinal `B` such that every family
  of lists of arity `α`, in objects of eligible levels `μ i > #α`, whose members have pairwise
  distinct `D`-diagrams, has at most `B` members. -/
  diagram_count_bound : ∀ (α : Type u), ∃ B : Cardinal.{u},
    ∀ {ι : Type u} (μ : ι → Cardinal.{u}) (hμ : ∀ i, μ i ∈ eligible)
      (X : ∀ i, Object (μ i) (hμ i))
      (xs : ∀ i, α → Occurrence K S (asSystem (hμ i) (X i))),
      (∀ i, #α < μ i) →
      (∀ i j, i ≠ j → ¬ DiagramEq (X := X i) (Y := X j) (xs i) (xs j)) → #ι ≤ B

/-- Ordinary schemes: structural isomorphism is vertexwise bijectivity. -/
abbrev bijectiveStructIso {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {eligible : Set Cardinal.{u}}
    {Object : ∀ μ : Cardinal.{u}, μ ∈ eligible → Type u}
    (asSystem : ∀ {μ} (h : μ ∈ eligible), Object μ h → SystemObject K S)
    {μ : Cardinal.{u}} {hμ : μ ∈ eligible} (X Y : Object μ hμ)
    (f : SystemArrow K S (asSystem hμ X) (asSystem hμ Y)) : Prop :=
  ∀ v, Function.Bijective (f.onVertex v)

end
end AEC
end

-- from AEC/Section5/PresentationClause.lean
section
namespace AEC
section
universe u
open FirstOrder Cardinal

/-- **Finite-support term data of a template** (Definition 5.2(2)). At each vertex `v`, the
elements of `F(I)` are realizations of labels `Lab v` applied to finite increasing lists from
`I` (surjectively); substitution along an order embedding is `F(f)`; equality, the function and
relation symbols, and the specified maps are evaluated from the labels and the order and
equality pattern of the positions used. -/
structure TermTemplate.FiniteSupport {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (F : TermTemplate K S) where
  Lab : S.Vertex → Type u
  arity : ∀ v, Lab v → ℕ
  realize : ∀ {I : Type u} [LinearOrder I] [Nonempty I] (v : S.Vertex),
    SupportTerm (Lab v) (arity v) I → ((F.present I).obj v).carrier
  realize_surjective : ∀ {I : Type u} [LinearOrder I] [Nonempty I] (v : S.Vertex),
    Function.Surjective (realize (I := I) v)
  /-- Substitution of positions along an order embedding is `F(f)`. -/
  realize_map : ∀ {I J : Type u} [LinearOrder I] [LinearOrder J] [Nonempty I] [Nonempty J]
    (f : I ↪o J) (v : S.Vertex) (t : SupportTerm (Lab v) (arity v) I),
    (F.onOrder f).onVertex v (realize v t) =
      realize v ⟨t.label, f ∘ t.pos, f.strictMono.comp t.increasing⟩
  /-- Equality and the symbols of the vertex structures are evaluated from the labels and the
  order and equality pattern. -/
  pattern_vertex : ∀ {I : Type u} [LinearOrder I] [Nonempty I] (v : S.Vertex) {n : ℕ}
    (t s : Fin n → SupportTerm (Lab v) (arity v) I)
    (hlabel : ∀ i, (t i).label = (s i).label),
    (∀ i j (a : Fin (arity v (t i).label)) (b : Fin (arity v (t j).label)),
      (t i).pos a = (t j).pos b ↔
        (s i).pos (Fin.cast (congrArg (arity v) (hlabel i)) a) =
          (s j).pos (Fin.cast (congrArg (arity v) (hlabel j)) b)) →
    (∀ i j (a : Fin (arity v (t i).label)) (b : Fin (arity v (t j).label)),
      (t i).pos a < (t j).pos b ↔
        (s i).pos (Fin.cast (congrArg (arity v) (hlabel i)) a) <
          (s j).pos (Fin.cast (congrArg (arity v) (hlabel j)) b)) →
    (∀ i j, realize v (t i) = realize v (t j) ↔ realize v (s i) = realize v (s j)) ∧
    (∀ {k} (f : K.τ.Functions k) (idx : Fin k → Fin n) (j : Fin n),
      Language.Structure.funMap f (fun a => realize v (t (idx a))) = realize v (t j) ↔
        Language.Structure.funMap f (fun a => realize v (s (idx a))) = realize v (s j)) ∧
    (∀ {k₁ k₂ : ℕ} (f₁ : K.τ.Functions k₁) (f₂ : K.τ.Functions k₂)
      (idx₁ : Fin k₁ → Fin n) (idx₂ : Fin k₂ → Fin n),
      Language.Structure.funMap f₁ (fun a => realize v (t (idx₁ a))) =
          Language.Structure.funMap f₂ (fun a => realize v (t (idx₂ a))) ↔
        Language.Structure.funMap f₁ (fun a => realize v (s (idx₁ a))) =
          Language.Structure.funMap f₂ (fun a => realize v (s (idx₂ a)))) ∧
    (∀ {k} (r : K.τ.Relations k) (idx : Fin k → Fin n),
      Language.Structure.RelMap r (fun a => realize v (t (idx a))) ↔
        Language.Structure.RelMap r (fun a => realize v (s (idx a))))
  /-- The specified maps are evaluated from the labels and the joint order and equality
  pattern of the two position lists. -/
  pattern_edge : ∀ {I : Type u} [LinearOrder I] [Nonempty I] {i j : S.Vertex}
    (h : S.specified i j) (a : Lab i) (b : Lab j)
    (p p' : Fin (arity i a) → I) (q q' : Fin (arity j b) → I)
    (hp : StrictMono p) (hp' : StrictMono p') (hq : StrictMono q) (hq' : StrictMono q'),
    (∀ x y, (p x = q y ↔ p' x = q' y) ∧ (p x < q y ↔ p' x < q' y) ∧
      (q y < p x ↔ q' y < p' x)) →
    ((F.present I).edge h (realize i ⟨a, p, hp⟩) = realize j ⟨b, q, hq⟩ ↔
      (F.present I).edge h (realize i ⟨a, p', hp'⟩) = realize j ⟨b, q', hq'⟩)

/-- **Definition 5.2(2), the presentation clause** for a working scheme `W` and its template
`F = W.template`: `F` is a finite-support term template; for every well-order `I` of eligible
cardinality `µ`, `F(I)` is an object of `C_µ` (an object `pres I` with vertexwise identifications
commuting with the specified maps); substitution along an order embedding of such well-orders
induces an arrow, also between different eligible levels; and every object at a level is
isomorphic (by a structural isomorphism) to a well-ordered presentation; and (Definition 5.2(3)) diagrams of
term lists are natural, also between eligible levels. -/
class HasTermPresentations {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) : Prop where
  finiteSupport : Nonempty W.template.FiniteSupport
  present : ∃ (fs : W.template.FiniteSupport) (pres : ∀ {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) (I : Type u) [LinearOrder I]
        [WellFoundedLT I] [Nonempty I], #I = μ → W.Object μ hμ)
      (e : ∀ {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) (I : Type u) [LinearOrder I]
        [WellFoundedLT I] [Nonempty I] (hI : #I = μ) (v : S.Vertex),
        ((W.template.present I).obj v).carrier ≃[K.τ]
          ((W.asSystem hμ (pres hμ I hI)).obj v).carrier),
      (∀ {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) (I : Type u) [LinearOrder I]
          [WellFoundedLT I] [Nonempty I] (hI : #I = μ) {i j : S.Vertex}
          (h : S.specified i j) (x : ((W.template.present I).obj i).carrier),
          (W.asSystem hμ (pres hμ I hI)).edge h (e hμ I hI i x) =
            e hμ I hI j ((W.template.present I).edge h x)) ∧
      (∀ {μ ν : Cardinal.{u}} (hμ : μ ∈ W.eligible) (hν : ν ∈ W.eligible)
          (I J : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
          [LinearOrder J] [WellFoundedLT J] [Nonempty J] (hI : #I = μ) (hJ : #J = ν)
          (f : I ↪o J),
          ∃ arr : SystemArrow K S (W.asSystem hμ (pres hμ I hI)) (W.asSystem hν (pres hν J hJ)),
            W.permitted (X := pres hμ I hI) (Y := pres hν J hJ) arr ∧
            ∀ v x, arr.onVertex v (e hμ I hI v x) =
              e hν J hJ v ((W.template.onOrder f).onVertex v x)) ∧
      (∀ {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) (X : W.Object μ hμ),
          ∃ (I : Type u) (_ : LinearOrder I) (_ : WellFoundedLT I) (_ : Nonempty I)
            (hI : #I = μ)
            (φ : SystemArrow K S (W.asSystem hμ (pres hμ I hI)) (W.asSystem hμ X)),
            W.IsStructIso (X := pres hμ I hI) (Y := X) φ) ∧
      -- Definition 5.2(3): "On term lists diagrams are natural: they depend only on labels and the
      -- order and equality pattern of all positions used, including in comparisons between eligible
      -- levels." Terms `t` on `I` and the same labels on positions moved by an order embedding `ρ` of a
      -- set `U ⊇` all positions used into `J` (same order and equality pattern) have equal diagrams.
      (∀ {μ ν : Cardinal.{u}} (hμ : μ ∈ W.eligible) (hν : ν ∈ W.eligible)
          (I J : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
          [LinearOrder J] [WellFoundedLT J] [Nonempty J] (hI : #I = μ) (hJ : #J = ν)
          {α : Type u} (_hαμ : #α < μ) (_hαν : #α < ν) (v : α → S.Vertex)
          (t : ∀ i, SupportTerm (fs.Lab (v i)) (fs.arity (v i)) I) (U : Set I)
          (hU : ∀ i a, (t i).pos a ∈ U) (ρ : ↥U ↪o J),
          W.DiagramEq (X := pres hμ I hI) (Y := pres hν J hJ)
            (fun i => ⟨v i, e hμ I hI (v i) (fs.realize (v i) (t i))⟩)
            (fun i => ⟨v i, e hν J hJ (v i) (fs.realize (v i)
              ⟨(t i).label, fun a => ρ ⟨(t i).pos a, hU i a⟩,
                fun _ _ h => ρ.strictMono ((t i).increasing h)⟩)⟩))

end
end AEC
end

-- from AEC/Section5/PackageClauses.lean
section
namespace AEC
section
universe u
open FirstOrder Cardinal

/-- Definition 5.2(1), unions. Paper (aec.tex 2383): "For an increasing nonempty chain of objects at level
`µ`, whose union has total cardinality `µ`, the union is an object at that level and the inclusions into it are
arrows. If all members of the chain map by the inclusions into one object `Z` at an eligible level `ν ≥ µ`,
then the inclusion of the union into `Z` is an arrow."

The chain is indexed by a nonempty linear order, with arrows `le i j` only for `i ≤ j` (identity at `i = i`,
composing along `i ≤ j ≤ k`). "whose union has total cardinality `µ`": at each vertex a set `A` of at most `µ` elements
of the members represents every element up to the chain identifications. The union `U` receives permitted
arrows `incl i` forming a cocone that jointly covers `U` (it is the union, not a larger object); a cocone of
permitted arrows into `Z` at `ν ≥ µ` factors through `U` by a permitted arrow. -/
class HasChainUnions {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) : Prop where
  union : ∀ {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) (index : Type u) [LinearOrder index]
    [Nonempty index] (obj : index → W.Object μ hμ)
    (le : ∀ i j : index, i ≤ j → SystemArrow K S (W.asSystem hμ (obj i)) (W.asSystem hμ (obj j)))
    (_le_arrow : ∀ i j h, W.permitted (X := obj i) (Y := obj j) (le i j h)),
    (∀ i, le i i le_rfl = SystemArrow.refl _) →
    (∀ i j k (hij : i ≤ j) (hjk : j ≤ k),
      SystemArrow.comp (le i j hij) (le j k hjk) = le i k (hij.trans hjk)) →
    (∀ v, ∃ A : Set (Σ i, ((W.asSystem hμ (obj i)).obj v).carrier), #A ≤ μ ∧
      ∀ i (x : ((W.asSystem hμ (obj i)).obj v).carrier), ∃ p, p ∈ A ∧ ∃ (k : index) (hik : i ≤ k)
        (hpk : p.1 ≤ k), (le i k hik).onVertex v x = (le p.1 k hpk).onVertex v p.2) →
    ∃ U : W.Object μ hμ,
      ∃ incl : (i : index) → SystemArrow K S (W.asSystem hμ (obj i)) (W.asSystem hμ U),
        (∀ i, W.permitted (X := obj i) (Y := U) (incl i)) ∧
        (∀ i j (h : i ≤ j), SystemArrow.comp (le i j h) (incl j) = incl i) ∧
        (∀ v (x : ((W.asSystem hμ U).obj v).carrier), ∃ i y, (incl i).onVertex v y = x) ∧
        ∀ {ν : Cardinal.{u}} (hν : ν ∈ W.eligible) (Z : W.Object ν hν)
          (toZ : (i : index) →
            SystemArrow K S (W.asSystem hμ (obj i)) (W.asSystem hν Z)),
          (∀ i, W.permitted (X := obj i) (Y := Z) (toZ i)) →
          (∀ i j (h : i ≤ j), SystemArrow.comp (le i j h) (toZ j) = toZ i) →
          μ ≤ ν →
          ∃ toU : SystemArrow K S (W.asSystem hμ U) (W.asSystem hν Z),
            W.permitted (X := U) (Y := Z) toU ∧
            ∀ i, SystemArrow.comp (incl i) toU = toZ i

/-- Definition 5.2(2), mixed downward closure. At most `ν` vertex occurrences in a level-`μ`
object sit in an arrow image of some level-`ν` object. -/
class HasMixedDownward {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) : Prop where
  downward : ∀ {μ ν : Cardinal.{u}} (hμ : μ ∈ W.eligible) (hν : ν ∈ W.eligible)
    (X : W.Object μ hμ) (ι : Type u)
    (occ : ι → Occurrence K S (W.asSystem hμ X)),
    ν ≤ μ → #ι ≤ ν →
    ∃ Y : W.Object ν hν,
      ∃ f : SystemArrow K S (W.asSystem hν Y) (W.asSystem hμ X),
        W.permitted (X := Y) (Y := X) f ∧
        ∀ i, ∃ y : Occurrence K S (W.asSystem hν Y),
          occ i = ⟨y.1, f.onVertex y.1 y.2⟩

/-- Definition 5.2(3), saturation. A joint diagram of bounded length that extends the diagram
of an actual bounded list, and is witnessed in any eligible object, is realized over that list at
its own level.

The witness `ext` extends the list `base` whose diagram is that of the actual list `xs`
(`ext ∘ Sum.inl = base`). Without this link the clause would ask for a realization of an
arbitrary list `ext` over `xs`, which fails already for `ext` constant and `xs` injective. -/
class IsSaturated {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) : Prop where
  saturated : ∀ {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {α β : Type u} (X : W.Object μ hμ) (Y : W.Object ν hν)
    (xs : α → Occurrence K S (W.asSystem hμ X))
    (base : α → Occurrence K S (W.asSystem hν Y))
    (ext : α ⊕ β → Occurrence K S (W.asSystem hν Y)),
    #α < μ → #β < μ →
    (∀ i, ext (Sum.inl i) = base i) →
    W.DiagramEq (X := X) (Y := Y) xs base →
    ∃ (Z : W.Object μ hμ)
      (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Z))
      (zs : α ⊕ β → Occurrence K S (W.asSystem hμ Z)),
      W.permitted (X := X) (Y := Z) f ∧
      (∀ i, zs (Sum.inl i) = ⟨(xs i).1, f.onVertex (xs i).1 (xs i).2⟩) ∧
      W.DiagramEq (X := Z) (Y := Y) zs ext

/-- Definition 5.2(4), paper form (`AEC/Section5/text.md` clause 4 / aec.tex 2389).

A `SystemArrow` (strong vertex maps + edge commutation) is `permitted` when it arises from
compatible `DiagramEq` matches on an **increasing `ℕ`-chain of bounded lists that exhaust the
domain**. Component strongness is already the `onVertex_strong` field; concluding `permitted` is
the additional scheme condition.

The previous Lean form (DiagramEq on **every** list of size `< μ`) was strictly stronger than the
paper and blocked `general_615_tower_exhaust`: at `cf μ = ω`, a countable list can meet every stage
of a countable exhaustion, so the tower supplies no match for that list. -/
class SatisfiesExhaustion {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) : Prop where
  exhaustion : ∀ {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    (X Y : W.Object μ hμ)
    (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    {α : ℕ → Type u}
    (xs : ∀ n, α n → Occurrence K S (W.asSystem hμ X))
    (_hα : ∀ n, #(α n) < μ)
    (_hmono : ∀ n, ∃ e : α n → α (n + 1), ∀ i, xs (n + 1) (e i) = xs n i)
    (_hcov : ∀ o : Occurrence K S (W.asSystem hμ X), ∃ n i, xs n i = o)
    (_hdiag : ∀ n, W.DiagramEq (X := X) (Y := Y) (xs n)
      (fun i => ⟨(xs n i).1, f.onVertex (xs n i).1 (xs n i).2⟩)),
    W.permitted (X := X) (Y := Y) f

/-- **Definition 5.2**: the working-package clauses beyond the scheme data, including the
presentation clause of 5.2(2) (`HasTermPresentations`: finite-support term template, `F(I)`
objects, substitution arrows also across levels, every object isomorphic to a well-ordered
presentation). -/
def IsWorkingPackage {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) : Prop :=
  HasChainUnions W ∧ HasMixedDownward W ∧ IsSaturated W ∧ SatisfiesExhaustion W ∧
    HasTermPresentations W

end
end AEC
end

-- from AEC/Section6/TupleOver.lean
section
namespace AEC
section
universe u
open FirstOrder

/-- A tuple in an extension of a scheme object `base`. The extension may sit at another
eligible level. This is the data of an actual type `tp(v/A)` before identifying two such
presentations. -/
structure TupleOver (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible)
    (base : W.Object μ hμ) where
  ν : Cardinal.{u}
  hν : ν ∈ W.eligible
  host : W.Object ν hν
  incl : SystemArrow K S (W.asSystem hμ base) (W.asSystem hν host)
  incl_arrow : W.permitted (X := base) (Y := host) incl
  idx : Type u
  val : idx → Occurrence K S (W.asSystem hν host)

/-- **Theorem 6.6.** Two equally indexed tuples over the same base have the same Galois type
when some pair of arrows into a common object identifies them and commutes with the inclusions
of the base. -/
def SameGaloisType {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {base : W.Object μ hμ} {idx : Type u}
    (t1 t2 : TupleOver K S W hμ base) (e1 : t1.idx ≃ idx) (e2 : t2.idx ≃ idx) : Prop :=
  ∃ (ρ : Cardinal.{u}) (hρ : ρ ∈ W.eligible) (top : W.Object ρ hρ)
    (f1 : SystemArrow K S (W.asSystem t1.hν t1.host) (W.asSystem hρ top))
    (f2 : SystemArrow K S (W.asSystem t2.hν t2.host) (W.asSystem hρ top)),
    W.permitted (X := t1.host) (Y := top) f1 ∧
    W.permitted (X := t2.host) (Y := top) f2 ∧
    (∀ v, (f1.onVertex v).comp (t1.incl.onVertex v) =
      (f2.onVertex v).comp (t2.incl.onVertex v)) ∧
    ∀ i : idx,
      (⟨(t1.val (e1.symm i)).1,
          f1.onVertex (t1.val (e1.symm i)).1 (t1.val (e1.symm i)).2⟩ :
        Occurrence K S (W.asSystem hρ top)) =
      ⟨(t2.val (e2.symm i)).1,
          f2.onVertex (t2.val (e2.symm i)).1 (t2.val (e2.symm i)).2⟩

end
end AEC
end

-- from AEC/Section6/ApproximationSequence.lean
section
namespace AEC
section
universe u
open Cardinal
variable {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}}
    {W : WorkingScheme K S}
    {μ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible}
    {base : W.Object μ hμ}

/-- The joint list of a tuple in `X` with an enumerated parameter set in `X`. -/
def seqJoint {idx ι : Type u} {X : SystemObject K S}
    (v : idx → Occurrence K S X) (Z : ι → Occurrence K S X) :
    idx ⊕ ι → Occurrence K S X
  | Sum.inl i => v i
  | Sum.inr j => Z j

/-- The joint list of an actual type with parameters from its base, pushed along the inclusion. -/
def typeJoint {p : TupleOver K S W hμ base} {ι : Type u}
    (Z : ι → Occurrence K S (W.asSystem hμ base)) :
    p.idx ⊕ ι → Occurrence K S (W.asSystem p.hν p.host)
  | Sum.inl i => p.val i
  | Sum.inr j => ⟨(Z j).1, p.incl.onVertex (Z j).1 (Z j).2⟩

/-- The subtuple (coordinate reindexing) of an actual type. -/
def TupleOver.reindex {ι : Type u} (p : TupleOver K S W hμ base) (ρ : ι → p.idx) :
    TupleOver K S W hμ base where
  ν := p.ν
  hν := p.hν
  host := p.host
  incl := p.incl
  incl_arrow := p.incl_arrow
  idx := ι
  val := fun j => p.val (ρ j)

/-- **Definition 6.8.** An approximation sequence for `p = tp(v/A)` at query size `τ` is an
indexed family `(vᵢ : i < κ)` in `A`, each of the same index set as `v`, with bounded
concatenation, such that for every parameter enumeration `Z` of size at most `τ` the set of
indices whose joint diagram with `Z` differs from `p ↾ Z` has size at most `|Z| + ℵ₀`.
The same bound holds for every subtuple of the displayed tuple
(`ApproximationSequence.subtuple_uniform`). -/
structure ApproximationSequence (p : TupleOver K S W hμ base) where
  τ : Cardinal.{u}
  κIndex : Type u
  family : κIndex → p.idx → Occurrence K S (W.asSystem hμ base)
  concat_bounded : #(κIndex × p.idx) < μ
  few_exceptions : ∀ {ι : Type u}
    (Z : ι → Occurrence K S (W.asSystem hμ base)),
    #ι ≤ τ →
    # {i : κIndex // ¬ W.DiagramEq (X := p.host) (Y := base)
        (typeJoint Z) (seqJoint (family i) Z)} ≤ #ι + aleph0

end
end AEC
end

-- from AEC/Section6/FreeExtension.lean
section
namespace AEC
section
universe u
open Cardinal
variable {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}}
    {W : WorkingScheme K S}

/-- The same tuple, read over the source of an arrow `A → B` by composing inclusions. -/
def TupleOver.restrict {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {A : W.Object μ hμ} {B : W.Object ν hν}
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hν B))
    (hf : W.permitted (X := A) (Y := B) f)
    (q : TupleOver K S W hν B) : TupleOver K S W hμ A where
  ν := q.ν
  hν := q.hν
  host := q.host
  incl := SystemArrow.comp f q.incl
  incl_arrow := W.comp f q.incl hf q.incl_arrow
  idx := q.idx
  val := q.val

end
end AEC
end

-- from AEC/Section6/ProductType.lean
section
namespace AEC
section
universe u
variable {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}}
    {W : WorkingScheme K S}
    {μ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible}
    {A : W.Object μ hμ}

/-- The concatenation of a tuple `x` over `A` with a tuple `y` over the host of `x`. -/
def TupleOver.join (x : TupleOver K S W hμ A) (y : TupleOver K S W x.hν x.host) :
    TupleOver K S W hμ A where
  ν := y.ν
  hν := y.hν
  host := y.host
  incl := SystemArrow.comp x.incl y.incl
  incl_arrow := W.comp x.incl y.incl x.incl_arrow y.incl_arrow
  idx := x.idx ⊕ y.idx
  val := fun i =>
    match i with
    | Sum.inl i => ⟨(x.val i).1, y.incl.onVertex (x.val i).1 (x.val i).2⟩
    | Sum.inr j => y.val j

end
end AEC
end

-- from AEC/Section7/RelativeIsolation.lean
section
namespace AEC
section
universe u
open Cardinal
variable {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}}
    {W : WorkingScheme K S}
    {μ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible}
    {base : W.Object μ hμ}

/-- Reindex a joint list along an identification of the tuple coordinates. -/
def alignJoint {idx idx' ι : Type u} {X : SystemObject K S} (e : idx ≃ idx')
    (xs : idx ⊕ ι → Occurrence K S X) : idx' ⊕ ι → Occurrence K S X
  | Sum.inl i => xs (Sum.inl (e.symm i))
  | Sum.inr j => xs (Sum.inr j)

/-- The marginal of a concatenated tuple on the first summand. -/
def TupleOver.marginal {uIdx cIdx : Type u} (q : TupleOver K S W hμ base)
    (e : q.idx ≃ uIdx ⊕ cIdx) : TupleOver K S W hμ base where
  ν := q.ν
  hν := q.hν
  host := q.host
  incl := q.incl
  incl_arrow := q.incl_arrow
  idx := uIdx
  val i := q.val (e.symm (Sum.inl i))

/-- **Definition 7.1.** `q = tp(u, c/A)` is isolated relative to `u` when some bounded
`Z ⊆ A` isolates it: any same-level `q'` with the same marginal on `u` and the same diagram
over `Z` equals `q`. The set `Z` is an isolating fragment.

Path A packaging: displayed types sit at one eligible level (`q'.ν = μ`), matching the
convention of Section 6 (`p.ν = μ`) and the English “one eligible level” rule. -/
def IsRelativelyIsolated (q : TupleOver K S W hμ base) {uIdx cIdx : Type u}
    (e : q.idx ≃ uIdx ⊕ cIdx) : Prop :=
  ∃ (ι : Type u) (Z : ι → Occurrence K S (W.asSystem hμ base)),
    #ι < μ ∧
    ∀ (q' : TupleOver K S W hμ base) (e' : q'.idx ≃ uIdx ⊕ cIdx),
      q'.ν = μ →
      SameGaloisType (q.marginal e) (q'.marginal e') (Equiv.refl uIdx) (Equiv.refl uIdx) →
      W.DiagramEq (X := q.host) (Y := q'.host)
        (alignJoint e (typeJoint (p := q) Z)) (alignJoint e' (typeJoint (p := q') Z)) →
      SameGaloisType q q' e e'

end
end AEC
end

-- from AEC/Section7/AllDominated.lean
section
namespace AEC
section
universe u
open Cardinal
variable {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}}
    {W : WorkingScheme K S}
    {μ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible}

/-- View a list of occurrences in `Y` as a tuple over `X` along an arrow `X → Y`. -/
def asTuple {X Y : W.Object μ hμ}
    (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (hincl : W.permitted (X := X) (Y := Y) incl) {idx : Type u}
    (val : idx → Occurrence K S (W.asSystem hμ Y)) : TupleOver K S W hμ X where
  ν := μ
  hν := hμ
  host := Y
  incl := incl
  incl_arrow := hincl
  idx := idx
  val := val

/-- **Definition 7.4.** `Y` is all-dominated over `X + b` when, for every bounded tuple `c`
from `Y`, `tp(b, c/X)` is isolated relative to `b`. -/
def AllDominated {X Y : W.Object μ hμ}
    (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (hincl : W.permitted (X := X) (Y := Y) incl) (bIdx : Type u)
    (b : bIdx → Occurrence K S (W.asSystem hμ Y)) : Prop :=
  ∀ (cIdx : Type u) (c : cIdx → Occurrence K S (W.asSystem hμ Y)),
    #cIdx < μ →
    IsRelativelyIsolated (uIdx := bIdx) (cIdx := cIdx)
      (asTuple incl hincl (seqJoint b c)) (Equiv.refl (bIdx ⊕ cIdx))

end
end AEC
end

-- from AEC/Section4/UniformTesting.lean
section
namespace AEC
section
universe u
open FirstOrder Cardinal
section
variable {lab : Type u}
    {arity : lab → ℕ}
    {I : Type u}
    [LinearOrder I]

/-- The finite set of positions used by a term. -/
def termSupport (t : SupportTerm lab arity I) : Set I :=
  Set.range t.pos

end
end
end AEC
end

-- from AEC/Section4/CompactPlacement.lean
section
namespace AEC
section
universe u
open FirstOrder Cardinal

/-- A placement of an `α`-tuple over `I`: an extension `f : I ↪o J` of the index order together
with a list of terms over `J`. -/
structure Placement (lab : Type u) (arity : lab → ℕ) (I : Type u) [LinearOrder I]
    (α : Type u) where
  /-- The extended index order. -/
  J : Type u
  [ord : LinearOrder J]
  /-- The inclusion of the old positions. -/
  f : I ↪o J
  /-- The terms of the placed tuple. -/
  z : α → SupportTerm lab arity J
attribute [instance] Placement.ord

end
end AEC
end

-- from AEC/Section4/CompactPlacement.lean
section
namespace AEC
section
universe u
open FirstOrder Cardinal
namespace Placement
variable {lab : Type u}
    {arity : lab → ℕ}
    {I : Type u}
    [LinearOrder I]
    {α : Type u}
    (P : Placement lab arity I α)

instance [Nonempty I] : Nonempty P.J := by
  admit -- proved in repo: AEC/Section4/CompactPlacement.lean

/-- The placed tuple together with a list of parameters given by terms over `I`. -/
def joint {β : Type u} (par : β → SupportTerm lab arity I) :
    α ⊕ β → SupportTerm lab arity P.J :=
  Sum.elim P.z (fun b => SupportTerm.along P.f (par b))

end Placement
end
end AEC
end

-- from AEC/Section4/PlacedTesting.lean
section
namespace AEC
section
universe u
open FirstOrder Cardinal
section
variable {K : AbstractElementaryClass.{u}}
    (E : OrderPresentation K)
    (D : StableDiagram K)

/-- **Agreement on `X`.** The placements `P`, `P'` over `I` have the same natural diagram with
every list of parameters supported in the set `X` of positions. For `X = Set.univ` this says
that `P` and `P'` have the same placed comparison over `E(I)`. -/
def Placement.AgreeOn {I : Type u} [LinearOrder I] [Nonempty I] {α : Type u}
    (P P' : Placement E.lab E.arity I α) (X : Set I) : Prop :=
  ∀ ⦃β : Type u⦄ (par : β → SupportTerm E.lab E.arity I) (τ : Cardinal.{u}) (_ : aleph0 ≤ τ)
    (hj : #(α ⊕ β) ≤ τ), (∀ b, termSupport (par b) ⊆ X) →
    SameNaturalDiagram K E D τ hj (P.joint par) (P'.joint par)

/-- **Proposition 4.8, as a property of `g`.** Over every well-order `I`, two placements of a
tuple of length at most an infinite `σ` whose natural diagrams agree over every set of at
most `g σ` positions of `I` have the same placed comparison over all of `E(I)`. -/
def PlacedTester (K : AbstractElementaryClass.{u}) (E : OrderPresentation K)
    (D : StableDiagram K) (g : Cardinal.{u} → Cardinal.{u}) : Prop :=
  ∀ ⦃I : Type u⦄ [LinearOrder I] [Nonempty I] [WellFoundedLT I] ⦃α : Type u⦄
    (σ : Cardinal.{u}), aleph0 ≤ σ → #α ≤ σ → ∀ P P' : Placement E.lab E.arity I α,
      (∀ X : Set I, #X ≤ g σ → P.AgreeOn E D P' X) → P.AgreeOn E D P' Set.univ

end
end
end AEC
end

-- from AEC/Section4/PlacedTesting.lean
section
namespace AEC
section
universe u
open FirstOrder Cardinal
section
variable {K : AbstractElementaryClass.{u}}
    {E : OrderPresentation K}
    {D : StableDiagram K}
    {I : Type u}
    [LinearOrder I]
    [Nonempty I]
    {L : Type u}
    [LinearOrder L]
    {α : Type u}
    {σ : Cardinal.{u}}
variable [WellFoundedLT I]

/-- **Proposition 4.8 (Uniform testing of placed comparisons), English form.** There is a
nondecreasing infinite cardinal function `g` such that, over every well-order `I`, two
placements of a tuple of length at most `σ` over `E(I)` with different placed comparisons
over `E(I)` already have different natural diagrams over a set of at most `g(σ)` positions of
`I`. The bound is independent of `|I|`.

Proof as in `text.md`: amalgamate the two support orders over `I`; freeze the order of the
union `T` of the two supports, the labels and supports, and the positions of `T` in `I`
(`FrozenData`); the lengths of the components of `I \ T` in the strict slots over `T` form
an ordinal vector; domination gives an embedding of configurations (`Layout.exists_embedding`)
and natural diagrams respect it (`Placement.AgreeOn.of_base_change`); Lemma 4.7 gives a set
of witnesses. -/
theorem exists_placedTester [CategoricalUnbounded K] (E : OrderPresentation K)
    (D : StableDiagram K) :
    ∃ g : Cardinal.{u} → Cardinal.{u},
      (∀ σ τ, σ ≤ τ → g σ ≤ g τ) ∧ (∀ σ, aleph0 ≤ g σ) ∧ PlacedTester K E D g := by
  admit -- proved in repo: AEC/Section4/PlacedTesting.lean

end
end
end AEC
end

-- from AEC/Section5/StrictClosure.lean
section
namespace AEC
section
universe u
open Cardinal

/-- `μ` is strictly closed under a cardinal function `u` when `u(θ) < μ` for every
infinite `θ < μ`. -/
class StrictlyClosed (u : Cardinal.{u} → Cardinal.{u}) (μ : Cardinal.{u}) : Prop where
  below : ∀ θ : Cardinal.{u}, aleph0 ≤ θ → θ < μ → u θ < μ

end
end AEC
end

-- from AEC/Section5/EligibleLevel.lean
section
namespace AEC
section
universe u
open Cardinal

/-- An eligible level is an infinite cardinal at which the construction under
consideration has been established. The working levels used after the preliminary
arguments are strong limits of countable cofinality. -/
class IsWorkingLevel (μ : Cardinal.{u}) : Prop where
  infinite : aleph0 ≤ μ
  strongLimit : μ.IsStrongLimit
  countableCof : Ordinal.cof μ.ord = aleph0

end
end AEC
end

-- from AEC/Section4/CountableClosure.lean
section
namespace AEC
section
universe u
open Cardinal

/-- A closure point in the sense of the construction after Proposition 4.3:
a strong limit of countable cofinality, strictly closed under each listed bound. -/
class IsClosurePoint (bounds : Set (Cardinal.{u} → Cardinal.{u})) (μ : Cardinal.{u}) : Prop where
  working : IsWorkingLevel μ
  closed : ∀ u ∈ bounds, StrictlyClosed u μ

end
end AEC
end

-- from AEC/Section4/StableDiagramConstruction.lean
section
namespace AEC
section
universe u
set_option linter.unusedVariables false
open FirstOrder Cardinal

theorem exists_orderPresentation_of_categoricalUnbounded (K : AbstractElementaryClass.{u})
    [CategoricalUnbounded K] :
    ∃ E : OrderPresentation K,
      (∀ (I : Type u) [LinearOrder I] [Nonempty I], K.Mem (E.obj I)) ∧
      ∀ κ : Cardinal.{u}, aleph0 ≤ κ → ls K ≤ κ →
        ∃ M : Model K.τ, K.Mem M ∧ Model.card M = κ := by
  admit -- proved in repo: AEC/Section4/StableDiagramConstruction.lean

end
end AEC
end

-- from AEC/Section4/Results.lean
section
namespace AEC
section
universe u
set_option linter.unusedVariables false
open FirstOrder Cardinal

/-- **Proposition 4.2** (Stable diagrams). The returned `StableDiagram` packages the
canonical diagrams together with Prop 4.2’s operational clauses (`trans`, `of_strong`,
`to_strong`, `realize_joint`). -/
theorem proposition_4_2 (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] :
    Nonempty (StableDiagram K) := by
  admit -- proved in repo: AEC/Section4/Results.lean

end
end AEC
end

-- from AEC/Section5/SingleModelScheme.lean
section
namespace AEC
section
universe u
open FirstOrder Cardinal

/-- The system shape with a single vertex and no specified map. -/
def oneVertexShape : SystemShape.{u} := ⟨PUnit, inferInstance, fun _ _ => False⟩

instance : Nonempty (oneVertexShape.{u}).Vertex := by
  admit -- proved in repo: AEC/Section5/SingleModelScheme.lean

instance : Subsingleton (oneVertexShape.{u}).Vertex := by
  admit -- proved in repo: AEC/Section5/SingleModelScheme.lean

end
end AEC
end

-- from AEC/Section5/SingleModelScheme.lean
section
namespace AEC
section
universe u
open FirstOrder Cardinal
variable {K : AbstractElementaryClass.{u}}

/-- A single `K`-model as a system of shape `oneVertexShape`. -/
def oneVertexObject (K : AbstractElementaryClass.{u}) (M : Model K.τ) (hM : K.Mem M) :
    SystemObject K oneVertexShape :=
  ⟨fun _ => M, fun _ => hM, fun h => h.elim, fun h => h.elim⟩

/-- A strong map as an arrow of one-vertex systems. -/
def oneVertexArrow {M N : Model K.τ} {hM : K.Mem M} {hN : K.Mem N}
    (f : Language.Embedding K.τ M.carrier N.carrier) (hf : K.Strong f) :
    SystemArrow K oneVertexShape (oneVertexObject K M hM) (oneVertexObject K N hN) :=
  ⟨fun _ => f, fun _ => hf, fun h => h.elim⟩

/-- The element under an occurrence of a one-vertex system. -/
def oneVertexVal {M : Model K.τ} {hM : K.Mem M}
    (x : Occurrence K oneVertexShape (oneVertexObject K M hM)) : M.carrier :=
  x.2

/-- An element as an occurrence of a one-vertex system. -/
def oneVertexOcc {M : Model K.τ} {hM : K.Mem M} (a : M.carrier) :
    Occurrence K oneVertexShape (oneVertexObject K M hM) :=
  ⟨PUnit.unit, a⟩

/-- The term template of an order presentation: `I ↦ E(I)`, with `E.map` on order embeddings. -/
def orderPresentationTemplate (E : OrderPresentation K)
    (hE : ∀ (I : Type u) [LinearOrder I] [Nonempty I], K.Mem (E.obj I)) :
    TermTemplate K oneVertexShape where
  present I := oneVertexObject K (E.obj I) (hE I)
  onOrder f := oneVertexArrow (E.map f) (E.map_strong f)
  onOrder_id := fun {I} _ _ v x => by
    change E.map (OrderIso.refl I).toOrderEmbedding x = x
    rw [E.map_id]
    rfl
  onOrder_comp := fun {I J P} _ _ _ _ _ _ f g v x => by
    change E.map (f.trans g) x = E.map g (E.map f x)
    rw [E.map_comp]
    rfl

/-- `D`-diagram equality of two lists at the canonical bound `#α ⊔ ℵ₀`, in models above the
threshold `t(#α ⊔ ℵ₀)`. -/
def StableDiagram.SameD (D : StableDiagram K) {α : Type u} (M N : Model K.τ)
    (xs : α → M.carrier) (ys : α → N.carrier) : Prop :=
  ∃ (hM : K.Mem M) (hN : K.Mem N) (hMc : D.t (max #α ℵ₀) ≤ Model.card M)
    (hNc : D.t (max #α ℵ₀) ≤ Model.card N),
    D.same (le_max_left _ _) hM hN hMc hNc xs ys

/-- A `K`-model of cardinality `μ`, coded as a structure on the carrier `μ.ord.ToType`. -/
def SMObject (K : AbstractElementaryClass.{u}) (μ : Cardinal.{u}) : Type u :=
  { s : K.τ.Structure μ.ord.ToType // K.Mem ⟨μ.ord.ToType, s⟩ }

end
end AEC
end

-- from AEC/Section5/SingleModelScheme.lean
section
namespace AEC
section
universe u
open FirstOrder Cardinal
variable {K : AbstractElementaryClass.{u}}
namespace SMObject
variable {μ : Cardinal.{u}}

/-- The model under a coded object. -/
def model (X : SMObject K μ) : Model K.τ := ⟨μ.ord.ToType, X.1⟩

theorem mem (X : SMObject K μ) : K.Mem X.model := by
  admit -- proved in repo: AEC/Section5/SingleModelScheme.lean

theorem card (X : SMObject K μ) : Model.card X.model = μ := by
  admit -- proved in repo: AEC/Section5/SingleModelScheme.lean

/-- The one-vertex system of a coded object. -/
def system (X : SMObject K μ) : SystemObject K oneVertexShape :=
  oneVertexObject K X.model X.mem

/-- The element under an occurrence. -/
def val (X : SMObject K μ) (x : Occurrence K oneVertexShape X.system) : X.model.carrier :=
  oneVertexVal x

/-- An element as an occurrence. -/
def occ (X : SMObject K μ) (a : X.model.carrier) : Occurrence K oneVertexShape X.system :=
  oneVertexOcc a

end SMObject
end
end AEC
end

-- from AEC/Section5/SingleModelScheme.lean
section
namespace AEC
section
universe u
open FirstOrder Cardinal
variable {K : AbstractElementaryClass.{u}}

/-- A nonempty well-order of cardinality `μ` (for `μ ≥ 1`). -/
abbrev lvlOrder (μ : Cardinal.{u}) : Type u := (max μ 1).ord.ToType

instance (μ : Cardinal.{u}) : Nonempty (lvlOrder μ) := by
  admit -- proved in repo: AEC/Section5/SingleModelScheme.lean

/-- For `μ ≤ ρ`, the well-order of `μ` is an initial segment of the well-order of `ρ`. -/
noncomputable def lvlSeg {μ ρ : Cardinal.{u}} (h : μ ≤ ρ) : lvlOrder μ ≤i lvlOrder ρ :=
  Classical.choice
    ((Ordinal.type_le_iff (r := ((· < ·) : lvlOrder μ → lvlOrder μ → Prop))
      (s := ((· < ·) : lvlOrder ρ → lvlOrder ρ → Prop))).mp (by
        rw [Ordinal.type_toType, Ordinal.type_toType]
        exact Cardinal.ord_le_ord.mpr (max_le_max h le_rfl)))

/-- The order embedding of the well-order of `μ` into the well-order of `ρ ≥ μ`. -/
noncomputable def lvlEmb {μ ρ : Cardinal.{u}} (h : μ ≤ ρ) : lvlOrder μ ↪o lvlOrder ρ :=
  (lvlSeg h).toOrderEmbedding

/-- The data of the single-model scheme of Proposition 5.6: a stable-diagram function, a bound
`g`, and an order presentation. The bound `g` is required to be a `PlacedTester` so closed
levels (`ClosedLevel K E D g μ`) are available at every eligible `μ` (Thm 4.11 / 6.6). -/
structure SingleModelData (K : AbstractElementaryClass.{u}) where
  /-- The stable-diagram function of Proposition 4.2. -/
  D : StableDiagram K
  /-- A further bound under which the levels are closed. -/
  g : Cardinal.{u} → Cardinal.{u}
  /-- The order presentation of Theorem 2.6. -/
  E : OrderPresentation K
  /-- The presentations are models of `K`. -/
  hE : ∀ (I : Type u) [LinearOrder I] [Nonempty I], K.Mem (E.obj I)
  /-- `g` is a placed testing bound (Proposition 4.8). -/
  tester : PlacedTester K E D g

end
end AEC
end

-- from AEC/Section5/SingleModelScheme.lean
section
namespace AEC
section
universe u
open FirstOrder Cardinal
variable {K : AbstractElementaryClass.{u}}
namespace SingleModelData
variable (P : SingleModelData K)

/-- The levels: closure points of `{D.t, g}` above `ℓ = LS(K)`. -/
def eligible : Set Cardinal.{u} := {μ | IsClosurePoint {P.D.t, P.g} μ ∧ ls K < μ}

end SingleModelData
end
end AEC
end

-- from AEC/Section5/SingleModelScheme.lean
section
namespace AEC
section
universe u
open FirstOrder Cardinal
variable {K : AbstractElementaryClass.{u}}
namespace SingleModelData
variable (P : SingleModelData K)
variable {P}
variable {μ ν ρ κ : Cardinal.{u}}

theorem aleph0_le (hμ : μ ∈ P.eligible) : ℵ₀ ≤ μ := by
  admit -- proved in repo: AEC/Section5/SingleModelScheme.lean

variable (P) in
/-- The levels are unbounded (the countable closure construction after Proposition 4.3). -/
theorem exists_ge (κ : Cardinal.{u}) : ∃ μ, κ ≤ μ ∧ μ ∈ P.eligible := by
  admit -- proved in repo: AEC/Section5/SingleModelScheme.lean

theorem sameD_refl (hρ : ρ ∈ P.eligible) {M : Model K.τ} (hM : K.Mem M)
    (hc : Model.card M = ρ) {α : Type u} (xs : α → M.carrier) (hα : #α < ρ) :
    P.D.SameD M M xs xs := by
  admit -- proved in repo: AEC/Section5/SingleModelScheme.lean

variable (P) in
/-- The presentation `E(μ)` on the well-order of the level `μ`. -/
noncomputable def G (μ : Cardinal.{u}) : Model K.τ := P.E.obj (lvlOrder μ)

variable (P) in
theorem mem_G (μ : Cardinal.{u}) : K.Mem (P.G μ) := by
  admit -- proved in repo: AEC/Section5/SingleModelScheme.lean

/-- `‖E(μ)‖ = μ` at a level: `μ ≤ ‖E(μ)‖ ≤ μ + ℓ` and `ℓ < μ`. -/
theorem card_G (hμ : μ ∈ P.eligible) : Model.card (P.G μ) = μ := by
  admit -- proved in repo: AEC/Section5/SingleModelScheme.lean

variable (P) in
/-- The order arrow `E(μ) → E(ρ)` for levels `μ ≤ ρ`. -/
noncomputable def lift (h : μ ≤ ρ) :
    Language.Embedding K.τ (P.G μ).carrier (P.G ρ).carrier :=
  P.E.map (lvlEmb h)

/-- Categoricity at a level: every object is isomorphic to the presentation at that level. -/
theorem exists_chart (hμ : μ ∈ P.eligible) (X : SMObject K μ) :
    Nonempty (X.model.carrier ≃[K.τ] (P.G μ).carrier) := by
  admit -- proved in repo: AEC/Section5/SingleModelScheme.lean

/-- A chart of an object: an isomorphism with the presentation at its level. -/
noncomputable def chart (hμ : μ ∈ P.eligible) (X : SMObject K μ) :
    X.model.carrier ≃[K.τ] (P.G μ).carrier :=
  Classical.choice (exists_chart hμ X)

/-- The chart of an object followed by the order arrow into the presentation at a level
`ρ ≥ μ`. -/
noncomputable def push (hμ : μ ∈ P.eligible) (h : μ ≤ ρ) (X : SMObject K μ) :
    Language.Embedding K.τ X.model.carrier (P.G ρ).carrier :=
  (P.lift h).comp (chart hμ X).toEmbedding

/-- Equality of `D`-diagrams of a list of an object at `μ` and a list of an object at `ν`:
at every level `ρ ≥ μ, ν` at which the lists are bounded, their images in the presentation
`E(ρ)` under the charts have the same `D`-diagram. For lists bounded at `μ` and `ν` this is
`D.same` in the two models themselves (`diagramEq_iff_sameD`). -/
def DiagramEq {α : Type u} (hμ : μ ∈ P.eligible) (hν : ν ∈ P.eligible)
    (X : SMObject K μ) (Y : SMObject K ν)
    (xs : α → X.model.carrier) (ys : α → Y.model.carrier) : Prop :=
  ∀ ρ (_ : ρ ∈ P.eligible) (hμρ : μ ≤ ρ) (hνρ : ν ≤ ρ), #α < ρ →
    P.D.SameD (P.G ρ) (P.G ρ) (fun i => push hμ hμρ X (xs i)) (fun i => push hν hνρ Y (ys i))

theorem diagramEq_refl {α : Type u} (hμ : μ ∈ P.eligible) (X : SMObject K μ)
    (xs : α → X.model.carrier) : DiagramEq hμ hμ X X xs xs := by
  admit -- proved in repo: AEC/Section5/SingleModelScheme.lean

theorem DiagramEq.symm {α : Type u} {hμ : μ ∈ P.eligible} {hν : ν ∈ P.eligible}
    {X : SMObject K μ} {Y : SMObject K ν}
    {xs : α → X.model.carrier} {ys : α → Y.model.carrier}
    (h : DiagramEq hμ hν X Y xs ys) : DiagramEq hν hμ Y X ys xs := by
  admit -- proved in repo: AEC/Section5/SingleModelScheme.lean

/-- Diagram equality is transitive, for lists of every length: compare the three lists at a
level above the three objects. -/
theorem DiagramEq.trans {α : Type u} {hμ : μ ∈ P.eligible} {hν : ν ∈ P.eligible}
    {hκ : κ ∈ P.eligible} {X : SMObject K μ} {Y : SMObject K ν} {Z : SMObject K κ}
    {xs : α → X.model.carrier} {ys : α → Y.model.carrier} {zs : α → Z.model.carrier}
    (h₁ : DiagramEq hμ hν X Y xs ys) (h₂ : DiagramEq hν hκ Y Z ys zs) :
    DiagramEq hμ hκ X Z xs zs := by
  admit -- proved in repo: AEC/Section5/SingleModelScheme.lean

/-- Diagram equality passes to sublists and reindexings: compare at a level at which the
original lists are bounded. -/
theorem DiagramEq.comp {α γ : Type u} {hμ : μ ∈ P.eligible} {hν : ν ∈ P.eligible}
    {X : SMObject K μ} {Y : SMObject K ν}
    {xs : α → X.model.carrier} {ys : α → Y.model.carrier}
    (h : DiagramEq hμ hν X Y xs ys) (ι : γ → α) :
    DiagramEq hμ hν X Y (fun c => xs (ι c)) (fun c => ys (ι c)) := by
  admit -- proved in repo: AEC/Section5/SingleModelScheme.lean

/-- Strong maps preserve the diagrams of lists bounded at both levels (Proposition 4.2). -/
theorem diagramEq_of_strong {α : Type u} (hμ : μ ∈ P.eligible) (hν : ν ∈ P.eligible)
    (X : SMObject K μ) (Y : SMObject K ν)
    (f : Language.Embedding K.τ X.model.carrier Y.model.carrier) (hf : K.Strong f)
    (xs : α → X.model.carrier) (hαμ : #α < μ) (hαν : #α < ν) :
    DiagramEq hμ hν X Y xs (fun i => f (xs i)) := by
  admit -- proved in repo: AEC/Section5/SingleModelScheme.lean

/-- Homogeneity (Proposition 4.3): at one level, two bounded lists have the same diagram
exactly when an isomorphism of their models takes one to the other. -/
theorem diagramEq_iff_equiv {α : Type u} (hμ : μ ∈ P.eligible) (X Y : SMObject K μ)
    (xs : α → X.model.carrier) (ys : α → Y.model.carrier) (hα : #α < μ) :
    DiagramEq hμ hμ X Y xs ys ↔
      ∃ e : X.model.carrier ≃[K.τ] Y.model.carrier, ∀ i, e (xs i) = ys i := by
  admit -- proved in repo: AEC/Section5/SingleModelScheme.lean

variable (P) in
/-- The term template of the scheme: the order presentation `E`. -/
def template : TermTemplate K oneVertexShape := orderPresentationTemplate P.E P.hE

/-- Definition 5.2(3): the number of `D`-diagrams of lists of a fixed arity has a set-sized bound
independent of the level. Distinct diagrams of a family are separated at one large enough level
`ρ` (`DiagramEq.of_level`); there they are distinct strong-map classes of `E(ρ)`, whose number is
at most `B(ℓ, σ)` (`mk_strongClassQuotient_le`, Proposition 4.2). -/
theorem count_bound (α : Type u) : ∃ B : Cardinal.{u},
    ∀ {ι : Type u} (μ : ι → Cardinal.{u}) (hμ : ∀ i, μ i ∈ P.eligible)
      (X : ∀ i, SMObject K (μ i)) (xs : ∀ i, α → (X i).model.carrier),
      (∀ i, #α < μ i) →
      (∀ i j, i ≠ j → ¬ DiagramEq (hμ i) (hμ j) (X i) (X j) (xs i) (xs j)) → #ι ≤ B := by
  admit -- proved in repo: AEC/Section5/SingleModelScheme.lean

/-- **The single-model working scheme** (Proposition 5.6). Levels: the closure points of
`{D.t, g}` above `ℓ`. Objects at `μ`: the `K`-models coded on `μ.ord.ToType`. Arrows: all
strong maps. Structural isomorphisms: the bijective ones. Diagrams: `D.same`. -/
noncomputable def scheme : WorkingScheme K oneVertexShape where
  eligible := P.eligible
  eligible_unbounded := P.exists_ge
  eligible_infinite := fun _ h => aleph0_le h
  Object := fun μ _ => SMObject K μ
  asSystem := fun _ X => X.system
  vertex_card := fun _ X _ => X.card
  template := P.template
  permitted := fun _ _ _ => True
  IsStructIso := fun {μ} {hμ} X Y f =>
    bijectiveStructIso (K := K) (S := oneVertexShape) (eligible := P.eligible)
      (Object := fun μ _ => SMObject K μ) (fun _ X => X.system) (hμ := hμ) X Y f
  isStructIso_bijective := fun _ _ _ h => h
  isStructIso_refl := fun _ _ => Function.bijective_id
  structural_iso := fun _ _ _ _ => trivial
  comp := fun _ _ _ _ => trivial
  coherent := fun _ _ _ _ _ _ => trivial
  DiagramEq := fun {α μ ν} {hμ} {hν} X Y xs ys =>
    DiagramEq hμ hν X Y (fun i => X.val (xs i)) (fun i => Y.val (ys i))
  diagram_refl := fun {α μ} {hμ} X xs => diagramEq_refl hμ X _
  diagram_symm := fun _ _ _ _ h => h.symm
  diagram_trans := fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂
  diagram_empty := fun {μ ν} {hμ} {hν} X Y => by
    intro ρ hρ hμρ hνρ hα
    have he : (fun i : PEmpty.{u + 1} => push hμ hμρ X (X.val (i.elim))) =
        (fun i : PEmpty.{u + 1} => push hν hνρ Y (Y.val (i.elim))) :=
      funext fun i => i.elim
    rw [he]
    exact sameD_refl hρ (P.mem_G ρ) (card_G hρ) _ hα
  diagram_preserved := fun {α μ ν} {hμ} {hν} X Y f _ xs hαμ hαν =>
    diagramEq_of_strong hμ hν X Y (f.onVertex PUnit.unit) (f.onVertex_strong PUnit.unit)
      (fun i => X.val (xs i)) hαμ hαν
  diagram_reindex := fun {α β μ ν} {hμ} {hν} X Y e xs ys =>
    ⟨fun h => h.comp e.symm, fun h => by simpa using h.comp e⟩
  diagram_restrict := fun _ _ _ _ _ _ h => ⟨h.comp Sum.inl, h.comp Sum.inr⟩
  diagram_iso := fun {α μ} {hμ} X Y xs ys hα => by
    constructor
    · intro h
      obtain ⟨e, he⟩ := (diagramEq_iff_equiv hμ X Y _ _ hα).mp h
      refine ⟨oneVertexArrow e.toEmbedding (strong_of_equiv K e X.mem),
        fun _ => e.bijective, fun i => ?_⟩
      exact (congrArg Y.occ (he i)).symm
    · rintro ⟨f, -, hf⟩
      have h := diagramEq_of_strong hμ hμ X Y (f.onVertex PUnit.unit)
        (f.onVertex_strong PUnit.unit) (fun i => X.val (xs i)) hα hα
      have he : (fun i => Y.val (ys i)) =
          fun i => f.onVertex PUnit.unit (X.val (xs i)) :=
        funext fun i => congrArg Y.val (hf i)
      rw [he]
      exact h
  diagram_count_bound := fun α => by
    obtain ⟨B, hB⟩ := count_bound (P := P) α
    exact ⟨B, fun {ι} μ hμ X xs hα hne =>
      hB μ hμ X (fun i a => (X i).val (xs i a)) hα hne⟩

end SingleModelData
end
end AEC
end

-- from AEC/Section5/EligibleSubclass.lean
section
namespace AEC
section
universe u
open Cardinal

/-- A class of cardinals is closed under strictly increasing countable suprema. -/
class CountablySupClosed (T : Set Cardinal.{u}) : Prop where
  sup : ∀ f : ℕ → Cardinal.{u}, (∀ n, f n ∈ T) → StrictMono f → sSup (Set.range f) ∈ T

/-- **Convention 5.3.** The input eligible class `S` contains a fixed definable unbounded
subclass `T` closed under suprema of strictly increasing countable sequences. -/
def EligibleSubclass (S T : Set Cardinal.{u}) : Prop :=
  T ⊆ S ∧ (∀ κ : Cardinal.{u}, ∃ μ, κ ≤ μ ∧ μ ∈ T) ∧ CountablySupClosed T

end
end AEC
end

-- from AEC/Section5/NamedWorkingScheme.lean
section
namespace AEC
section
universe u
open FirstOrder Cardinal
variable {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}}

/-- Image of an occurrence under a system arrow. -/
def SystemArrow.mapOcc {X Y : SystemObject K S} (f : SystemArrow K S X Y)
    (x : Occurrence K S X) : Occurrence K S Y :=
  ⟨x.1, f.onVertex x.1 x.2⟩

end
end AEC
end

-- from AEC/Section6/PaddedPlacement.lean
section
namespace AEC
section
universe u
open FirstOrder Cardinal
variable {K : AbstractElementaryClass.{u}}
attribute [local instance] Classical.propDecidable

/-- The padded profile recursion. At `0` it is the test size `β₀`. At a successor it is
`2^β + σ + b`. At a limit it is the supremum of the earlier values. The value at `(σ⁺).ord`
is `sup_{i < σ⁺} β_i`. -/
noncomputable def infra_69_pad_recursion (σ b β₀ : Cardinal.{u}) : Ordinal.{u} → Cardinal.{u} :=
  WellFounded.fix (r := (· < · : Ordinal.{u} → Ordinal.{u} → Prop)) wellFounded_lt
    fun i ih =>
      if h : Order.IsSuccPrelimit i then
        if i = 0 then β₀ else ⨆ j : Set.Iio i, ih j.1 (Set.mem_Iio.mp j.2)
      else
        have hex : ∃ j, CovBy j i := by
          by_contra hno
          exact h (fun j hj => hno ⟨j, hj⟩)
        (2 : Cardinal.{u}) ^ ih (Classical.choose hex) (Classical.choose_spec hex).1 + σ + b

/-- **Infra `infra_69_pad_recursion_closed`.** The `σ⁺` supremum of the profile recursion lies
strictly below `μ`. This is the paper's closure under the whole recursion. It is not inherited
from `IsClosurePoint {D.t, g}`. -/
def infra_69_pad_recursion_closed (σ b β₀ μ : Cardinal.{u}) : Prop :=
  infra_69_pad_recursion σ b β₀ (Order.succ σ).ord < μ

end
end AEC
end

-- from AEC/Section6/UniformApproximations.lean
section
namespace AEC
section
universe u
open FirstOrder Cardinal
variable {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}}
    {W : WorkingScheme K S}
open Function

/-- Eligible levels on which every smaller test size is profile-recursion closed. -/
def recursionClosedLevels (P : SingleModelData K) (σ : Cardinal.{u}) : Set Cardinal.{u} :=
  {μ | μ ∈ P.eligible ∧ ∀ β₀, β₀ < μ →
    infra_69_pad_recursion_closed σ (max (ls K) ℵ₀) β₀ μ}

end
end AEC
end

-- from AEC/Section6/TestCardinal.lean
section
namespace AEC
section
universe u
open Cardinal

/-- Equation (1). For a testing function `g` and the fixed label bound `b`,
`c(σ, τ) = 2^{g(σ) + b + σ + τ}`. -/
noncomputable def testPair (b : Cardinal.{u}) (g : Cardinal.{u} → Cardinal.{u})
    (σ τ : Cardinal.{u}) : Cardinal.{u} :=
  (2 : Cardinal.{u}) ^ (g σ + b + σ + τ)

/-- `c(σ) = c(σ, ℵ₀)`. -/
noncomputable def testCardinal (b : Cardinal.{u}) (g : Cardinal.{u} → Cardinal.{u})
    (σ : Cardinal.{u}) : Cardinal.{u} :=
  testPair b g σ aleph0

end
end AEC
end

-- from AEC/Section6/BoundedProducts.lean
section
namespace AEC
section
universe u
open Cardinal FirstOrder
variable {K : AbstractElementaryClass.{u}}

/-- The joint of a free lift with a query from its base, read on the source index of `q`. -/
def infra_612_anchored {qIdx yIdx ι : Type u} {XB XY : SystemObject K oneVertexShape}
    (e : qIdx ≃ yIdx) (incl : SystemArrow K oneVertexShape XB XY)
    (val : yIdx → Occurrence K oneVertexShape XY)
    (Z : ι → Occurrence K oneVertexShape XB) : qIdx ⊕ ι → Occurrence K oneVertexShape XY
  | Sum.inl i => val (e i)
  | Sum.inr j => ⟨(Z j).1, incl.onVertex (Z j).1 (Z j).2⟩

end
end AEC
end

-- from AEC/Section6/LocalCharacter.lean
section
namespace AEC
section
universe u
open Cardinal FirstOrder Function
set_option linter.unusedVariables false
variable {K : AbstractElementaryClass.{u}}

/-- Push an occurrence along a one-vertex arrow. -/
abbrev pushOcc {X Y : SystemObject K oneVertexShape}
    (f : SystemArrow K oneVertexShape X Y) (x : Occurrence K oneVertexShape X) :
    Occurrence K oneVertexShape Y :=
  ⟨x.1, f.onVertex x.1 x.2⟩

/-- An increasing chain of objects at one eligible level, indexed by a nonzero limit
ordinal, together with a cocone whose legs jointly cover the union. -/
structure SameLevelChain (P : SingleModelData K) {μ : Cardinal.{u}}
    (hμ : μ ∈ P.eligible) where
  δ : Ordinal.{u}
  hlim : (0 : Ordinal.{u}) < δ ∧ Order.IsSuccLimit δ
  obj : (i : Ordinal.{u}) → i < δ → P.scheme.Object μ hμ
  le : ∀ {i j : Ordinal.{u}} (hi : i < δ) (hj : j < δ), i ≤ j →
    SystemArrow K oneVertexShape
      (P.scheme.asSystem hμ (obj i hi)) (P.scheme.asSystem hμ (obj j hj))
  le_arrow : ∀ {i j : Ordinal.{u}} (hi : i < δ) (hj : j < δ) (hij : i ≤ j),
    P.scheme.permitted (X := obj i hi) (Y := obj j hj) (le hi hj hij)
  le_comp : ∀ {i j k : Ordinal.{u}} (hi : i < δ) (hj : j < δ) (hk : k < δ)
    (hij : i ≤ j) (hjk : j ≤ k),
    SystemArrow.comp (le hi hj hij) (le hj hk hjk) = le hi hk (hij.trans hjk)
  unionObj : P.scheme.Object μ hμ
  toUnion : ∀ (i : Ordinal.{u}) (hi : i < δ),
    SystemArrow K oneVertexShape
      (P.scheme.asSystem hμ (obj i hi)) (P.scheme.asSystem hμ unionObj)
  toUnion_arrow : ∀ i (hi : i < δ),
    P.scheme.permitted (X := obj i hi) (Y := unionObj) (toUnion i hi)
  toUnion_comp : ∀ {i j : Ordinal.{u}} (hi : i < δ) (hj : j < δ) (hij : i ≤ j),
    SystemArrow.comp (le hi hj hij) (toUnion j hj) = toUnion i hi
  joint : ∀ x : Occurrence K oneVertexShape (P.scheme.asSystem hμ unionObj),
    ∃ i : Ordinal.{u}, ∃ hi : i < δ,
      ∃ y : Occurrence K oneVertexShape (P.scheme.asSystem hμ (obj i hi)),
        pushOcc (toUnion i hi) y = x

end
end AEC
end

-- from AEC/Section6/FreshStrip.lean
section
namespace AEC
section
universe u
open Cardinal FirstOrder Function
attribute [local instance] Classical.propDecidable
variable {K : AbstractElementaryClass.{u}}

/-- Eligible levels at which every smaller infinite length is profile-recursion closed.
Approximation sequences for the exhaustion are taken at those lengths. -/
def infra_615_closed (P : SingleModelData K) : Set Cardinal.{u} :=
  {μ | μ ∈ P.eligible ∧ ∀ σ, ℵ₀ ≤ σ → σ < μ → ∀ β₀, β₀ < μ →
    infra_69_pad_recursion_closed σ (max (ls K) ℵ₀) β₀ μ}

end
end AEC
end

-- from AEC/Section6/Results.lean
section
namespace AEC
section
universe u
set_option linter.unusedVariables false
open FirstOrder Cardinal

/-- `T` is an unbounded subclass of the eligible levels. -/
def Tail (S T : Set Cardinal.{u}) : Prop :=
  T ⊆ S ∧ ∀ κ : Cardinal.{u}, ∃ μ, κ ≤ μ ∧ μ ∈ T

theorem Tail.mem {S T : Set Cardinal.{u}} (h : Tail S T) {μ : Cardinal.{u}}
    (hμ : μ ∈ T) : μ ∈ S := by
  admit -- proved in repo: AEC/Section6/Results.lean

end
end AEC
end

-- from AEC/Section7/IsolationBound.lean
section
namespace AEC
section
universe u
open Cardinal FirstOrder Function
attribute [local instance] Classical.propDecidable
noncomputable section
variable {K : AbstractElementaryClass.{u}}

/-- Testing / approximation cardinal used to size the uniform fragment. -/
noncomputable def infra_73_chi (P : SingleModelData K) (σ : Cardinal.{u}) : Cardinal.{u} :=
  max (testCardinal (max (ls K) ℵ₀) P.g σ) (P.g σ + max (ls K) ℵ₀)

/-- `h(σ)` dominates the approximation-family enumeration used as `Z₀`. -/
noncomputable def infra_73_h (P : SingleModelData K) (σ : Cardinal.{u}) : Cardinal.{u} :=
  Order.succ (max σ (infra_73_chi P σ))

def infra_73_tailSet (P : SingleModelData K) (σ : Cardinal.{u}) : Set Cardinal.{u} :=
  {μ | μ ∈ recursionClosedLevels P σ ∧ Order.succ (max σ (infra_73_h P σ)) ≤ μ}

/-- A parameter list `Z` in `B` is a sequence-move of `Z₀` in `A` when every copy of the
approximation family keeps its diagram. -/
def infra_73_isMove
    {P : SingleModelData K} {μ : Cardinal.{u}} {hμ : μ ∈ P.eligible}
    {A B : P.scheme.Object μ hμ}
    (f : SystemArrow K oneVertexShape (P.scheme.asSystem hμ A) (P.scheme.asSystem hμ B))
    {q : TupleOver K oneVertexShape P.scheme hμ A}
    (seq : ApproximationSequence q) {ι : Type u}
    (Z : ι → Occurrence K oneVertexShape (P.scheme.asSystem hμ B))
    (Z0 : ι → Occurrence K oneVertexShape (P.scheme.asSystem hμ A)) : Prop :=
  ∀ i : seq.κIndex,
    P.scheme.DiagramEq (X := A) (Y := B)
      (seqJoint (seq.family i) Z0)
      (seqJoint
        (fun j => ⟨(seq.family i j).1, f.onVertex (seq.family i j).1 (seq.family i j).2⟩)
        Z)

/-- English free evaluation: on a long approximation sequence, every small sequence-move
`Z` of `Z₀` is answered by `q` on `Z₀`. The moved list `pushParams f Z₀` is what an
extension automatically matches; the clause here is the original query `Z`.

`SameDiagramAt` does not concatenate. A `DiagramEq` is one strong map of the hulls
matching that list (`SameStrongClass`), and `preserves_atomic` sees equalities only
inside the list. Separate equalities of a head and a tail therefore do not yield the
joint, so `DiagramEq (Sum.elim xs xs') (Sum.elim ys ys')` is not available from
`DiagramEq xs ys` and `DiagramEq xs' ys'`. The gap in `IsTiedFree` is exactly that
joint: `hExt` matches `typeJoint q Z₀` with `anchored (pushParams f Z₀)`, while a
sequence-move only identifies the parameter lists `Z₀` and `Z`. -/
def IsTiedFree
    {P : SingleModelData K} {μ : Cardinal.{u}} {hμ : μ ∈ P.eligible}
    {A B : P.scheme.Object μ hμ}
    (f : SystemArrow K oneVertexShape (P.scheme.asSystem hμ A) (P.scheme.asSystem hμ B))
    (q : TupleOver K oneVertexShape P.scheme hμ A)
    (qB : TupleOver K oneVertexShape P.scheme hμ B)
    (eB : q.idx ≃ qB.idx) : Prop :=
  ∀ (seq : ApproximationSequence q) {ι : Type u}
    (Z : ι → Occurrence K oneVertexShape (P.scheme.asSystem hμ B))
    (Z0 : ι → Occurrence K oneVertexShape (P.scheme.asSystem hμ A)),
    seq.τ + ℵ₀ < #(seq.κIndex) →
    #ι ≤ seq.τ → #ι < μ →
    infra_73_isMove f seq Z Z0 →
    P.scheme.DiagramEq (X := q.host) (Y := qB.host)
      (typeJoint (p := q) Z0)
      (infra_612_anchored eB qB.incl qB.val Z)

end
end
end AEC
end

-- from AEC/Section7/MixedLevel.lean
section
namespace AEC
section
universe u
open Cardinal FirstOrder Function
variable {K : AbstractElementaryClass.{u}}

/-- A **mixed-level sequence-move**: `Z` (in `B`, level `μ`) and `Z0` (in `A`, level `ν`) are
answered alike by every member of the approximation sequence, pushed along `f : A → B`. -/
def infra_78_isMoveMixed
    {P : SingleModelData K} {ν μ : Cardinal.{u}} {hν : ν ∈ P.eligible} {hμ : μ ∈ P.eligible}
    {A : P.scheme.Object ν hν} {B : P.scheme.Object μ hμ}
    (f : SystemArrow K oneVertexShape (P.scheme.asSystem hν A) (P.scheme.asSystem hμ B))
    {q : TupleOver K oneVertexShape P.scheme hν A}
    (seq : ApproximationSequence q) {ι : Type u}
    (Z : ι → Occurrence K oneVertexShape (P.scheme.asSystem hμ B))
    (Z0 : ι → Occurrence K oneVertexShape (P.scheme.asSystem hν A)) : Prop :=
  ∀ i : seq.κIndex,
    P.scheme.DiagramEq (X := A) (Y := B)
      (seqJoint (seq.family i) Z0)
      (seqJoint
        (fun j => ⟨(seq.family i j).1, f.onVertex (seq.family i j).1 (seq.family i j).2⟩)
        Z)

/-- **Mixed-level tied freeness**: `IsTiedFree` with the base `A` at level `ν` and `B` at level
`μ` (queries bounded below the smaller level `ν`). For `ν = μ` it has the same shape as
`IsTiedFree`. -/
def IsTiedFreeMixed
    {P : SingleModelData K} {ν μ : Cardinal.{u}} {hν : ν ∈ P.eligible} {hμ : μ ∈ P.eligible}
    {A : P.scheme.Object ν hν} {B : P.scheme.Object μ hμ}
    (f : SystemArrow K oneVertexShape (P.scheme.asSystem hν A) (P.scheme.asSystem hμ B))
    (q : TupleOver K oneVertexShape P.scheme hν A)
    (qB : TupleOver K oneVertexShape P.scheme hμ B)
    (eB : q.idx ≃ qB.idx) : Prop :=
  ∀ (seq : ApproximationSequence q) {ι : Type u}
    (Z : ι → Occurrence K oneVertexShape (P.scheme.asSystem hμ B))
    (Z0 : ι → Occurrence K oneVertexShape (P.scheme.asSystem hν A)),
    seq.τ + ℵ₀ < #(seq.κIndex) →
    #ι ≤ seq.τ → #ι < ν →
    infra_78_isMoveMixed f seq Z Z0 →
    P.scheme.DiagramEq (X := q.host) (Y := qB.host)
      (typeJoint (p := q) Z0)
      (infra_612_anchored eB qB.incl qB.val Z)

end
end AEC
end

-- from AEC/Section7/ProductIndependent.lean
section
namespace AEC
section
universe u
variable {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}}
    {W : WorkingScheme K S}
    {μ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible}
    {A : W.Object μ hμ}

/-- A list of tuples in one extension of `A` (finite entries: `TupleList.FiniteEach`; bounded
entries, Lemma 7.12(2): `#(indexAt i) < μ`). -/
structure TupleList (W : WorkingScheme K S) {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible)
    (A : W.Object μ hμ) where
  δ : Type u
  host : W.Object μ hμ
  incl : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ host)
  incl_arrow : W.permitted (X := A) (Y := host) incl
  indexAt : δ → Type u
  val : (i : δ) → indexAt i → Occurrence K S (W.asSystem hμ host)

/-- A list of *finite* tuples (the default of Section 7). -/
class TupleList.FiniteEach (L : TupleList W hμ A) : Prop where
  finite_each : ∀ i, Finite (L.indexAt i)

/-- The type over `A` of one entry of a tuple list. -/
def TupleList.one (L : TupleList W hμ A) (i : L.δ) : TupleOver K S W hμ A where
  ν := μ
  hν := hμ
  host := L.host
  incl := L.incl
  incl_arrow := L.incl_arrow
  idx := L.indexAt i
  val := L.val i

/-- The joint type over `A` of a finite sublist. -/
def TupleList.subConcat (L : TupleList W hμ A) (n : ℕ) (ix : Fin n → L.δ) :
    TupleOver K S W hμ A where
  ν := μ
  hν := hμ
  host := L.host
  incl := L.incl
  incl_arrow := L.incl_arrow
  idx := Σ i : Fin n, L.indexAt (ix i)
  val := fun p => L.val (ix p.1) p.2

end
end AEC
end

-- from AEC/Section7/ListChain.lean
section
namespace AEC
section
universe u
open Cardinal
variable {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}}
    {W : WorkingScheme K S}
    {μ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible}
    {A : W.Object μ hμ}

/-- The whole tuple of a list, indexed by `Σ i, L.indexAt i`. -/
def TupleList.whole (L : TupleList W hμ A) : TupleOver K S W hμ A where
  ν := μ
  hν := hμ
  host := L.host
  incl := L.incl
  incl_arrow := L.incl_arrow
  idx := Σ i, L.indexAt i
  val := fun p => L.val p.1 p.2

end
end AEC
end

-- from AEC/Section6/ProductTied.lean
section
namespace AEC
section
universe u
open Cardinal
variable {K : AbstractElementaryClass.{u}}

/-- **Product of types (tied).** `joint` is `p ⊗ q`: the type over `A` of a realization `x`
of `p` followed by a tied free lift `y` of `q` to the host of `x`. -/
def IsProductTied {P : SingleModelData K} {μ : Cardinal.{u}} {hμ : μ ∈ P.eligible}
    {A : P.scheme.Object μ hμ}
    (p q joint : TupleOver K oneVertexShape P.scheme hμ A) (e : p.idx ⊕ q.idx ≃ joint.idx) :
    Prop :=
  ∃ (x : TupleOver K oneVertexShape P.scheme hμ A) (ex : p.idx ≃ x.idx),
    SameGaloisType p x ex (Equiv.refl x.idx) ∧
    ∃ (y : TupleOver K oneVertexShape P.scheme x.hν x.host) (ey : q.idx ≃ y.idx),
      IsTiedFreeMixed x.incl q y ey ∧
      SameGaloisType joint (x.join y)
        (e.symm.trans (Equiv.sumCongr ex ey)) (Equiv.refl (x.idx ⊕ y.idx))

/-- **Finite products (tied).** `joint` is `b 0 ⊗ ⋯ ⊗ b (n-1)` (left-bracketed), with `E`
identifying the coordinates `Σ i, (b i).idx` with those of `joint`. -/
def IsFiniteProductTied {P : SingleModelData K} {μ : Cardinal.{u}} {hμ : μ ∈ P.eligible}
    {A : P.scheme.Object μ hμ} :
    (n : ℕ) → (b : Fin n → TupleOver K oneVertexShape P.scheme hμ A) →
    (joint : TupleOver K oneVertexShape P.scheme hμ A) →
    ((Σ i, (b i).idx) ≃ joint.idx) → Prop
  | 0, _, joint, _ => IsEmpty joint.idx
  | n + 1, b, joint, E =>
      ∃ (left : TupleOver K oneVertexShape P.scheme hμ A)
        (El : (Σ i : Fin n, (b i.castSucc).idx) ≃ left.idx),
        IsFiniteProductTied n (fun i => b i.castSucc) left El ∧
        ∃ e : left.idx ⊕ (b (Fin.last n)).idx ≃ joint.idx,
          IsProductTied left (b (Fin.last n)) joint e ∧
          (∀ (i : Fin n) (k : (b i.castSucc).idx), E ⟨i.castSucc, k⟩ = e (Sum.inl (El ⟨i, k⟩))) ∧
          (∀ k : (b (Fin.last n)).idx, E ⟨Fin.last n, k⟩ = e (Sum.inr k))

end
end AEC
end

-- from AEC/Section7/TiedListChain.lean
section
namespace AEC
noncomputable section
universe u
open Cardinal
variable {K : AbstractElementaryClass.{u}}
    {P : SingleModelData K}
    {μ : Cardinal.{u}}
    {hμ : μ ∈ P.eligible}
    {A : P.scheme.Object μ hμ}

/-- **Definition 7.10 (tied).** The list is product-independent over `A` when each finite
sublist (injective selection) has the tied product (`IsFiniteProductTied`, Proposition 6.12) of
its marginal types over `A`. -/
def ProductIndependentTied (L : TupleList P.scheme hμ A) : Prop :=
  ∀ (n : ℕ) (ix : Fin n → L.δ), Function.Injective ix →
    ∃ (joint : TupleOver K oneVertexShape P.scheme hμ A)
      (E : (Σ i, (L.one (ix i)).idx) ≃ joint.idx),
      IsFiniteProductTied n (fun i => L.one (ix i)) joint E ∧
      SameGaloisType (L.subConcat n ix) joint E (Equiv.refl joint.idx)

end
end AEC
end

-- from AEC/Section7/ProductFreeLevel.lean
section
namespace AEC
noncomputable section
universe u
open Cardinal
variable {K : AbstractElementaryClass.{u}}
variable {P : SingleModelData K}
    {μ : Cardinal.{u}}
    {hμ : μ ∈ P.eligible}

/-- The arity `σ + (g(σ) + LS(K))`: bounded tests of size `≤ g(σ) + LS(K)` together with the
marks. The level form of 7.5(3) is stated at levels closed at this arity as well (the paper's
"sufficiently closed eligible level"), since its symmetry step runs on `(b, c)`. -/
def infra_75_wide (P : SingleModelData K) (σ : Cardinal.{u}) : Cardinal.{u} :=
  σ + (P.g σ + ls K)

end
end AEC
end

-- from AEC/Section7/ClosureLevel.lean
section
universe u
open Cardinal
namespace AEC
variable {K : AbstractElementaryClass.{u}}

/-- **The closure tail of Prop 7.8.** Eligible levels `μ` lying in `infra_73_tailSet P σ` for
every infinite `σ < μ`, and limits of eligible levels. -/
def infra_78_closedTail (P : SingleModelData K) : Set Cardinal.{u} :=
  {μ | μ ∈ P.eligible ∧ (∀ σ, ℵ₀ ≤ σ → σ < μ → μ ∈ infra_73_tailSet P σ) ∧
    ∀ θ, θ < μ → ∃ ℓ, ℓ ∈ P.eligible ∧ θ < ℓ ∧ ℓ < μ}

end AEC
end

-- from AEC/Section7/Lemma712Products.lean
section
namespace AEC
noncomputable section
open Cardinal
variable {K : AbstractElementaryClass.{u}}
variable {P : SingleModelData K}
    {μ : Cardinal.{u}}
    {hμ : μ ∈ P.eligible}
    {A : P.scheme.Object μ hμ}

/-- The 7.12(1) levels: Theorem 7.9 levels above `infra_75_wide P ℵ₀`. -/
def infra_712_levels (P : SingleModelData K) : Set Cardinal.{u} :=
  {μ | μ ∈ infra_78_closedTail P ∧ μ ∈ infra_615_closed P ∧ infra_75_wide P ℵ₀ < μ}

end
end AEC
end

-- from AEC/Section7/Theorem713.lean
section
namespace AEC
section
universe u
open Cardinal
variable {K : AbstractElementaryClass.{u}}

/-- **Definition 7.7, tied form (cycle 90; widened to the English level quantifier, cycle 91).**
English: "A bounded marginal type `p` satisfies the continuity condition used here if the
following holds at every sufficiently closed eligible level to which `p` is freely lifted.
Suppose `X₀ ≤ X₁ ≤ ⋯ (i < δ)` is a continuous chain at that level, its union is an object at that
level, and a fixed realization `b` in a coupled extension satisfies
`tp(b/Xᵢ) = tp(b/X₀)^fr_{Xᵢ}` (`i < δ`). Then the same equality holds over the union. The type at
`X₀` is required to be the appropriate free lift of `p`."
Formalized: there is a tail `T` of eligible levels ("sufficiently closed") such that at every
`μ' ∈ T` with `μ ≤ μ'` (a level to which `p`, at level `μ`, is freely lifted), for every
continuous same-level chain at `μ'` (`SameLevelChain`, union an object at `μ'`), every base arrow
`A → X₀` (mixed level `μ → μ'`; a class embedding, `permitted`, as the English base inclusion
`A ≤ X₀` is — ruling cycle 93; the chain maps `Xᵢ → Xⱼ` and `Xᵢ → ⋃` are class embeddings by
`SameLevelChain.le_arrow` / `toUnion_arrow`, as in the English), and every realization `b` over the union at `μ'`: if `tp(b/X₀)` is
the tied free lift of `p` (`IsTiedFreeMixed`; for `μ' = μ` the shape of `IsTiedFree`) and
`tp(b/Xᵢ) = tp(b/X₀)^fr_{Xᵢ}` (tied) for every `i < δ`, then the same holds over the union.
**Ruling (cycle 94, option (a)):** "sufficiently closed" is made explicit: the tail `T` consists of
levels in `infra_78_closedTail P` (the Prop 7.8 closure tail: Lemma 7.6 / Prop 7.3 closure at every
infinite `σ` below the level), matching the English "every sufficiently closed eligible level".
Theorem 7.13 (2) (`infra_713_continuity`) supplies it with `T = infra_712_levels P`. -/
def SatisfiesContinuityTied {K : AbstractElementaryClass.{u}} {P : SingleModelData K}
    {μ : Cardinal.{u}} {hμ : μ ∈ P.eligible} {A : P.scheme.Object μ hμ}
    (p : TupleOver K oneVertexShape P.scheme hμ A) : Prop :=
  ∃ T, ∃ hT : Tail P.eligible T, T ⊆ infra_78_closedTail P ∧ ∀ μ' (hμ' : μ' ∈ T), μ ≤ μ' →
  ∀ (C : SameLevelChain P (Tail.mem hT hμ'))
    (g : SystemArrow K oneVertexShape (P.scheme.asSystem hμ A)
      (P.scheme.asSystem (Tail.mem hT hμ') (C.obj 0 C.hlim.1)))
    (_hg : P.scheme.permitted (X := A) (Y := C.obj 0 C.hlim.1) g)
    (b : TupleOver K oneVertexShape P.scheme (Tail.mem hT hμ') C.unionObj) (e : p.idx ≃ b.idx),
    b.ν = μ' →
    IsTiedFreeMixed g p (b.restrict (C.toUnion 0 C.hlim.1) (C.toUnion_arrow 0 C.hlim.1)) e →
    (∀ (i : Ordinal.{u}) (hi : i < C.δ),
      IsTiedFree (C.le C.hlim.1 hi (bot_le : (0 : Ordinal.{u}) ≤ i))
        (b.restrict (C.toUnion 0 C.hlim.1) (C.toUnion_arrow 0 C.hlim.1))
        (b.restrict (C.toUnion i hi) (C.toUnion_arrow i hi)) (Equiv.refl _)) →
    IsTiedFree (C.toUnion 0 C.hlim.1)
      (b.restrict (C.toUnion 0 C.hlim.1) (C.toUnion_arrow 0 C.hlim.1)) b (Equiv.refl _)

/-- **Theorem 7.13 (3), level-wise (statement; open tip `infra_713_realize`).** -/
def infra_713_realize_statement (P : SingleModelData K) : Prop :=
  ∀ {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible), μ ∈ infra_712_levels P →
    ∀ (X : P.scheme.Object μ hμ) (L : TupleList P.scheme hμ X) [LinearOrder L.δ] [L.FiniteEach]
      [WellFoundedLT L.δ], ProductIndependentTied L → #(Σ i, L.indexAt i) < μ →
        (∃ (Y : P.scheme.Object μ hμ)
          (f : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ Y))
          (b : L.whole.idx → Occurrence K oneVertexShape (P.scheme.asSystem hμ Y)),
          AllDominated f trivial L.whole.idx b ∧
          SameGaloisType L.whole (asTuple f trivial b) (Equiv.refl _) (Equiv.refl _) ∧
          ∃ (N : P.scheme.Object μ hμ)
            (h : SystemArrow K oneVertexShape (P.scheme.asSystem hμ L.host)
              (P.scheme.asSystem hμ N))
            (g : SystemArrow K oneVertexShape (P.scheme.asSystem hμ Y) (P.scheme.asSystem hμ N)),
            (∀ v, (g.onVertex v).comp (f.onVertex v) = (h.onVertex v).comp (L.incl.onVertex v)) ∧
            ∀ a, g.mapOcc (b a) = h.mapOcc (L.whole.val a))

/-- **Theorem 7.13 (3) for a finite list (proved, cycle 93).** When the concatenated index of the
list is finite, Theorem 7.9 at the level (`infra_79_existence_at`, `infra_79_primeness_same_level`)
gives the all-dominated realization, and it embeds over `X, b` into `L.host` itself. -/
theorem infra_713_realize_finite (P : SingleModelData K) {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible)
    (hl : μ ∈ infra_712_levels P) (X : P.scheme.Object μ hμ) (L : TupleList P.scheme hμ X)
    (hfin : Finite L.whole.idx) :
    ∃ (Y : P.scheme.Object μ hμ)
      (f : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ Y))
      (b : L.whole.idx → Occurrence K oneVertexShape (P.scheme.asSystem hμ Y)),
      AllDominated f trivial L.whole.idx b ∧
      SameGaloisType L.whole (asTuple f trivial b) (Equiv.refl _) (Equiv.refl _) ∧
      ∃ (N : P.scheme.Object μ hμ)
        (h : SystemArrow K oneVertexShape (P.scheme.asSystem hμ L.host)
          (P.scheme.asSystem hμ N))
        (g : SystemArrow K oneVertexShape (P.scheme.asSystem hμ Y) (P.scheme.asSystem hμ N)),
        (∀ v, (g.onVertex v).comp (f.onVertex v) = (h.onVertex v).comp (L.incl.onVertex v)) ∧
        ∀ a, g.mapOcc (b a) = h.mapOcc (L.whole.val a) := by
  admit -- cited by the proof; proved in repo: AEC/Section7/Theorem713.lean

end
end AEC
end

-- from AEC/Section7/Prop78General.lean
section
universe u
open Cardinal
namespace AEC
variable {K : AbstractElementaryClass.{u}}

/-- **Theorem 7.13 (3) for an infinite list (proved, cycle 94: from `infra_79_general`).** Follows from the
general Theorem 7.9 (`infra_79_general`); Definition 7.7 for the mark is clause (2). -/
theorem infra_713_realize_infinite (P : SingleModelData K) {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible)
    (hl : μ ∈ infra_712_levels P) (X : P.scheme.Object μ hμ) (L : TupleList P.scheme hμ X)
    [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ] (hPI : ProductIndependentTied L)
    (hS : #(Σ i, L.indexAt i) < μ) (_hinf : ¬ Finite L.whole.idx) :
    ∃ (Y : P.scheme.Object μ hμ)
      (f : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ Y))
      (b : L.whole.idx → Occurrence K oneVertexShape (P.scheme.asSystem hμ Y)),
      AllDominated f trivial L.whole.idx b ∧
      SameGaloisType L.whole (asTuple f trivial b) (Equiv.refl _) (Equiv.refl _) ∧
      ∃ (N : P.scheme.Object μ hμ)
        (h : SystemArrow K oneVertexShape (P.scheme.asSystem hμ L.host)
          (P.scheme.asSystem hμ N))
        (g : SystemArrow K oneVertexShape (P.scheme.asSystem hμ Y) (P.scheme.asSystem hμ N)),
        (∀ v, (g.onVertex v).comp (f.onVertex v) = (h.onVertex v).comp (L.incl.onVertex v)) ∧
        ∀ a, g.mapOcc (b a) = h.mapOcc (L.whole.val a) := by
  admit -- cited by the proof; proved in repo: AEC/Section7/Prop78General.lean

/-- **Theorem 7.13 (3) (proved, cycle 94):** the finite case `infra_713_realize_finite`, the
infinite case `infra_713_realize_infinite`. -/
theorem infra_713_realize (P : SingleModelData K) : infra_713_realize_statement P := by
  admit -- cited by the proof; proved in repo: AEC/Section7/Prop78General.lean

end AEC
end

-- from AEC/Section7/Results.lean
section
namespace AEC
section
universe u
set_option linter.unusedVariables false
open Cardinal

/-- **Theorem 7.13 (restated cycle 90 to the tied notions, per the cycle-76 7.12 precedent).**
At the levels of a tail, let `L = (bᵢ)_{i<δ}` be a *bounded* (`#(Σ i, idx bᵢ) < μ`)
product-independent (`ProductIndependentTied`) well-ordered list of finite tuples
(`TupleList.FiniteEach`) over `X`.
(1a) Its whole type is determined by the product data on finite sublists: any other such list
with the same marginal types has the same whole type.
(1b) Its tied free lift `q` along `X → B` is product-independent (each finite sublist of `q` has
the tied finite product of the lifted marginals) and is the unique whole type over `B` with the
lifted finite data (any `q'` over `B` whose finite subtuples have the types of those of `q` has
the type of `q`).
The base arrow `f : X → B` in (1b) is assumed `permitted` (a class embedding): the English takes
`B ≥ X` in the class (ruling cycle 93; `IsTiedFree` alone does not imply it).
(2) The marked marginal `tp(b/X)` satisfies Definition 7.7 (`SatisfiesContinuityTied`).
(3) There is an all-dominated object `Y` over `X + b` realizing it, and `Y` embeds over these data
into an actual ambient containing the given list. -/
theorem theorem_7_13 {K : AbstractElementaryClass.{u}} (P : SingleModelData K) :
    ∃ T, ∃ hT : Tail P.eligible T,
      ∀ μ (hμ : μ ∈ T) (X : P.scheme.Object μ (Tail.mem hT hμ))
        (L : TupleList P.scheme (Tail.mem hT hμ) X) [LinearOrder L.δ] [L.FiniteEach]
        [WellFoundedLT L.δ],
        ProductIndependentTied L → #(Σ i, L.indexAt i) < μ →
        -- (1a) uniqueness from finite product data
        (∀ (L' : TupleList P.scheme (Tail.mem hT hμ) X) [L'.FiniteEach] (e : L.δ ≃ L'.δ)
            (ei : ∀ i, L.indexAt i ≃ L'.indexAt (e i)),
          ProductIndependentTied L' →
          (∀ i, SameGaloisType (L.one i) (L'.one (e i)) (ei i) (Equiv.refl _)) →
          SameGaloisType L.whole L'.whole (Equiv.sigmaCongr e ei) (Equiv.refl _)) ∧
        -- (1b) the tied free lift is product-independent and determined by its finite data
        (∀ (B : P.scheme.Object μ (Tail.mem hT hμ))
            (f : SystemArrow K oneVertexShape (P.scheme.asSystem _ X) (P.scheme.asSystem _ B))
            (hf : P.scheme.permitted (X := X) (Y := B) f)
            (q : TupleOver K oneVertexShape P.scheme (Tail.mem hT hμ) B)
            (eq : L.whole.idx ≃ q.idx),
          IsTiedFree f L.whole q eq → q.ν = μ →
          (∀ (n : ℕ) (ix : Fin n → L.δ), Function.Injective ix →
            ∃ (joint : TupleOver K oneVertexShape P.scheme (Tail.mem hT hμ) B)
              (E : (Σ s, ((q.reindex (fun a : L.indexAt (ix s) => eq ⟨ix s, a⟩))).idx) ≃
                joint.idx),
              IsFiniteProductTied n (fun s => q.reindex (fun a : L.indexAt (ix s) => eq ⟨ix s, a⟩))
                joint E ∧
              SameGaloisType
                (q.reindex (fun p : Σ s : Fin n, L.indexAt (ix s) => eq ⟨ix p.1, p.2⟩)) joint E
                (Equiv.refl _)) ∧
          ∀ (q' : TupleOver K oneVertexShape P.scheme (Tail.mem hT hμ) B) (eq' : q.idx ≃ q'.idx),
            q'.ν = μ →
            (∀ (ι : Type u) [Finite ι] (ix : ι → q.idx), Function.Injective ix →
              SameGaloisType (q.reindex ix) (q'.reindex (fun s => eq' (ix s)))
                (Equiv.refl _) (Equiv.refl _)) →
            SameGaloisType q q' eq' (Equiv.refl _)) ∧
        -- (2) continuity (Definition 7.7, tied)
        SatisfiesContinuityTied L.whole ∧
        -- (3) all-dominated realization, embedding into an ambient containing the list
        (∃ (Y : P.scheme.Object μ (Tail.mem hT hμ))
          (f : SystemArrow K oneVertexShape (P.scheme.asSystem _ X) (P.scheme.asSystem _ Y))
          (b : L.whole.idx → Occurrence K oneVertexShape (P.scheme.asSystem _ Y)),
          AllDominated f trivial L.whole.idx b ∧
          SameGaloisType L.whole (asTuple f trivial b) (Equiv.refl _) (Equiv.refl _) ∧
          ∃ (N : P.scheme.Object μ (Tail.mem hT hμ))
            (h : SystemArrow K oneVertexShape (P.scheme.asSystem _ L.host)
              (P.scheme.asSystem _ N))
            (g : SystemArrow K oneVertexShape (P.scheme.asSystem _ Y) (P.scheme.asSystem _ N)),
            (∀ v, (g.onVertex v).comp (f.onVertex v) = (h.onVertex v).comp (L.incl.onVertex v)) ∧
            ∀ a, g.mapOcc (b a) = h.mapOcc (L.whole.val a)) := by
  admit -- cited by the proof; proved in repo: AEC/Section7/Results.lean

end
end AEC
end

-- from AEC/Section7/GeneralVocabulary.lean
section
universe u
open Cardinal FirstOrder
namespace AEC.General
noncomputable section
variable {K : AbstractElementaryClass.{u}}

/-- **The closure tail.** Members of the eligible subclass `T` (Convention 5.3) closed at every
infinite `σ` below them (`infra_73_tailSet P σ`: profile-recursion closed at `σ` and above `h(σ)`),
and limits of members of `T`: the refined subclass of the second paragraph of Convention 5.3
(abstraction of `infra_78_closedTail P`). -/
def closureTail (P : SingleModelData K) (T : Set Cardinal.{u}) : Set Cardinal.{u} :=
  {μ | μ ∈ T ∧ (∀ σ, ℵ₀ ≤ σ → σ < μ → μ ∈ infra_73_tailSet P σ) ∧
    ∀ θ, θ < μ → ∃ ℓ, ℓ ∈ T ∧ θ < ℓ ∧ ℓ < μ}

/-- **Level-closure abstraction.** The paper's "sufficiently closed eligible level" is relative to the
stable-diagram function `D` of Proposition 4.2, the placed-testing bound `g` of Proposition 4.8 and the
order presentation of Theorem 2.6 (properties of `K`; in the single-model package they are the fields
of `SingleModelData`, used here only through those fields). Given the eligible subclass `T` of
Convention 5.3, a level closure is such data `P` together with the unboundedness of the refined
subclass `closureTail P T` inside `T`. -/
structure LevelClosure {S : SystemShape.{u}} (W : WorkingScheme K S) (T : Set Cardinal.{u}) where
  P : SingleModelData K
  tail_unbounded : ∀ κ : Cardinal.{u}, ∃ μ, κ ≤ μ ∧ μ ∈ closureTail P T

/-- The closure tail of a level closure. -/
def LevelClosure.tail {S : SystemShape.{u}} {W : WorkingScheme K S} {T : Set Cardinal.{u}}
    (C : LevelClosure W T) : Set Cardinal.{u} :=
  closureTail C.P T

/-- The joint of a free lift with a query from its base, read on the source index of `q`. -/
def infra_612_anchored {qIdx yIdx ι : Type u} {XB XY : SystemObject K S}
    (e : qIdx ≃ yIdx) (incl : SystemArrow K S XB XY)
    (val : yIdx → Occurrence K S XY)
    (Z : ι → Occurrence K S XB) : qIdx ⊕ ι → Occurrence K S XY
  | Sum.inl i => val (e i)
  | Sum.inr j => ⟨(Z j).1, incl.onVertex (Z j).1 (Z j).2⟩

/-- A parameter list `Z` in `B` is a sequence-move of `Z₀` in `A` when every copy of the
approximation family keeps its diagram. -/
def infra_73_isMove
    {S : SystemShape.{u}} {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {A B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
    {q : TupleOver K S W hμ A}
    (seq : ApproximationSequence q) {ι : Type u}
    (Z : ι → Occurrence K S (W.asSystem hμ B))
    (Z0 : ι → Occurrence K S (W.asSystem hμ A)) : Prop :=
  ∀ i : seq.κIndex,
    W.DiagramEq (X := A) (Y := B)
      (seqJoint (seq.family i) Z0)
      (seqJoint
        (fun j => ⟨(seq.family i j).1, f.onVertex (seq.family i j).1 (seq.family i j).2⟩)
        Z)

/-- English free evaluation: on a long approximation sequence, every small sequence-move
`Z` of `Z₀` is answered by `q` on `Z₀`. The moved list `pushParams f Z₀` is what an
extension automatically matches; the clause here is the original query `Z`.

`SameDiagramAt` does not concatenate. A `DiagramEq` is one strong map of the hulls
matching that list (`SameStrongClass`), and `preserves_atomic` sees equalities only
inside the list. Separate equalities of a head and a tail therefore do not yield the
joint, so `DiagramEq (Sum.elim xs xs') (Sum.elim ys ys')` is not available from
`DiagramEq xs ys` and `DiagramEq xs' ys'`. The gap in `IsTiedFree` is exactly that
joint: `hExt` matches `typeJoint q Z₀` with `anchored (pushParams f Z₀)`, while a
sequence-move only identifies the parameter lists `Z₀` and `Z`. -/
def IsTiedFree
    {S : SystemShape.{u}} {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {A B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
    (q : TupleOver K S W hμ A)
    (qB : TupleOver K S W hμ B)
    (eB : q.idx ≃ qB.idx) : Prop :=
  ∀ (seq : ApproximationSequence q) {ι : Type u}
    (Z : ι → Occurrence K S (W.asSystem hμ B))
    (Z0 : ι → Occurrence K S (W.asSystem hμ A)),
    seq.τ + ℵ₀ < #(seq.κIndex) →
    #ι ≤ seq.τ → #ι < μ →
    infra_73_isMove f seq Z Z0 →
    W.DiagramEq (X := q.host) (Y := qB.host)
      (typeJoint (p := q) Z0)
      (infra_612_anchored eB qB.incl qB.val Z)

/-- A **mixed-level sequence-move**: `Z` (in `B`, level `μ`) and `Z0` (in `A`, level `ν`) are
answered alike by every member of the approximation sequence, pushed along `f : A → B`. -/
def infra_78_isMoveMixed
    {S : SystemShape.{u}} {W : WorkingScheme K S} {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    {q : TupleOver K S W hν A}
    (seq : ApproximationSequence q) {ι : Type u}
    (Z : ι → Occurrence K S (W.asSystem hμ B))
    (Z0 : ι → Occurrence K S (W.asSystem hν A)) : Prop :=
  ∀ i : seq.κIndex,
    W.DiagramEq (X := A) (Y := B)
      (seqJoint (seq.family i) Z0)
      (seqJoint
        (fun j => ⟨(seq.family i j).1, f.onVertex (seq.family i j).1 (seq.family i j).2⟩)
        Z)

/-- **Mixed-level tied freeness**: `IsTiedFree` with the base `A` at level `ν` and `B` at level
`μ` (queries bounded below the smaller level `ν`). For `ν = μ` it has the same shape as
`IsTiedFree`. -/
def IsTiedFreeMixed
    {S : SystemShape.{u}} {W : WorkingScheme K S} {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (q : TupleOver K S W hν A)
    (qB : TupleOver K S W hμ B)
    (eB : q.idx ≃ qB.idx) : Prop :=
  ∀ (seq : ApproximationSequence q) {ι : Type u}
    (Z : ι → Occurrence K S (W.asSystem hμ B))
    (Z0 : ι → Occurrence K S (W.asSystem hν A)),
    seq.τ + ℵ₀ < #(seq.κIndex) →
    #ι ≤ seq.τ → #ι < ν →
    infra_78_isMoveMixed f seq Z Z0 →
    W.DiagramEq (X := q.host) (Y := qB.host)
      (typeJoint (p := q) Z0)
      (infra_612_anchored eB qB.incl qB.val Z)

/-- **Product of types (tied).** `joint` is `p ⊗ q`: the type over `A` of a realization `x`
of `p` followed by a tied free lift `y` of `q` to the host of `x`. -/
def IsProductTied {S : SystemShape.{u}} {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {A : W.Object μ hμ}
    (p q joint : TupleOver K S W hμ A) (e : p.idx ⊕ q.idx ≃ joint.idx) :
    Prop :=
  ∃ (x : TupleOver K S W hμ A) (ex : p.idx ≃ x.idx),
    SameGaloisType p x ex (Equiv.refl x.idx) ∧
    ∃ (y : TupleOver K S W x.hν x.host) (ey : q.idx ≃ y.idx),
      IsTiedFreeMixed x.incl q y ey ∧
      SameGaloisType joint (x.join y)
        (e.symm.trans (Equiv.sumCongr ex ey)) (Equiv.refl (x.idx ⊕ y.idx))

/-- **Finite products (tied).** `joint` is `b 0 ⊗ ⋯ ⊗ b (n-1)` (left-bracketed), with `E`
identifying the coordinates `Σ i, (b i).idx` with those of `joint`. -/
def IsFiniteProductTied {S : SystemShape.{u}} {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {A : W.Object μ hμ} :
    (n : ℕ) → (b : Fin n → TupleOver K S W hμ A) →
    (joint : TupleOver K S W hμ A) →
    ((Σ i, (b i).idx) ≃ joint.idx) → Prop
  | 0, _, joint, _ => IsEmpty joint.idx
  | n + 1, b, joint, E =>
      ∃ (left : TupleOver K S W hμ A)
        (El : (Σ i : Fin n, (b i.castSucc).idx) ≃ left.idx),
        IsFiniteProductTied n (fun i => b i.castSucc) left El ∧
        ∃ e : left.idx ⊕ (b (Fin.last n)).idx ≃ joint.idx,
          IsProductTied left (b (Fin.last n)) joint e ∧
          (∀ (i : Fin n) (k : (b i.castSucc).idx), E ⟨i.castSucc, k⟩ = e (Sum.inl (El ⟨i, k⟩))) ∧
          (∀ k : (b (Fin.last n)).idx, E ⟨Fin.last n, k⟩ = e (Sum.inr k))

/-- An increasing chain of objects at one eligible level, indexed by a nonzero limit
ordinal, together with a cocone whose legs jointly cover the union. -/
structure SameLevelChain {S : SystemShape.{u}} (W : WorkingScheme K S) {μ : Cardinal.{u}}
    (hμ : μ ∈ W.eligible) where
  δ : Ordinal.{u}
  hlim : (0 : Ordinal.{u}) < δ ∧ Order.IsSuccLimit δ
  obj : (i : Ordinal.{u}) → i < δ → W.Object μ hμ
  le : ∀ {i j : Ordinal.{u}} (hi : i < δ) (hj : j < δ), i ≤ j →
    SystemArrow K S
      (W.asSystem hμ (obj i hi)) (W.asSystem hμ (obj j hj))
  le_arrow : ∀ {i j : Ordinal.{u}} (hi : i < δ) (hj : j < δ) (hij : i ≤ j),
    W.permitted (X := obj i hi) (Y := obj j hj) (le hi hj hij)
  le_comp : ∀ {i j k : Ordinal.{u}} (hi : i < δ) (hj : j < δ) (hk : k < δ)
    (hij : i ≤ j) (hjk : j ≤ k),
    SystemArrow.comp (le hi hj hij) (le hj hk hjk) = le hi hk (hij.trans hjk)
  unionObj : W.Object μ hμ
  toUnion : ∀ (i : Ordinal.{u}) (hi : i < δ),
    SystemArrow K S
      (W.asSystem hμ (obj i hi)) (W.asSystem hμ unionObj)
  toUnion_arrow : ∀ i (hi : i < δ),
    W.permitted (X := obj i hi) (Y := unionObj) (toUnion i hi)
  toUnion_comp : ∀ {i j : Ordinal.{u}} (hi : i < δ) (hj : j < δ) (hij : i ≤ j),
    SystemArrow.comp (le hi hj hij) (toUnion j hj) = toUnion i hi
  joint : ∀ x : Occurrence K S (W.asSystem hμ unionObj),
    ∃ i : Ordinal.{u}, ∃ hi : i < δ,
      ∃ y : Occurrence K S (W.asSystem hμ (obj i hi)),
        (toUnion i hi).mapOcc y = x

/-- **Definition 7.7 (continuity, tied), general scheme.** As `SatisfiesContinuityTied`, with the
closure tail of the level closure `C`. -/
def SatisfiesContinuityTied {S : SystemShape.{u}} {W : WorkingScheme K S} {T5 : Set Cardinal.{u}} (C : LevelClosure W T5)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    (p : TupleOver K S W hμ A) : Prop :=
  ∃ T, ∃ hT : Tail W.eligible T, T ⊆ C.tail ∧ ∀ μ' (hμ' : μ' ∈ T), μ ≤ μ' →
  ∀ (C' : SameLevelChain W (Tail.mem hT hμ'))
    (g : SystemArrow K S (W.asSystem hμ A)
      (W.asSystem (Tail.mem hT hμ') (C'.obj 0 C'.hlim.1)))
    (_hg : W.permitted (X := A) (Y := C'.obj 0 C'.hlim.1) g)
    (b : TupleOver K S W (Tail.mem hT hμ') C'.unionObj) (e : p.idx ≃ b.idx),
    b.ν = μ' →
    IsTiedFreeMixed g p (b.restrict (C'.toUnion 0 C'.hlim.1) (C'.toUnion_arrow 0 C'.hlim.1)) e →
    (∀ (i : Ordinal.{u}) (hi : i < C'.δ),
      IsTiedFree (C'.le C'.hlim.1 hi (bot_le : (0 : Ordinal.{u}) ≤ i))
        (b.restrict (C'.toUnion 0 C'.hlim.1) (C'.toUnion_arrow 0 C'.hlim.1))
        (b.restrict (C'.toUnion i hi) (C'.toUnion_arrow i hi)) (Equiv.refl _)) →
    IsTiedFree (C'.toUnion 0 C'.hlim.1)
      (b.restrict (C'.toUnion 0 C'.hlim.1) (C'.toUnion_arrow 0 C'.hlim.1)) b (Equiv.refl _)

end
end AEC.General
end

-- from AEC/Section7/GeneralVocabulary.lean
section
universe u
open Cardinal FirstOrder
namespace AEC.General
noncomputable section
variable {K : AbstractElementaryClass.{u}}
section
variable {S : SystemShape.{u}}
    {W : WorkingScheme K S}
    {μ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible}
    {A : W.Object μ hμ}

/-- **Definition 7.10 (tied).** The list is product-independent over `A` when each finite
sublist (injective selection) has the tied product (`IsFiniteProductTied`, Proposition 6.12) of
its marginal types over `A`. -/
def ProductIndependentTied (L : TupleList W hμ A) : Prop :=
  ∀ (n : ℕ) (ix : Fin n → L.δ), Function.Injective ix →
    ∃ (joint : TupleOver K S W hμ A)
      (E : (Σ i, (L.one (ix i)).idx) ≃ joint.idx),
      IsFiniteProductTied n (fun i => L.one (ix i)) joint E ∧
      SameGaloisType (L.subConcat n ix) joint E (Equiv.refl joint.idx)

end
end
end AEC.General
end

-- from AEC/Section7/GeneralPackage.lean
section
universe u
open Cardinal FirstOrder
namespace AEC
variable {K : AbstractElementaryClass.{u}}

/-- The K-level data of Proposition 4.2 (stable diagram `D`), Theorem 2.6 (order presentation `E`) and
Proposition 4.8 (placed-testing bound `g`) for a class categorical in unboundedly many cardinals, as
in the proof of Proposition 5.6. -/
noncomputable def singleModelData_of_categorical (K : AbstractElementaryClass.{u})
    [CategoricalUnbounded K] : SingleModelData K :=
  let D : StableDiagram K := Classical.choice (proposition_4_2 K)
  let hEx := exists_orderPresentation_of_categoricalUnbounded K
  let E : OrderPresentation K := Classical.choose hEx
  let hE := (Classical.choose_spec hEx).1
  let hg := exists_placedTester E D
  ⟨D, Classical.choose hg, E, hE, (Classical.choose_spec hg).2.2⟩

/-- **Theorem 7.13 (Path-A packaging).** On `W = Cl.P.scheme` and the tail `Cl.tail ⊆ T5`,
let `L = (bᵢ)_{i<δ}` be a *bounded* (`#(Σ i, idx bᵢ) < μ`)
product-independent (`ProductIndependentTied`) well-ordered list of finite tuples
(`TupleList.FiniteEach`) over `X`.
(1a) Its whole type is determined by the product data on finite sublists: any other such list
with the same marginal types has the same whole type.
(1b) Its tied free lift `q` along `X → B` is product-independent (each finite sublist of `q` has
the tied finite product of the lifted marginals) and is the unique whole type over `B` with the
lifted finite data (any `q'` over `B` whose finite subtuples have the types of those of `q` has
the type of `q`).
The base arrow `f : X → B` in (1b) is assumed `permitted` (a class embedding): the English takes
`B ≥ X` in the class (ruling cycle 93; `IsTiedFree` alone does not imply it).
(2) The marked marginal `tp(b/X)` satisfies Definition 7.7 (`SatisfiesContinuityTied`).
(3) There is an all-dominated object `Y` over `X + b` realizing it, and `Y` embeds over these data
into an actual ambient containing the given list. Both objects and the common ambient are
at `μ`; continuity tests chains at every `ν ≥ μ` on `Cl.tail`, not just at `μ`.
The arbitrary-scheme versions of these statements do not follow from `LevelClosure` alone. -/
theorem general_theorem_7_13 {W : WorkingScheme K oneVertexShape} (hW : IsWorkingPackage W)
    [CategoricalUnbounded K] (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) (hPack : W = Cl.P.scheme) :
    ∃ T, ∃ hT : Tail W.eligible T,
      T ⊆ T5 ∧
      ∀ μ (hμ : μ ∈ T) (X : W.Object μ (Tail.mem hT hμ))
        (L : TupleList W (Tail.mem hT hμ) X) [LinearOrder L.δ] [L.FiniteEach]
        [WellFoundedLT L.δ],
        General.ProductIndependentTied L → #(Σ i, L.indexAt i) < μ →
        -- (1a) uniqueness from finite product data
        (∀ (L' : TupleList W (Tail.mem hT hμ) X) [L'.FiniteEach] (e : L.δ ≃ L'.δ)
            (ei : ∀ i, L.indexAt i ≃ L'.indexAt (e i)),
          General.ProductIndependentTied L' →
          (∀ i, SameGaloisType (L.one i) (L'.one (e i)) (ei i) (Equiv.refl _)) →
          SameGaloisType L.whole L'.whole (Equiv.sigmaCongr e ei) (Equiv.refl _)) ∧
        -- (1b) the tied free lift is product-independent and determined by its finite data
        (∀ (B : W.Object μ (Tail.mem hT hμ))
            (f : SystemArrow K oneVertexShape (W.asSystem _ X) (W.asSystem _ B))
            (hf : W.permitted (X := X) (Y := B) f)
            (q : TupleOver K oneVertexShape W (Tail.mem hT hμ) B)
            (eq : L.whole.idx ≃ q.idx),
          General.IsTiedFree f L.whole q eq → q.ν = μ →
          (∀ (n : ℕ) (ix : Fin n → L.δ), Function.Injective ix →
            ∃ (joint : TupleOver K oneVertexShape W (Tail.mem hT hμ) B)
              (E : (Σ s, ((q.reindex (fun a : L.indexAt (ix s) => eq ⟨ix s, a⟩))).idx) ≃
                joint.idx),
              General.IsFiniteProductTied n (fun s => q.reindex (fun a : L.indexAt (ix s) => eq ⟨ix s, a⟩))
                joint E ∧
              SameGaloisType
                (q.reindex (fun p : Σ s : Fin n, L.indexAt (ix s) => eq ⟨ix p.1, p.2⟩)) joint E
                (Equiv.refl _)) ∧
          ∀ (q' : TupleOver K oneVertexShape W (Tail.mem hT hμ) B) (eq' : q.idx ≃ q'.idx),
            q'.ν = μ →
            (∀ (ι : Type u) [Finite ι] (ix : ι → q.idx), Function.Injective ix →
              SameGaloisType (q.reindex ix) (q'.reindex (fun s => eq' (ix s)))
                (Equiv.refl _) (Equiv.refl _)) →
            SameGaloisType q q' eq' (Equiv.refl _)) ∧
        -- (2) continuity (Definition 7.7, tied)
        General.SatisfiesContinuityTied Cl L.whole ∧
        -- (3) all-dominated realization, embedding into an ambient containing the list
        (∃ (Y : W.Object μ (Tail.mem hT hμ))
          (f : SystemArrow K oneVertexShape (W.asSystem _ X) (W.asSystem _ Y))
          (hf : W.permitted (X := X) (Y := Y) f)
          (b : L.whole.idx → Occurrence K oneVertexShape (W.asSystem _ Y)),
          AllDominated f hf L.whole.idx b ∧
          SameGaloisType L.whole (asTuple f hf b) (Equiv.refl _) (Equiv.refl _) ∧
          ∃ (N : W.Object μ (Tail.mem hT hμ))
            (h : SystemArrow K oneVertexShape (W.asSystem _ L.host)
              (W.asSystem _ N))
            (g : SystemArrow K oneVertexShape (W.asSystem _ Y) (W.asSystem _ N)),
            (∀ v, (g.onVertex v).comp (f.onVertex v) = (h.onVertex v).comp (L.incl.onVertex v)) ∧
            ∀ a, g.mapOcc (b a) = h.mapOcc (L.whole.val a)) := by
  admit -- cited by the proof; proved in repo: AEC/Section7/GeneralPackage.lean

end AEC
end

-- from AEC/Section10/ResultsSupport.lean
section
namespace AEC
section
universe u
set_option linter.unusedVariables false
open FirstOrder Cardinal

/-- **λ₀ is a sufficiently closed single-model level** (Proposition 10.2, aec.tex 3990: "There is
a sufficiently closed single-model level λ₀"; aec.tex 3992: "We may require at the outset strict
closure under all the fixed bounds used below for finite tuples and their bounded tests"; aec.tex
4078: "We may and do choose λ₀ closed enough that the comparisons and local-character bounds used
here fit below it"). `λ₀ > ℵ₀` lies in the closure tail of the fixed single-model data
(`singleModelData_of_categorical K`: stable diagram, order presentation, placed testing bound):
it is a closure point of those bounds, closed under the profile recursion at every smaller test
size (`infra_73_tailSet`), and a limit of levels. -/
def LamClosedLevel (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (lam0 : Cardinal.{u}) : Prop :=
  ℵ₀ < lam0 ∧ lam0 ∈ General.closureTail (singleModelData_of_categorical K) Set.univ

/-- The distinguished level `λ₀` of minimal data is sufficiently closed (Proposition 10.2). -/
def MinimalData.LamClosed {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    (D : MinimalData K) : Prop :=
  LamClosedLevel K D.lam0

end
end AEC
end

-- from AEC/Section10/infra_10_7_st_defs.lean
section
namespace AEC
section
universe u
set_option linter.unusedVariables false
open FirstOrder Cardinal

/-- A list `u` in `N` is a product of copies of `p₀` over the λ₀-model `A` (strong in `N` by
`a`, with its copy `fa` of `M₀`): its entries realize `p₀`, and each entry lies outside a
λ₀-model strong in `N` containing `A` and all preceding entries (aec.tex 4076: "A product can be
witnessed by successive free realizations in models containing all preceding entries"). -/
def IsProductOverModel {K : AbstractElementaryClass.{u}} (D : MinimalData K) {A N : Model K.τ}
    (fa : Language.Embedding K.τ D.M0.carrier A.carrier)
    (a : Language.Embedding K.τ A.carrier N.carrier) (u : List N.carrier) : Prop :=
  (∀ x ∈ u, D.realizes N (a.comp fa) x) ∧
  ∀ i : Fin u.length,
    ∃ (M' : Model K.τ) (k : Language.Embedding K.τ M'.carrier N.carrier)
      (b : Language.Embedding K.τ A.carrier M'.carrier),
      K.Mem M' ∧ K.Strong k ∧ K.Strong b ∧ Model.card M' = D.lam0 ∧
      (∀ x, k (b x) = a x) ∧
      (∀ j : Fin u.length, j < i → ∃ y, k y = u.get j) ∧
      ∀ y, k y ≠ u.get i

end
end AEC
end

-- from AEC/Section10/infra_10_7_st_chain.lean
section
namespace AEC
section
universe u
set_option linter.unusedVariables false
open FirstOrder Cardinal

-- ======================================================================
-- TARGET HOLE: AEC.infra_10_7_st_chain
-- original file: AEC/Section10/infra_10_7_st_chain.lean, line 23
-- ======================================================================

/-
Cited results and their scope (results the paper excerpt below cites; each is
included above, lemmas as statements proved `by admit`, definitions in full):

* Theorem 7.13:
  - `AEC.theorem_7_13` (proved in repo, AEC/Section7/Results.lean).
    Doc: **Theorem 7.13 (restated cycle 90 to the tied notions, per the cycle-76 7.12 precedent).** At the levels of a tail, let `L = (bᵢ)_{i<δ}` be a *bounded* (`#(Σ i, idx bᵢ) < μ`) product-independent (`ProductIndependentTied`) well-ordered list of finite tuples (`TupleList.FiniteEach`) over `X`. (1a) Its whole type is determined by the product data on finite sublists: any other such list with the same marginal types has the same whole type. (1b) Its tied free lift `q` along `X → B` is product-independent (each finite sublist of `q` has the tied finite product of the lifted marginals) and is the unique whole type over `B` with the lifted finite data (any `q'` over `B` whose finite subtuples have the types of those of `q` has the type of `q`). The base arrow `f : X → B` in (1b) is assumed `permitted` (a class embedding): the English takes `B ≥ X` in the class (ruling cycle 93; `IsTiedFree` alone does not imply it). (2) The marked marginal `tp(b/X)` satisfies Definition 7.7 (`SatisfiesContinuityTied`). (3) There is an all-dominated object `Y` over `X + b` realizing it, and `Y` embeds over these data into an actual ambient containing the given list.
  - `AEC.general_theorem_7_13` (proved in repo, AEC/Section7/GeneralPackage.lean).
    Doc: **Theorem 7.13 (Path-A packaging).** On `W = Cl.P.scheme` and the tail `Cl.tail ⊆ T5`, let `L = (bᵢ)_{i<δ}` be a *bounded* (`#(Σ i, idx bᵢ) < μ`) product-independent (`ProductIndependentTied`) well-ordered list of finite tuples (`TupleList.FiniteEach`) over `X`. (1a) Its whole type is determined by the product data on finite sublists: any other such list with the same marginal types has the same whole type. (1b) Its tied free lift `q` along `X → B` is product-independent (each finite sublist of `q` has the tied finite product of the lifted marginals) and is the unique whole type over `B` with the lifted finite data (any `q'` over `B` whose finite subtuples have the types of those of `q` has the type of `q`). The base arrow `f : X → B` in (1b) is assumed `permitted` (a class embedding): the English takes `B ≥ X` in the class (ruling cycle 93; `IsTiedFree` alone does not imply it). (2) The marked marginal `tp(b/X)` satisfies Definition 7.7 (`SatisfiesContinuityTied`). (3) There is an all-dominated object `Y` over `X + b` realizing it, and `Y` embeds over these data into an actual ambient containing the given list. Both objects and the common ambient are at `μ`; continuity tests chains at every `ν ≥ μ` on `Cl.tail`, not just at `μ`. The arbitrary-scheme versions of these statements do not follow from `LevelClosure` alone.
  - `AEC.infra_713_realize_infinite` (proved in repo, AEC/Section7/Prop78General.lean).
    Doc: **Theorem 7.13 (3) for an infinite list (proved, cycle 94: from `infra_79_general`).** Follows from the general Theorem 7.9 (`infra_79_general`); Definition 7.7 for the mark is clause (2).
  - `AEC.infra_713_realize_finite` (proved in repo, AEC/Section7/Theorem713.lean).
    Doc: **Theorem 7.13 (3) for a finite list (proved, cycle 93).** When the concatenated index of the list is finite, Theorem 7.9 at the level (`infra_79_existence_at`, `infra_79_primeness_same_level`) gives the all-dominated realization, and it embeds over `X, b` into `L.host` itself.
  - `AEC.infra_713_realize` (proved in repo, AEC/Section7/Prop78General.lean).
    Doc: **Theorem 7.13 (3) (proved, cycle 94):** the finite case `infra_713_realize_finite`, the infinite case `infra_713_realize_infinite`.
-/

/-!
- result: Proposition 10.7 (Change of base for the geometry), converse
- source: aec.tex:4082
- step: Theorem 7.13 gives a continuous witness chain (A_i : i ≤ θ) inside a λ₀-section N.
- excerpt: Take a strong section $N \leq_K B $ of size \(λ_{0}\) containing $ M_{0},$ Z, and all the copies. Their finite sublists have product type over $ M_{0}.$ The independent-list and finite-domination conclusions of Theorem 7.13 give a continuous witness chain $ (A_{i}: i ≤$ θ) inside N, starting at $ M_{0},$ in which $ x_{i}$ is free over $ A_{i}$ from $ M_{0}$ and is included in $ A_{i+1}.$ One may keep the chain inside N: at each step primeness embeds the required all-dominated increment into N over its already placed base and the specified next list. At limits finite domination keeps the next finite list free, and unions remain strong in N.
-/

/-- The Theorem 7.13 witness chain inside a λ₀-section `Ns ≤ B` containing `M₀`, `Z` and the
copies: a continuous increasing chain of λ₀-models `A_i ≤ Ns` (`i < θ`) with top `A_θ` their union,
starting at `M₀`, each copy `x_i` a product of copies of `p₀` over `A_i` (free over `A_i` from
`M₀`) and included in every later `A_j`. -/
theorem infra_10_7_st_chain (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    (B : PointedModel K D) (hB : K.Mem B.M) (hcard : D.lam0 < Model.card B.M)
    (β : Type u) (Z : β → B.M.carrier) (θ : Cardinal.{u}) (hθ : θ.IsRegular) (hZ : #β < θ)
    (hθ0 : θ < D.lam0) (x : θ.ord.ToType → List B.M.carrier)
    (hind : ∀ l : List θ.ord.ToType, l.Nodup → FiniteIndependent D B.M B.copy (l.flatMap x)) :
    ∃ (Ns : Model K.τ) (s : Language.Embedding K.τ Ns.carrier B.M.carrier)
      (fs : Language.Embedding K.τ D.M0.carrier Ns.carrier)
      (xN : θ.ord.ToType → List Ns.carrier)
      (A : θ.ord.ToType → Model K.τ) (a : ∀ i, Language.Embedding K.τ (A i).carrier Ns.carrier)
      (fa : ∀ i, Language.Embedding K.τ D.M0.carrier (A i).carrier)
      (Aθ : Model K.τ) (aθ : Language.Embedding K.τ Aθ.carrier Ns.carrier),
      K.Mem Ns ∧ K.Strong s ∧ K.Strong fs ∧ Model.card Ns = D.lam0 ∧
      (∀ m, s (fs m) = B.copy m) ∧ (∀ z, ∃ y, s y = Z z) ∧ (∀ i, (xN i).map s = x i) ∧
      (∀ i, K.Mem (A i) ∧ K.Strong (a i) ∧ K.Strong (fa i) ∧ Model.card (A i) = D.lam0) ∧
      (∀ i m, a i (fa i m) = fs m) ∧
      (∀ i, (∀ j, i ≤ j) → Set.range (a i) = Set.range fs) ∧
      (∀ i j, i ≤ j → Set.range (a i) ⊆ Set.range (a j)) ∧
      (∀ j, (∃ i, i < j) → (∀ i, i < j → ∃ k, i < k ∧ k < j) →
        Set.range (a j) = {y | ∃ i, i < j ∧ y ∈ Set.range (a i)}) ∧
      K.Mem Aθ ∧ K.Strong aθ ∧ Set.range aθ = {y | ∃ i, y ∈ Set.range (a i)} ∧
      (∀ i j, i < j → ∀ y ∈ xN i, y ∈ Set.range (a j)) ∧
      (∀ i, IsProductOverModel D (fa i) (a i) (xN i)) := by
  sorry

end
end AEC
end
