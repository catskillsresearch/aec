/-
Standalone extract of one open hole from the Lean formalization of aec.tex.

  GitHub repo : catskillsresearch/aec  (https://github.com/catskillsresearch/aec)
  Target      : AEC.infra_11_10_orbit_bound
  Original    : AEC/Section11/infra_11_10_orbit_bound.lean, line 23
  Snapshot    : commit 21cf6809a8

Imports only Mathlib. Everything below the import is copied verbatim from the repo,
in dependency order, with the original namespaces, `open`s, `variable`s and universes:
  * 48 repo definitions / structures / instances / abbrevs, with full bodies;
  * 3 repo lemmas, as statements only (proof replaced by `by admit`, marked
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

-- from AEC/Section11/AdmissibleFamily.lean
section
namespace AEC
section
universe u

/-- Push a label along the inclusion of the first `n` axes into `n + 1` axes. -/
def castUp (n : ℕ) (s : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  s.map Fin.castSuccEmb

/-- Add the new last axis to a label. -/
def withLast (n : ℕ) (s : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  insert (Fin.last n) (s.map Fin.castSuccEmb)

/-- `Q` is upward closed in `L`. -/
def UpwardClosed {n : ℕ} (L Q : Set (Finset (Fin n))) : Prop :=
  ∀ s t, s ∈ Q → s ⊆ t → t ∈ L → t ∈ Q

/-- The family obtained by adding a last axis, with new labels `s ∪ {k}` for `s ∈ Q`. -/
def extendFamily (n : ℕ) (L Q : Set (Finset (Fin n))) : Set (Finset (Fin (n + 1))) :=
  {t | ∃ s, s ∈ L ∧ t = castUp n s} ∪ {t | ∃ s, s ∈ Q ∧ t = withLast n s}

/-- **Definition 11.1.** An admissible family of active labels. On no axes the family is `{∅}`.
At a new last axis one chooses an upward closed subset `Q` of the previous family and adds
`s ∪ {k}` for each `s ∈ Q`. -/
inductive Admissible : (n : ℕ) → Set (Finset (Fin n)) → Prop
  | nil : Admissible 0 ({∅} : Set (Finset (Fin 0)))
  | step {n : ℕ} {L Q : Set (Finset (Fin n))} :
      Admissible n L → Q ⊆ L → UpwardClosed L Q →
      Admissible (n + 1) (extendFamily n L Q)

end
end AEC
end

-- from AEC/Section10/GeomClosure.lean
section
namespace AEC
section
universe u

/-- `x` independently extends `S` when it lies outside `S` and `S ∪ {x}` is independent. -/
def IndependentlyExtends {α : Type u} (indep : Set α → Prop) (x : α) (S : Set α) : Prop :=
  x ∉ S ∧ indep (insert x S)

/-- `S` is a maximal independent subset of `F`. -/
def MaximallyIndependent {α : Type u} (indep : Set α → Prop) (F S : Set α) : Prop :=
  S ⊆ F ∧ indep S ∧ ∀ y ∈ F, ¬ IndependentlyExtends indep y S

/-- **Theorem 10.5.** For finite `F`, `x ∈ cl(F)` when `x` does not independently extend some
maximal independent subset of `F`. -/
def InFiniteClosure {α : Type u} (indep : Set α → Prop) (F : Set α) (x : α) : Prop :=
  ∃ S : Set α, MaximallyIndependent indep F S ∧ ¬ IndependentlyExtends indep x S

/-- Closure of an arbitrary set is the union of the closures of its finite subsets.
A non-point lies in every bare closure: it cannot independently extend the empty set. -/
def InClosure {α : Type u} (indep : Set α → Prop) (A : Set α) (x : α) : Prop :=
  ∃ F : Set α, F ⊆ A ∧ F.Finite ∧ InFiniteClosure indep F x

/-- Closure computed inside the point set of `indep`. Membership `indep {x}` is the
point predicate; the bare `InClosure` also contains every non-point. -/
def PointClosureOf {α : Type u} (indep : Set α → Prop) (A : Set α) : Set α :=
  {x | indep {x} ∧ InClosure indep A x}

end
end AEC
end

-- from AEC/Section11/GeometricSystem.lean
section
namespace AEC
section
universe u
open FirstOrder Cardinal

/-- **Definition 11.1.** A geometric system of shape `L`: pointed models `X_t` for each subset
of the axes, strong along inclusions, with a witnessing basis partition `(H_s)` of the top such
that `P(X_t)` is the closure of the pieces `H_s` for `s ⊆ t`. `pieceRank s` is the cardinality
of the active piece at `s`. At a uniform level every piece rank equals `level`. -/
structure GeometricSystem (K : AbstractElementaryClass.{u}) (n : ℕ)
    (L : Set (Finset (Fin n))) where
  admissible : Admissible n L
  level : Cardinal.{u}
  vertex : Finset (Fin n) → Model K.τ
  inK : ∀ t, K.Mem (vertex t)
  le : ∀ {s t : Finset (Fin n)}, s ⊆ t →
    Language.Embedding K.τ (vertex s).carrier (vertex t).carrier
  le_strong : ∀ {s t : Finset (Fin n)} (h : s ⊆ t), K.Strong (le h)
  le_refl : ∀ s, le (Finset.Subset.refl s) = Language.Embedding.refl K.τ (vertex s).carrier
  le_trans : ∀ {s t u : Finset (Fin n)} (hst : s ⊆ t) (htu : t ⊆ u),
    le (hst.trans htu) = (le htu).comp (le hst)
  indep : (t : Finset (Fin n)) → Set (vertex t).carrier → Prop
  inP : (t : Finset (Fin n)) → Set (vertex t).carrier
  piece : ∀ s, s ∈ L → Set (vertex s).carrier
  pieceRank : ∀ s, s ∈ L → Cardinal.{u}
  piece_card : ∀ s (hs : s ∈ L), #(piece s hs) = pieceRank s hs
  /-- `P(X_t)` is the closure of the pieces below `t`, computed inside the point set.
  The bare `InClosure` also contains every non-point. -/
  span : ∀ t, inP t = PointClosureOf (indep t)
    {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ piece s hs ∧ le hst z = y}

/-- An arrow of geometric systems is a commuting family of strong embeddings carrying a
witnessing partition of the domain into a witnessing partition of the codomain. Independence
of finite sets is preserved and reflected along each vertex map, so relative-span calculations
transport (Lemma 11.4). -/
structure GeometricArrow (K : AbstractElementaryClass.{u}) {n : ℕ} {L : Set (Finset (Fin n))}
    (X Y : GeometricSystem K n L) where
  onVertex : ∀ t, Language.Embedding K.τ (X.vertex t).carrier (Y.vertex t).carrier
  onVertex_strong : ∀ t, K.Strong (onVertex t)
  comm : ∀ {s t : Finset (Fin n)} (h : s ⊆ t),
    (onVertex t).comp (X.le h) = (Y.le h).comp (onVertex s)
  extends_piece : ∀ s (hs : s ∈ L),
    onVertex s '' X.piece s hs ⊆ Y.piece s hs
  indep_image : ∀ t (S : Set (X.vertex t).carrier),
    X.indep t S ↔ Y.indep t (onVertex t '' S)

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

/-- Finite independence on `P(M)` read as a predicate on sets (Definition 10.3). -/
def pointIndep {K : AbstractElementaryClass.{u}} (D : MinimalData K) (M : Model K.τ)
    (incl : Language.Embedding K.τ D.M0.carrier M.carrier) : Set M.carrier → Prop :=
  fun s => ∃ ys : List M.carrier, FiniteIndependent D M incl ys ∧ ∀ z, z ∈ s ↔ z ∈ ys

end
end AEC
end

-- from AEC/Section11/PointedSystem.lean
section
namespace AEC
section
universe u
open FirstOrder Cardinal

/-- **Definition 11.1, pointed form.** A geometric system *of the minimal type `D`*: every
vertex is a pointed model (a strong copy of `M₀` with diagram `Δ`, compatible along the
inclusions), `P(X_t)` is the point set of `D`, independence is the finite independence of
Definition 10.3, the pieces are pairwise disjoint in the top and their union is independent there
(a partition of a basis). Uniformity (`|H_s| = μ`) is the separate predicate
`GeometricSystem.UniformAt`.

The bare `GeometricSystem` leaves `indep`, `inP` and the pieces unconstrained, which made
Proposition 11.6 degenerate and Claims 11.10, 11.13 and Theorem 11.9 false
(`AEC.Audit.claim_11_10_arbitrary_false`, `claim_11_13_false`, `theorem_11_9_arbitrary_false`). -/
structure GeometricSystem.IsPointed {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    {n : ℕ} {L : Set (Finset (Fin n))} (X : GeometricSystem K n L) where
  copy : ∀ t, Language.Embedding K.τ D.M0.carrier (X.vertex t).carrier
  copy_strong : ∀ t, K.Strong (copy t)
  copy_delta : ∀ t, D.Delta (X.vertex t) (copy t)
  copy_comm : ∀ {s t : Finset (Fin n)} (h : s ⊆ t), (X.le h).comp (copy s) = copy t
  inP_eq : ∀ t, X.inP t = {x | InPointSet D (X.vertex t) (copy t) x}
  indep_eq : ∀ t (S : Set (X.vertex t).carrier), X.indep t S ↔ pointIndep D (X.vertex t) (copy t) S
  piece_disjoint : ∀ s (hs : s ∈ L) t (ht : t ∈ L), s ≠ t →
    Disjoint (X.le (Finset.subset_univ s) '' X.piece s hs)
      (X.le (Finset.subset_univ t) '' X.piece t ht)
  piece_indep : ∀ F : Set (X.vertex Finset.univ).carrier, F.Finite →
    F ⊆ {y | ∃ s, ∃ hs : s ∈ L, ∃ z, z ∈ X.piece s hs ∧ X.le (Finset.subset_univ s) z = y} →
    pointIndep D (X.vertex Finset.univ) (copy Finset.univ) F

/-- A geometric system is uniform at level `μ` (Definition 11.1): its level is `μ` and every
active piece has rank `μ`. Section 14 systems carry a cardinal assignment instead. -/
def GeometricSystem.UniformAt {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} (X : GeometricSystem K n L) (μ : Cardinal.{u}) : Prop :=
  X.level = μ ∧ ∀ s (hs : s ∈ L), X.pieceRank s hs = μ

/-- An arrow of pointed geometric systems preserves the copies of `M₀` pointwise. -/
def GeometricArrow.IsPointed {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    {n : ℕ} {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L}
    (PX : X.IsPointed D) (PY : Y.IsPointed D) (f : GeometricArrow K X Y) : Prop :=
  ∀ t, (f.onVertex t).comp (PX.copy t) = PY.copy t

/-- `G_L` is categorical at `μ`: any two pointed systems of level `μ` are isomorphic by a pointed
arrow that is bijective at every vertex. -/
def GLCategoricalAt {K : AbstractElementaryClass.{u}} (D : MinimalData K) (n : ℕ)
    (L : Set (Finset (Fin n))) (μ : Cardinal.{u}) : Prop :=
  ∀ (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
    X.UniformAt μ → Y.UniformAt μ →
    ∃ f : GeometricArrow K X Y, f.IsPointed PX PY ∧ ∀ t, Function.Bijective (f.onVertex t)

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

end
end AEC
end

-- from AEC/Section6/ParameterOrbits.lean
section
namespace AEC
section
universe u
open FirstOrder Cardinal
variable {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}}

/-- Structural isomorphisms include vertexwise language automorphisms that fix a bounded
set `B` of occurrences (empty for unmarked single-model schemes; the names for named schemes).

At every object there is a set `B` of at most `b` occurrences such that every family of strong
automorphisms of the vertex models that fixes `B` pointwise and commutes with the specified
maps is the family of vertex maps of a structural isomorphism of the object.

This is the hypothesis of Lemma 6.1 that turns the automorphism orbits of Lemma 4.5 into
`D`-diagrams. It does not follow from `IsWorkingPackage` and `HasPresentations`. -/
def AssemblesStructIso (W : WorkingScheme K S) (b : Cardinal.{u}) : Prop :=
  ∀ μ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ),
    ∃ B : Set (Occurrence K S (W.asSystem hμ X)), #B ≤ b ∧
      ∀ (e : ∀ v, ((W.asSystem hμ X).obj v).carrier ≃[K.τ]
          ((W.asSystem hμ X).obj v).carrier),
        (∀ v, K.Strong (e v).toEmbedding) →
        (∀ o ∈ B, e o.1 o.2 = o.2) →
        (∀ {i j} (h : S.specified i j) (x),
          (e j) ((W.asSystem hμ X).edge h x) =
            (W.asSystem hμ X).edge h (e i x)) →
        ∃ f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ X),
          W.IsStructIso (X := X) (Y := X) f ∧
          ∀ v x, f.onVertex v x = e v x

/-- **Lemma 6.1 with an explicit threshold.** Let `W` be a working scheme of a shape with no
specified map, categorical at its levels, in which vertex automorphisms fixing at most `b`
occurrences assemble into structural isomorphisms. Let `σ` be infinite, `χ ^ σ = χ`,
`χ > b + σ` and `χ ≥ ℓ + 2^(2^σ)`. Above a threshold `κ0` and above `χ`, at every object the
`σ`-tuples have at most `χ` diagrams over a fixed parameter list of length at most `χ`.

Proof: `exists_vertexwise_orbit_reps` over the parameters and the exceptional occurrences gives
at most `χ` representatives and, for every tuple, a family of strong vertex automorphisms that
fixes the parameters and moves the tuple to a representative. The family commutes with the
specified maps because there are none, so it is a structural isomorphism, and
`W.diagram_iso` applies to the list of length `#ι + #ρ ≤ χ < μ`. -/
theorem WorkingScheme.exists_parameter_orbit_reps [CategoricalUnbounded K]
    (W : WorkingScheme K S) (hedge : ∀ i j, ¬ S.specified i j)
    (hcat : ∀ μ ∈ W.eligible, Categorical K μ)
    (σ χ b : Cardinal.{u})
    (hσ : aleph0 ≤ σ) (hpow : χ ^ σ = χ)
    (hb : b + σ < χ)
    (hχ : ls K + (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ σ) ≤ χ)
    (hiso : AssemblesStructIso W b) :
    ∃ κ0 : Cardinal.{u}, ∀ μ (hμ : μ ∈ W.eligible), κ0 ≤ μ → χ < μ →
      ∀ (X : W.Object μ hμ) {ι ρ : Type u}, #ι ≤ σ → #ρ ≤ χ →
        ∀ params : ρ → Occurrence K S (W.asSystem hμ X),
          ∃ reps : Set (ι → Occurrence K S (W.asSystem hμ X)), #reps ≤ χ ∧
            ∀ xs : ι → Occurrence K S (W.asSystem hμ X), ∃ ys ∈ reps,
              W.DiagramEq (X := X) (Y := X) (Sum.elim xs params) (Sum.elim ys params) := by
  admit -- cited by the proof; proved in repo: AEC/Section6/ParameterOrbits.lean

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

/-- **Lemma 6.1** (Parameter orbits for a scheme). If `χ ^ σ = χ` and `χ > b + σ`, then at
every sufficiently closed level greater than `χ` there are at most `χ` diagrams of `σ`-tuples
over a parameter tuple of length at most `χ`.

Hypotheses on the scheme. For a bare `WorkingScheme` the statement fails (`DiagramEq` may be
equality of lists). Assuming a working package with presentations is not enough either:
`IsWorkingPackage` and `HasPresentations` do not make the automorphisms of the vertex models
structural isomorphisms, for instance when the isomorphisms of the scheme respect a colouring
of the occurrences by more than `χ` colours. The link to Lemma 4.5 is
`hiso : AssemblesStructIso W b`: strong vertex automorphisms fixing a set of at most `b`
occurrences assemble into structural isomorphisms.
`b` is the bound of the English statement, and `hb : b + σ < χ` is the English hypothesis. For
the single-model scheme of Proposition 5.6, `b = 0` (`SingleModelData.assemblesStructIso`); for
the named scheme of Proposition 5.7, `b` grows by the number of names
(`WorkingScheme.assemblesStructIso_named`). Further hypotheses: `hcat`, categoricity at the
levels (true at closure points), `hχ`, the bound of Lemma 4.5, and `hedge`, the shape has no
specified map.

`hedge` is needed by this proof. Lemma 4.5 gives automorphisms of the vertex models one vertex
at a time, with nothing forcing them to commute with the maps of a system, and
`AssemblesStructIso` assembles commuting families only. The number of vertices is not
restricted. A single vertex with a specified map to itself is not covered.

Proof: `WorkingScheme.exists_parameter_orbit_reps` (`ParameterOrbits.lean`), from Lemma 4.5 at
each vertex and `W.diagram_iso`. The tail is the levels above `χ` and the threshold of
Lemma 4.5. The clause of the English statement on block transpositions is `lemma_4_6`. -/
theorem lemma_6_1 {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K]
    (W : WorkingScheme K S)
    (hedge : ∀ i j, ¬ S.specified i j)
    (hcat : ∀ μ ∈ W.eligible, Categorical K μ)
    (σ χ b : Cardinal.{u})
    (hσ : aleph0 ≤ σ) (hpow : χ ^ σ = χ)
    (hb : b + σ < χ)
    (hχ : ls K + (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ σ) ≤ χ)
    (hiso : AssemblesStructIso W b) :
    ∃ T, ∃ hT : Tail W.eligible T,
      ∀ μ (hμ : μ ∈ T) (X : W.Object μ (Tail.mem hT hμ))
        {ι ρ : Type u} (hι : #ι ≤ σ) (hρ : #ρ ≤ χ)
        (params : ρ → Occurrence K S (W.asSystem _ X))
        (family : Set (ι → Occurrence K S (W.asSystem _ X))),
        ∃ reps : Set (ι → Occurrence K S (W.asSystem _ X)),
          #reps ≤ χ ∧ ∀ xs ∈ family, ∃ ys ∈ reps,
            W.DiagramEq (X := X) (Y := X)
              (Sum.elim xs params) (Sum.elim ys params) := by
  admit -- cited by the proof; proved in repo: AEC/Section6/Results.lean

end
end AEC
end

-- from AEC/Section11/Claim1110.lean
section
namespace AEC
section
universe u
set_option linter.unusedVariables false
open FirstOrder Cardinal
variable {K : AbstractElementaryClass.{u}}
    {n : ℕ}
    {L : Set (Finset (Fin n))}

/-- A tuple indexed by an arbitrary type, used for the reserved parameter set of size at most `χ`. -/
structure ParamTuple (U : GeometricSystem K n L) (ι : Type u) where
  label : ι → Finset (Fin n)
  active : ∀ i, label i ∈ L
  val : ∀ i, (U.vertex (label i)).carrier

/-- A finite tuple with fixed labels, the shape of the image of the distinguishing tuple `f`. -/
structure MarkTuple (U : GeometricSystem K n L) (len : ℕ)
    (label : Fin len → Finset (Fin n)) where
  val : ∀ i, (U.vertex (label i)).carrier

/-- Two marks in `U` lie in the same orbit over the parameter tuple `c` when a pointed
automorphism of `U` fixes `c` and carries one mark to the other. The automorphism carries
each piece onto itself, so the inverse is again an arrow. This is the orbit relation
to which Lemma 6.1 is applied inside `G_L`. -/
def SameOrbit {D : MinimalData K} {U : GeometricSystem K n L} (PU : U.IsPointed D)
    {ι : Type u} (c : ParamTuple U ι) (len : ℕ) (label : Fin len → Finset (Fin n))
    (a b : MarkTuple U len label) : Prop :=
  ∃ g : GeometricArrow K U U,
    g.IsPointed PU PU ∧
    (∀ t, Function.Bijective (g.onVertex t)) ∧
    (∀ s (hs : s ∈ L), g.onVertex s '' U.piece s hs = U.piece s hs) ∧
    (∀ i, g.onVertex (c.label i) (c.val i) = c.val i) ∧
    (∀ i, g.onVertex (label i) (a.val i) = b.val i)

/-- Cardinals for the binary tree in the proof of Claim 11.10. `ε` is least with `2^ε > χ`,
so every shorter height contributes at most `χ` nodes, and `2^ε < μ`. -/
structure TreeScale (μ : Cardinal.{u}) where
  arity : ℕ
  χ : Cardinal.{u}
  ε : Cardinal.{u}
  chi_inf : ℵ₀ ≤ χ
  chi_pow : χ ^ ((arity : Cardinal.{u}) + ℵ₀) = χ
  chi_lt : χ < μ
  eps_le : ε ≤ χ
  tall : χ < (2 : Cardinal.{u}) ^ ε
  fit : (2 : Cardinal.{u}) ^ ε < μ
  short : ∀ δ : Cardinal.{u}, δ < ε → (2 : Cardinal.{u}) ^ δ ≤ χ

/-- Images of `f`, in one pointed system, over a parameter tuple of size at most `χ`. -/
structure OrbitFamily (D : MinimalData K) (μ : Cardinal.{u}) (sc : TreeScale μ) where
  U : GeometricSystem K n L
  PU : U.IsPointed D
  uniform : U.UniformAt μ
  ι : Type u
  param : ParamTuple U ι
  paramCard : #ι ≤ sc.χ
  label : Fin sc.arity → Finset (Fin n)
  active : ∀ i, label i ∈ L
  Branch : Type u
  image : Branch → MarkTuple U sc.arity label

end
end AEC
end

-- from AEC/Section11/infra_11_10_orbit_bound.lean
section
namespace AEC
section
universe u
set_option linter.unusedVariables false
open FirstOrder Cardinal

-- ======================================================================
-- TARGET HOLE: AEC.infra_11_10_orbit_bound
-- original file: AEC/Section11/infra_11_10_orbit_bound.lean, line 23
-- ======================================================================

/-
Cited results and their scope (results the paper excerpt below cites; each is
included above, lemmas as statements proved `by admit`, definitions in full):

* Lemma 6.1:
  - `AEC.lemma_6_1` (proved in repo, AEC/Section6/Results.lean).
    Doc: **Lemma 6.1** (Parameter orbits for a scheme). If `χ ^ σ = χ` and `χ > b + σ`, then at every sufficiently closed level greater than `χ` there are at most `χ` diagrams of `σ`-tuples over a parameter tuple of length at most `χ`.
  - `AEC.WorkingScheme.exists_parameter_orbit_reps` (proved in repo, AEC/Section6/ParameterOrbits.lean).
    Doc: **Lemma 6.1 with an explicit threshold.** Let `W` be a working scheme of a shape with no specified map, categorical at its levels, in which vertex automorphisms fixing at most `b` occurrences assemble into structural isomorphisms. Let `σ` be infinite, `χ ^ σ = χ`, `χ > b + σ` and `χ ≥ ℓ + 2^(2^σ)`. Above a threshold `κ0` and above `χ`, at every object the `σ`-tuples have at most `χ` diagrams over a fixed parameter list of length at most `χ`.
-/

/-!
- result: Claim 11.10 (Uniqueness of finite fresh types)
- source: AEC/Section11/text.md:182
- step: The parameter-orbit bound of Lemma 6.1, applied to the working scheme, is χ at these arities, a contradiction.
- excerpt: The parameter-orbit bound of Lemma 6.1, applied to the working scheme, is χ at these arities, a contradiction.
-/

theorem infra_11_10_orbit_bound (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ} {L : Set (Finset (Fin n))}
    (hL : Admissible n L) {μ : Cardinal.{u}} (hSL : μ.IsStrongLimit)
    (hcat : GLCategoricalAt D n L μ) {sc : TreeScale μ}
    (F : OrbitFamily (K := K) (n := n) (L := L) D μ sc) :
    ∃ reps : Set F.Branch, #reps ≤ sc.χ ∧ ∀ b, ∃ r, r ∈ reps ∧
      SameOrbit F.PU F.param sc.arity F.label (F.image b) (F.image r) := by
  sorry

end
end AEC
end
