/-
Standalone extract of one open hole from the Lean formalization of aec.tex.

  GitHub repo : catskillsresearch/aec  (https://github.com/catskillsresearch/aec)
  Target      : AEC.infra_11_12_finite_bound
  Original    : AEC/Section11/infra_11_12_finite_bound.lean, line 23
  Snapshot    : commit b8d1cbb43e

Imports only Mathlib. Everything below the import is copied verbatim from the repo,
in dependency order, with the original namespaces, `open`s, `variable`s and universes:
  * 99 repo definitions / structures / instances / abbrevs, with full bodies;
  * 23 repo lemmas, as statements only (proof replaced by `by admit`, marked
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

-- from AEC/Section11/JointFreshness.lean
section
namespace AEC
section
universe u v
open Cardinal

/-- **Definition 11.8** for an index of any cardinality. A `List` is finite, while a bounded
fresh list in the claims may have any size below the level. The entries lie in the
complementary pieces of some extension of the pieces of `X`, and they are distinct occurrences:
aec.tex 4458 "is jointly fresh over X if it is a *sublist* of the complementary pieces";
"Coordinates are regarded as occurrences in their designated vertex sorts." Without
distinctness a repeated entry `(a, a)` and a distinct pair `(c, d)` would both be fresh, and
Claim 11.10 would be false (no injective amalgam identifies them). -/
def JointlyFreshIndexed {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L}
    (f : GeometricArrow K X Y) {ι : Type v} (label : ι → Finset (Fin n))
    (active : ∀ i, label i ∈ L) (val : ∀ i, (Y.vertex (label i)).carrier) : Prop :=
  (∃ extra : ∀ s (_hs : s ∈ L), Set (Y.vertex s).carrier,
    (∀ s hs, Disjoint (f.onVertex s '' X.piece s hs) (extra s hs)) ∧
    (∀ s hs, f.onVertex s '' X.piece s hs ∪ extra s hs = Y.piece s hs) ∧
    ∀ i, val i ∈ extra (label i) (active i)) ∧
  Function.Injective (fun i => (⟨label i, val i⟩ : Σ t : Finset (Fin n), (Y.vertex t).carrier))

/-- `X → Y` factors as `X → U → Y`. -/
def FactorsThrough {K : AbstractElementaryClass.{u}} {n : ℕ} {L : Set (Finset (Fin n))}
    {X Y U : GeometricSystem K n L} (f : GeometricArrow K X Y)
    (xu : GeometricArrow K X U) (uy : GeometricArrow K U Y) : Prop :=
  ∀ t, (uy.onVertex t).comp (xu.onVertex t) = f.onVertex t

/-- `extra` is a complementary-piece partition of the active pieces of `Y` over `X`. -/
def IsPieceExtension {K : AbstractElementaryClass.{u}} {n : ℕ} {L : Set (Finset (Fin n))}
    {X Y : GeometricSystem K n L} (f : GeometricArrow K X Y)
    (extra : ∀ s, s ∈ L → Set (Y.vertex s).carrier) : Prop :=
  ∀ s (hs : s ∈ L),
    Disjoint (f.onVertex s '' X.piece s hs) (extra s hs) ∧
    f.onVertex s '' X.piece s hs ∪ extra s hs = Y.piece s hs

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

/-- `U → Y` reflects pieces: a piece element of `Y` in the image comes from a piece of `U`. -/
def GeometricArrow.ReflectsPieces {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} {U Y : GeometricSystem K n L} (h : GeometricArrow K U Y) : Prop :=
  ∀ s (hs : s ∈ L), h.onVertex s '' U.piece s hs = Y.piece s hs ∩ Set.range (h.onVertex s)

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

-- from AEC/Section6/MajorityValue.lean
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
    {p : TupleOver K S W hμ base}

/-- **Definition 6.8.** A diagram is the majority value of an approximation sequence on `Z`
when it disagrees with the sequence on at most `|Z| + ℵ₀` indices. Whenever the index is
longer than that, the value is unique. -/
def IsMajorityValue (A : ApproximationSequence p) {ι : Type u}
    (Z : ι → Occurrence K S (W.asSystem hμ base))
    {ν : Cardinal.{u}} (hν : ν ∈ W.eligible) (repr : W.Object ν hν)
    (xs : p.idx ⊕ ι → Occurrence K S (W.asSystem hν repr)) : Prop :=
  # {i : A.κIndex // ¬ W.DiagramEq (X := base) (Y := repr)
      (seqJoint (A.family i) Z) xs} ≤ #ι + aleph0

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

/-- **Theorem 6.10.** `q` over `B` is the free lift of `p` along `A → B` when some
approximation sequence for `p` has a majority value on every query from `B` of size at most
`I.τ`.

The majority answer is the Prop 4.9–reflected joint `eB ∘ qPres` (freeness with identical
params on the majority clause). Same Galois type is Thm 6.6 amalgam via the Lem 6.4 / Prop 4.9
placement root (`infra_610_place_z_as_free_lift`, chart-root tests). -/
def IsFreeLift {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {A : W.Object μ hμ} {B : W.Object ν hν}
    (p : TupleOver K S W hμ A) (q : TupleOver K S W hν B)
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hν B))
    (hf : W.permitted (X := A) (Y := B) f)
    (e : p.idx ≃ q.idx) : Prop :=
  SameGaloisType p (q.restrict f hf) e (Equiv.refl q.idx) ∧
  ∃ I : ApproximationSequence p,
    ∀ {ι : Type u} (Z : ι → Occurrence K S (W.asSystem hν B)),
      #ι ≤ I.τ →
      ∃ (Z0 : ι → Occurrence K S (W.asSystem hμ A))
        (xs : p.idx ⊕ ι → Occurrence K S (W.asSystem q.hν q.host)),
        IsMajorityValue I Z0 q.hν q.host xs

/-- An actual type over `B` is free from `A` when it is the free lift of its restriction to `A`. -/
def IsFreeFrom {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {A : W.Object μ hμ} {B : W.Object ν hν}
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hν B))
    (hf : W.permitted (X := A) (Y := B) f)
    (q : TupleOver K S W hν B) : Prop :=
  ∃ p : TupleOver K S W hμ A, ∃ e : p.idx ≃ q.idx, IsFreeLift p q f hf e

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

/-- **Proposition 6.13** (Local character and continuity). At a recursion-closed level, a
same-level chain `(A_i : i < δ)` with union `A` has local character for tuples shorter than
`cf(δ)`: the type over `A` is free from some stage. If every stage restriction is free from a
fixed base `X ≤ A_0`, the union type is free from `X`.

Same packaging as Theorem 6.10. The chain is `SameLevelChain` (joint cover, not
`HasChainUnions`). The proof is `infra_613_local` (trap a Lemma 6.9 code in one stage, then
`infra_611_isFreeFrom`) and `infra_613_continuity` (`infra_613_freeFrom_trans` along the
cocone). Mixed levels and Section 7 `SatisfiesContinuity` stay deferred. 

**Audit (grokbot_02): degenerate as formalized, NOT the paper statement.** Both clauses conclude
the vacuous untied `IsFreeFrom` (`AEC/Audit/FreeFromVacuous.lean`). The honest English
`proposition_6_13` (tied freeness) is in `AEC/Section6/LocalCharacterTied.lean`; this untied
wrapper is kept only under the name `proposition_6_13_untied`. -/
theorem proposition_6_13_untied {K : AbstractElementaryClass.{u}}
    (P : SingleModelData K) (σ : Cardinal.{u}) (hσ : aleph0 ≤ σ) :
    ∃ T, ∃ hT : Tail P.eligible T,
      ∀ μ (hμ : μ ∈ T) (C : SameLevelChain P (Tail.mem hT hμ))
        (p : TupleOver K oneVertexShape P.scheme (Tail.mem hT hμ) C.unionObj),
        p.ν = μ → #p.idx ≤ σ → #p.idx < C.δ.cof →
        (∃ (i : Ordinal.{u}) (hi : i < C.δ),
          IsFreeFrom (C.toUnion i hi) (C.toUnion_arrow i hi) p) ∧
        (∀ (X : P.scheme.Object μ (Tail.mem hT hμ))
          (g : SystemArrow K oneVertexShape
            (P.scheme.asSystem _ X)
            (P.scheme.asSystem _ (C.obj 0 C.hlim.1)))
          (hg : P.scheme.permitted (X := X) (Y := C.obj 0 C.hlim.1) g),
          (∀ (i : Ordinal.{u}) (hi : i < C.δ),
            IsFreeFrom
              (SystemArrow.comp g
                (C.le C.hlim.1 hi (bot_le : (0 : Ordinal.{u}) ≤ i)))
              (P.scheme.comp g
                (C.le C.hlim.1 hi (bot_le : (0 : Ordinal.{u}) ≤ i)) hg
                (C.le_arrow C.hlim.1 hi (bot_le : (0 : Ordinal.{u}) ≤ i)))
              (p.restrict (C.toUnion i hi) (C.toUnion_arrow i hi))) →
          IsFreeFrom
            (SystemArrow.comp g (C.toUnion 0 C.hlim.1))
            (P.scheme.comp g (C.toUnion 0 C.hlim.1) hg (C.toUnion_arrow 0 C.hlim.1))
            p) := by
  admit -- cited by the proof; proved in repo: AEC/Section6/Results.lean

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

-- from AEC/Section6/LocalCharacterTied.lean
section
namespace AEC
section
universe u
open Cardinal

/-- **Proposition 6.13** (Local character and continuity). Let `(A_i : i < δ)` be an increasing
chain of objects at one eligible level `μ` with union `A` of size `μ`, `δ` a nonzero limit
ordinal. If `p = tp(v/A)` and `|v| < cf(δ)`, then `p` is free from some `A_i`. If, in addition,
every restriction `tp(v/A_i)` is free from a fixed base `X ≤ A_0`, then `p` is free from `X`.

"Free from `A_i`" is `IsTiedFree (A_i → A) (p ↾ A_i) p`: on every long approximation sequence
of `p ↾ A_i` and every bounded query of `A` with a sequence-move, `p` answers with the type of
`p ↾ A_i` (Theorem 6.10's free lift). Same packaging as Theorem 6.10: a tail of
recursion-closed levels `μ ≥ σ⁺`, tuples of size `≤ σ`, and the chain is `SameLevelChain`
(the finite-`v` case is covered since `cf δ ≥ ℵ₀`). Proof: `infra_78_tied_local` (stage-trapped
Lemma 6.9 code at the testing arity plus the testing reduction `infra_78_tiedFree_of_upTo`) and
`infra_78_tied_continuity` (transitivity `infra_78_tiedFree_trans` along the cocone). -/
theorem proposition_6_13 {K : AbstractElementaryClass.{u}}
    (P : SingleModelData K) (σ : Cardinal.{u}) (hσ : aleph0 ≤ σ) :
    ∃ T, ∃ hT : Tail P.eligible T,
      ∀ μ (hμ : μ ∈ T) (C : SameLevelChain P (Tail.mem hT hμ))
        (p : TupleOver K oneVertexShape P.scheme (Tail.mem hT hμ) C.unionObj),
        p.ν = μ → #p.idx ≤ σ → #p.idx < C.δ.cof →
        (∃ (i : Ordinal.{u}) (hi : i < C.δ),
          IsTiedFree (C.toUnion i hi)
            (p.restrict (C.toUnion i hi) (C.toUnion_arrow i hi)) p (Equiv.refl _)) ∧
        (∀ (X : P.scheme.Object μ (Tail.mem hT hμ))
          (g : SystemArrow K oneVertexShape
            (P.scheme.asSystem _ X)
            (P.scheme.asSystem _ (C.obj 0 C.hlim.1)))
          (hg : P.scheme.permitted (X := X) (Y := C.obj 0 C.hlim.1) g),
          (∀ (i : Ordinal.{u}) (hi : i < C.δ),
            IsTiedFree
              (SystemArrow.comp g (C.le C.hlim.1 hi (bot_le : (0 : Ordinal.{u}) ≤ i)))
              ((p.restrict (C.toUnion i hi) (C.toUnion_arrow i hi)).restrict
                (SystemArrow.comp g (C.le C.hlim.1 hi (bot_le : (0 : Ordinal.{u}) ≤ i)))
                (P.scheme.comp g (C.le C.hlim.1 hi (bot_le : (0 : Ordinal.{u}) ≤ i)) hg
                  (C.le_arrow C.hlim.1 hi (bot_le : (0 : Ordinal.{u}) ≤ i))))
              (p.restrict (C.toUnion i hi) (C.toUnion_arrow i hi)) (Equiv.refl _)) →
          IsTiedFree (SystemArrow.comp g (C.toUnion 0 C.hlim.1))
            (p.restrict (SystemArrow.comp g (C.toUnion 0 C.hlim.1))
              (P.scheme.comp g (C.toUnion 0 C.hlim.1) hg (C.toUnion_arrow 0 C.hlim.1)))
            p (Equiv.refl _)) := by
  admit -- cited by the proof; proved in repo: AEC/Section6/LocalCharacterTied.lean

end
end AEC
end

-- from AEC/Section11/ResultsSupport.lean
section
namespace AEC
section
universe u
set_option linter.unusedVariables false
open FirstOrder Cardinal

/-- A pointed subextension `X → U → Y` of a pointed arrow `f : X → Y`: `U` is pointed, both
arrows are pointed, `U → Y` reflects pieces, the composite is `f`, and `extra` is a
complementary partition of `X → U`. -/
def IsPointedSubextension {K : AbstractElementaryClass.{u}} (D : MinimalData K) {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y U : GeometricSystem K n L}
    (PX : X.IsPointed D) (PY : Y.IsPointed D) (f : GeometricArrow K X Y)
    (g : GeometricArrow K X U) (h : GeometricArrow K U Y)
    (extra : ∀ s, s ∈ L → Set (U.vertex s).carrier) : Prop :=
  ∃ PU : U.IsPointed D, g.IsPointed PX PU ∧ h.IsPointed PU PY ∧ h.ReflectsPieces ∧
    FactorsThrough f g h ∧ IsPieceExtension g extra

end
end AEC
end

-- from AEC/Section11/infra_11_12_finite_bound.lean
section
namespace AEC
section
universe u
set_option linter.unusedVariables false
open FirstOrder Cardinal

-- ======================================================================
-- TARGET HOLE: AEC.infra_11_12_finite_bound
-- original file: AEC/Section11/infra_11_12_finite_bound.lean, line 23
-- ======================================================================

/-
Cited results and their scope (results the paper excerpt below cites; each is
included above, lemmas as statements proved `by admit`, definitions in full):

* Proposition 6.13:
  - `AEC.proposition_6_13` (proved in repo, AEC/Section6/LocalCharacterTied.lean).
    Doc: **Proposition 6.13** (Local character and continuity). Let `(A_i : i < δ)` be an increasing chain of objects at one eligible level `μ` with union `A` of size `μ`, `δ` a nonzero limit ordinal. If `p = tp(v/A)` and `|v| < cf(δ)`, then `p` is free from some `A_i`. If, in addition, every restriction `tp(v/A_i)` is free from a fixed base `X ≤ A_0`, then `p` is free from `X`.
  - `AEC.proposition_6_13_untied` (proved in repo, AEC/Section6/Results.lean).
    Doc: **Proposition 6.13** (Local character and continuity). At a recursion-closed level, a same-level chain `(A_i : i < δ)` with union `A` has local character for tuples shorter than `cf(δ)`: the type over `A` is free from some stage. If every stage restriction is free from a fixed base `X ≤ A_0`, the union type is free from `X`.
-/

/-!
- result: Claim 11.12 (Bounded rank cost and chosen coordinates)
- source: AEC/Section11/text.md:214
- step: The tuple d is finite, so Proposition 6.13 at the limit of cofinality ω makes the actual type $ tp(d/V_{ω}; $ U) free from some $ V_{n}. $
- excerpt: The tuple d is finite, so Proposition 6.13 at the limit of cofinality ω makes the actual type $ tp(d/V_{ω}; $ U) free from some $ V_{n}. $ Hence d and $ a_{n} $ have product over $ V_{n}. $
-/

theorem infra_11_12_finite_bound (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ} {L : Set (Finset (Fin n))}
    (hL : Admissible n L) :
    ∃ μ0 : Cardinal.{u}, ∀ μ, μ0 ≤ μ → aleph0 ≤ μ → GLCategoricalAt D n L μ →
      ∀ (X Y U : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
        (f : GeometricArrow K X Y) (g : GeometricArrow K X U) (h : GeometricArrow K U Y)
        (extra : ∀ s, s ∈ L → Set (U.vertex s).carrier),
        X.UniformAt μ → Y.UniformAt μ → U.UniformAt μ →
        f.IsPointed PX PY →
        IsPointedSubextension D PX PY f g h extra →
        (∀ s hs, aleph0 ≤ #(↥(extra s hs)) →
          ∃ b : ℕ → (U.vertex s).carrier,
            (∀ i, b i ∈ extra s hs) ∧
            JointlyFreshIndexed g (fun _ : ℕ => s) (fun _ => hs) b) →
        ∀ s hs, #(↥(extra s hs)) < aleph0 := by
  sorry

end
end AEC
end
