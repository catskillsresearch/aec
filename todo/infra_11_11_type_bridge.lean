/-
Standalone extract of one open hole from the Lean formalization of aec.tex.

  GitHub repo : catskillsresearch/aec  (https://github.com/catskillsresearch/aec)
  Target      : AEC.infra_11_11_type_bridge
  Original    : AEC/Section11/infra_11_11_type_bridge.lean, line 26
  Snapshot    : commit b8d1cbb43e

Imports only Mathlib. Everything below the import is copied verbatim from the repo,
in dependency order, with the original namespaces, `open`s, `variable`s and universes:
  * 67 repo definitions / structures / instances / abbrevs, with full bodies;
  * 1 repo lemmas, as statements only (proof replaced by `by admit`, marked
    `-- proved in repo: <file>`).
The target theorem is at the end, after the paper excerpt its sorry is about.
Fill the target's `sorry`; keep its statement and all definitions unchanged.
Results the paper's proof cites are included too; see "Cited results and their scope"
just above the target.

WARNING:
  * cites Proposition 11.7, which is still OPEN in the repo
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

-- cited by the proof (Definition 11.1): AEC/Section11/AdmissibleFamily.lean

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

-- cited by the proof (Definition 11.1): AEC/Section11/GeometricSystem.lean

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

/-- A coordinate in a designated vertex. -/
structure Coordinate {K : AbstractElementaryClass.{u}} {n : ℕ} {L : Set (Finset (Fin n))}
    (Y : GeometricSystem K n L) where
  label : Finset (Fin n)
  active : label ∈ L
  val : (Y.vertex label).carrier

/-- Transport an element along an equality of vertex labels. -/
def castCarrier {K : AbstractElementaryClass.{u}} {n : ℕ} {L : Set (Finset (Fin n))}
    {Y : GeometricSystem K n L} {s t : Finset (Fin n)} (h : s = t)
    (x : (Y.vertex s).carrier) : (Y.vertex t).carrier :=
  (congrArg (fun u => (Y.vertex u).carrier) h) ▸ x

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

/-- `R` is a witnessing partition of `X` (Definition 11.1): the pieces are disjoint in the top,
their union is independent there, and every `P(X_t)` is the closure of the pieces below `t`.
aec.tex 4332: "The basis partition witnesses the definition; it is not named in the system
structure." -/
def GeometricSystem.IsWitnessingPartition {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} (X : GeometricSystem K n L)
    (R : ∀ s, s ∈ L → Set (X.vertex s).carrier) : Prop :=
  (∀ s (hs : s ∈ L) t (ht : t ∈ L), s ≠ t →
    Disjoint (X.le (Finset.subset_univ s) '' R s hs) (X.le (Finset.subset_univ t) '' R t ht)) ∧
  (∀ F : Set (X.vertex Finset.univ).carrier, F.Finite →
    F ⊆ {y | ∃ s, ∃ hs : s ∈ L, ∃ z, z ∈ R s hs ∧ X.le (Finset.subset_univ s) z = y} →
    X.indep Finset.univ F) ∧
  ∀ t, X.inP t = PointClosureOf (X.indep t)
    {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ R s hs ∧ X.le hst z = y}

/-- **An arrow of `G_L` as in the paper** (aec.tex 4338): "An arrow X → Y is a commuting family
of pointed strong embeddings for which a witnessing partition for X extends to a witnessing
partition for Y." The partitions are not the named pieces (aec.tex 4332). `GeometricArrow`
additionally carries the named pieces into the named pieces; it is the arrow used once pieces
have been chosen ("Choose pieces of X, extend them to pieces of Y", Theorem 11.9(2)). Types
over a base are computed with these maps. -/
structure PointedSystemMap {K : AbstractElementaryClass.{u}} {D : MinimalData K} {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L}
    (PX : X.IsPointed D) (PY : Y.IsPointed D) where
  onVertex : ∀ t, Language.Embedding K.τ (X.vertex t).carrier (Y.vertex t).carrier
  onVertex_strong : ∀ t, K.Strong (onVertex t)
  comm : ∀ {s t : Finset (Fin n)} (h : s ⊆ t),
    (onVertex t).comp (X.le h) = (Y.le h).comp (onVertex s)
  pointed : ∀ t, (onVertex t).comp (PX.copy t) = PY.copy t
  extends_witness : ∃ (R : ∀ s, s ∈ L → Set (X.vertex s).carrier)
    (Q : ∀ s, s ∈ L → Set (Y.vertex s).carrier),
    X.IsWitnessingPartition R ∧ Y.IsWitnessingPartition Q ∧
      ∀ s (hs : s ∈ L), onVertex s '' R s hs ⊆ Q s hs

/-- Same type of finite labeled tuples over `X` inside pointed systems: a pair of arrows of
`G_L` (`PointedSystemMap`, partitions not named) into a common pointed system identifies them
and commutes with the inclusions of `X`. aec.tex 4486: "Types in the pointed scheme over a whole
pointed base are the underlying K-types: an amalgam or type identification over that base
already fixes the point." -/
def SamePointedGeometricType {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    {n : ℕ} {L : Set (Finset (Fin n))}
    {k : ℕ} {X Y0 Y1 : GeometricSystem K n L} (P0 : Y0.IsPointed D) (P1 : Y1.IsPointed D)
    (f0 : GeometricArrow K X Y0) (f1 : GeometricArrow K X Y1) (labs : Fin k → Finset (Fin n))
    (b0 : ∀ i, (Y0.vertex (labs i)).carrier)
    (b1 : ∀ i, (Y1.vertex (labs i)).carrier) : Prop :=
  ∃ (Z : GeometricSystem K n L) (PZ : Z.IsPointed D)
    (g0 : PointedSystemMap P0 PZ) (g1 : PointedSystemMap P1 PZ),
    (∀ t, (g0.onVertex t).comp (f0.onVertex t) = (g1.onVertex t).comp (f1.onVertex t)) ∧
    ∀ i, g0.onVertex (labs i) (b0 i) = g1.onVertex (labs i) (b1 i)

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

-- from AEC/Section11/ResultsSupport.lean
section
namespace AEC
section
universe u
set_option linter.unusedVariables false
open FirstOrder Cardinal

/-- A scheme object read as a geometric system, vertex by vertex. -/
structure SchemeFace {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
    {n : ℕ} {L : Set (Finset (Fin n))} (G : GeometricSystem K n L) where
  vertex : S.Vertex ≃ Finset (Fin n)
  carrier : ∀ v, ((W.asSystem hμ X).obj v).carrier ≃ (G.vertex (vertex v)).carrier

-- cited by the proof (Proposition 11.7): AEC/Section11/ResultsSupport.lean

/-- **Proposition 11.7** ("with its actual system isomorphisms and its arrows from Definition
11.1"): the scheme's own presentation of an object `X` as a pointed geometric system. -/
structure GLFace {K : AbstractElementaryClass.{u}} (D : MinimalData K) {S : SystemShape.{u}}
    (W : WorkingScheme K S) {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
    (n : ℕ) (L : Set (Finset (Fin n))) where
  G : GeometricSystem K n L
  PG : G.IsPointed D
  F : SchemeFace W hμ X G

/-- The scheme occurrence of a geometric coordinate. -/
def SchemeFace.toOccurrence {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X : W.Object μ hμ}
    {n : ℕ} {L : Set (Finset (Fin n))} {G : GeometricSystem K n L}
    (F : SchemeFace W hμ X G) (c : Coordinate G) :
    Occurrence K S (W.asSystem hμ X) :=
  ⟨F.vertex.symm c.label,
    (F.carrier (F.vertex.symm c.label)).symm
      (castCarrier (F.vertex.apply_symm_apply c.label).symm c.val)⟩

/-- The scheme arrow and the geometric arrow are the same map of vertices. -/
def SchemeFacesAgree {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {X : W.Object μ hμ} {Y : W.Object ν hν} {n : ℕ} {L : Set (Finset (Fin n))}
    {Gx Gy : GeometricSystem K n L} (f : GeometricArrow K Gx Gy)
    (sf : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν Y))
    (Fx : SchemeFace W hμ X Gx) (Fy : SchemeFace W hν Y Gy) : Prop :=
  ∀ v, ∃ h : Fx.vertex v = Fy.vertex v, ∀ x,
    Fy.carrier v (sf.onVertex v x) =
      castCarrier h (f.onVertex (Fx.vertex v) (Fx.carrier v x))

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

/-- Uniqueness of finite jointly fresh types over a pointed base, at one level. -/
abbrev FreshUniqueness (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) {n : ℕ} {L : Set (Finset (Fin n))} (μ : Cardinal.{u}) : Prop :=
  ∀ (X Y0 Y1 : GeometricSystem K n L) (PX : X.IsPointed D) (P0 : Y0.IsPointed D)
    (P1 : Y1.IsPointed D),
    X.UniformAt μ → Y0.UniformAt μ → Y1.UniformAt μ →
    ∀ (f0 : GeometricArrow K X Y0) (f1 : GeometricArrow K X Y1),
      f0.IsPointed PX P0 → f1.IsPointed PX P1 →
      ∀ (k : ℕ) (labs : Fin k → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
        (b0 : ∀ i, (Y0.vertex (labs i)).carrier)
        (b1 : ∀ i, (Y1.vertex (labs i)).carrier),
        JointlyFreshIndexed f0 labs hlabs b0 →
        JointlyFreshIndexed f1 labs hlabs b1 →
        SamePointedGeometricType D P0 P1 f0 f1 labs b0 b1

end
end AEC
end

-- from AEC/Section11/Claim1111.lean
section
namespace AEC
section
universe u v w
set_option linter.unusedVariables false
open FirstOrder Cardinal

/-- **The scheme `G_L` of Theorem 11.9's proof** (aec.tex 4482: "Refine the levels using
Proposition 11.7. All the one-dimensional calculus and dominated-hull results are then available
for G_L. The rest of the proof is given in four claims."). Its objects are read as pointed
geometric systems uniform at their level by the scheme's own faces, its arrows are the pointed
geometric arrows (Proposition 11.7, aec.tex 4426: "with its actual system isomorphisms and its
arrows from Definition 11.1"; the fields are those of `proposition_11_7`), and at its levels
Claim 11.10 holds (the claims are proved in order on the refined levels; 4504 "For each active s,
let p_{s^X} denote the unique fresh singleton type given by the claim"). -/
structure GLSchemeData {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    {S : SystemShape.{u}} (W : WorkingScheme K S) (D : MinimalData K) (n : ℕ)
    (L : Set (Finset (Fin n))) where
  face : ∀ μ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ), GLFace D W hμ X n L
  uniform : ∀ μ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ), (face μ hμ X).G.UniformAt μ
  permitted_iff : ∀ μ ν (hμ : μ ∈ W.eligible) (hν : ν ∈ W.eligible) (X : W.Object μ hμ)
    (Y : W.Object ν hν) (sf : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν Y)),
    W.permitted (X := X) (Y := Y) sf ↔
      ∃ f : GeometricArrow K (face μ hμ X).G (face ν hν Y).G,
        f.IsPointed (face μ hμ X).PG (face ν hν Y).PG ∧
        SchemeFacesAgree f sf (face μ hμ X).F (face ν hν Y).F
  fresh : ∀ μ, μ ∈ W.eligible → FreshUniqueness K D (n := n) (L := L) μ

end
end AEC
end

-- from AEC/Section11/Claim1111.lean
section
namespace AEC
section
universe u v w
set_option linter.unusedVariables false
open FirstOrder Cardinal
namespace GLSchemeData
variable {K : AbstractElementaryClass.{u}}
    [CategoricalUnbounded K]
    {S : SystemShape.{u}}
    {W : WorkingScheme K S}
    {D : MinimalData K}
    {n : ℕ}
    {L : Set (Finset (Fin n))}

/-- The pointed geometric system of an object. -/
abbrev G (Gd : GLSchemeData W D n L) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    (X : W.Object μ hμ) : GeometricSystem K n L := (Gd.face μ hμ X).G

/-- Its face. -/
abbrev F (Gd : GLSchemeData W D n L) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    (X : W.Object μ hμ) : SchemeFace W hμ X (Gd.G X) := (Gd.face μ hμ X).F

/-- Its pointing. -/
abbrev P (Gd : GLSchemeData W D n L) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    (X : W.Object μ hμ) : (Gd.G X).IsPointed D := (Gd.face μ hμ X).PG

end GLSchemeData
end
end AEC
end

-- from AEC/Section11/Results.lean
section
namespace AEC
section
universe u
set_option linter.unusedVariables false
open FirstOrder Cardinal

/-- **Proposition 11.7** (Conditional working package). Fix an admissible shape `L`. If `G_L` is
categorical at every level of an unbounded class of eligible levels, then on an unbounded further
class it satisfies the full working package of Definition 5.2, with its actual system
isomorphisms and its arrows from Definition 11.1; the output class keeps the eligible-subclass
hypothesis.

**Statement (restated, honest form, open):** the categoricity hypothesis is now present
(`GLCategoricalAt` on an eligible subclass `T`), and the conclusion is a working package `W` on a
shape with vertices `Finset (Fin n)` whose objects are exactly the pointed geometric systems of
the level (each object is one, via `SchemeFace`, and each one is an object), with objects at every
eligible level and permitted arrows = pointed geometric arrows. The arrow clause is read through
the scheme's own face presentation `face X : GLFace` ("its actual system isomorphisms"); it was
stated for arbitrary carrier bijections `SchemeFace`, which is stronger than the paper. The former statement had no
categoricity hypothesis and was proved by the object-free `WorkingScheme.emptied` (degenerate). -/
theorem proposition_11_7 (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L)
    (S : SystemShape.{u}) (V : S.Vertex ≃ Finset (Fin n)) (E T : Set Cardinal.{u})
    (hT : EligibleSubclass E T) (hcat : ∀ μ ∈ T, GLCategoricalAt D n L μ) :
    ∃ W : WorkingScheme K S, IsWorkingPackage W ∧ EligibleSubclass T W.eligible ∧
      (∀ μ (hμ : μ ∈ W.eligible), Nonempty (W.Object μ hμ)) ∧
      ∃ face : ∀ μ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ), GLFace D W hμ X n L,
      (∀ μ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ),
        (face μ hμ X).G.UniformAt μ ∧ (face μ hμ X).F.vertex = V) ∧
      (∀ μ (hμ : μ ∈ W.eligible) (G : GeometricSystem K n L), G.IsPointed D → G.UniformAt μ →
        ∃ (X : W.Object μ hμ) (F : SchemeFace W hμ X G), F.vertex = V) ∧
      (∀ μ ν (hμ : μ ∈ W.eligible) (hν : ν ∈ W.eligible) (X : W.Object μ hμ) (Y : W.Object ν hν)
        (sf : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν Y)),
        W.permitted (X := X) (Y := Y) sf ↔
          ∃ f : GeometricArrow K (face μ hμ X).G (face ν hν Y).G,
            f.IsPointed (face μ hμ X).PG (face ν hν Y).PG ∧
            SchemeFacesAgree f sf (face μ hμ X).F (face ν hν Y).F) := by
  admit -- cited by the proof; OPEN in repo (sorry): AEC/Section11/Results.lean

end
end AEC
end

-- from AEC/Section11/infra_11_11_type_bridge.lean
section
namespace AEC
section
universe u
set_option linter.unusedVariables false
open FirstOrder Cardinal

-- ======================================================================
-- TARGET HOLE: AEC.infra_11_11_type_bridge
-- original file: AEC/Section11/infra_11_11_type_bridge.lean, line 26
-- ======================================================================

/-
Cited results and their scope (results the paper excerpt below cites; each is
included above, lemmas as statements proved `by admit`, definitions in full):

* Proposition 11.7:
  - `AEC.proposition_11_7` (OPEN in repo (sorry), AEC/Section11/Results.lean).
    Doc: **Proposition 11.7** (Conditional working package). Fix an admissible shape `L`. If `G_L` is categorical at every level of an unbounded class of eligible levels, then on an unbounded further class it satisfies the full working package of Definition 5.2, with its actual system isomorphisms and its arrows from Definition 11.1; the output class keeps the eligible-subclass hypothesis.
  - `AEC.GLFace` (induct, given in full above, AEC/Section11/ResultsSupport.lean).
    Doc: **Proposition 11.7** ("with its actual system isomorphisms and its arrows from Definition 11.1"): the scheme's own presentation of an object `X` as a pointed geometric system.
* Definition 11.1:
  - `AEC.GeometricSystem` (induct, given in full above, AEC/Section11/GeometricSystem.lean).
    Doc: **Definition 11.1.** A geometric system of shape `L`: pointed models `X_t` for each subset of the axes, strong along inclusions, with a witnessing basis partition `(H_s)` of the top such that `P(X_t)` is the closure of the pieces `H_s` for `s ⊆ t`. `pieceRank s` is the cardinality of the active piece at `s`. At a uniform level every piece rank equals `level`.
  - `AEC.Admissible` (induct, given in full above, AEC/Section11/AdmissibleFamily.lean).
    Doc: **Definition 11.1.** An admissible family of active labels. On no axes the family is `{∅}`. At a new last axis one chooses an upward closed subset `Q` of the previous family and adds `s ∪ {k}` for each `s ∈ Q`.
-/

/-!
- result: Claim 11.11 (Free lifts preserve freshness), inside Theorem 11.9's proof
- step: a type identification of pointed geometric systems over the base is a Galois-type
  identification in the scheme `G_L`.
- excerpt: aec.tex 4486 "Types in the pointed scheme over a whole pointed base are the underlying
  K-types: an amalgam or type identification over that base already fixes the point." The arrows
  of `G_L` are the pointed geometric arrows (Proposition 11.7, 4426 "with its actual system
  isomorphisms and its arrows from Definition 11.1").
-/

/-- Claim 11.10's pointed type identification, read in the scheme `G_L`. -/
theorem infra_11_11_type_bridge (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (μ : Cardinal.{u}) (hμ : μ ∈ W.eligible) (X Y0 Y1 : W.Object μ hμ)
    (sf0 : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y0))
    (hf0 : W.permitted (X := X) (Y := Y0) sf0)
    (sf1 : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y1))
    (hf1 : W.permitted (X := X) (Y := Y1) sf1)
    (g0 : GeometricArrow K (Gd.G X) (Gd.G Y0)) (g1 : GeometricArrow K (Gd.G X) (Gd.G Y1))
    (hp0 : g0.IsPointed (Gd.P X) (Gd.P Y0)) (hp1 : g1.IsPointed (Gd.P X) (Gd.P Y1))
    (hface0 : SchemeFacesAgree g0 sf0 (Gd.F X) (Gd.F Y0))
    (hface1 : SchemeFacesAgree g1 sf1 (Gd.F X) (Gd.F Y1))
    (k : ℕ) (labs : Fin k → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
    (b0 : ∀ i, ((Gd.G Y0).vertex (labs i)).carrier)
    (b1 : ∀ i, ((Gd.G Y1).vertex (labs i)).carrier)
    (h : SamePointedGeometricType D (Gd.P Y0) (Gd.P Y1) g0 g1 labs b0 b1)
    {ι : Type u} (ix : ι → Fin k) :
    SameGaloisType
      (asTuple sf0 hf0 (fun j : ι =>
        (Gd.F Y0).toOccurrence (⟨labs (ix j), hlabs (ix j), b0 (ix j)⟩ : Coordinate (Gd.G Y0))))
      (asTuple sf1 hf1 (fun j : ι =>
        (Gd.F Y1).toOccurrence (⟨labs (ix j), hlabs (ix j), b1 (ix j)⟩ : Coordinate (Gd.G Y1))))
      (Equiv.refl _) (Equiv.refl _) := by
  sorry

end
end AEC
end
