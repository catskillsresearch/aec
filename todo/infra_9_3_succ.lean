/-
Standalone extract of one open hole from the Lean formalization of aec.tex.

  GitHub repo : catskillsresearch/aec  (https://github.com/catskillsresearch/aec)
  Target      : AEC.infra_9_3_succ
  Original    : AEC/Section9/infra_9_3_succ.lean, line 23
  Snapshot    : commit 21cf6809a8

Imports only Mathlib. Everything below the import is copied verbatim from the repo,
in dependency order, with the original namespaces, `open`s, `variable`s and universes:
  * 114 repo definitions / structures / instances / abbrevs, with full bodies;
  * 23 repo lemmas, as statements only (proof replaced by `by admit`, marked
    `-- proved in repo: <file>`).
The target theorem is at the end, after the paper excerpt its sorry is about.
Fill the target's `sorry`; keep its statement and all definitions unchanged.
Results the paper's proof cites are included too; see "Cited results and their scope"
just above the target.

WARNING:
  * cites Theorem 8.6, which is still OPEN in the repo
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

-- from AEC/Section8/StationaryPrescription.lean
section
namespace AEC
section
universe u

/-- **Definition 8.1.** A stationary finite prescription assigns to every object the type of one
finite tuple, so that the assignment along any arrow, including a mixed-level arrow, is the free
extension. -/
structure StationaryPrescription (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) where
  n : ℕ
  assign : ∀ {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) (X : W.Object μ hμ),
    TupleOver K S W hμ X
  arity : ∀ {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) (X : W.Object μ hμ),
    (assign hμ X).idx ≃ Fin n
  along : ∀ {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {X : W.Object μ hμ} {Y : W.Object ν hν}
    (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν Y))
    (hf : W.permitted (X := X) (Y := Y) f),
    ∃ e : (assign hμ X).idx ≃ (assign hν Y).idx,
      IsFreeLift (assign hμ X) (assign hν Y) f hf e

/-- **Definition 8.1, "commutes with isomorphisms"** (cycle 95; a hypothesis predicate on the
prescription, not a field). English: "A stationary finite prescription for C assigns to every
object X a type pX of a finite tuple, with specified component sorts. The assignment commutes with
isomorphisms, and, for every arrow X → X′, including an arrow between eligible levels, pX′ is the
free extension of pX, after identifying the base by that arrow." For a structural isomorphism
`e : X ≅ X′` (a vertexwise bijective permitted arrow at one level), `p_{X′}` read back along `e`
has the type of `p_X`, position by position: `p_X` is the type of a finite tuple with specified
component sorts, so the coordinates are matched through `arity` (cycle 96; previously an arbitrary
permutation `κ` of the coordinates was allowed, which is weaker than the English when entries of
the prescribed tuple are interchangeable). -/
def StationaryPrescription.CommutesWithIso {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} {W : WorkingScheme K S} (Pr : StationaryPrescription K S W) : Prop :=
  ∀ {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (X X' : W.Object μ hμ)
    (e : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ X'))
    (he : W.permitted (X := X) (Y := X') e),
    (∀ v, Function.Bijective (e.onVertex v)) →
    SameGaloisType (Pr.assign hμ X) ((Pr.assign hμ X').restrict e he)
      ((Pr.arity hμ X).trans (Pr.arity hμ X').symm) (Equiv.refl _)

end
end AEC
end

-- from AEC/Section8/MarkedPair.lean
section
namespace AEC
section
universe u

/-- The shape of the marked increment `C^b` (Section 8): two copies of `S` (base `X` and
extension `Y`), with the specified maps of each copy and the inclusion `X_v → Y_v`. -/
def SystemShape.doubled (S : SystemShape.{u}) : SystemShape.{u} where
  Vertex := S.Vertex ⊕ S.Vertex
  vertexFinite := by have := S.vertexFinite; infer_instance
  specified
    | Sum.inl i, Sum.inl j => S.specified i j
    | Sum.inr i, Sum.inr j => S.specified i j
    | Sum.inl i, Sum.inr j => i = j
    | Sum.inr _, Sum.inl _ => False

/-- The **distinguished data** of a working scheme (Section 8 convention; Definition 5.2(2):
"Fixed distinguished data are included in this request"): at each object a family of
occurrences, each carrying a label. For the input scheme `C` with no marks the family is empty
(`DistinguishedData.none`); for a marked scheme it is the mark, all positions carrying one label
(Definition 8.1: "The inclusions and the mark are part of the structure"); for the pointed
scheme of Proposition 10.6 it is the enumeration of the copy of `M₀`, labelled by position
("Arrows preserve the indicated copy pointwise"). -/
structure DistinguishedData {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) where
  Label : Type u
  idx : ∀ {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}, W.Object μ hμ → Type u
  dat : ∀ {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (X : W.Object μ hμ),
    idx X → Occurrence K S (W.asSystem hμ X)
  lab : ∀ {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (X : W.Object μ hμ), idx X → Label

/-- A system arrow preserves the distinguished data: it carries the data of the source,
entry by entry, onto the data of the target, matching labels (a bijection of the index
families, as "taking the mark to the mark" matches the mark's positions). -/
def DistinguishedData.Preserves {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (D : DistinguishedData W)
    {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {X : W.Object μ hμ} {Y : W.Object ν hν}
    (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν Y)) : Prop :=
  ∃ σ : D.idx X ≃ D.idx Y, ∀ i, D.lab Y (σ i) = D.lab X i ∧ f.mapOcc (D.dat X i) = D.dat Y (σ i)

/-- **Standing convention of Section 8.** English: "Throughout this Section, C is a
working scheme whose arrows are precisely the componentwise strong embeddings preserving its
specified maps and distinguished data. In particular, there is no additional condition on
intersections or on bases." (`SystemArrow` already preserves the specified maps.) A hypothesis,
not a `WorkingScheme` field; `D` is the scheme's distinguished data. -/
def Section8Arrows {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (D : DistinguishedData W) : Prop :=
  ∀ {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    (X : W.Object μ hμ) (Y : W.Object ν hν)
    (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν Y)),
    W.permitted (X := X) (Y := Y) f ↔ (∀ v, K.Strong (f.onVertex v)) ∧ D.Preserves f

/-- **Definition 8.1.** An object of the marked scheme `C_b` at level `μ` is a triple `(X, Y, b)`
with `b` realizing the prescribed type and `Y` all-dominated over `X + b`. -/
structure MarkedPair (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (P : StationaryPrescription K S W) where
  μ : Cardinal.{u}
  hμ : μ ∈ W.eligible
  X : W.Object μ hμ
  Y : W.Object μ hμ
  incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y)
  incl_arrow : W.permitted (X := X) (Y := Y) incl
  bIdx : Type u
  b : bIdx → Occurrence K S (W.asSystem hμ Y)
  /-- The realizing identification of the mark's list positions with the prescribed tuple's
  coordinates, kept as data (cycle 97 ruling) so that marks of different pairs can be matched by
  position. -/
  realEq : bIdx ≃ (P.assign hμ X).idx
  realizes : SameGaloisType (asTuple incl incl_arrow b) (P.assign hμ X) realEq (Equiv.refl _)
  dominated : AllDominated incl incl_arrow bIdx b

/-- An arrow of marked pairs is a commuting pair of arrows carrying the mark to the mark.
English (Definition 8.1): "An arrow is a commuting pair of componentwise strong embeddings taking
the mark to the mark." The mark is a tuple, so the arrow carries it entrywise: `markMap` matches
the list positions (cycle 95; it was setwise `∀ i, ∃ j`, which is weaker than the English when
mark values repeat). -/
structure MarkedArrow (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (M N : MarkedPair K S W P) where
  onX : SystemArrow K S (W.asSystem M.hμ M.X) (W.asSystem N.hμ N.X)
  onY : SystemArrow K S (W.asSystem M.hμ M.Y) (W.asSystem N.hμ N.Y)
  onX_arrow : W.permitted (X := M.X) (Y := N.X) onX
  onY_arrow : W.permitted (X := M.Y) (Y := N.Y) onY
  comm : SystemArrow.comp M.incl onY = SystemArrow.comp onX N.incl
  markMap : M.bIdx ≃ N.bIdx
  preserves_mark : ∀ i,
    (⟨(M.b i).1, onY.onVertex (M.b i).1 (M.b i).2⟩ :
      Occurrence K S (W.asSystem N.hμ N.Y)) = N.b (markMap i)

end
end AEC
end

-- from AEC/Section8/MarkedPairScheme.lean
section
namespace AEC
section
universe u
open FirstOrder Cardinal

/-- **Definition 8.1** as a working scheme of shape `S.doubled` presented by marked pairs. -/
structure MarkedPairScheme {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W) where
  scheme : WorkingScheme K S.doubled
  /-- The marked pair `(X, Y, b)` presenting an object. -/
  pres : ∀ {μ : Cardinal.{u}} {hμ : μ ∈ scheme.eligible}, scheme.Object μ hμ → MarkedPair K S W P
  pres_level : ∀ {μ : Cardinal.{u}} {hμ : μ ∈ scheme.eligible} (X' : scheme.Object μ hμ),
    (pres X').μ = μ
  /-- The lower copy of vertex `v` is `X_v`. -/
  isoX : ∀ {μ : Cardinal.{u}} {hμ : μ ∈ scheme.eligible} (X' : scheme.Object μ hμ) (v : S.Vertex),
    ((scheme.asSystem hμ X').obj (Sum.inl v)).carrier ≃[K.τ]
      ((W.asSystem (pres X').hμ (pres X').X).obj v).carrier
  /-- The upper copy of vertex `v` is `Y_v`. -/
  isoY : ∀ {μ : Cardinal.{u}} {hμ : μ ∈ scheme.eligible} (X' : scheme.Object μ hμ) (v : S.Vertex),
    ((scheme.asSystem hμ X').obj (Sum.inr v)).carrier ≃[K.τ]
      ((W.asSystem (pres X').hμ (pres X').Y).obj v).carrier
  /-- The specified maps of the lower copy are those of `X`. -/
  isoX_edge : ∀ {μ : Cardinal.{u}} {hμ : μ ∈ scheme.eligible} (X' : scheme.Object μ hμ)
    {i j : S.Vertex} (h : S.specified i j) (x),
    isoX X' j ((scheme.asSystem hμ X').edge (i := Sum.inl i) (j := Sum.inl j) h x) =
      (W.asSystem (pres X').hμ (pres X').X).edge h (isoX X' i x)
  /-- The specified maps of the upper copy are those of `Y`. -/
  isoY_edge : ∀ {μ : Cardinal.{u}} {hμ : μ ∈ scheme.eligible} (X' : scheme.Object μ hμ)
    {i j : S.Vertex} (h : S.specified i j) (x),
    isoY X' j ((scheme.asSystem hμ X').edge (i := Sum.inr i) (j := Sum.inr j) h x) =
      (W.asSystem (pres X').hμ (pres X').Y).edge h (isoY X' i x)
  /-- The vertical specified map is the inclusion `X ≤ Y` ("The inclusions ... are part of the
  structure"). -/
  isoIncl : ∀ {μ : Cardinal.{u}} {hμ : μ ∈ scheme.eligible} (X' : scheme.Object μ hμ)
    (v : S.Vertex) (x),
    isoY X' v ((scheme.asSystem hμ X').edge (i := Sum.inl v) (j := Sum.inr v) rfl x) =
      (pres X').incl.onVertex v (isoX X' v x)
  /-- Every marked pair at a level of the scheme is an object up to isomorphism of marked pairs. -/
  covers : ∀ (M : MarkedPair K S W P) (h : M.μ ∈ scheme.eligible),
    ∃ (X' : scheme.Object M.μ h) (a : MarkedArrow K S W P M (pres X')),
      (∀ v, Function.Bijective (a.onX.onVertex v)) ∧ ∀ v, Function.Bijective (a.onY.onVertex v)
  /-- Permitted arrows are exactly the marked arrows read through the presentations ("An arrow
  is a commuting pair of componentwise strong embeddings taking the mark to the mark"). -/
  permitted_iff : ∀ {μ ν : Cardinal.{u}} {hμ : μ ∈ scheme.eligible} {hν : ν ∈ scheme.eligible}
    (X' : scheme.Object μ hμ) (Y' : scheme.Object ν hν)
    (f : SystemArrow K S.doubled (scheme.asSystem hμ X') (scheme.asSystem hν Y')),
    scheme.permitted (X := X') (Y := Y') f ↔
      ∃ a : MarkedArrow K S W P (pres X') (pres Y'),
        (∀ v x, a.onX.onVertex v (isoX X' v x) = isoX Y' v (f.onVertex (Sum.inl v) x)) ∧
        (∀ v x, a.onY.onVertex v (isoY X' v x) = isoY Y' v (f.onVertex (Sum.inr v) x))

end
end AEC
end

-- from AEC/Section8/MarkedPairScheme.lean
section
namespace AEC
section
universe u
open FirstOrder Cardinal
namespace MarkedPairScheme
variable {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}}
    {W : WorkingScheme K S}
    {P : StationaryPrescription K S W}

/-- The distinguished data of `C^b`: the mark, together with the distinguished data `D` of `C`
on each of the two copies (an arrow of `C^b` is a pair of arrows of `C`, which preserve `D`). -/
def data (W' : MarkedPairScheme W P) (D : DistinguishedData W) :
    DistinguishedData W'.scheme where
  Label := Option (D.Label ⊕ D.Label)
  idx X' := (W'.pres X').bIdx ⊕ (D.idx (W'.pres X').X ⊕ D.idx (W'.pres X').Y)
  dat X'
    | Sum.inl i => ⟨Sum.inr ((W'.pres X').b i).1, (W'.isoY X' _).symm ((W'.pres X').b i).2⟩
    | Sum.inr (Sum.inl j) => ⟨Sum.inl (D.dat _ j).1, (W'.isoX X' _).symm (D.dat _ j).2⟩
    | Sum.inr (Sum.inr j) => ⟨Sum.inr (D.dat _ j).1, (W'.isoY X' _).symm (D.dat _ j).2⟩
  lab X'
    | Sum.inl _ => none
    | Sum.inr (Sum.inl j) => some (Sum.inl (D.lab _ j))
    | Sum.inr (Sum.inr j) => some (Sum.inr (D.lab _ j))

end MarkedPairScheme
end
end AEC
end

-- from AEC/Section8/ResultsSupport.lean
section
namespace AEC
section
universe u
set_option linter.unusedVariables false
open FirstOrder Cardinal

-- cited by the proof (Theorem 8.6): AEC/Section8/ResultsSupport.lean

/-- **Theorem 8.6** conclusion (named so assemble can target it): the marked scheme `C^b` of
Definition 8.1, presented by marked pairs, is a working package on a further eligible subclass,
with arrows the componentwise strong embeddings preserving its distinguished data. -/
def Theorem86Conclusion {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (D : DistinguishedData W) (P : StationaryPrescription K S W)
    (R : Set Cardinal.{u}) : Prop :=
  ∃ W' : MarkedPairScheme W P,
    IsWorkingPackage W'.scheme ∧ EligibleSubclass R W'.scheme.eligible ∧
    Section8Arrows W'.scheme (W'.data D) ∧
    (∀ μ (hμ : μ ∈ W'.scheme.eligible), Nonempty (W'.scheme.Object μ hμ)) ∧
    (∀ μ (hμ : μ ∈ W'.scheme.eligible) (X' : W'.scheme.Object μ hμ),
      ∃ M : MarkedPair K S W P, M.μ = μ ∧
        (∀ v, Nonempty (((W'.scheme.asSystem hμ X').obj (Sum.inl v)).carrier ≃[K.τ]
          ((W.asSystem M.hμ M.X).obj v).carrier)) ∧
        (∀ v, Nonempty (((W'.scheme.asSystem hμ X').obj (Sum.inr v)).carrier ≃[K.τ]
          ((W.asSystem M.hμ M.Y).obj v).carrier))) ∧
    (∀ M : MarkedPair K S W P, ∀ hμ' : M.μ ∈ W'.scheme.eligible,
      ∃ X' : W'.scheme.Object M.μ hμ',
        (∀ v, Nonempty (((W'.scheme.asSystem hμ' X').obj (Sum.inl v)).carrier ≃[K.τ]
          ((W.asSystem M.hμ M.X).obj v).carrier)) ∧
        (∀ v, Nonempty (((W'.scheme.asSystem hμ' X').obj (Sum.inr v)).carrier ≃[K.τ]
          ((W.asSystem M.hμ M.Y).obj v).carrier))) ∧
    (∀ μ ν (hμ : μ ∈ W'.scheme.eligible) (hν : ν ∈ W'.scheme.eligible)
      (X' : W'.scheme.Object μ hμ) (Y' : W'.scheme.Object ν hν)
      (f : SystemArrow K S.doubled (W'.scheme.asSystem hμ X') (W'.scheme.asSystem hν Y')),
      W'.scheme.permitted (X := X') (Y := Y') f →
      ∃ (M N : MarkedPair K S W P) (arr : MarkedArrow K S W P M N),
        M.μ = μ ∧ N.μ = ν ∧
        (∀ v, Nonempty (((W'.scheme.asSystem hμ X').obj (Sum.inl v)).carrier ≃[K.τ]
          ((W.asSystem M.hμ M.X).obj v).carrier)) ∧
        (∀ v, Nonempty (((W'.scheme.asSystem hμ X').obj (Sum.inr v)).carrier ≃[K.τ]
          ((W.asSystem M.hμ M.Y).obj v).carrier)) ∧
        (∀ v, Nonempty (((W'.scheme.asSystem hν Y').obj (Sum.inl v)).carrier ≃[K.τ]
          ((W.asSystem N.hμ N.X).obj v).carrier)) ∧
        (∀ v, Nonempty (((W'.scheme.asSystem hν Y').obj (Sum.inr v)).carrier ≃[K.τ]
          ((W.asSystem N.hμ N.Y).obj v).carrier)))

end
end AEC
end

-- from AEC/Section8/Results.lean
section
namespace AEC
section
universe u
set_option linter.unusedVariables false
open FirstOrder Cardinal

/-- **Theorem 8.6** (The marked-increment working package). Glue over `infra_86_assemble`. -/
theorem theorem_8_6 {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hne : ∀ μ (hμ : μ ∈ W.eligible), Nonempty (W.Object μ hμ))
    (P : StationaryPrescription K S W)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    Theorem86Conclusion W DD P R := by
  admit -- cited by the proof; OPEN in repo (sorry): AEC/Section8/Results.lean

end
end AEC
end

-- from AEC/Section9/FaceFamily.lean
section
namespace AEC
section
universe u
open FirstOrder

/-- An `n`-axis object: one `K`-model for each subset of the axes, with strong inclusions along
containment of subsets. -/
structure FaceFamily (K : AbstractElementaryClass.{u}) (n : ℕ) where
  obj : Set (Fin n) → Model K.τ
  inK : ∀ s, K.Mem (obj s)
  incl : ∀ {s t : Set (Fin n)}, s ⊆ t →
    Language.Embedding K.τ (obj s).carrier (obj t).carrier
  incl_strong : ∀ {s t : Set (Fin n)} (h : s ⊆ t), K.Strong (incl h)
  incl_refl : ∀ s, incl (Set.Subset.refl s) = Language.Embedding.refl K.τ (obj s).carrier
  incl_trans : ∀ {s t u : Set (Fin n)} (hst : s ⊆ t) (htu : t ⊆ u),
    incl (hst.trans htu) = (incl htu).comp (incl hst)

end
end AEC
end

-- from AEC/Section9/CubeScheme.lean
section
namespace AEC
section
universe u
open FirstOrder Cardinal

/-- The `n`-cube shape: one vertex for each set of axes, with a specified map along every
inclusion. This is the shape of the `n`-fold marked increment `C_n` (Section 9). -/
def cubeShape (n : ℕ) : SystemShape.{u} where
  Vertex := ULift.{u} (Set (Fin n))
  vertexFinite := inferInstance
  specified s t := s.down ⊆ t.down

/-- A working scheme on the `n`-cube shape whose objects are functorial along inclusions, so
each object is a `FaceFamily` (its projections). This is the Lean carrier for the marked
scheme `C_n`: an object `J ∈ C_n` has proper projections `J ↾ s` for `s ⊊ n` and top `J`. -/
structure CubeScheme (K : AbstractElementaryClass.{u}) (n : ℕ) where
  W : WorkingScheme K (cubeShape.{u} n)
  edge_refl : ∀ {μ} (hμ : μ ∈ W.eligible) (X : W.Object μ hμ) (s : Set (Fin n)),
    (W.asSystem hμ X).edge (i := ⟨s⟩) (j := ⟨s⟩) (Set.Subset.refl s) =
      Language.Embedding.refl K.τ ((W.asSystem hμ X).obj ⟨s⟩).carrier
  edge_trans : ∀ {μ} (hμ : μ ∈ W.eligible) (X : W.Object μ hμ) {s t r : Set (Fin n)}
    (hst : s ⊆ t) (htr : t ⊆ r),
    (W.asSystem hμ X).edge (i := ⟨s⟩) (j := ⟨r⟩) (hst.trans htr) =
      ((W.asSystem hμ X).edge (i := ⟨t⟩) (j := ⟨r⟩) htr).comp
        ((W.asSystem hμ X).edge (i := ⟨s⟩) (j := ⟨t⟩) hst)
  /-- The scheme's *specified distinguished data*: the marks of `C_n` (aec.tex 3624). A `0`-cube
  has none; the increment `C_{n+1} = (C_n)^b` carries its axis marks (`Increment`). -/
  markData : DistinguishedData W

/-- The face family (projections and their inclusions) of an object of a cube scheme. -/
def CubeScheme.faces {K : AbstractElementaryClass.{u}} {n : ℕ} (C : CubeScheme K n)
    {μ : Cardinal.{u}} (hμ : μ ∈ C.W.eligible) (X : C.W.Object μ hμ) : FaceFamily K n where
  obj s := (C.W.asSystem hμ X).obj ⟨s⟩
  inK s := (C.W.asSystem hμ X).inK ⟨s⟩
  incl h := (C.W.asSystem hμ X).edge (i := ⟨_⟩) (j := ⟨_⟩) h
  incl_strong h := (C.W.asSystem hμ X).edge_strong (i := ⟨_⟩) (j := ⟨_⟩) h
  incl_refl s := C.edge_refl hμ X s
  incl_trans hst htu := C.edge_trans hμ X hst htu

/-- Working-package and level properties of `C_n`: a working package on the cube shape,
with objects at every eligible level, at working levels only, whose arrows are the componentwise
strong embeddings preserving its distinguished data (the Section 9 convention). These rule out the object-free
(`WorkingScheme.emptied`) vacuity. They do not identify the marks: Theorem 9.3 separately
specifies the construction by `CubeScheme.IteratedIncrement` in `IteratedIncrement.lean`. -/
structure CubeScheme.IsMarked {K : AbstractElementaryClass.{u}} {n : ℕ}
    (C : CubeScheme K n) : Prop where
  package : IsWorkingPackage C.W
  nonempty : ∀ μ (hμ : μ ∈ C.W.eligible), Nonempty (C.W.Object μ hμ)
  working : ∀ μ ∈ C.W.eligible, IsWorkingLevel μ
  /-- Section 9 preamble (aec.tex 3624): "We work with schemes whose arrows are componentwise
  strong system embeddings, preserving the specified distinguished data." The data are the
  scheme's *specified* marks `C.markData`, not merely "some data that happens to work": in the
  iterated increment `C_{n+1} = (C_n)^b` these are the axis marks `(axis A).mark` of `Increment`
  (`IteratedIncrement.lean`), whose preservation is exactly the arrow law `Increment.arrows`. A
  `0`-cube has `DistinguishedData.none`. -/
  arrows : Section8Arrows C.W C.markData

end
end AEC
end

-- from AEC/Section9/Projection.lean
section
namespace AEC
section
universe u
open FirstOrder Cardinal

/-- A **projection** `P : C → D` of working schemes (Proposition 9.1): `D`'s vertices are
retained vertices of `C` (`vmap`), every `C`-level is a `D`-level, `P` takes objects to objects
(with vertexwise isomorphisms onto the retained components) and permitted arrows, including
mixed-level ones, to permitted arrows, compatibly with those isomorphisms. -/
structure SchemeProjection {K : AbstractElementaryClass.{u}} {S S' : SystemShape.{u}}
    (C : WorkingScheme K S) (D : WorkingScheme K S') where
  vmap : S'.Vertex → S.Vertex
  levels : ∀ {μ : Cardinal.{u}}, μ ∈ C.eligible → μ ∈ D.eligible
  obj : ∀ {μ : Cardinal.{u}} {hμ : μ ∈ C.eligible}, C.Object μ hμ → D.Object μ (levels hμ)
  iso : ∀ {μ : Cardinal.{u}} {hμ : μ ∈ C.eligible} (X : C.Object μ hμ) (v : S'.Vertex),
    ((C.asSystem hμ X).obj (vmap v)).carrier ≃[K.τ] ((D.asSystem (levels hμ) (obj X)).obj v).carrier
  arr : ∀ {μ ν : Cardinal.{u}} {hμ : μ ∈ C.eligible} {hν : ν ∈ C.eligible}
    (X : C.Object μ hμ) (Y : C.Object ν hν)
    (f : SystemArrow K S (C.asSystem hμ X) (C.asSystem hν Y)), C.permitted (X := X) (Y := Y) f →
    SystemArrow K S' (D.asSystem (levels hμ) (obj X)) (D.asSystem (levels hν) (obj Y))
  arr_permitted : ∀ {μ ν : Cardinal.{u}} {hμ : μ ∈ C.eligible} {hν : ν ∈ C.eligible}
    (X : C.Object μ hμ) (Y : C.Object ν hν)
    (f : SystemArrow K S (C.asSystem hμ X) (C.asSystem hν Y))
    (hf : C.permitted (X := X) (Y := Y) f),
    D.permitted (X := obj X) (Y := obj Y) (arr X Y f hf)
  arr_comm : ∀ {μ ν : Cardinal.{u}} {hμ : μ ∈ C.eligible} {hν : ν ∈ C.eligible}
    (X : C.Object μ hμ) (Y : C.Object ν hν)
    (f : SystemArrow K S (C.asSystem hμ X) (C.asSystem hν Y))
    (hf : C.permitted (X := X) (Y := Y) f) (v : S'.Vertex) (x),
    (arr X Y f hf).onVertex v (iso X v x) = iso Y v (f.onVertex (vmap v) x)

end
end AEC
end

-- from AEC/Section9/Projection.lean
section
namespace AEC
section
universe u
open FirstOrder Cardinal
namespace SchemeProjection
variable {K : AbstractElementaryClass.{u}}
    {S S' : SystemShape.{u}}
    {C : WorkingScheme K S}
    {D : WorkingScheme K S'}
    (P : SchemeProjection C D)

/-- A tuple of occurrences in the retained sorts of a `C`-system. -/
abbrev Retained {μ : Cardinal.{u}} {hμ : μ ∈ C.eligible} (X : C.Object μ hμ) (α : Type u) :=
  α → Σ v : S'.Vertex, ((C.asSystem hμ X).obj (P.vmap v)).carrier

/-- The retained tuple read in `C`. -/
def full {μ : Cardinal.{u}} {hμ : μ ∈ C.eligible} {X : C.Object μ hμ} {α : Type u}
    (xs : P.Retained X α) : α → Occurrence K S (C.asSystem hμ X) :=
  fun i => ⟨P.vmap (xs i).1, (xs i).2⟩

/-- The retained tuple read in the projection `P X`. -/
def proj {μ : Cardinal.{u}} {hμ : μ ∈ C.eligible} {X : C.Object μ hμ} {α : Type u}
    (xs : P.Retained X α) : α → Occurrence K S' (D.asSystem (P.levels hμ) (P.obj X)) :=
  fun i => ⟨(xs i).1, P.iso X _ (xs i).2⟩

/-- **Diagram comparison hypothesis** of Proposition 9.1: for bounded retained tuples (bounded at
both levels), equality of `C`-diagrams is equivalent to equality of projected `D`-diagrams. -/
def Comparison : Prop :=
  ∀ {μ ν : Cardinal.{u}} {hμ : μ ∈ C.eligible} {hν : ν ∈ C.eligible}
    (X : C.Object μ hμ) (Y : C.Object ν hν) {α : Type u}
    (xs : P.Retained X α) (ys : P.Retained Y α), #α < μ → #α < ν →
    (C.DiagramEq (X := X) (Y := Y) (P.full xs) (P.full ys) ↔
      D.DiagramEq (X := P.obj X) (Y := P.obj Y) (P.proj xs) (P.proj ys))

/-- A tuple over a `C`-object whose entries lie in retained sorts. -/
structure RetainedOver {μ : Cardinal.{u}} (hμ : μ ∈ C.eligible) (X : C.Object μ hμ) where
  ν : Cardinal.{u}
  hν : ν ∈ C.eligible
  host : C.Object ν hν
  incl : SystemArrow K S (C.asSystem hμ X) (C.asSystem hν host)
  incl_arrow : C.permitted (X := X) (Y := host) incl
  idx : Type u
  val : P.Retained host idx

/-- The `C`-type it determines (parameters: all of `X`, forgotten components included). -/
def RetainedOver.toFull {μ : Cardinal.{u}} {hμ : μ ∈ C.eligible} {X : C.Object μ hμ}
    (p : P.RetainedOver hμ X) : TupleOver K S C hμ X :=
  ⟨p.ν, p.hν, p.host, p.incl, p.incl_arrow, p.idx, P.full p.val⟩

/-- Its projection: a `D`-type over `P X`. -/
def RetainedOver.toProj {μ : Cardinal.{u}} {hμ : μ ∈ C.eligible} {X : C.Object μ hμ}
    (p : P.RetainedOver hμ X) : TupleOver K S' D (P.levels hμ) (P.obj X) :=
  ⟨p.ν, P.levels p.hν, P.obj p.host, P.arr X p.host p.incl p.incl_arrow,
    P.arr_permitted X p.host p.incl p.incl_arrow, p.idx, P.proj p.val⟩

end SchemeProjection
end
end AEC
end

-- from AEC/Section9/IteratedIncrement.lean
section
namespace AEC
universe u
open FirstOrder Cardinal
variable {K : AbstractElementaryClass.{u}}

/-- The new prescription lives in the retained sorts and projects, in the prescribed order, to
the old prescription. Using a common retained representative avoids identifying different hosts
of a Galois type. In particular iterating this condition lifts the *given* root prescription. -/
def SchemeProjection.LiftsPrescription {S S' : SystemShape.{u}}
    {W : WorkingScheme K S} {W' : WorkingScheme K S'} (π : SchemeProjection W W')
    (p : StationaryPrescription K S W) (r : StationaryPrescription K S' W') : Prop :=
  ∃ h : p.n = r.n, ∀ μ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ),
    ∃ (t : π.RetainedOver hμ X) (e : t.idx ≃ Fin p.n),
      SameGaloisType t.toFull (p.assign hμ X) (e.trans (p.arity hμ X).symm) (Equiv.refl _) ∧
      SameGaloisType t.toProj (r.assign (π.levels hμ) (π.obj X))
        ((e.trans (finCongr h)).trans (r.arity _ _).symm) (Equiv.refl _)

end AEC
end

-- from AEC/Section9/IteratedIncrement.lean
section
namespace AEC
universe u
open FirstOrder Cardinal
variable {K : AbstractElementaryClass.{u}}
namespace CubeScheme
variable {n : ℕ}
    {C : CubeScheme K n}
    {D : CubeScheme K (n + 1)}

/-- The two copies of a face in the doubled shape of Theorem 8.6, written in subset coordinates.
The new axis is the last one. -/
def layerFace (upper : Bool) (s : Set (Fin n)) : Set (Fin (n + 1)) :=
  if upper then insert (Fin.last n) (Fin.castSucc '' s) else Fin.castSucc '' s

private theorem layerFace_mono (upper : Bool) : Monotone (layerFace (n := n) upper) := by
  admit -- proved in repo: AEC/Section9/IteratedIncrement.lean

/-- Projection to a particular layer of the successor cube. The comparison isomorphisms
identify not just the models at its vertices but their specified inclusions. -/
structure Layer (D : CubeScheme K (n + 1)) (C : CubeScheme K n) (upper : Bool)
    extends SchemeProjection D.W C.W where
  face : ∀ s : Set (Fin n), (vmap ⟨s⟩).down = layerFace upper s
  edge : ∀ {μ} {hμ : μ ∈ D.W.eligible} (A : D.W.Object μ hμ)
    {s t : Set (Fin n)} (h : s ⊆ t) (x),
    iso A ⟨t⟩ ((D.faces hμ A).incl (show (vmap ⟨s⟩).down ⊆ (vmap ⟨t⟩).down by
      rw [face, face]; exact layerFace_mono upper h) x) =
      (C.faces (levels hμ) (obj A)).incl h (iso A ⟨s⟩ x)

/-- Definition 8.1 on the two actual layers of `A`: the vertical edge is a permitted
inclusion, the mark realizes `p`, and the upper layer is all-dominated over the lower layer
together with the mark. -/
structure AxisMark (L : Layer D C false) (U : Layer D C true)
    (p : StationaryPrescription K _ C.W) {μ} {hμ : μ ∈ D.W.eligible} (A : D.W.Object μ hμ) where
  incl : SystemArrow K _ (C.W.asSystem (L.levels hμ) (L.obj A))
    (C.W.asSystem (U.levels hμ) (U.obj A))
  permitted : C.W.permitted (X := L.obj A) (Y := U.obj A) incl
  vertical : ∀ (s : Set (Fin n)) (x),
    U.iso A ⟨s⟩ ((D.faces hμ A).incl (show (L.vmap ⟨s⟩).down ⊆ (U.vmap ⟨s⟩).down by
      rw [L.face, U.face]; exact Set.subset_insert ..) x) = incl.onVertex ⟨s⟩ (L.iso A ⟨s⟩ x)
  mark : (p.assign (L.levels hμ) (L.obj A)).idx →
    Occurrence K _ (C.W.asSystem (U.levels hμ) (U.obj A))
  realizes : SameGaloisType (asTuple incl permitted mark) (p.assign (L.levels hμ) (L.obj A))
    (Equiv.refl _) (Equiv.refl _)
  dominated : AllDominated incl permitted _ mark

/-- Read the two layers, the vertical inclusion, and the prescribed mark as a Section 8 object.
Index the tuple by the prescription's positions, not by an arbitrary permutation. -/
def AxisMark.pair {L : Layer D C false} {U : Layer D C true}
    {p : StationaryPrescription K _ C.W} {μ} {hμ : μ ∈ D.W.eligible} {A : D.W.Object μ hμ}
    (m : AxisMark L U p A) : MarkedPair K _ C.W p where
  μ := μ
  hμ := L.levels hμ
  X := L.obj A
  Y := U.obj A
  incl := m.incl
  incl_arrow := m.permitted
  bIdx := (p.assign (L.levels hμ) (L.obj A)).idx
  b := m.mark
  realEq := Equiv.refl _
  realizes := m.realizes
  dominated := m.dominated

/-- A presentation of `D = C^b` (Theorem 8.6), using the two subset-indexed layers instead
of the two summands of `SystemShape.doubled`. Every marked pair at a retained level occurs up
to marked isomorphism. The permitted arrows, even between distinct levels, are exactly the
componentwise strong arrows inducing position-preserving `MarkedArrow`s on those same pairs. -/
structure Increment (C : CubeScheme K n) (D : CubeScheme K (n + 1))
    (p : StationaryPrescription K _ C.W) where
  levels : EligibleSubclass C.W.eligible D.W.eligible
  lower : Layer D C false
  upper : Layer D C true
  lower_comparison : lower.toSchemeProjection.Comparison
  axis : ∀ {μ} {hμ : μ ∈ D.W.eligible} (A : D.W.Object μ hμ), AxisMark lower upper p A
  covers : ∀ (M : MarkedPair K _ C.W p) (h : M.μ ∈ D.W.eligible),
    ∃ (A : D.W.Object M.μ h) (a : MarkedArrow K _ C.W p M (axis A).pair),
      a.markMap = (M.realEq.trans (p.arity M.hμ M.X)).trans (p.arity _ (lower.obj A)).symm ∧
      (∀ v, Function.Bijective (a.onX.onVertex v)) ∧ ∀ v, Function.Bijective (a.onY.onVertex v)
  arrows : ∀ {μ ν} {hμ : μ ∈ D.W.eligible} {hν : ν ∈ D.W.eligible}
    (A : D.W.Object μ hμ) (B : D.W.Object ν hν)
    (f : SystemArrow K _ (D.W.asSystem hμ A) (D.W.asSystem hν B)),
    D.W.permitted (X := A) (Y := B) f ↔
      ∃ a : MarkedArrow K _ C.W p (axis A).pair (axis B).pair,
        a.markMap = (p.arity _ (lower.obj A)).trans (p.arity _ (lower.obj B)).symm ∧
        (∀ v x, a.onX.onVertex v (lower.iso A v x) = lower.iso B v (f.onVertex (lower.vmap v) x)) ∧
        (∀ v x, a.onY.onVertex v (upper.iso A v x) = upper.iso B v (f.onVertex (upper.vmap v) x))

/-- A zero-cube is the original one-vertex scheme in subset coordinates. On its levels the
projection identifies the objects, arrows and bounded diagrams; the sole face is `∅`. -/
structure AtZero (C : CubeScheme K 0) (W : WorkingScheme K oneVertexShape)
    extends SchemeProjection C.W W where
  eligible : C.W.eligible = W.eligible
  objects : ∀ μ (hμ : μ ∈ C.W.eligible), Function.Bijective (obj (hμ := hμ))
  comparison : toSchemeProjection.Comparison
  full : ∀ {μ ν} {hμ : μ ∈ C.W.eligible} {hν : ν ∈ C.W.eligible}
    (A : C.W.Object μ hμ) (B : C.W.Object ν hν)
    (a : SystemArrow K _ (W.asSystem (levels hμ) (obj A)) (W.asSystem (levels hν) (obj B))),
    W.permitted (X := obj A) (Y := obj B) a →
    ∃ (f : SystemArrow K _ (C.W.asSystem hμ A) (C.W.asSystem hν B))
      (hf : C.W.permitted (X := A) (Y := B) f), arr A B f hf = a

/-- The finite iteration, indexed by its *actual output* and the stationary prescription
lying over the original `r`. `zero` reindexes the single model; `succ` applies Definition 8.1
to the preceding working cube and lifts its prescription along the lower projection for the
next step. This is a specification by witnesses, not a choice function for Theorem 8.6. -/
inductive IteratedIncrement (W : WorkingScheme K oneVertexShape)
    (r : StationaryPrescription K _ W) :
    (n : ℕ) → (C : CubeScheme K n) → StationaryPrescription K _ C.W → Prop where
  | zero {C p} (root : AtZero C W) (lift : root.toSchemeProjection.LiftsPrescription p r)
      (iso : p.CommutesWithIso) :
      IteratedIncrement W r 0 C p
  | succ {n C p D q} (prev : IteratedIncrement W r n C p) (working : C.IsMarked)
      (step : Increment C D p) (lift : step.lower.toSchemeProjection.LiftsPrescription q p)
      (iso : q.CommutesWithIso) :
      IteratedIncrement W r (n + 1) D q

end CubeScheme
end AEC
end

-- from AEC/Section9/IteratedIncrement.lean
section
namespace AEC
universe u
open FirstOrder Cardinal
variable {K : AbstractElementaryClass.{u}}

/-- Some entry of the prescribed tuple lies outside the base, at every object. Definition 8.1
also permits algebraic or empty tuples, for which strict inclusions need not be proper. -/
def StationaryPrescription.AddsNewEntry {S : SystemShape.{u}} {W : WorkingScheme K S}
    (r : StationaryPrescription K S W) : Prop :=
  ∀ μ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ),
    let t := r.assign hμ X
    ∃ i, t.val i ∉ Set.range t.incl.mapOcc

end AEC
end

-- from AEC/Section9/infra_9_3_zero.lean
section
namespace AEC
section
universe u
set_option linter.unusedVariables false
open FirstOrder Cardinal SingleModelData
variable {K : AbstractElementaryClass.{u}}
namespace ZeroCube

instance : Subsingleton (cubeShape.{u} 0).Vertex := by
  admit -- proved in repo: AEC/Section9/infra_9_3_zero.lean

end ZeroCube
end
end AEC
end

-- from AEC/Section9/infra_9_3_succ.lean
section
namespace AEC
section
universe u
set_option linter.unusedVariables false
open FirstOrder Cardinal

-- ======================================================================
-- TARGET HOLE: AEC.infra_9_3_succ
-- original file: AEC/Section9/infra_9_3_succ.lean, line 23
-- ======================================================================

/-
Cited results and their scope (results the paper excerpt below cites; each is
included above, lemmas as statements proved `by admit`, definitions in full):

* Theorem 8.6:
  - `AEC.theorem_8_6` (OPEN in repo (sorry), AEC/Section8/Results.lean).
    Doc: **Theorem 8.6** (The marked-increment working package). Glue over `infra_86_assemble`.
  - `AEC.Theorem86Conclusion` (def, given in full above, AEC/Section8/ResultsSupport.lean).
    Doc: **Theorem 8.6** conclusion (named so assemble can target it): the marked scheme `C^b` of Definition 8.1, presented by marked pairs, is a working package on a further eligible subclass, with arrows the componentwise strong embeddings preserving its distinguished data.
-/

/-!
- result: Theorem 9.3 (Finite marked systems)
- source: AEC/Section9/text.md:68
- step: Suppose the assertion is known for $ C_{n}. $
- excerpt: Proof. We induct on the number of axes. At depth zero the working package and the prescription r are the given ones. Suppose the assertion is known for $ C_{n}. $ By the exact type correspondence for the root projection, r determines a unique type over every $ C_{n}-object. $ Projection commutes with free lifting, so this prescription is stationary, including under mixed arrows. Theorem 8.6 therefore supplies the working scheme $ C_{n+1} = (C_{n})^{b}. $
-/

theorem infra_9_3_succ (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] (n : ℕ)
    (B : SingleModelData K) (r : StationaryPrescription K _ B.scheme) (hr : r.CommutesWithIso)
    (ih : ∃ (C : CubeScheme K n) (p : StationaryPrescription K _ C.W),
      C.IsMarked ∧ CubeScheme.IteratedIncrement B.scheme r n C p ∧
      (r.AddsNewEntry → ∀ μ (hμ : μ ∈ C.W.eligible) (X : C.W.Object μ hμ)
        (s t : Set (Fin n)) (h : s ⊂ t), ¬ Function.Surjective ((C.faces hμ X).incl h.subset))) :
    ∃ (C : CubeScheme K (n + 1)) (p : StationaryPrescription K _ C.W),
      C.IsMarked ∧ CubeScheme.IteratedIncrement B.scheme r (n + 1) C p ∧
      (r.AddsNewEntry → ∀ μ (hμ : μ ∈ C.W.eligible) (X : C.W.Object μ hμ)
        (s t : Set (Fin (n + 1))) (h : s ⊂ t),
          ¬ Function.Surjective ((C.faces hμ X).incl h.subset)) := by
  sorry

end
end AEC
end
