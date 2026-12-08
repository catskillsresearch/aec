/-
Standalone extract of one open hole from the Lean formalization of aec.tex.

  GitHub repo : catskillsresearch/aec  (https://github.com/catskillsresearch/aec)
  Target      : AEC.infra_10_2_type
  Original    : AEC/Section10/infra_10_2_type.lean, line 23
  Snapshot    : commit 13a232882d

Imports only Mathlib. Everything below the import is copied verbatim from the repo,
in dependency order, with the original namespaces, `open`s, `variable`s and universes:
  * 38 repo definitions / structures / instances / abbrevs, with full bodies;
  * 4 repo lemmas, as statements only (proof replaced by `by admit`, marked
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
variable {K : AbstractElementaryClass.{u}}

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

end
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

end
end AEC
end

-- from AEC/Section10/infra_10_2_type.lean
section
namespace AEC
section
universe u
set_option linter.unusedVariables false
open FirstOrder Cardinal

-- ======================================================================
-- TARGET HOLE: AEC.infra_10_2_type
-- original file: AEC/Section10/infra_10_2_type.lean, line 23
-- ======================================================================

/-!
- result: Proposition 10.2 (A minimal type)
- source: AEC/Section10/text.md:10
- step: There is a sufficiently closed single-model level $ λ_{0}, a $ model $ M_{0} ∈ K $ of size $ λ_{0}, $ and a nonalgebraic singleton type $ p_{0} $ over $ M_{0} $ such that, over every $ M_{0} ≤_{K} A ∈ K $ of size $ λ_{0}, $ there is exactly one nonalgebraic extension of $ p_{0}. $
- excerpt: There is a sufficiently closed single-model level $ λ_{0}, a $ model $ M_{0} ∈ K $ of size $ λ_{0}, $ and a nonalgebraic singleton type $ p_{0} $ over $ M_{0} $ such that, over every $ M_{0} ≤_{K} A ∈ K $ of size $ λ_{0}, $ there is exactly one nonalgebraic extension of $ p_{0}. $ This extension is its free lift.
-/

/-- The splitting construction: some nonalgebraic type over `M₀` has exactly one nonalgebraic
extension to every model of size `λ₀`, and that extension is realized by a fresh element. -/
theorem infra_10_2_type (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {lam0 : Cardinal.{u}} (hlam0 : LamClosedLevel K lam0) {M0 : Model K.τ} (hM : K.Mem M0)
    (hcard : Model.card M0 = lam0) :
    ∃ realizes : (M : Model K.τ) → Language.Embedding K.τ M0.carrier M.carrier → M.carrier → Prop,
      (∀ a : M0.carrier, ¬ realizes M0 (Language.Embedding.refl K.τ M0.carrier) a) ∧
      (∀ (A : Model K.τ) (f : Language.Embedding K.τ M0.carrier A.carrier),
        K.Mem A → K.Strong f → Model.card A = lam0 →
        ∃ (N : Model K.τ) (g : Language.Embedding K.τ A.carrier N.carrier) (a : N.carrier),
          K.Mem N ∧ K.Strong g ∧ Model.card N = lam0 ∧ realizes N (g.comp f) a ∧ ∀ b, g b ≠ a) ∧
      (∀ (A : Model K.τ) (f : Language.Embedding K.τ M0.carrier A.carrier)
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
          K.Mem N ∧ K.Strong h1 ∧ K.Strong h2 ∧ h1 a1 = h2 a2 ∧ ∀ x, h1 (g1 x) = h2 (g2 x)) := by
  sorry

end
end AEC
end
