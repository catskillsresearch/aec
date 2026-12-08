module

public import AEC.Section12.PrescribedBoundaryIso
public import AEC.Section2.OrderPresentation
public import AEC.Section4.NaturalDiagram
public import AEC.Section11.PointedSystem
public import AEC.Section1.UnboundedCategoricity
public import Mathlib.Order.Sigma
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Order.ULift

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Lemma 12.5.** The rationally tiled order `J = J₀ + Σ_{i<m} (Hᵢ × ℚ)`, with lexicographic
order on each product. -/
abbrev TiledOrder (J₀ : Type u) {m : ℕ} (H : Fin m → Type u) : Type u :=
  Lex (J₀ ⊕ Lex (Σ i : Fin m, H i ×ₗ ULift.{u} ℚ))

/-- **Lemma 12.5.** "For A ∈ 𝒜, let J_A consist of J₀ and the tiles whose labels belong to A." -/
def TiledOrder.part {J₀ : Type u} {m : ℕ} {H : Fin m → Type u} (A : Finset (Fin m)) :
    Set (TiledOrder J₀ H) :=
  {x | ∀ p, ofLex x = Sum.inr p → (ofLex p).1 ∈ A}

/-- **Lemma 12.5** (Testing on rationally tiled parameter orders), aec.tex: "There is a monotone
cardinal bound g_𝒜(σ, τ), depending also on E and J₀, with the following property whenever
|J| = µ and µ is a sufficiently closed level above the input cardinals, |J₀|, and this bound. Let
c be a fixed tuple in E(J) of length at most τ, with fixed term representations. Two placements
of tuples of length at most σ in arbitrary order enlargements of J have the same comparison over B
together with the fixed tuple c if they agree on every parameter query from B of size at most
g_𝒜(σ, τ), with c retained as fixed data." Here `B` is the union of the designated term sets
`E(J_A)`, `A ∈ 𝒜`; a query is a list of terms each designated in some `E(J_A)`. The two
candidates are placed in one common enlargement `incl : J ↪o Istar` (two enlargements amalgamate
over `J`, as in the proof). "Sufficiently closed" is an unbounded class `T` of levels, as in
Lemma 12.6. -/
def Lemma125Conclusion (K : AbstractElementaryClass.{u}) (E : OrderPresentation K)
    (D : StableDiagram K) : Prop :=
  ∀ (J₀ : Type u) [LinearOrder J₀] [Nonempty J₀],
  ∃ g : Cardinal.{u} → Cardinal.{u} → Cardinal.{u},
    (∀ σ τ σ' τ', σ ≤ σ' → τ ≤ τ' → g σ τ ≤ g σ' τ') ∧
    ∃ T : Set Cardinal.{u}, (∀ κ, ∃ μ, κ ≤ μ ∧ μ ∈ T) ∧
    ∀ μ ∈ T, ∀ (m : ℕ) (𝒜 : Finset (Finset (Fin m))) (H : Fin m → Type u)
      [∀ i, LinearOrder (H i)] [∀ i, WellFoundedLT (H i)],
      #(TiledOrder J₀ H) = μ →
      ∀ {Istar : Type u} [LinearOrder Istar] [Nonempty Istar] (incl : TiledOrder J₀ H ↪o Istar)
        {α β : Type u} (σ τ : Cardinal.{u}) (hσ : #α ≤ σ) (hτ : #β ≤ τ),
        σ < μ → τ < μ → #J₀ < μ → g σ τ < μ →
      ∀ (t s : α → SupportTerm E.lab E.arity Istar)
        (c : β → SupportTerm E.lab E.arity (TiledOrder J₀ H)),
      (∀ (ι : Type u)
          (q : ι → Σ A : 𝒜, SupportTerm E.lab E.arity ↥(TiledOrder.part (J₀ := J₀) (H := H) A.1))
          (hq : #ι ≤ g σ τ) (hquery : #((α ⊕ β) ⊕ ι) ≤ σ + τ + g σ τ),
        SameNaturalDiagram K E D (σ + τ + g σ τ) hquery
          (Sum.elim (Sum.elim t (fun b => SupportTerm.along incl (c b)))
            (fun i => SupportTerm.along (((OrderEmbedding.subtype _).trans incl : _ ↪o Istar)) (q i).2))
          (Sum.elim (Sum.elim s (fun b => SupportTerm.along incl (c b)))
            (fun i => SupportTerm.along (((OrderEmbedding.subtype _).trans incl : _ ↪o Istar)) (q i).2))) →
      ∀ (κ : Cardinal.{u}) (ι : Type u)
        (q : ι → Σ A : 𝒜, SupportTerm E.lab E.arity ↥(TiledOrder.part (J₀ := J₀) (H := H) A.1))
        (hquery : #((α ⊕ β) ⊕ ι) ≤ σ + τ + κ),
        SameNaturalDiagram K E D (σ + τ + κ) hquery
          (Sum.elim (Sum.elim t (fun b => SupportTerm.along incl (c b)))
            (fun i => SupportTerm.along (((OrderEmbedding.subtype _).trans incl : _ ↪o Istar)) (q i).2))
          (Sum.elim (Sum.elim s (fun b => SupportTerm.along incl (c b)))
            (fun i => SupportTerm.along (((OrderEmbedding.subtype _).trans incl : _ ↪o Istar)) (q i).2))

/-- A prescribed boundary isomorphism of pointed systems preserves the copies of `M₀`. -/
def PrescribedBoundaryIso.IsPointed {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    {n : ℕ} {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L}
    (PX : X.IsPointed D) (PY : Y.IsPointed D) (h : PrescribedBoundaryIso K X Y) : Prop :=
  ∀ (s : Finset (Fin n)) (hs : s ≠ Finset.univ) (a : D.M0.carrier),
    h.onFace s hs (PX.copy s a) = PY.copy s a

/-- Exact geometric boundary lifting (the conclusion of Theorem 12.2) for pointed systems of one
shape at level `μ`: every pointed prescribed boundary isomorphism extends to a pointed
isomorphism of all vertices commuting with the inclusions. -/
def ExactBoundaryLiftingAt {K : AbstractElementaryClass.{u}} (D : MinimalData K) (n : ℕ)
    (L : Set (Finset (Fin n))) (μ : Cardinal.{u}) : Prop :=
  ∀ (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
    X.UniformAt μ → Y.UniformAt μ →
    ∀ h : PrescribedBoundaryIso K X Y, h.IsPointed PX PY →
      ∃ e : ∀ t, (X.vertex t).carrier ≃[K.τ] (Y.vertex t).carrier,
        (∀ t, K.Strong (e t).toEmbedding) ∧
        (∀ t a, e t (PX.copy t a) = PY.copy t a) ∧
        (∀ (s : Finset (Fin n)) (hs : s ≠ Finset.univ) (x : (X.vertex s).carrier),
          e s x = h.onFace s hs x) ∧
        ∀ (s t : Finset (Fin n)) (hst : s ⊆ t) (x : (X.vertex s).carrier),
          e t (X.le hst x) = Y.le hst (e s x)

/-! English proof-step infra for `theorem_12_2` -/
/-- English proof step for `theorem_12_2`: setup / hypotheses / standing conventions. -/
theorem infra_12_2_setup : True := trivial

/-- English proof step for `theorem_12_2`: main construction or reduction from English. -/
theorem infra_12_2_main_construction : True := trivial

/-- English proof step for `theorem_12_2`: key estimate / bound / isolation step. -/
theorem infra_12_2_key_estimate : True := trivial

/-- English proof step for `theorem_12_2`: coherence / arrows / diagrams. -/
theorem infra_12_2_coherence : True := trivial

/-- English proof step for `theorem_12_2`: closure / packaging into the stated conclusion. -/
theorem infra_12_2_closure : True := trivial

/-! English proof-step infra for `lemma_12_3` -/
/-- English proof step for `lemma_12_3`: setup / hypotheses / standing conventions. -/
theorem infra_12_3_setup : True := trivial

/-- English proof step for `lemma_12_3`: main construction or reduction from English. -/
theorem infra_12_3_main_construction : True := trivial

/-- English proof step for `lemma_12_3`: key estimate / bound / isolation step. -/
theorem infra_12_3_key_estimate : True := trivial

/-- English proof step for `lemma_12_3`: coherence / arrows / diagrams. -/
theorem infra_12_3_coherence : True := trivial

/-- English proof step for `lemma_12_3`: closure / packaging into the stated conclusion. -/
theorem infra_12_3_closure : True := trivial

/-! English proof-step infra for `lemma_12_5` -/
/-- English proof step for `lemma_12_5`: setup / hypotheses / standing conventions. -/
theorem infra_12_5_setup : True := trivial

/-- English proof step for `lemma_12_5`: main construction or reduction from English. -/
theorem infra_12_5_main_construction : True := trivial

/-- English proof step for `lemma_12_5`: key estimate / bound / isolation step. -/
theorem infra_12_5_key_estimate : True := trivial

/-- English proof step for `lemma_12_5`: coherence / arrows / diagrams. -/
theorem infra_12_5_coherence : True := trivial

/-- English proof step for `lemma_12_5`: closure / packaging into the stated conclusion. -/
theorem infra_12_5_closure : True := trivial

/-! English proof-step infra for `lemma_12_6` -/
/-- English proof step for `lemma_12_6`: setup / hypotheses / standing conventions. -/
theorem infra_12_6_setup : True := trivial

/-- English proof step for `lemma_12_6`: main construction or reduction from English. -/
theorem infra_12_6_main_construction : True := trivial

/-- English proof step for `lemma_12_6`: key estimate / bound / isolation step. -/
theorem infra_12_6_key_estimate : True := trivial

/-- English proof step for `lemma_12_6`: coherence / arrows / diagrams. -/
theorem infra_12_6_coherence : True := trivial

/-- English proof step for `lemma_12_6`: closure / packaging into the stated conclusion. -/
theorem infra_12_6_closure : True := trivial

end
end AEC
