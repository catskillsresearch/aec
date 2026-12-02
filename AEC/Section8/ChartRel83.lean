module

public import AEC.Section8.PairLangR83

/-!
# Lemma 8.3: chart relations (skeleton predicates and chart orders)

A purely relational language recording which elements are chart (skeleton) points of `X` and
of `Y`, and the chart orders between them.  Relations do not change term hulls, but they are
recorded in the hull types, so a homogeneous witness bundle carries the chart of each hull and
its order (needed to read `X_H = F(J_H)`, `Y_H ≅ F(Z_H)` and the order-saturation demand off
the colors).
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language Cardinal

namespace AEC
namespace Lab83

/-- Chart relations: unary `isChart_s` and binary `chartLt_s` for the three sorts `s : Fin 3`:
`0` the `X`-chart `J`, `1` the `Y`-chart `Z`, `2` the `L`-chart `J + W = Jp` (all skeleton points of
`E(Jp)`; its `W`-part is the sort-`2` points that are not sort-`0` points). -/
def chartLang : Language.{u, u} where
  Functions n := {_i : ULift.{u} ℕ // n = 1}
  Relations n := {_s : ULift.{u} (Fin 3) // n = 1} ⊕ {_s : ULift.{u} (Fin 3) // n = 2}

variable {K : AbstractElementaryClass.{u}} {E : OrderPresentation K}
  {J Z Jp : Type u} [LinearOrder J] [Nonempty J] [LinearOrder Z] [Nonempty Z]
  [LinearOrder Jp] [Nonempty Jp]

open Classical in
/-- Interpretation on `L = E(J⁺)`: sort `0` is the `X`-chart `skeleton ∘ emb`, sort `1` the
`Y`-chart `e ∘ skeleton`, sort `2` the `L`-chart `skeleton` of all of `J⁺ = J + W`, each with its
chart order. -/
@[instance_reducible]
noncomputable def chartStr (emb : J ↪o Jp) (e : (E.obj Z).carrier → (E.obj Jp).carrier) :
    (chartLang.{u}).Structure (E.obj Jp).carrier where
  funMap := fun {n} f x => Lab83.repFun (OrderIso.refl Jp).toOrderEmbedding f.1.down
    (x ⟨0, by have := f.2; omega⟩)
  RelMap := fun {n} r x => match r with
    | Sum.inl ⟨⟨s⟩, h⟩ =>
      if s = 0 then ∃ j, E.skeleton (emb j) = x ⟨0, by omega⟩
      else if s = 1 then ∃ z, e (E.skeleton z) = x ⟨0, by omega⟩
      else ∃ j, E.skeleton j = x ⟨0, by omega⟩
    | Sum.inr ⟨⟨s⟩, h⟩ =>
      if s = 0 then ∃ j j', j < j' ∧ E.skeleton (emb j) = x ⟨0, by omega⟩ ∧
        E.skeleton (emb j') = x ⟨1, by omega⟩
      else if s = 1 then ∃ z z', z < z' ∧ e (E.skeleton z) = x ⟨0, by omega⟩ ∧
        e (E.skeleton z') = x ⟨1, by omega⟩
      else ∃ j j', j < j' ∧ E.skeleton j = x ⟨0, by omega⟩ ∧ E.skeleton j' = x ⟨1, by omega⟩

/-- `chartLang` has countably many function symbols (the `L`-coordinate functions). -/
theorem chartLang_functions : #(Σ i, (chartLang.{u}).Functions i) ≤ ℵ₀ := by
  have h : #(Σ i, (chartLang.{u}).Functions i) ≤ #(ULift.{u} ℕ) := by
    refine Cardinal.mk_le_of_injective (f := fun p => (p.2.1 : ULift.{u} ℕ)) ?_
    rintro ⟨n, f⟩ ⟨m, g⟩ h
    obtain ⟨i, hi⟩ := f
    obtain ⟨j, hj⟩ := g
    simp only at h
    subst h hi hj
    rfl
  simpa using h

end Lab83
namespace LS83

open Hull83

variable {K : AbstractElementaryClass.{u}} (E : OrderPresentation K)

/-- The full language with chart relations. -/
abbrev pairLangR4 : Language.{u, u} := (pairLangR3 E).sum Lab83.chartLang

abbrev pairInlR4 : lsLang K →ᴸ pairLangR4 E :=
  (LHom.sumInl : pairLangR3 E →ᴸ pairLangR4 E).comp (pairInlR3 E)

theorem hullStrong_pairR4 :
    HullStrong ((pairInlR4 E).comp (lsInl K)) (fun N _ => @LSClosed K N ((pairInlR4 E).reduct N)) :=
  hullStrong_exp _

theorem pairLangR4_functions_le : max ℵ₀ #(Σ i, (pairLangR4 E).Functions i) ≤ ls K :=
  sum_functions_le (pairLangR3_functions_le E) (Lab83.chartLang_functions.trans (isLSBound_ls K).1)

end LS83

end AEC
