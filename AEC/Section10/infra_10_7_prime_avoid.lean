module

public import AEC.Section10.ResultsSupport
public import AEC.Section10.ProductAxioms
public import AEC.Section10.infra_10_7_prime_hull
public import AEC.Section10.infra_10_1_remaining

/-!
- result: Proposition 10.7 helper (avoiding form), scheme level, for the pointed
  single-model data of Section 10
- excerpt: aec.tex 4082 (Proposition 10.7): "One may keep the chain inside N: at each step primeness embeds the required all-dominated increment into N..."
- uses: Theorem 7.13(3) primeness, aec.tex 3071 "There is an all-dominated object over X + b, and it
  embeds over these data into an actual ambient containing the given list."; Proposition 7.5(3),
  aec.tex 2888 "if a bounded tuple x has product with b over X, then tp(x/Y) is free from X";
  Lemma 10.1, nonalgebraicity of free lifts.
- step: aec.tex 4082 (Proposition 10.7): "One may keep the chain inside N: at each step
  primeness embeds the required all-dominated increment into N over its already placed base and
  the specified next list."
- note: with `y` nonalgebraic over `X` and having product with `ys` over `X`, the all-dominated
  hull of `X + ys` placed inside `H` by primeness (`infra_10_7_prime_hull`) omits `y`. The earlier
  hypothesis "`y` outside the closure of `P(A)` and `ys`" is not in the paper and was replaced by
  the product hypothesis. Cited by `infra_10_7_st_chain`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Finite lists of points of `H`, read as tuples over `X` through `incl`. -/
noncomputable def pointsOver (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD0 : D.LamClosed) {X H : SMObject K D.lam0}
    (incl : SystemArrow K oneVertexShape
      ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 X)
      ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 H))
    (hincl : (singleModelData_of_categorical K).scheme.permitted (X := X) (Y := H) incl)
    {idx : Type u} (v : idx → H.model.carrier) :
    TupleOver K oneVertexShape (singleModelData_of_categorical K).scheme hD0.2.1 X :=
  asTuple (W := (singleModelData_of_categorical K).scheme) (idx := idx) incl hincl
    (fun i => H.occ (v i))

theorem lamClosed_wide_lt (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD0 : D.LamClosed) :
    infra_75_wide (singleModelData_of_categorical K) ℵ₀ < D.lam0 := by
  let P := singleModelData_of_categorical K
  have hμ : D.lam0 ∈ P.eligible := hD0.2.1
  have h0 : ℵ₀ < D.lam0 := hD0.1
  have hT := hD0.2.2.1 ℵ₀ le_rfl h0
  have hg : P.g ℵ₀ < D.lam0 := by
    have h1 : P.g ℵ₀ ≤ infra_73_chi P ℵ₀ :=
      (le_add_right le_rfl).trans (le_max_right _ _)
    have h2 : infra_73_chi P ℵ₀ < infra_73_h P ℵ₀ :=
      (Order.lt_succ _).trans_le' (le_max_right _ _)
    have h3 : infra_73_h P ℵ₀ < D.lam0 :=
      (Order.lt_succ _).trans_le' (le_max_right _ _) |>.trans_le hT.2
    exact h1.trans_lt (h2.trans h3)
  exact add_lt_of_lt h0.le h0 (add_lt_of_lt h0.le hg (P.ls_lt hμ))

theorem tupleOver_eq_of {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    {ν : Cardinal.{u}} {hν : ν ∈ W.eligible} {host : W.Object ν hν}
    {i1 i2 : SystemArrow K S (W.asSystem hμ A) (W.asSystem hν host)}
    {h1 : W.permitted (X := A) (Y := host) i1} {h2 : W.permitted (X := A) (Y := host) i2}
    {idx : Type u} {v1 v2 : idx → Occurrence K S (W.asSystem hν host)}
    (hi : i1 = i2) (hv : v1 = v2) :
    (⟨ν, hν, host, i1, h1, idx, v1⟩ : TupleOver K S W hμ A) = ⟨ν, hν, host, i2, h2, idx, v2⟩ := by
  subst hi hv
  rfl

theorem isProductTied_congr {K : AbstractElementaryClass.{u}} {P : SingleModelData K}
    {μ : Cardinal.{u}} {hμ : μ ∈ P.eligible} {A : P.scheme.Object μ hμ}
    {p p' q q' J J' : TupleOver K oneVertexShape P.scheme hμ A}
    (hp : p = p') (hq : q = q') (hJ : J = J')
    {e : p.idx ⊕ q.idx ≃ J.idx} {e' : p'.idx ⊕ q'.idx ≃ J'.idx} (he : HEq e e')
    (h : IsProductTied p q J e) : IsProductTied p' q' J' e' := by
  subst hp hq hJ
  cases he
  exact h

/-- **Proposition 10.7 helper: avoiding form (primeness, Proposition 7.5(3), Lemma 10.1).**
Paper-faithful form of aec.tex 4082, at the level of the single-model scheme: the next entry `y`
of a product is free over the placed base. Let `X ≤ H` be λ₀-objects, `ys` a finite list of `H`,
and let `y ∈ H` be nonalgebraic over `X` with product with `ys` over `X`. The all-dominated
increment `Y` over `X + ys` embeds into `H` by primeness (`infra_10_7_prime_hull`); `tp(y/Y)` is
then free from `X` (Proposition 7.5(3)), so `y` is outside the image of `Y` (Lemma 10.1). -/
theorem infra_10_7_prime_avoid (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD0 : D.LamClosed)
    (X H : SMObject K D.lam0)
    (incl : SystemArrow K oneVertexShape
      ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 X)
      ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 H))
    (hincl : (singleModelData_of_categorical K).scheme.permitted (X := X) (Y := H) incl)
    (ys : List H.model.carrier) (y : H.model.carrier)
    (hnonalg : ∀ x : X.model.carrier, incl.onVertex PUnit.unit x ≠ y)
    (hprod : IsProductTied
      (pointsOver K D hD0 incl hincl (idx := PUnit.{u + 1}) (fun _ => y))
      (pointsOver K D hD0 incl hincl (idx := ULift.{u} (Fin ys.length)) (fun i => ys.get i.down))
      (pointsOver K D hD0 incl hincl (idx := PUnit.{u + 1} ⊕ ULift.{u} (Fin ys.length))
        (Sum.elim (fun _ => y) (fun i => ys.get i.down)))
      (Equiv.refl _)) :
    ∃ (Y : SMObject K D.lam0)
      (f : SystemArrow K oneVertexShape
        ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 X)
        ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 Y))
      (bs : ULift.{u} (Fin ys.length) → Occurrence K oneVertexShape
        ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 Y))
      (j : SystemArrow K oneVertexShape
        ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 Y)
        ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 H)),
      AllDominated f trivial _ bs ∧
      SameGaloisType
        (pointsOver K D hD0 incl hincl (idx := ULift.{u} (Fin ys.length)) (fun i => ys.get i.down))
        (asTuple f trivial bs) (Equiv.refl _) (Equiv.refl _) ∧
      SystemArrow.comp f j = incl ∧
      (∀ i, j.onVertex (bs i).1 (bs i).2 = ys.get i.down) ∧
      ∀ w : Y.model.carrier, j.onVertex PUnit.unit w ≠ y := by
  classical
  let P := singleModelData_of_categorical K
  have hμ : D.lam0 ∈ P.eligible := hD0.2.1
  have h0 : ℵ₀ < D.lam0 := hD0.1
  have hμC : D.lam0 ∈ infra_615_closed P := by
    refine ⟨hμ, ?_⟩
    intro σ hσ hσμ β₀ hβ₀
    exact (hD0.2.2.1 σ hσ hσμ).1.2 β₀ hβ₀
  have hwide := lamClosed_wide_lt K D hD0
  have hw0 : ℵ₀ ≤ infra_75_wide P ℵ₀ := le_self_add
  have hrec1 : D.lam0 ∈ recursionClosedLevels P ℵ₀ := infra_712_recursionClosed_of_615 hμC le_rfl h0
  have hrec2 : D.lam0 ∈ recursionClosedLevels P (infra_75_wide P ℵ₀) :=
    infra_712_recursionClosed_of_615 hμC hw0 hwide
  obtain ⟨Y, f, bs, j, hAll, hSame, hcomp, hval⟩ :=
    infra_10_7_prime_hull K D hD0 X H incl hincl ys
  refine ⟨Y, f, bs, j, hAll, hSame, hcomp, hval, ?_⟩
  let x : TupleOver K oneVertexShape P.scheme hμ Y :=
    ⟨D.lam0, hμ, H, j, trivial, PUnit.{u + 1}, fun _ => H.occ y⟩
  have hmap : ∀ i, j.mapOcc (bs i) = H.occ (ys.get i.down) := by
    intro i
    have hv := hval i
    revert hv
    generalize bs i = o
    obtain ⟨⟨⟩, a⟩ := o
    intro hv
    exact congrArg (Sigma.mk PUnit.unit) hv
  have hjf_app (x' : X.model.carrier) :
      (j.onVertex PUnit.unit) (f.onVertex PUnit.unit x') = incl.onVertex PUnit.unit x' :=
    congrArg (fun q => q.onVertex PUnit.unit x') hcomp
  have hprod' : IsProductTied (x.restrict f trivial) (infra_75_markOver f trivial x bs)
      (infra_75_jointOver f trivial x bs) (Equiv.refl _) := by
    refine isProductTied_congr ?_ ?_ ?_ HEq.rfl hprod
    · exact tupleOver_eq_of hcomp.symm rfl
    · exact tupleOver_eq_of hcomp.symm (funext fun i => (hmap i).symm)
    · refine tupleOver_eq_of hcomp.symm (funext fun t => ?_)
      cases t with
      | inl _ => rfl
      | inr i => exact (hmap i).symm
  have hfree := infra_75_product_free_level P ℵ₀ le_rfl hμ hrec1
    (Order.succ_le_of_lt h0) hrec2 (Order.succ_le_of_lt hwide) X Y f trivial _ bs
    Cardinal.mk_le_aleph0 hAll x rfl (by
      show #(PUnit.{u + 1}) ≤ ℵ₀
      exact Cardinal.mk_le_aleph0) hprod'
  have hfreeM : General.IsTiedFreeMixed f (x.restrict f trivial) x (Equiv.refl _) :=
    fun seq {ι} Z Z0 h1 h2 h3 h4 => hfree seq Z Z0 h1 h2 h3 h4
  have hp : ∀ (i : (x.restrict f trivial).idx)
      (x' : ((P.scheme.asSystem hμ X).obj ((x.restrict f trivial).val i).1).carrier),
      (x.restrict f trivial).incl.onVertex ((x.restrict f trivial).val i).1 x' ≠
        ((x.restrict f trivial).val i).2 := by
    intro i x' hx
    exact hnonalg x' ((hjf_app x').symm.trans hx)
  obtain ⟨seq, ht, -, hlong⟩ := infra_78_exists_seq_ge P ℵ₀ le_rfl hμ hrec1
    (Order.succ_le_of_lt h0) (x.restrict f trivial) rfl (by
      show #(PUnit.{u + 1}) ≤ ℵ₀
      exact Cardinal.mk_le_aleph0) (t := 1) (lt_of_lt_of_le one_lt_aleph0 h0.le)
  intro w hw
  exact infra_10_1_remaining P.scheme P.isWorkingPackage f trivial le_rfl (x.restrict f trivial) x
    (Equiv.refl _) ⟨Equiv.refl _⟩ hp seq hlong ht hfreeM PUnit.unit w hw

end
end AEC
