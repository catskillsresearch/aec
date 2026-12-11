module

public import AEC.Section11.Claim1112
public import AEC.Section7.general_proposition_7_5_scheme_product_free

/-!
- result: Claim 11.12 (Bounded rank cost and chosen coordinates), in `G_L`
- source: aec.tex 4534
- step: "Domination of U over X + d now makes tp(a_n/U) free from X."
- From the product of `a_k` and `d` over `X` and `U` all-dominated over `X + d` (Definition 7.4):
  the realized type of `a_k` over `U` is the tied free lift of its type over `X`.
- This is Proposition 7.5(3) (aec.tex 2888 "In an actual coupling, if a bounded tuple x has product with
  b over X, then tp(x/Y) is free from X") for the scheme `G_L`, with `Y = U`, `b = d`, `x = a_k`. The
  repo has 7.5(3) only for single-model schemes (`general_75_product_free`, `oneVertexShape`); the
  any-scheme form is a Section 7 general port.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem fbd_tuple_eq {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    {ν : Cardinal.{u}} {hν : ν ∈ W.eligible} {host : W.Object ν hν}
    {i1 i2 : SystemArrow K S (W.asSystem hμ A) (W.asSystem hν host)}
    {h1 : W.permitted (X := A) (Y := host) i1} {h2 : W.permitted (X := A) (Y := host) i2}
    {idx : Type u} {v1 v2 : idx → Occurrence K S (W.asSystem hν host)}
    (hi : i1 = i2) (hv : v1 = v2) :
    (⟨ν, hν, host, i1, h1, idx, v1⟩ : TupleOver K S W hμ A) = ⟨ν, hν, host, i2, h2, idx, v2⟩ := by
  subst hi hv
  rfl

theorem fbd_productTied_congr {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    {p p' q q' J J' : TupleOver K S W hμ A}
    (hp : p = p') (hq : q = q') (hJ : J = J')
    {e : p.idx ⊕ q.idx ≃ J.idx} {e' : p'.idx ⊕ q'.idx ≃ J'.idx} (he : HEq e e')
    (h : General.IsProductTied p q J e) : General.IsProductTied p' q' J' e' := by
  subst hp hq hJ
  cases he
  exact h

theorem fbd_tiedFree_congr {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A B : W.Object μ hμ}
    {f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B)}
    {q q' : TupleOver K S W hμ A} {qB : TupleOver K S W hμ B}
    (hq : q = q') {e : q.idx ≃ qB.idx} {e' : q'.idx ≃ qB.idx} (he : HEq e e')
    (h : General.IsTiedFree f q qB e) : General.IsTiedFree f q' qB e' := by
  subst hq
  cases he
  exact h

theorem fbd_comp_refl {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {X U : SystemObject K S} (sg : SystemArrow K S X U) :
    SystemArrow.comp sg (SystemArrow.refl U) = sg :=
  SystemArrow.ext (fun v => by ext x; rfl)

/-- Domination turns the product over `X` into freeness of `tp(a_k/U)` from `X`. -/
theorem infra_11_12_fb_dominated (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (T : Set Cardinal.{u}) (hTe : EligibleSubclass W.eligible T) (hT : Tail W.eligible T)
    (hprod : FreshSequenceProduct K S W Gd T hT) :
    ∃ T', EligibleSubclass T T' ∧ ∃ hT' : Tail W.eligible T',
      FreshSequenceFree K S W Gd T' hT' := by
  obtain ⟨T1, hE, hFree⟩ := general_proposition_7_5_scheme_product_free W hpack T hTe
  have hEe : EligibleSubclass W.eligible T1 := EligibleSubclass.trans hE hTe
  refine ⟨T1, hE, ⟨hEe.1, hEe.2.1⟩, ?_⟩
  intro μ hμ X U Y sf sg hsg sh f g h extra ι dU s hs a hset
  have hset' := hset
  obtain ⟨-, -, hfin, hAll, -, -⟩ := hset'
  obtain ⟨k, hk⟩ := hprod μ (hE.1 hμ) X U Y sf sg hsg sh f g h extra dU s hs a hset
  refine ⟨k, ?_⟩
  let o := seqOcc K S W Gd hs a k
  have hinf : ℵ₀ ≤ μ := W.eligible_infinite μ (hEe.1 hμ)
  have hbd : #ι < μ := (Cardinal.lt_aleph0_of_finite ι).trans_le hinf
  have hone : #(selfTuple W U o).idx < μ := by
    show #(PUnit.{u + 1}) < μ
    exact (by simp : #(PUnit.{u + 1}) < ℵ₀).trans_le hinf
  have hcr := fbd_comp_refl sg
  have hprod' : General.IsProductTied ((selfTuple W U o).restrict sg hsg)
      (General.infra_75_markOver sg hsg (selfTuple W U o) dU)
      (General.infra_75_jointOver sg hsg (selfTuple W U o) dU) (Equiv.refl _) := by
    refine fbd_productTied_congr ?_ ?_ ?_ HEq.rfl hk
    · exact fbd_tuple_eq hcr.symm rfl
    · exact fbd_tuple_eq hcr.symm rfl
    · refine fbd_tuple_eq hcr.symm (funext fun t => ?_)
      cases t <;> rfl
  have hfree := hFree μ hμ (hEe.1 hμ) sg hsg dU hbd hAll (selfTuple W U o) rfl hone hprod'
  refine fbd_tiedFree_congr ?_ HEq.rfl
    (fun seq {ι'} Z Z0 h1 h2 h3 h4 => hfree seq Z Z0 h1 h2 h3 h4)
  exact fbd_tuple_eq hcr.symm rfl

end
end AEC
