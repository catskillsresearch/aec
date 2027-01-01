module

public import AEC.Section7.Infra_72
public import AEC.Section6.Infra_610s_b_b
public import AEC.Section7.Infra_79s_s0_b
public import AEC.Section7.GeneralPackage
public import AEC.Section6.general_theorem_6_10_scheme
public import AEC.Section6.Infra_612s_a
public import AEC.Section6.infra_69s_exists_seq
public import AEC.Section6.Infra_610s_b_a

@[expose] public section
/-! ### From infra_75s_base_congr -/
section
/-!
- result: Proposition 7.5 (3), arbitrary working scheme
- step: tied freeness depends on the base tuple only through its bounded diagrams
- excerpt: aec.tex 2904 "For every bounded c in Y, Lemma 7.2 says that (b, c)/W is free from X. Hence x and (b, c) have product over X."
- note: piece of `infra_75s_pf_product`; scheme form of `infra_75_tiedFree_base_congr`. Not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Tied freeness, base congruence (any scheme).** -/
theorem infra_75s_base_congr {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
    (p : GaloisTypeRep K S W hμ A)
    {ν' : Cardinal.{u}} {hν' : ν' ∈ W.eligible} {H' : W.Object ν' hν'}
    {incl' : SystemArrow K S (W.asSystem hμ A) (W.asSystem hν' H')}
    (hincl' : W.permitted (X := A) (Y := H') incl')
    (val' : p.idx → Occurrence K S (W.asSystem hν' H'))
    (qB : GaloisTypeRep K S W hμ B) (eB : p.idx ≃ qB.idx)
    (hD : ∀ {ι : Type u} (Z : ι → Occurrence K S (W.asSystem hμ A)),
      #ι < μ → W.DiagramEq (X := H') (Y := p.host)
        (typeJoint (p := (⟨ν', hν', H', incl', hincl', p.idx, val'⟩ :
          GaloisTypeRep K S W hμ A)) Z) (typeJoint (p := p) Z))
    (hT : General.IsTiedFreeMixed f p qB eB) :
    General.IsTiedFreeMixed f (⟨ν', hν', H', incl', hincl', p.idx, val'⟩ :
      GaloisTypeRep K S W hμ A) qB eB := by
  let p' : GaloisTypeRep K S W hμ A := ⟨ν', hν', H', incl', hincl', p.idx, val'⟩
  intro seq' ι Z Z0 hlong hι hιμ hmv
  let seq : ApproximationSequence p :=
    { τ := #ι
      κIndex := seq'.κIndex
      family := seq'.family
      concat_bounded := seq'.concat_bounded
      few_exceptions := fun {ι'} Z' h' => by
        have h0 := seq'.few_exceptions Z' (h'.trans hι)
        refine le_trans (Cardinal.mk_le_of_injective (f := fun s => (⟨s.1, ?_⟩ :
          {i : seq'.κIndex // ¬ W.DiagramEq (X := p'.host) (Y := A)
            (typeJoint (p := p') Z') (seqJoint (seq'.family i) Z')})) ?_) h0
        · intro hc
          apply s.2
          have d := hD Z' (h'.trans_lt hιμ)
          exact W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ d) hc
        · intro s1 s2 h
          have h2 := congrArg Subtype.val h
          exact Subtype.ext h2 }
  have hlong' : seq.τ + ℵ₀ < #seq.κIndex :=
    show #ι + ℵ₀ < #seq'.κIndex from (add_le_add hι le_rfl).trans_lt hlong
  have T := hT seq Z Z0 hlong' le_rfl hιμ hmv
  have d := hD Z0 hιμ
  exact W.diagram_trans _ _ _ _ _ _ d T

end
end AEC
end

/-! ### From infra_75s_pf_tests -/
section
/-!
- result: Proposition 7.5 (3), arbitrary working scheme
- step: testing theorem for tied freeness: agreement with the tied free lifts on bounded tests gives tied freeness
- excerpt: aec.tex 2904 "The testing theorem identifies tp(x/Y) with the free lift of tp(x/X)."
- note: filled from `infra_610s_exist` (Theorem 6.10), `infra_79s_testing_level` (Theorem 6.6) and `infra_79s_tiedFreeMixed_right_congr`; piece of `general_proposition_7_5_scheme_product_free`; general form of `infra_75_tiedFree_of_tests` (Theorem 6.6 testing, aec.tex 2643, and the existence of the tied free lift, Theorem 6.10, aec.tex 2710). Interpretation, not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Testing theorem for tied freeness (any scheme).** At the levels of an eligible subclass,
for each bounded arity `σ < μ` there is a bounded test size `τ0 < μ`: a tuple `q` over `B` that
answers every bounded test of size `≤ τ0` as every tied free lift of `q ↾ A` does is tied free
from `A`. -/
theorem infra_75s_pf_tests {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (σ : Cardinal.{u}), σ < μ → ∃ τ0, τ0 < μ ∧
      ∀ {A B : W.Object μ hμ} (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
        (hf : W.permitted (X := A) (Y := B) f) (q : GaloisTypeRep K S W hμ B),
        q.ν = μ → #q.idx ≤ σ →
        (∀ (qB : GaloisTypeRep K S W hμ B) (eB : (q.restrict f hf).idx ≃ qB.idx), qB.ν = μ →
          General.IsTiedFreeMixed f (q.restrict f hf) qB eB →
          ∀ {β : Type u} (Z : β → Occurrence K S (W.asSystem hμ B)), #β ≤ τ0 →
            W.DiagramEq (X := qB.host) (Y := q.host)
              (infra_612_anchored eB qB.incl qB.val Z)
              (infra_612_anchored (Equiv.refl q.idx) q.incl q.val Z)) →
        General.IsTiedFreeMixed f (q.restrict f hf) q (Equiv.refl _) := by
  classical
  obtain ⟨tail⟩ := infra_72_testing_tail W hW T5 hT5
  obtain ⟨T6, h6, H6⟩ := infra_610s_exist W hW T5 hT5
  refine ⟨tail.T ∩ T6, tail.subclass.inter h6, ?_⟩
  rintro μ ⟨hμT, hμ6⟩ hμ σ hσ
  have hμ0 : ℵ₀ < μ := (tail.mem hμT).2.1
  have hρμ : max σ ℵ₀ < μ := max_lt hσ hμ0
  refine ⟨tail.g (max σ ℵ₀), (tail.mem hμT).2.2 _ (le_max_right _ _) hρμ, ?_⟩
  intro A B f hf q hq hqσ htest
  -- the tied free lift of `q ↾ A` (Theorem 6.10)
  obtain ⟨qB, eB, hqB, -, hT⟩ := H6 μ μ hμ6 hμ6 hμ hμ le_rfl f hf (q.restrict f hf) hq
    (hqσ.trans_lt hσ)
  have hBσ : #qB.idx ≤ max σ ℵ₀ := ((mk_congr eB).symm.le.trans hqσ).trans (le_max_left _ _)
  -- the testing theorem (Theorem 6.6) identifies `q` with the free lift
  obtain ⟨top, f1, f2, hf1, hf2, hc, hd⟩ :=
    infra_79s_testing_level hW tail hμT qB q eB.symm hqB hq (le_max_right _ _) hρμ hBσ
      (fun {β} Z hβ => by
        have d := htest qB eB hqB hT Z hβ
        have e1 : infra_612_anchored eB qB.incl qB.val Z =
            alignJoint eB.symm (typeJoint (p := qB) Z) := by
          funext t
          rcases t with i | j
          · show qB.val (eB i) = qB.val (eB.symm.symm i)
            rfl
          · rfl
        have e2 : infra_612_anchored (Equiv.refl q.idx) q.incl q.val Z =
            typeJoint (p := q) Z := by
          funext t
          rcases t with i | j <;> rfl
        rw [e1] at d
        exact e2 ▸ d)
  have hS : SameGaloisType qB q eB.symm (Equiv.refl _) :=
    ⟨μ, hμ, top, f1, f2, hf1, hf2, hc, fun i => hd i⟩
  have H := infra_79s_tiedFreeMixed_right_congr f (q := q.restrict f hf) eB eB.symm hT hS
    (hqσ.trans_lt hσ) (le_of_eq hqB.symm) (le_of_eq hq.symm)
  have he : eB.trans eB.symm = Equiv.refl _ := Equiv.self_trans_symm eB
  exact he ▸ H

end
end AEC
end

/-! ### From infra_75s_target_push -/
section
/-!
- result: Proposition 7.5 (3), arbitrary working scheme
- step: tied freeness survives pushing the free lift's host forward
- excerpt: aec.tex 2904 "Type-identifying amalgamation brings W and the actual coupling into a common extension, identifying x and b over X."
- note: piece of `infra_75s_pf_product`; scheme form of `infra_75_tiedFree_target_push`. Not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Tied freeness pushed along the host (any scheme).** -/
theorem infra_75s_target_push {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
    (p : GaloisTypeRep K S W hμ A) (hpμ : #p.idx < μ)
    (qB : GaloisTypeRep K S W hμ B) (eB : p.idx ≃ qB.idx) (hqBν : qB.ν = μ)
    {T : W.Object μ hμ}
    (g : SystemArrow K S (W.asSystem qB.hν qB.host) (W.asSystem hμ T))
    (hg : W.permitted (X := qB.host) (Y := T) g)
    (hT : General.IsTiedFreeMixed f p qB eB) :
    General.IsTiedFreeMixed f p (⟨μ, hμ, T, SystemArrow.comp qB.incl g,
        W.comp qB.incl g qB.incl_arrow hg, p.idx,
        fun k => g.mapOcc (qB.val (eB k))⟩ : GaloisTypeRep K S W hμ B) (Equiv.refl _) := by
  intro seq ι Z Z0 hlong hι hιμ hmv
  have T0 := hT seq Z Z0 hlong hι hιμ hmv
  have hα : #(p.idx ⊕ ι) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite μ hμ) hpμ hιμ
  have hp := W.diagram_preserved qB.host T g hg
    (infra_612_anchored eB qB.incl qB.val Z) (by rw [hqBν]; exact hα) hα
  have hpush : (fun t => (⟨(infra_612_anchored eB qB.incl qB.val Z t).1,
      g.onVertex _ (infra_612_anchored eB qB.incl qB.val Z t).2⟩ :
        Occurrence K S (W.asSystem hμ T))) =
      infra_612_anchored (Equiv.refl _) (SystemArrow.comp qB.incl g)
        (fun k => g.mapOcc (qB.val (eB k))) Z := by
    funext t
    cases t <;> rfl
  rw [hpush] at hp
  exact W.diagram_trans _ _ _ _ _ _ T0 hp

end
end AEC
end

/-! ### From infra_75s_type_amalgam -/
section
/-!
- result: Proposition 7.5 (3), arbitrary working scheme
- step: type-identifying amalgamation at one level
- excerpt: aec.tex 2904 "Type-identifying amalgamation brings W and the actual coupling into a common extension, identifying x and b over X."
- note: piece of `infra_75s_pf_product`; scheme form of `infra_78_same_level_type_amalgam` (the Galois witness compressed into one level-κ object by the mixed downward clause, as in `exists_level_copy`). Not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Type-identifying amalgamation at one level (any scheme).** Two tuples over `A` hosted at the
level `κ` of `A` with the same Galois type have a level-`κ` amalgam identifying them. -/
theorem infra_75s_type_amalgam {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {κ : Cardinal.{u}} {hκ : κ ∈ W.eligible}
    {A : W.Object κ hκ} {idx : Type u}
    (t1 t2 : GaloisTypeRep K S W hκ A) (e1 : t1.idx ≃ idx) (e2 : t2.idx ≃ idx)
    (h1 : t1.ν = κ) (h2 : t2.ν = κ) (hS : SameGaloisType t1 t2 e1 e2) :
    ∃ (top : W.Object κ hκ)
      (f1 : SystemArrow K S (W.asSystem t1.hν t1.host) (W.asSystem hκ top))
      (f2 : SystemArrow K S (W.asSystem t2.hν t2.host) (W.asSystem hκ top)),
      W.permitted (X := t1.host) (Y := top) f1 ∧
      W.permitted (X := t2.host) (Y := top) f2 ∧
      (∀ v, (f1.onVertex v).comp (t1.incl.onVertex v) =
        (f2.onVertex v).comp (t2.incl.onVertex v)) ∧
      ∀ i : idx,
        (⟨(t1.val (e1.symm i)).1,
            f1.onVertex (t1.val (e1.symm i)).1 (t1.val (e1.symm i)).2⟩ :
          Occurrence K S (W.asSystem hκ top)) =
        ⟨(t2.val (e2.symm i)).1,
            f2.onVertex (t2.val (e2.symm i)).1 (t2.val (e2.symm i)).2⟩ := by
  classical
  rcases t1 with ⟨ν1, hν1, H1, i1, hi1, x1, v1⟩
  rcases t2 with ⟨ν2, hν2, H2, i2, hi2, x2, v2⟩
  simp only at h1 h2
  subst h1 h2
  obtain ⟨ρ, hρ, H, g1, g2, hg1, hg2, hc, hv⟩ := hS
  by_cases hV : Nonempty S.Vertex
  · obtain ⟨v0⟩ := hV
    have hle : ν2 ≤ ρ := by
      have a := W.vertex_card hκ H1 v0
      have b := W.vertex_card hρ H v0
      exact a.symm.le.trans
        ((Cardinal.mk_le_of_injective (g1.onVertex v0).injective).trans b.le)
    let xs := Sum.elim g1.mapOcc g2.mapOcc
    have hb : #(Occurrence K S (W.asSystem hν1 H1) ⊕ Occurrence K S (W.asSystem hν2 H2)) ≤ ν2 := by
      rw [mk_sum, lift_id, lift_id]
      exact (add_le_add (General.cardOcc H1) (General.cardOcc H2)).trans
        (add_eq_self (W.eligible_infinite _ hκ)).le
    obtain ⟨D, j, hj, hjr⟩ := hW.2.1.downward hρ hκ H _ xs hle hb
    obtain ⟨f1, hf1, hf1c⟩ := infra_79s_factorImage g1 j hg1 hj (fun a => by
      obtain ⟨y, hy⟩ := hjr (.inl a); exact ⟨y, hy⟩)
    obtain ⟨f2, hf2, hf2c⟩ := infra_79s_factorImage g2 j hg2 hj (fun a => by
      obtain ⟨y, hy⟩ := hjr (.inr a); exact ⟨y, hy⟩)
    refine ⟨D, f1, f2, hf1, hf2, fun v => ?_, fun i => ?_⟩
    · ext a
      apply (j.onVertex v).injective
      have h := DFunLike.congr_fun (hc v) a
      have e1 := DFunLike.congr_fun (congrArg (fun g => g.onVertex v) hf1c) (i1.onVertex v a)
      have e2 := DFunLike.congr_fun (congrArg (fun g => g.onVertex v) hf2c) (i2.onVertex v a)
      simp only [SystemArrow.comp, Language.Embedding.comp_apply] at h e1 e2 ⊢
      rw [e1, e2]
      exact h
    · have hinj : ∀ a b : Occurrence K S (W.asSystem hκ D), j.mapOcc a = j.mapOcc b → a = b := by
        rintro ⟨wa, ya⟩ ⟨wb, yb⟩ h
        simp only [SystemArrow.mapOcc, Sigma.mk.inj_iff] at h
        obtain ⟨rfl, h2⟩ := h
        exact congrArg (Sigma.mk wa) ((j.onVertex wa).injective (eq_of_heq h2))
      apply hinj
      have c1 := DFunLike.congr_fun (congrArg (fun g => g.onVertex (v1 (e1.symm i)).1) hf1c)
        (v1 (e1.symm i)).2
      have c2 := DFunLike.congr_fun (congrArg (fun g => g.onVertex (v2 (e2.symm i)).1) hf2c)
        (v2 (e2.symm i)).2
      simp only [SystemArrow.comp, Language.Embedding.comp_apply] at c1 c2
      simp only [SystemArrow.mapOcc]
      rw [c1, c2]
      exact hv i
  · have h0 : #PEmpty.{u + 1} < ν2 := by
      rw [mk_eq_zero]; exact aleph0_pos.trans_le (W.eligible_infinite _ hκ)
    obtain ⟨ψ, hψ, -⟩ := (W.diagram_iso H2 H1 _ _ h0).1 (W.diagram_empty H2 H1)
    exact ⟨H1, SystemArrow.refl _, ψ, W.structural_iso _ _ _ (W.isStructIso_refl _),
      W.structural_iso _ _ ψ hψ, fun v => (hV ⟨v⟩).elim,
      fun i => (hV ⟨(v1 (e1.symm i)).1⟩).elim⟩

end
end AEC
end

/-! ### From infra_75s_pf_product -/
section
/-!
- result: Proposition 7.5 (3), arbitrary working scheme
- step: x has product over X with (b, c) for every bounded c from Y
- excerpt: aec.tex 2904 "use symmetry and the definition of product to choose a model W ≥ X containing x over which b is free from X. Type-identifying amalgamation brings W and the actual coupling into a common extension, identifying x and b over X. For every bounded c in Y, Lemma 7.2 says that (b, c)/W is free from X. Hence x and (b, c) have product over X."
- note: piece of `general_proposition_7_5_scheme_product_free`; general form of `infra_75_eval_product`. Interpretation, not a repair.
- proof: port of `infra_75_product_extend`. A tied free lift `y_b` of the marks into the host of `x` (Theorem 6.10, `general_theorem_6_10_scheme`), independence of products (Proposition 6.12, `infra_612s_indep`) identifies `x ⊗ b` with `(x, y_b)`, a level-`µ` type-identifying amalgam (`infra_75s_type_amalgam`) carries `c` along, the pushed marginal is tied free (`infra_75s_target_push`, `infra_75s_base_congr`), and Lemma 7.2 (`infra_72_tied_of_isolated_scheme`, all-domination gives relative isolation of `tp(b, c/X)`) makes the whole extension tied free.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_75s_deq {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {α : Type u} {μ1 μ2 : Cardinal.{u}} {h1 : μ1 ∈ W.eligible}
    {h2 : μ2 ∈ W.eligible} {X1 : W.Object μ1 h1} {Y1 : W.Object μ2 h2}
    {xs xs' : α → Occurrence K S (W.asSystem h1 X1)}
    {ys ys' : α → Occurrence K S (W.asSystem h2 Y1)}
    (d : W.DiagramEq (X := X1) (Y := Y1) xs ys) (hx : xs = xs') (hy : ys = ys') :
    W.DiagramEq (X := X1) (Y := Y1) xs' ys' := by
  subst hx hy; exact d

/-- **Steps (i)–(iii) of Proposition 7.5(3) (any scheme).** -/
theorem infra_75s_pf_product {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) {X Y : W.Object μ hμ}
        (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
        (hf : W.permitted (X := X) (Y := Y) f) {bIdx : Type u}
        (b : bIdx → Occurrence K S (W.asSystem hμ Y)),
        #bIdx < μ → AllDominated f hf bIdx b →
      ∀ x : GaloisTypeRep K S W hμ Y, x.ν = μ → #x.idx < μ →
        General.IsProductTied (x.restrict f hf) (General.infra_75_markOver f hf x b)
          (General.infra_75_jointOver f hf x b) (Equiv.refl _) →
        (∀ {β : Type u} (Z : β → Occurrence K S (W.asSystem hμ Y)), #β < μ →
          General.IsProductTied (x.restrict f hf) (General.infra_75_markOver f hf x (Sum.elim b Z))
            (General.infra_75_jointOver f hf x (Sum.elim b Z)) (Equiv.refl _)) := by
  classical
  obtain ⟨T1, h1, H610, -⟩ := general_theorem_6_10_scheme W hW T5 hT5
  obtain ⟨T2, h2, Hind⟩ := infra_612s_indep W hW T5 hT5
  obtain ⟨T3, h3, H72⟩ := infra_72_tied_of_isolated_scheme W hW T5 hT5
  refine ⟨T1 ∩ T2 ∩ T3, (h1.inter h2).inter h3, ?_⟩
  rintro μ ⟨⟨m1, m2⟩, m3⟩ hμ X Y f hf bIdx b hb hAll x0 hxν hxμ hprod β Z hβ
  rcases x0 with ⟨ν, hν, H, xi, hxi, idx, val⟩
  simp only at hxν
  subst hxν
  let x : GaloisTypeRep K S W hμ Y := ⟨ν, hν, H, xi, hxi, idx, val⟩
  let q := x.restrict f hf
  let pb := General.infra_75_markOver f hf x b
  obtain ⟨yb, eyb, hybν, -, hybT⟩ :=
    H610 ν ν m1 m1 hμ hν le_rfl (A := X) (B := H) pb.incl pb.incl_arrow pb rfl hb
  have hprod2 : General.IsProductTied q pb (q.join yb) (Equiv.sumCongr (Equiv.refl _) eyb) := by
    refine ⟨q, Equiv.refl _, SameGaloisType.refl q, yb, eyb, hybT, ?_⟩
    have h : (Equiv.sumCongr (Equiv.refl q.idx) eyb).symm.trans
        (Equiv.sumCongr (Equiv.refl q.idx) eyb) = Equiv.refl (q.idx ⊕ yb.idx) :=
      Equiv.symm_trans_self _
    exact h ▸ SameGaloisType.refl (q.join yb)
  have S0 := Hind ν m2 hμ X q pb rfl rfl hxμ hb (General.infra_75_jointOver f hf x b)
    (q.join yb) (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) eyb) hprod hprod2
    (General.infra_75_jointOver f hf x b) (q.join yb) (Equiv.refl _) (Equiv.refl _)
    (SameGaloisType.refl _) (SameGaloisType.refl _) rfl hybν
  obtain ⟨T, g1, g2, hg1, hg2, hcomm, hval⟩ :=
    infra_75s_type_amalgam hW (General.infra_75_jointOver f hf x b) (q.join yb) _ _ rfl hybν S0
  let qB : GaloisTypeRep K S W hν H :=
    ⟨ν, hμ, T, SystemArrow.comp yb.incl g2, W.comp yb.incl g2 yb.incl_arrow hg2,
      bIdx ⊕ β, Sum.elim (fun t => g2.mapOcc (yb.val (eyb t)))
        (fun d => g1.mapOcc (xi.mapOcc (Z d)))⟩
  let qL := asTuple f hf (seqJoint b Z)
  have hTT : W.permitted (X := T) (Y := T) (SystemArrow.refl _) :=
    W.structural_iso T T (SystemArrow.refl _) (W.isStructIso_refl T)
  have hExt : SameGaloisType qL (qB.restrict pb.incl pb.incl_arrow)
      (Equiv.refl _) (Equiv.refl _) := by
    refine ⟨ν, hμ, T, SystemArrow.comp xi g1, SystemArrow.refl _,
      W.comp xi g1 hxi hg1, hTT, ?_, ?_⟩
    · intro v
      ext a
      exact DFunLike.congr_fun (hcomm v) a
    · rintro (t | d)
      · exact hval (Sum.inr t)
      · rfl
  have hc' : #(bIdx ⊕ β) < ν := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite ν hμ) hb hβ
  have hα : ∀ {ι : Type u}, #ι < ν → #(bIdx ⊕ ι) < ν := fun hι => by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite ν hμ) hb hι
  have hα' : ∀ {ι : Type u}, #ι < ν → #((bIdx ⊕ β) ⊕ ι) < ν := fun hι => by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite ν hμ) hc' hι
  have hM1 := infra_75s_target_push pb.incl pb hb yb eyb hybν g2 hg2 hybT
  have hDm : ∀ {ι : Type u} (Z' : ι → Occurrence K S (W.asSystem hμ X)),
      #ι < ν → W.DiagramEq (X := Y) (Y := H)
        (typeJoint (p := (⟨ν, hμ, Y, f, hf, bIdx, fun t => b t⟩ :
          GaloisTypeRep K S W hμ X)) Z') (typeJoint (p := pb) Z') := by
    intro ι Z' hι
    have d := W.diagram_preserved Y H xi hxi
      (typeJoint (p := (⟨ν, hμ, Y, f, hf, bIdx, fun t => b t⟩ :
          GaloisTypeRep K S W hμ X)) Z') (hα hι) (hα hι)
    exact infra_75s_deq d rfl (by funext t; cases t <;> rfl)
  let ybT : GaloisTypeRep K S W hν H :=
    ⟨ν, hμ, T, SystemArrow.comp yb.incl g2, W.comp yb.incl g2 yb.incl_arrow hg2, bIdx,
      fun k => g2.mapOcc (yb.val (eyb k))⟩
  have hM1' : General.IsTiedFreeMixed pb.incl pb ybT (Equiv.refl _) := hM1
  have hMarg := infra_75s_base_congr (A := X) (B := H) (p := pb) pb.incl hf (fun t => b t) ybT
    (Equiv.refl _) hDm hM1'
  have hTL := H72 (A := X) (B := H) pb.incl pb.incl_arrow qL qB (Equiv.refl _) (Equiv.refl _) rfl
    m3 hc' rfl rfl (hAll β Z hβ) hExt hMarg
  have hDc : ∀ {ι : Type u} (Z' : ι → Occurrence K S (W.asSystem hμ X)),
      #ι < ν → W.DiagramEq (X := H) (Y := Y)
        (typeJoint (p := (⟨ν, hν, H, pb.incl, pb.incl_arrow, bIdx ⊕ β,
          fun t => xi.mapOcc (Sum.elim b Z t)⟩ : GaloisTypeRep K S W hμ X)) Z')
        (typeJoint (p := qL) Z') := by
    intro ι Z' hι
    have d := W.diagram_preserved Y H xi hxi (typeJoint (p := qL) Z') (hα' hι) (hα' hι)
    exact W.diagram_symm _ _ _ _
      (infra_75s_deq d rfl (by funext t; rcases t with (t | t) | t <;> rfl))
  have hTc := infra_75s_base_congr (p := qL) pb.incl pb.incl_arrow
    (fun t => xi.mapOcc (Sum.elim b Z t)) qB (Equiv.refl _) hDc hTL
  refine ⟨q, Equiv.refl _, SameGaloisType.refl q, qB, Equiv.refl _, hTc, ?_⟩
  refine ⟨ν, hμ, T, g1, SystemArrow.refl _, hg1, hTT, ?_, ?_⟩
  · intro v
    ext a
    exact DFunLike.congr_fun (hcomm v) a
  · rintro (k | t | d)
    · exact hval (Sum.inl k)
    · exact hval (Sum.inr t)
    · rfl

end
end AEC
end

/-! ### From infra_75s_pf_project -/
section
/-!
- result: Proposition 7.5 (3), arbitrary working scheme
- step: symmetry and projection give the free evaluation of x on every bounded test from Y
- excerpt: aec.tex 2904 "Symmetry and projection give the free evaluation of x on every bounded test c from Y."
- proof: port of `infra_75_eval_one`. Symmetry of the level-joint product (Proposition 6.12, `infra_612s_symm`) against `x ↾ X ⊗ (b, c)` built from a tied free lift `y` of `x ↾ X` into the host of `x` (Theorem 6.10, `general_theorem_6_10_scheme`) makes `x` the free side; on one sequence-move of the test (`infra_69s_exists_seq`, `infra_610s_ta_move`) `y` and the given lift `qB` answer alike.
- note: piece of `general_proposition_7_5_scheme_product_free`; general form of `infra_75_eval_project`. Interpretation, not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Step (iv) of Proposition 7.5(3) (any scheme).** -/
theorem infra_75s_pf_project {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) {X Y : W.Object μ hμ}
        (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
        (hf : W.permitted (X := X) (Y := Y) f) {bIdx : Type u}
        (b : bIdx → Occurrence K S (W.asSystem hμ Y)),
        #bIdx < μ → AllDominated f hf bIdx b →
      ∀ x : GaloisTypeRep K S W hμ Y, x.ν = μ → #x.idx < μ →
        General.IsProductTied (x.restrict f hf) (General.infra_75_markOver f hf x b)
          (General.infra_75_jointOver f hf x b) (Equiv.refl _) →
        (∀ {β : Type u} (Z : β → Occurrence K S (W.asSystem hμ Y)), #β < μ →
          General.IsProductTied (x.restrict f hf) (General.infra_75_markOver f hf x (Sum.elim b Z))
            (General.infra_75_jointOver f hf x (Sum.elim b Z)) (Equiv.refl _)) →
        (∀ (qB : GaloisTypeRep K S W hμ Y) (eB : (x.restrict f hf).idx ≃ qB.idx), qB.ν = μ →
          General.IsTiedFreeMixed f (x.restrict f hf) qB eB →
          ∀ {β : Type u} (Z : β → Occurrence K S (W.asSystem hμ Y)), #β < μ →
            W.DiagramEq (X := qB.host) (Y := x.host)
              (infra_612_anchored eB qB.incl qB.val Z)
              (infra_612_anchored (Equiv.refl x.idx) x.incl x.val Z)) := by
  classical
  obtain ⟨T1, h1, H610, -⟩ := general_theorem_6_10_scheme W hW T5 hT5
  obtain ⟨T2, h2, Hsym⟩ := infra_612s_symm W hW T5 hT5
  obtain ⟨T3, h3, Hseq⟩ := infra_69s_exists_seq W hW T5 hT5
  refine ⟨T1 ∩ T2 ∩ T3, (h1.inter h2).inter h3, ?_⟩
  rintro μ ⟨⟨m1, m2⟩, m3⟩ hμ X Y f hf bIdx b hb hAll x0 hxν hxμ hprodb hprodZ qB eB hqBν hqB
    β Z hβ
  rcases x0 with ⟨ν, hν, H, xi, hxi, idx, val⟩
  simp only at hxν
  subst hxν
  let x : GaloisTypeRep K S W hμ Y := ⟨ν, hν, H, xi, hxi, idx, val⟩
  let q := x.restrict f hf
  let pc := General.infra_75_markOver f hf x (Sum.elim b Z)
  have hcμ : #(bIdx ⊕ β) < ν := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite ν hμ) hb hβ
  obtain ⟨y, ey, hyν, -, hyT⟩ :=
    H610 ν ν m1 m1 hμ hν le_rfl (A := X) (B := H) pc.incl pc.incl_arrow q rfl hxμ
  have hprod2 : General.IsProductTied pc q (pc.join y) (Equiv.sumCongr (Equiv.refl _) ey) := by
    refine ⟨pc, Equiv.refl _, SameGaloisType.refl pc, y, ey, hyT, ?_⟩
    have h : (Equiv.sumCongr (Equiv.refl pc.idx) ey).symm.trans
        (Equiv.sumCongr (Equiv.refl pc.idx) ey) = Equiv.refl (pc.idx ⊕ y.idx) :=
      Equiv.symm_trans_self _
    exact h ▸ SameGaloisType.refl (pc.join y)
  have S0 := Hsym ν m2 hμ X q pc rfl rfl hxμ hcμ
    (General.infra_75_jointOver f hf x (Sum.elim b Z)) (pc.join y) (Equiv.refl _)
    (Equiv.sumCongr (Equiv.refl _) ey) (hprodZ Z hβ) hprod2
    (General.infra_75_jointOver f hf x (Sum.elim b Z)) (pc.join y) (Equiv.refl _) (Equiv.refl _)
    (SameGaloisType.refl _) (SameGaloisType.refl _) rfl hyν
  have hιE : #(idx ⊕ (bIdx ⊕ β)) < ν := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite ν hμ) hxμ hcμ
  have hE0 : #PEmpty.{u + 1} < ν := by
    rw [Cardinal.mk_eq_zero]; exact lt_of_lt_of_le Cardinal.aleph0_pos (W.eligible_infinite ν hμ)
  have D := infra_612s_dEq_of_sameGalois S0 (fun e : PEmpty.{u + 1} => e.elim) hιE hE0
  let ρ : idx ⊕ β → (idx ⊕ (bIdx ⊕ β)) ⊕ PEmpty.{u + 1}
    | Sum.inl k => Sum.inl (Sum.inl k)
    | Sum.inr d => Sum.inl (Sum.inr (Sum.inr d))
  have hρ : Function.Injective ρ := by
    rintro (a | a) (c | c) h <;> simp_all [ρ]
  have D' := WorkingScheme.diagramEq_precomp (W := W) _ _ _ _ ρ hρ D
  let Z' : β → Occurrence K S (W.asSystem hν H) := fun d => xi.mapOcc (Z d)
  have Dx : W.DiagramEq (X := H) (Y := y.host)
      (infra_612_anchored (Equiv.refl idx) xi val Z)
      (infra_612_anchored ey y.incl y.val Z') :=
    infra_75s_deq D' (by funext t; cases t <;> rfl) (by funext t; cases t <;> rfl)
  obtain ⟨seq, hτlo, hlong, -, -⟩ := Hseq ν m3 hμ q rfl hxμ #β hβ
  obtain ⟨Z0, hZ0⟩ := infra_610s_ta_move hW f hf le_rfl seq Z hβ
  have TqB := hqB seq Z Z0 hlong hτlo hβ hZ0
  have hmv : General.infra_78_isMoveMixed pc.incl seq Z' Z0 := by
    intro i
    have hα : #(idx ⊕ β) < ν := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      exact Cardinal.add_lt_of_lt (W.eligible_infinite ν hμ) hxμ hβ
    have hp := W.diagram_preserved Y H xi hxi
      (seqJoint (fun j => (⟨(seq.family i j).1,
        f.onVertex (seq.family i j).1 (seq.family i j).2⟩ :
          Occurrence K S (W.asSystem hμ Y))) Z) hα hα
    exact W.diagram_trans _ _ _ _ _ _ (hZ0 i)
      (infra_75s_deq hp rfl (by funext t; cases t <;> rfl))
  have Ty := hyT seq Z' Z0 hlong hτlo hβ hmv
  exact W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ TqB)
    (W.diagram_trans _ _ _ _ _ _ Ty (W.diagram_symm _ _ _ _ Dx))

end
end AEC
end
