module

public import AEC.Section7.GeneralVocabulary

@[expose] public section

/-! # Relative isolation at an amalgamation level of a working scheme -/

namespace AEC.General

universe u
open Cardinal FirstOrder

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}
  {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}

abbrev ObjectArrow {ν ρ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hρ : ρ ∈ W.eligible}
    (X : W.Object ν hν) (Y : W.Object ρ hρ) :=
  SystemArrow K S (W.asSystem hν X) (W.asSystem hρ Y)

local notation "Arr" => ObjectArrow

/-- Same-level amalgamation, with no restriction on the chosen common base. -/
def AmalgamationAt (W : WorkingScheme K S) {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) : Prop :=
  ∀ (A B D : W.Object μ hμ) (f : Arr A B) (g : Arr A D),
    W.permitted A B f → W.permitted A D g →
    ∃ (H : W.Object μ hμ) (i : Arr B H) (j : Arr D H),
      W.permitted B H i ∧ W.permitted D H j ∧ f.comp i = g.comp j

private theorem isoBetween (A B : W.Object μ hμ) : ∃ f : Arr A B, W.IsStructIso A B f := by
  have hz : #PEmpty.{u+1} < μ := by
    rw [mk_eq_zero]; exact aleph0_pos.trans_le (W.eligible_infinite _ hμ)
  obtain ⟨f, hf, -⟩ := (W.diagram_iso A B _ _ hz).1 (W.diagram_empty A B)
  exact ⟨f, hf⟩

/-- A factor through an arrow image is a scheme arrow, by coherence at the vertices and
then coherence of the scheme. -/
theorem factorImage {ρ : Cardinal.{u}} {hρ : ρ ∈ W.eligible}
    {X Y : W.Object μ hμ} {H : W.Object ρ hρ} (f : Arr X H) (i : Arr Y H)
    (hf : W.permitted X H f) (hi : W.permitted Y H i)
    (hr : ∀ a, ∃ b, f.mapOcc a = i.mapOcc b) :
    ∃ j : Arr X Y, W.permitted X Y j ∧ j.comp i = f := by
  have hr' (v) (x : ((W.asSystem hμ X).obj v).carrier) : ∃ y, i.onVertex v y = f.onVertex v x := by
    obtain ⟨⟨w, y⟩, he⟩ := hr ⟨v,x⟩
    obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.mp he
    exact ⟨y, (eq_of_heq he).symm⟩
  let jv v := factorEmbedding (f.onVertex v) (i.onVertex v) (hr' v)
  have hj v x : i.onVertex v (jv v x) = f.onVertex v x := factorEmbedding_apply _ _ _ _
  let j : Arr X Y := {
    onVertex := jv
    onVertex_strong := fun v => strong_factorEmbedding _ _ (f.onVertex_strong v) (i.onVertex_strong v) _
    comm := by
      intro a b hab; ext x
      apply (i.onVertex b).injective
      simpa only [Language.Embedding.comp_apply, hj] using
        (DFunLike.congr_fun (f.comm hab) x).trans
          ((congrArg ((W.asSystem hρ H).edge hab) (hj a x).symm).trans
            (DFunLike.congr_fun (i.comm hab) (jv a x)).symm) }
  have hc v : (i.onVertex v).comp (j.onVertex v) = f.onVertex v := factorEmbedding_comp _ _ _
  exact ⟨j, W.coherent j f i hf hi hc, SystemArrow.ext hc⟩

/-- The total occurrence set of an object is no larger than its level (the shape is finite). -/
theorem cardOcc (X : W.Object μ hμ) : #(Occurrence K S (W.asSystem hμ X)) ≤ μ := by
  have := S.vertexFinite
  have hinf := W.eligible_infinite _ hμ
  change #(Σ v, ((W.asSystem hμ X).obj v).carrier) ≤ μ
  simp only [mk_sigma, show (fun v => #((W.asSystem hμ X).obj v).carrier) = fun _ => μ from
    funext (W.vertex_card hμ X), sum_const, lift_id]
  exact mul_le_of_le hinf ((lt_aleph0_of_finite S.Vertex).le.trans hinf) le_rfl

/-- A tuple of size at most `μ` over a level-`μ` base has a same-level copy.
Mixed downward closure retains the images of both the base and the tuple in one object.
The arrow back to the original host witnesses the Galois equality. This does not give
relative isolation or domination of the copy. -/
theorem exists_level_copy (hdown : HasMixedDownward W) {X : W.Object μ hμ}
    (p : TupleOver K S W hμ X) (hp : #p.idx ≤ μ) :
    ∃ (Y : W.Object μ hμ) (f : Arr X Y) (hf : W.permitted X Y f)
      (b : p.idx → Occurrence K S (W.asSystem hμ Y)),
      SameGaloisType p (asTuple f hf b) (Equiv.refl _) (Equiv.refl _) := by
  classical
  by_cases hv : Nonempty S.Vertex
  · obtain ⟨v⟩ := hv
    have hle : μ ≤ p.ν := by
      have a := W.vertex_card hμ X v
      have b := W.vertex_card p.hν p.host v
      exact a.symm.le.trans
        ((Cardinal.mk_le_of_injective (p.incl.onVertex v).injective).trans b.le)
    have hb : #(Occurrence K S (W.asSystem hμ X) ⊕ p.idx) ≤ μ := by
      rw [mk_sum, lift_id, lift_id]
      exact (add_le_add (cardOcc X) hp).trans (add_eq_self (W.eligible_infinite _ hμ)).le
    obtain ⟨Y, j, hj, hjr⟩ :=
      hdown.downward p.hν hμ p.host _ (Sum.elim p.incl.mapOcc p.val) hle hb
    obtain ⟨f, hf, hfj⟩ := factorImage p.incl j p.incl_arrow hj (fun a => hjr (.inl a))
    choose b hb using fun i => hjr (.inr i)
    refine ⟨Y, f, hf, b, p.ν, p.hν, p.host, SystemArrow.refl _, j,
      W.structural_iso _ _ _ (W.isStructIso_refl _), hj, ?_, hb⟩
    intro w
    rw [← hfj]
    rfl
  · let f := SystemArrow.refl (W.asSystem hμ X)
    have hf : W.permitted X X f := W.structural_iso X X f (W.isStructIso_refl X)
    let b (i : p.idx) : Occurrence K S (W.asSystem hμ X) := (hv ⟨(p.val i).1⟩).elim
    exact ⟨X, f, hf, b, p.ν, p.hν, p.host, SystemArrow.refl _, p.incl,
      W.structural_iso _ _ _ (W.isStructIso_refl _), p.incl_arrow,
      fun w => (hv ⟨w⟩).elim, fun i => (hv ⟨(p.val i).1⟩).elim⟩

/-- Compress both legs of a possibly larger Galois witness together, retaining all
equalities by injectivity of the inclusion. -/
private theorem compress {ρ : Cardinal.{u}} {hρ : ρ ∈ W.eligible}
    (hW : IsWorkingPackage W) {X Y : W.Object μ hμ} {H : W.Object ρ hρ}
    (f : Arr X H) (g : Arr Y H) (hf : W.permitted X H f) (hg : W.permitted Y H g) :
    ∃ (D : W.Object μ hμ) (j : Arr D H) (f' : Arr X D) (g' : Arr Y D),
      W.permitted X D f' ∧ W.permitted Y D g' ∧ f'.comp j = f ∧ g'.comp j = g := by
  by_cases hv : Nonempty S.Vertex
  · obtain ⟨v⟩ := hv
    have hle : μ ≤ ρ := by
      have a := W.vertex_card hμ X v
      have b := W.vertex_card hρ H v
      exact a.symm.le.trans
        ((Cardinal.mk_le_of_injective (f.onVertex v).injective).trans b.le)
    let xs := Sum.elim f.mapOcc g.mapOcc
    have hb : #(Occurrence K S (W.asSystem hμ X) ⊕ Occurrence K S (W.asSystem hμ Y)) ≤ μ := by
      rw [mk_sum, lift_id, lift_id]
      exact (add_le_add (cardOcc X) (cardOcc Y)).trans (add_eq_self (W.eligible_infinite _ hμ)).le
    obtain ⟨D, j, hj, hjr⟩ := hW.2.1.downward hρ hμ H _ xs hle hb
    obtain ⟨f', hf', hfc⟩ := factorImage f j hf hj (fun a => hjr (.inl a))
    obtain ⟨g', hg', hgc⟩ := factorImage g j hg hj (fun a => hjr (.inr a))
    exact ⟨D, j, f', g', hf', hg', hfc, hgc⟩
  · obtain ⟨g', hg'⟩ := isoBetween Y X
    exact ⟨X, f, SystemArrow.refl _, g', W.structural_iso _ _ _ (W.isStructIso_refl _),
      W.structural_iso _ _ _ hg', SystemArrow.ext (fun v => (hv ⟨v⟩).elim),
      SystemArrow.ext (fun v => (hv ⟨v⟩).elim)⟩

private theorem levelWitness (hW : IsWorkingPackage W) {A : W.Object μ hμ}
    {p q : TupleOver K S W hμ A} {α : Type u} {e : p.idx ≃ α} {d : q.idx ≃ α}
    (hp : p.ν = μ) (hq : q.ν = μ) (h : SameGaloisType p q e d) :
    ∃ (D : W.Object μ hμ) (f : Arr p.host D) (g : Arr q.host D),
      W.permitted p.host D f ∧ W.permitted q.host D g ∧ p.incl.comp f = q.incl.comp g ∧
      ∀ a, f.mapOcc (p.val (e.symm a)) = g.mapOcc (q.val (d.symm a)) := by
  rcases p with ⟨ν, _, X, pi, _, _, pv⟩
  rcases q with ⟨ν', _, Y, qi, _, _, qv⟩
  dsimp at hp hq; subst ν; subst ν'
  obtain ⟨ρ, hρ, H, i, j, hi, hj, hc, hv⟩ := h
  obtain ⟨D, k, f, g, hf, hg, hfk, hgk⟩ := compress hW i j hi hj
  refine ⟨D, f, g, hf, hg, SystemArrow.ext (fun v => ?_), fun a => k.mapOcc_injective ?_⟩
  · ext x
    apply (k.onVertex v).injective
    subst i; subst j
    exact DFunLike.congr_fun (hc v) x
  · subst i; subst j; exact hv a

/-- Galois witnesses compose at an amalgamation level even if their original tops are
at different levels. -/
theorem isolation_trans (hW : IsWorkingPackage W) (hap : AmalgamationAt W hμ)
    {A : W.Object μ hμ} {p q r : TupleOver K S W hμ A} {α : Type u}
    {a : p.idx ≃ α} {b : q.idx ≃ α} {c : r.idx ≃ α}
    (hp : p.ν = μ) (hq : q.ν = μ) (hr : r.ν = μ)
    (h₁ : SameGaloisType p q a b) (h₂ : SameGaloisType q r b c) :
    SameGaloisType p r a c := by
  obtain ⟨D, i, j, hi, hj, hc, hv⟩ := levelWitness hW hp hq h₁
  obtain ⟨E, k, l, hk, hl, hd, hw⟩ := levelWitness hW hq hr h₂
  rcases q with ⟨ν, _, Q, qi, hqi, qiIdx, qv⟩
  dsimp at hq; subst ν
  obtain ⟨H, m, n, hm, hn, hmn⟩ := hap _ D E j k hj hk
  refine ⟨_, hμ, H, i.comp m, l.comp n, W.comp _ _ hi hm, W.comp _ _ hl hn, ?_, ?_⟩
  · have hh : p.incl.comp (i.comp m) = r.incl.comp (l.comp n) := by
      rw [← SystemArrow.comp_assoc, hc, SystemArrow.comp_assoc, hmn,
        ← SystemArrow.comp_assoc, hd, SystemArrow.comp_assoc]
    exact fun v => congrArg (fun z => z.onVertex v) hh
  · intro x
    change m.mapOcc (i.mapOcc _) = n.mapOcc (l.mapOcc _)
    rw [hv, ← SystemArrow.mapOcc_comp, hmn, SystemArrow.mapOcc_comp, hw]

/-- Bounded joint queries of Galois-equal tuples have equal diagrams. -/
theorem isolation_diagram (hW : IsWorkingPackage W) {A : W.Object μ hμ}
    {p q : TupleOver K S W hμ A} {α β : Type u} {a : p.idx ≃ α} {b : q.idx ≃ α}
    (hp : p.ν = μ) (hq : q.ν = μ) (h : SameGaloisType p q a b)
    (Z : β → Occurrence K S (W.asSystem hμ A)) (hlen : #(α ⊕ β) < μ) :
    W.DiagramEq (X := p.host) (Y := q.host)
      (alignJoint a (typeJoint (p := p) Z)) (alignJoint b (typeJoint (p := q) Z)) := by
  obtain ⟨D, f, g, hf, hg, hc, hv⟩ := levelWitness hW hp hq h
  have hp' := W.diagram_preserved p.host D f hf (alignJoint a (typeJoint (p := p) Z)) (hlen.trans_eq hp.symm) hlen
  have hq' := W.diagram_preserved q.host D g hg (alignJoint b (typeJoint (p := q) Z)) (hlen.trans_eq hq.symm) hlen
  apply W.diagram_trans _ D _ _ _ _ hp'
  apply W.diagram_symm
  convert hq' using 1
  funext t
  cases t with
  | inl x => exact hv x
  | inr j => exact congrArg (fun z => z.mapOcc (Z j)) hc

/-- The isomorphism matching the projected fragment transports the omitted coordinates
to the competitor's host. Isolation of the full tuple then identifies its projection. -/
theorem isolation_project {A : W.Object μ hμ} (q : TupleOver K S W hμ A)
    {uIdx c₀ c₁ β : Type u} (e : q.idx ≃ uIdx ⊕ (c₀ ⊕ c₁))
    (Z : β → Occurrence K S (W.asSystem hμ A)) (h : IsIsolatingFragment q e Z)
    (hq : q.ν = μ) (hlen : #q.idx < μ) :
    IsIsolatingFragment (q.projectUC0 e) projectDecomp Z := by
  refine ⟨h.1, ?_⟩
  intro r d hr hm hd
  cases q with | mk ν hel H i hi α xs =>
   cases r with | mk ν' hel' H' j hj γ ys =>
    dsimp at hq hr; subst ν; subst ν'
    have hfull := (mk_congr e).symm.trans_lt hlen
    have hb : #((uIdx ⊕ c₀) ⊕ β) < μ := by
      rw [mk_sum, lift_id, lift_id]
      exact add_lt_of_lt (W.eligible_infinite _ hμ) (mk_uc0_le_three.trans_lt hfull) h.1
    obtain ⟨φ, hφ, hmatch⟩ := (W.diagram_iso H H' _ _ hb).1 hd
    let lift : uIdx ⊕ (c₀ ⊕ c₁) → Occurrence K S (W.asSystem hμ H')
      | .inl a => ys (d.symm (.inl a))
      | .inr (.inl b) => ys (d.symm (.inr b))
      | .inr (.inr c) => φ.mapOcc (xs (e.symm (.inr (.inr c))))
    let s := asTuple j hj lift
    have hb' : #((uIdx ⊕ (c₀ ⊕ c₁)) ⊕ β) < μ := by
      rw [mk_sum, lift_id, lift_id]; exact add_lt_of_lt (W.eligible_infinite _ hμ) hfull h.1
    have hs := h.2 s (Equiv.refl _) rfl hm ((W.diagram_iso H H' _ _ hb').2 ⟨φ, hφ, by
      rintro (((a | (b | c)) | z))
      · exact hmatch (.inl (.inl a))
      · exact hmatch (.inl (.inr b))
      · rfl
      · exact hmatch (.inr z)⟩)
    obtain ⟨ρ, hρ, D, l, m, hl, hm, hc, hv⟩ := hs
    exact ⟨ρ, hρ, D, l, m, hl, hm, hc, fun t => by
      cases t with
      | inl a => exact hv (.inl a)
      | inr b => exact hv (.inr (.inl b))⟩

/-- The images under a bounded subsequence of approximate retractions give genuine
approximations: a row is good whenever the retraction fixes all the query parameters. -/
private theorem retractionSequence {A H : W.Object μ hμ}
    {i : Arr A H} (hi : W.permitted A H i) {α : Type u}
    (xs : α → Occurrence K S (W.asSystem hμ H)) (R : ApproximateRetraction K S W hμ A H i)
    {σ : Cardinal.{u}} (hσ : ℵ₀ ≤ σ) (hσμ : Order.succ σ < μ) (hα : #α < μ) :
    ∃ seq : ApproximationSequence (asTuple i hi xs), seq.τ = σ ∧ seq.τ + ℵ₀ < #seq.κIndex := by
  classical
  obtain ⟨κ, hκ, emb, -⟩ := infra_617_pick_subindex R.index_card hσμ.le
  let family (k : κ) := (R.retr (emb k)).mapOcc ∘ xs
  refine ⟨⟨σ, κ, family, ?_, ?_⟩, rfl, ?_⟩
  · rw [mk_prod, lift_id, lift_id, hκ]
    exact mul_lt_of_lt (W.eligible_infinite _ hμ) hσμ hα
  · intro β Z hβ
    let bad (b : β) := {k : κ | (R.retr (emb k)).onVertex (Z b).1
      (i.onVertex (Z b).1 (Z b).2) ≠ (Z b).2}
    have hb (b : β) : #(bad b) ≤ ℵ₀ := by
      have := R.almost_id (Z b)
      have : Finite (bad b) := Finite.of_injective
        (fun k : bad b => (⟨emb k.1, k.2⟩ : {j : R.index // (R.retr j).onVertex (Z b).1
          (i.onVertex (Z b).1 (Z b).2) ≠ (Z b).2}))
        (fun _ _ h => Subtype.ext (emb.injective (congrArg Subtype.val h)))
      exact (lt_aleph0_of_finite _).le
    apply (mk_subtype_mono (q := fun k => k ∈ ⋃ b, bad b) ?_).trans
      ((mk_iUnion_le bad).trans ((mul_le_mul' (le_self_add : #β ≤ #β + ℵ₀)
        ((ciSup_le' hb).trans le_add_self)).trans (mul_eq_self le_add_self).le))
    intro k hk
    by_contra hn
    apply hk
    have hlen : #(α ⊕ β) < μ := by
      rw [mk_sum, lift_id, lift_id]
      exact add_lt_of_lt (W.eligible_infinite _ hμ) hα (hβ.trans_lt ((Order.lt_succ σ).trans hσμ))
    have hp := W.diagram_preserved H A (R.retr (emb k)) (R.retr_arrow _)
      (typeJoint (p := asTuple i hi xs) Z) hlen hlen
    have heq : seqJoint (family k) Z =
        (R.retr (emb k)).mapOcc ∘ typeJoint (p := asTuple i hi xs) Z := by
      funext j
      cases j with
      | inl a => rfl
      | inr b =>
        exact congrArg (Sigma.mk (Z b).1)
          (not_not.mp (fun h => hn (Set.mem_iUnion.mpr ⟨b,h⟩))).symm
    exact (congrArg (fun z => W.DiagramEq (X := H) (Y := A)
      (typeJoint (p := asTuple i hi xs) Z) z) heq).mpr hp
  · change σ + ℵ₀ < #κ
    rw [add_eq_left hσ hσ, hκ]; exact Order.lt_succ _

private theorem alignExtension {A : W.Object μ hμ} {p q : TupleOver K S W hμ A}
    {α : Type u} (a : p.idx ≃ α) (e : p.idx ≃ q.idx)
    (h : SameGaloisType p q e (Equiv.refl _)) :
    SameGaloisType p q a (e.symm.trans a) := by
  obtain ⟨ρ, hρ, D, l, r, hl, hr, hc, hv⟩ := h
  refine ⟨ρ, hρ, D, l, r, hl, hr, hc, fun x => ?_⟩
  have hval (y) : l.mapOcc (p.val (e.symm y)) = r.mapOcc (q.val y) := hv y
  change l.mapOcc (p.val (a.symm x)) = r.mapOcc (q.val (e (a.symm x)))
  simpa only [Equiv.symm_apply_apply] using hval (e (a.symm x))

/-- Free lift for the untied formulation. Move the query to the base by an isomorphism
agreeing with `f` on the entire sequence, then evaluate the extension on the pushed query. -/
theorem isolation_free (hW : IsWorkingPackage W)
    {A B : W.Object μ hμ} (f : Arr A B) (hf : W.permitted A B f)
    {p : TupleOver K S W hμ A} {q : TupleOver K S W hμ B} (e : p.idx ≃ q.idx)
    (hp : p.ν = μ) (hq : q.ν = μ) (he : SameGaloisType p (q.restrict f hf) e (Equiv.refl _))
    (hret : ∀ (H : W.Object μ hμ) (i : Arr A H), W.permitted A H i →
      Nonempty (ApproximateRetraction K S W hμ A H i))
    {σ : Cardinal.{u}} (hσ : ℵ₀ ≤ σ) (hσμ : Order.succ σ < μ) (hlen : #p.idx < μ) :
    IsFreeLift p q f hf e := by
  classical
  rcases p with ⟨ν, _, H, i, hi, α, xs⟩
  dsimp at hp; subst ν
  let p := asTuple i hi xs
  obtain ⟨R⟩ := hret H i hi
  obtain ⟨seq, hτ, -⟩ := retractionSequence hi xs R hσ hσμ hlen
  refine ⟨he, seq, ?_⟩
  intro β Z hβ
  let rows (t : seq.κIndex × α) := seq.family t.1 t.2
  have hr := W.diagram_preserved A B f hf rows seq.concat_bounded seq.concat_bounded
  obtain ⟨φ, hφ, _⟩ := (W.diagram_iso A B _ _ seq.concat_bounded).1 hr
  let Z0 : β → Occurrence K S (W.asSystem hμ A) := fun b =>
    ⟨(Z b).1, ((W.isStructIso_bijective A B φ hφ (Z b).1).surjective (Z b).2).choose⟩
  have hb : #(α ⊕ β) < μ := by
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt (W.eligible_infinite _ hμ) hlen ((hβ.trans_eq hτ).trans_lt ((Order.lt_succ σ).trans hσμ))
  have hd := isolation_diagram hW (p := p) (q := q.restrict f hf) rfl hq
    (alignExtension (p := p) (q := q.restrict f hf) (Equiv.refl α) e he) Z0 hb
  have hL : alignJoint (Equiv.refl α) (typeJoint (p := p) Z0) = typeJoint (p := p) Z0 := by
    funext t; cases t <;> rfl
  have hd' : W.DiagramEq (X := H) (Y := q.host) (typeJoint (p := p) Z0)
      (alignJoint (e.symm.trans (Equiv.refl α)) (typeJoint (p := q.restrict f hf) Z0)) :=
    (congrArg (fun w => W.DiagramEq (X := H) (Y := q.host) w _) hL).mp hd
  refine ⟨Z0, alignJoint (e.symm.trans (Equiv.refl α)) (typeJoint (p := q.restrict f hf) Z0),
    (mk_subtype_mono ?_).trans (seq.few_exceptions Z0 hβ)⟩
  intro k hk hgood
  exact hk (W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ hgood) hd')

/-- Restriction turns the competitor's match on the pushed fragment into a match on the
original fragment. Both restrictions are then identified with `p` over `A`. -/
theorem isolation_restrict (hW : IsWorkingPackage W) (hap : AmalgamationAt W hμ)
    {A B : W.Object μ hμ} (f : Arr A B) (hf : W.permitted A B f)
    {p : TupleOver K S W hμ A} {q : TupleOver K S W hμ B}
    {uIdx cIdx β : Type u} (a : p.idx ≃ uIdx ⊕ cIdx) (e : p.idx ≃ q.idx)
    (hp : p.ν = μ) (hq : q.ν = μ) (hlen : #p.idx < μ)
    (Z : β → Occurrence K S (W.asSystem hμ A)) (hiso : IsIsolatingFragment p a Z)
    (he : SameGaloisType p (q.restrict f hf) e (Equiv.refl _))
    (hm : IsFreeLift (p.marginal a) (q.marginal (e.symm.trans a)) f hf (Equiv.refl _)) :
    IsRestrictIsolatingFragment f hf q (e.symm.trans a) (pushParams f Z) := by
  refine ⟨hiso.1, ?_⟩
  intro r b hr hm' hd
  have hqr : SameGaloisType ((q.marginal (e.symm.trans a)).restrict f hf)
      ((r.marginal b).restrict f hf) (Equiv.refl uIdx) (Equiv.refl uIdx) := by
    obtain ⟨ρ, hρ, H, i, j, hi, hj, hc, hv⟩ := hm'
    exact ⟨ρ, hρ, H, i, j, hi, hj, fun v => by
      ext x; exact DFunLike.congr_fun (hc v) (f.onVertex v x), hv⟩
  have hmarg := isolation_trans hW hap (p := p.marginal a)
    (q := (q.marginal (e.symm.trans a)).restrict f hf) (r := (r.marginal b).restrict f hf)
    hp hq hr hm.1 hqr
  have hpe := alignExtension (q := q.restrict f hf) a e he
  have hsize : #((uIdx ⊕ cIdx) ⊕ β) < μ := by
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt (W.eligible_infinite _ hμ) ((mk_congr a).symm.trans_lt hlen) hiso.1
  have hd₁ := isolation_diagram hW (q := q.restrict f hf) hp hq hpe Z hsize
  have pushed (s : TupleOver K S W hμ B) :
      typeJoint (p := s.restrict f hf) Z = typeJoint (p := s) (pushParams f Z) := by
    funext t; cases t <;> rfl
  rw [pushed] at hd₁
  rw [← pushed r] at hd
  have hpr := hiso.2 (r.restrict f hf) b hr hmarg (W.diagram_trans _ _ _ _ _ _ hd₁ hd)
  exact isolation_trans hW hap (p := q.restrict f hf) (r := r.restrict f hf)
    hq hp hr (SameGaloisType.symm hpe) hpr

/-- Descent for a pushed fragment: the very same parameter list isolates downstairs.
Amalgamate a competitor with the given lift along the shared marginal, so its image is
a competitor over `B` with the correct marginal and the correct pushed diagram. -/
theorem isolation_descend (hW : IsWorkingPackage W) (hap : AmalgamationAt W hμ)
    {A B : W.Object μ hμ} (f : Arr A B) (hf : W.permitted A B f)
    {p : TupleOver K S W hμ A} {q : TupleOver K S W hμ B}
    {uIdx cIdx β : Type u} (a : p.idx ≃ uIdx ⊕ cIdx) (e : p.idx ≃ q.idx)
    (hp : p.ν = μ) (hq : q.ν = μ) (hlen : #p.idx < μ)
    (he : SameGaloisType p (q.restrict f hf) e (Equiv.refl _))
    (hm : SameGaloisType (p.marginal a) ((q.marginal (e.symm.trans a)).restrict f hf)
      (Equiv.refl uIdx) (Equiv.refl uIdx))
    (Z : β → Occurrence K S (W.asSystem hμ A))
    (hiso : IsIsolatingFragment q (e.symm.trans a) (pushParams f Z)) :
    IsIsolatingFragment p a Z := by
  refine ⟨hiso.1, ?_⟩
  intro r d hr hmr hd
  let b := e.symm.trans a
  have hlink := isolation_trans hW hap (p := (q.marginal b).restrict f hf)
    (q := p.marginal a) (r := r.marginal d) hq hp hr (SameGaloisType.symm hm) hmr
  obtain ⟨D, i, j, hi, hj, hc, hv⟩ :=
    levelWitness hW (p := (q.marginal b).restrict f hf) (q := r.marginal d) hq hr hlink
  let s := asTuple (q.incl.comp i) (W.comp _ _ q.incl_arrow hi) (j.mapOcc ∘ r.val)
  have hid := W.structural_iso D D _ (W.isStructIso_refl D)
  have hms : SameGaloisType (q.marginal b) (s.marginal d)
      (Equiv.refl uIdx) (Equiv.refl uIdx) :=
    ⟨μ, hμ, D, i, SystemArrow.refl _, hi, hid, fun _ => rfl, hv⟩
  have hrs : SameGaloisType r (s.restrict f hf) d d := by
    refine ⟨μ, hμ, D, j, SystemArrow.refl _, hj, hid, fun v => ?_, fun _ => rfl⟩
    exact congrArg (fun z => z.onVertex v) hc.symm
  -- Restricting to `A` reads exactly the pushed parameters in each host over `B`.
  have pushed (t : TupleOver K S W hμ B) :
      typeJoint (p := t.restrict f hf) Z = typeJoint (p := t) (pushParams f Z) := by
    funext k; cases k <;> rfl
  have hsize : #((uIdx ⊕ cIdx) ⊕ β) < μ := by
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt (W.eligible_infinite _ hμ) ((mk_congr a).symm.trans_lt hlen) hiso.1
  have hpq := alignExtension (q := q.restrict f hf) a e he
  have hdq := isolation_diagram hW (q := q.restrict f hf) hp hq hpq Z hsize
  have hds := isolation_diagram hW (q := s.restrict f hf) hr rfl hrs Z hsize
  rw [pushed] at hdq hds
  have hqs := hiso.2 s d rfl hms (W.diagram_trans _ _ _ _ _ _
    (W.diagram_symm _ _ _ _ hdq) (W.diagram_trans _ _ _ _ _ _ hd hds))
  have hres : SameGaloisType (q.restrict f hf) (s.restrict f hf) b d := by
    obtain ⟨ρ, hρ, H, k, l, hk, hl, hbase, hval⟩ := hqs
    exact ⟨ρ, hρ, H, k, l, hk, hl, fun v => by
      ext x; exact DFunLike.congr_fun (hbase v) (f.onVertex v x), hval⟩
  exact isolation_trans hW hap (q := q.restrict f hf) hp hq hr hpq
    (isolation_trans hW hap (p := q.restrict f hf) (q := s.restrict f hf) hq rfl hr hres
      (SameGaloisType.symm hrs))

/-- A tuple coming from the base is isolated by its own list of base coordinates. -/
theorem isolation_of_base_values {A H : W.Object μ hμ} {i : Arr A H}
    (hi : W.permitted A H i) {α uIdx cIdx : Type u}
    (xs : α → Occurrence K S (W.asSystem hμ H)) (e : α ≃ uIdx ⊕ cIdx)
    (Z : α → Occurrence K S (W.asSystem hμ A)) (hZ : ∀ a, xs a = i.mapOcc (Z a))
    (hα : #α < μ) : IsIsolatingFragment (asTuple i hi xs) e Z := by
  refine ⟨hα, ?_⟩
  rintro ⟨ν, _, H', j, hj, γ, ys⟩ d hν hm hd
  dsimp at hν; subst ν
  have hb : #((uIdx ⊕ cIdx) ⊕ α) < μ := by
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt (W.eligible_infinite _ hμ) ((mk_congr e).symm.trans_lt hα) hα
  obtain ⟨φ, -, hφ⟩ := (W.diagram_iso H H' _ _ hb).1 hd
  have hys (k : uIdx ⊕ cIdx) : ys (d.symm k) = j.mapOcc (Z (e.symm k)) := by
    have h₁ : ys (d.symm k) = φ.mapOcc (xs (e.symm k)) := hφ (.inl k)
    exact h₁.trans ((congrArg φ.mapOcc (hZ _)).trans (hφ (.inr (e.symm k))).symm)
  -- The marginal witness already supplies a common host over the entire base.
  obtain ⟨ρ, hρ, D, l, r, hl, hr, hc, -⟩ := hm
  have heq : i.comp l = j.comp r := SystemArrow.ext hc
  refine ⟨ρ, hρ, D, l, r, hl, hr, hc, fun k => ?_⟩
  change l.mapOcc (xs (e.symm k)) = r.mapOcc (ys (d.symm k))
  rw [hZ, hys]
  exact congrArg (fun f => f.mapOcc (Z (e.symm k))) heq

/-- If the extension of a tuple to its own host is tied free, its values already lie in
the base. Move the tuple itself as a query along an isomorphism matching the approximation
rows. The answer in the host has identical tuple and parameter halves. -/
theorem base_values_of_tied_realization {A H : W.Object μ hμ} {i : Arr A H}
    (hi : W.permitted A H i) {α : Type u} (xs : α → Occurrence K S (W.asSystem hμ H))
    (hid : W.permitted H H (SystemArrow.refl _)) (R : ApproximateRetraction K S W hμ A H i)
    {σ : Cardinal.{u}} (hσ : ℵ₀ ≤ σ) (hσμ : Order.succ σ < μ) (hα : #α ≤ σ)
    (ht : IsTiedFree i (asTuple i hi xs) (asTuple (SystemArrow.refl _) hid xs) (Equiv.refl α)) :
    ∃ Z : α → Occurrence K S (W.asSystem hμ A), ∀ a, xs a = i.mapOcc (Z a) := by
  classical
  have hαμ := hα.trans_lt ((Order.lt_succ σ).trans hσμ)
  have hb : #(α ⊕ α) < μ := by
    simpa only [mk_sum, lift_id] using add_lt_of_lt (W.eligible_infinite _ hμ) hαμ hαμ
  obtain ⟨seq, hτ, hlong⟩ := retractionSequence hi xs R hσ hσμ hαμ
  let rows (t : seq.κIndex × α) := seq.family t.1 t.2
  have hd := W.diagram_preserved A H i hi rows seq.concat_bounded seq.concat_bounded
  obtain ⟨φ, hφ, hrows⟩ := (W.diagram_iso A H _ _ seq.concat_bounded).1 hd
  choose pre hpre using fun a => (W.isStructIso_bijective A H φ hφ (xs a).1).surjective (xs a).2
  let Z (a : α) : Occurrence K S (W.asSystem hμ A) := ⟨(xs a).1, pre a⟩
  have hmove : infra_73_isMove i seq xs Z := by
    intro k
    apply (W.diagram_iso A H _ _ hb).2
    refine ⟨φ, hφ, ?_⟩
    rintro (a | a)
    · exact hrows (k, a)
    · exact congrArg (Sigma.mk (xs a).1) (hpre a).symm
  have hdiag := ht seq xs Z hlong (hτ ▸ hα) hαμ hmove
  obtain ⟨ψ, -, hψ⟩ := (W.diagram_iso H H _ _ hb).1 hdiag
  exact ⟨Z, fun a => ψ.mapOcc_injective ((hψ (.inl a)).symm.trans (hψ (.inr a)))⟩

end AEC.General
