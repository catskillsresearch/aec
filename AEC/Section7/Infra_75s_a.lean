module

public import AEC.Section7.GeneralPackage
public import AEC.Section7.Infra_79s_s0_a
public import AEC.Section4.ClosedLevelAmalgam

@[expose] public section
/-! ### From infra_75s_embed_down -/
section
/-!
- result: Proposition 7.5 (1), arbitrary working scheme
- step: the type of b' over X is computed in the section
- excerpt: aec.tex 2900 "If an extension N of X contains a tuple b' of the same type over X" (the section N0 is an extension of X containing the preimage of b').
- note: piece of `general_proposition_7_5_scheme_embed`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The type over `X` of a tuple of `N` is the type of its preimage in a section `N0 → N` through
which the base arrow factors. -/
theorem infra_75s_embed_down {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {X N0 : W.Object μ hμ} {N : W.Object ν hν} (p : GaloisTypeRep K S W hμ X)
    (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν N))
    (hg : W.permitted (X := X) (Y := N) g)
    (k : SystemArrow K S (W.asSystem hμ N0) (W.asSystem hν N))
    (g0 : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ N0))
    (hk : W.permitted (X := N0) (Y := N) k) (hg0 : W.permitted (X := X) (Y := N0) g0)
    (hgk : SystemArrow.comp g0 k = g)
    (b' : p.idx → Occurrence K S (W.asSystem hν N))
    (b0 : p.idx → Occurrence K S (W.asSystem hμ N0))
    (hb : ∀ i, k.mapOcc (b0 i) = b' i)
    (h : SameGaloisType p (⟨ν, hν, N, g, hg, p.idx, b'⟩ : GaloisTypeRep K S W hμ X)
      (Equiv.refl p.idx) (Equiv.refl p.idx)) :
    SameGaloisType p (⟨μ, hμ, N0, g0, hg0, p.idx, b0⟩ : GaloisTypeRep K S W hμ X)
      (Equiv.refl p.idx) (Equiv.refl p.idx) := by
  have hb' : b' = fun i => k.mapOcc (b0 i) := funext fun i => (hb i).symm
  subst hb' hgk
  rcases h with ⟨ρ, hρ, top, f1, f2, h1, h2, hc, hv⟩
  refine ⟨ρ, hρ, top, f1, SystemArrow.comp k f2, h1, W.comp k f2 hk h2, fun v => ?_, fun i => ?_⟩
  · rw [hc v]
    rfl
  · exact hv i

end
end AEC
end

/-! ### From infra_75s_embed_section -/
section
/-!
- result: Proposition 7.5 (1), arbitrary working scheme
- step: the target may be at a larger eligible level: pass to a level-μ section of the target containing the base image and b'
- excerpt: aec.tex 2103 "If ν ≤ µ are eligible and A is a set of at most ν vertex occurrences in an object of level µ, there is an arrow inclusion of an object of level ν containing A."; 2114 "If an already given small object is also to be included, put supports for all its occurrences into the request and use coherence."; 2900 "This proves the first assertion, also into a larger target because every saturation request is bounded at the source level."
- note: piece of `general_proposition_7_5_scheme_embed`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Mixed downward section.** A bounded tuple of an extension `N` of `X` at a level `ν ≥ μ`
lies in a level-`μ` object `N0 → N` through which the base arrow `X → N` factors. -/
theorem infra_75s_embed_section {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) {ν : Cardinal.{u}} (hν : ν ∈ W.eligible), μ ≤ ν →
      ∀ (X : W.Object μ hμ) (N : W.Object ν hν)
        (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν N))
        (hg : W.permitted (X := X) (Y := N) g)
        {I : Type u} (b' : I → Occurrence K S (W.asSystem hν N)), #I < μ →
        ∃ (N0 : W.Object μ hμ) (k : SystemArrow K S (W.asSystem hμ N0) (W.asSystem hν N))
          (g0 : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ N0))
          (b0 : I → Occurrence K S (W.asSystem hμ N0)),
          W.permitted (X := N0) (Y := N) k ∧ W.permitted (X := X) (Y := N0) g0 ∧
          SystemArrow.comp g0 k = g ∧ ∀ i, k.mapOcc (b0 i) = b' i := by
  classical
  refine ⟨T5, ⟨subset_rfl, hT5.2.1, hT5.2.2⟩, ?_⟩
  intro μ hμT hμ ν hν hμν X N g hg I b' hI
  -- request: the image of `X` and the entries of `b'` (aec.tex 2114)
  let xs : Occurrence K S (W.asSystem hμ X) ⊕ I → Occurrence K S (W.asSystem hν N) :=
    Sum.elim g.mapOcc b'
  have hb : #(Occurrence K S (W.asSystem hμ X) ⊕ I) ≤ μ := by
    rw [mk_sum, lift_id, lift_id]
    exact (add_le_add (General.cardOcc X) hI.le).trans (add_eq_self (W.eligible_infinite _ hμ)).le
  obtain ⟨N0, k, hk, hkr⟩ := hW.2.1.downward hν hμ N _ xs hμν hb
  obtain ⟨g0, hg0, hgc⟩ := infra_79s_factorImage g k hg hk (fun x => hkr (.inl x))
  refine ⟨N0, k, g0, fun i => (hkr (.inr i)).choose, hk, hg0, hgc, fun i => ?_⟩
  exact ((hkr (.inr i)).choose_spec).symm

end
end AEC
end

/-! ### From infra_75s_es_step -/
section
/-!
- result: Proposition 7.5 (1), arbitrary working scheme
- step: one step of the copy construction
- excerpt: aec.tex 2900 "Suppose the image of c_n has already been chosen with the correct full type over X. Let Z_{n+1} ⊆ X isolate tp(b, c_{n+1}/X). The old image and the source list have the same diagram over Z_{n+1}. Saturation in N extends this bounded match to (b, c_{n+1}, Z_{n+1}). Relative isolation makes its full type over X correct."
- note: piece of `infra_75s_embed_same`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Pushing occurrences along an arrow is injective. -/
theorem infra_75s_occ_inj {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {X Y : SystemObject K S} (f : SystemArrow K S X Y) {o o' : Occurrence K S X}
    (h : (⟨o.1, f.onVertex o.1 o.2⟩ : Occurrence K S Y) = ⟨o'.1, f.onVertex o'.1 o'.2⟩) :
    o = o' := by
  obtain ⟨v, x⟩ := o
  obtain ⟨v', x'⟩ := o'
  obtain ⟨rfl, hx⟩ := Sigma.mk.inj_iff.mp h
  have hx' : x = x' := (f.onVertex v).injective (eq_of_heq hx)
  subst hx'
  rfl

/-- A diagram equality restricts along an injective reindexing (a sublist): complete the image to
the whole index by its complement and restrict (Definition 5.2(3) reindexing and restriction). -/
theorem infra_75s_dEq_sub {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {X : W.Object μ hμ} {Y : W.Object ν hν} {γ δ : Type u}
    {xs : γ → Occurrence K S (W.asSystem hμ X)} {ys : γ → Occurrence K S (W.asSystem hν Y)}
    (h : W.DiagramEq (X := X) (Y := Y) xs ys) (ρ : δ → γ) (hρ : Function.Injective ρ)
    {xs' : δ → Occurrence K S (W.asSystem hμ X)} {ys' : δ → Occurrence K S (W.asSystem hν Y)}
    (hx : ∀ k, xs' k = xs (ρ k)) (hy : ∀ k, ys' k = ys (ρ k)) :
    W.DiagramEq (X := X) (Y := Y) xs' ys' := by
  classical
  let E : δ ⊕ ↥(Set.range ρ)ᶜ ≃ γ :=
    (Equiv.sumCongr (Equiv.ofInjective ρ hρ) (Equiv.refl _)).trans (Equiv.Set.sumCompl _)
  have h2 := infra_79s_dEq_transport h E
    (xs' := Sum.elim xs' (fun c => xs c.1)) (ys' := Sum.elim ys' (fun c => ys c.1))
    (by rintro (k | c) <;> simp [E, hx]) (by rintro (k | c) <;> simp [E, hy])
  exact (W.diagram_restrict X Y _ _ _ _ h2).1

/-- **Saturation pulled back into an object** (Definition 5.2(3), aec.tex 2389; as in
`infra_610s_move_mixed`): if a bounded list `xs` of `N` has the diagram of `ys` in `Y` (same
level), any bounded extension of `ys` in `Y` is matched by an extension of `xs` inside `N`.
Saturation realizes the joint diagram over `xs` in an extension of `N`; the one-level diagram
criterion identifies that extension with `N` over `xs`. -/
theorem infra_75s_sat_pull {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    (N Y : W.Object μ hμ) {γ β : Type u} (xs : γ → Occurrence K S (W.asSystem hμ N))
    (ys : γ → Occurrence K S (W.asSystem hμ Y)) (c' : β → Occurrence K S (W.asSystem hμ Y))
    (hγ : #γ < μ) (hβ : #β < μ) (h : W.DiagramEq (X := N) (Y := Y) xs ys) :
    ∃ w : β → Occurrence K S (W.asSystem hμ N),
      W.DiagramEq (X := N) (Y := Y) (Sum.elim xs w) (Sum.elim ys c') := by
  classical
  have hsat : IsSaturated W := hW.2.2.1
  obtain ⟨Zext, φ, zs, hφ, hzs, hzsEq⟩ :=
    hsat.saturated N Y xs ys (Sum.elim ys c') hγ hβ (fun _ => rfl) h
  have hEqZsInl : W.DiagramEq (X := N) (Y := Zext) xs (fun a => zs (Sum.inl a)) := by
    have h := W.diagram_preserved N Zext φ hφ xs hγ hγ
    have e : (fun a => zs (Sum.inl a)) = fun i => ⟨(xs i).1, φ.onVertex (xs i).1 (xs i).2⟩ :=
      funext hzs
    rw [e]; exact h
  obtain ⟨ψ, hψiso, hψ⟩ := (W.diagram_iso N Zext xs (fun a => zs (Sum.inl a)) hγ).mp hEqZsInl
  have hbij := W.isStructIso_bijective N Zext ψ hψiso
  let w : β → Occurrence K S (W.asSystem hμ N) := fun j =>
    ⟨(zs (Sum.inr j)).1, Function.surjInv (hbij (zs (Sum.inr j)).1).2 (zs (Sum.inr j)).2⟩
  have hψjoint : ∀ t, zs t = ψ.mapOcc (Sum.elim xs w t) := by
    rintro (a | j)
    · exact hψ a
    · show zs (Sum.inr j) = ⟨(zs (Sum.inr j)).1, ψ.onVertex (zs (Sum.inr j)).1
        (Function.surjInv (hbij (zs (Sum.inr j)).1).2 (zs (Sum.inr j)).2)⟩
      rw [Function.surjInv_eq (hbij (zs (Sum.inr j)).1).2]
  have hcard : #(γ ⊕ β) < μ := by
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt (W.eligible_infinite μ hμ) hγ hβ
  have hPush : W.DiagramEq (X := N) (Y := Zext) (Sum.elim xs w) zs := by
    have h := W.diagram_preserved N Zext ψ (W.structural_iso N Zext ψ hψiso) (Sum.elim xs w)
      hcard hcard
    have heq : (fun t => (⟨(Sum.elim xs w t).1, ψ.onVertex _ (Sum.elim xs w t).2⟩ :
        Occurrence K S (W.asSystem hμ Zext))) = zs := funext fun t => (hψjoint t).symm
    rwa [heq] at h
  exact ⟨w, W.diagram_trans _ _ _ _ _ _ hPush hzsEq⟩


/-- **Recursion step, isolation form (Prop 7.5 proof, aec.tex 2900; reused by Lemma 8.3,
aec.tex 3391 "At each step the whole new list, the preceding list, and b satisfy the isolation
conclusion already proved. The constructive primeness argument of Proposition 7.5 realizes the new
list over the previous assignment and X_H").** Only the relative isolation of `tp(b, c'/X)` for the
new list is used: if the image `d` of a bounded list `c` in a level-`μ` extension `N` has the
correct full type over `X` jointly with `b ↦ b'`, then `d` extends to an image `d'` of `c'` with
the correct full type.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): the body of `infra_75s_es_step` with its
all-domination hypothesis weakened to isolation of the new list, so that Lemma 8.3 shares it. -/
theorem infra_75s_es_step_iso {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) (X Y : W.Object μ hμ)
    (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (hf : W.permitted (X := X) (Y := Y) f) {bIdx : Type u}
    (b : bIdx → Occurrence K S (W.asSystem hμ Y)) (hb : #bIdx < μ)
    (N : W.Object μ hμ)
    (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ N))
    (hg : W.permitted (X := X) (Y := N) g)
    (b' : bIdx → Occurrence K S (W.asSystem hμ N)) {α β : Type u}
    (c : α → Occurrence K S (W.asSystem hμ Y)) (c' : β → Occurrence K S (W.asSystem hμ Y))
    (e : α → β) (hce : ∀ i, c' (e i) = c i) (hβ : #β < μ)
    (hIsoNew : IsRelativelyIsolated (uIdx := bIdx) (cIdx := β)
      (asTuple f hf (seqJoint b c')) (Equiv.refl _))
    (d : α → Occurrence K S (W.asSystem hμ N))
    (hGal : SameGaloisType (asTuple f hf (seqJoint b c))
      (⟨μ, hμ, N, g, hg, bIdx ⊕ α, seqJoint b' d⟩ : GaloisTypeRep K S W hμ X)
      (Equiv.refl _) (Equiv.refl _)) :
    ∃ d' : β → Occurrence K S (W.asSystem hμ N), (∀ i, d' (e i) = d i) ∧
      SameGaloisType (asTuple f hf (seqJoint b c'))
        (⟨μ, hμ, N, g, hg, bIdx ⊕ β, seqJoint b' d'⟩ : GaloisTypeRep K S W hμ X)
        (Equiv.refl _) (Equiv.refl _) := by
  classical
  have hinf : ℵ₀ ≤ μ := W.eligible_infinite μ hμ
  -- the bounded part of the old list: the entries of `c'` already matched (`e` need not be
  -- injective, and its domain need not be bounded)
  let α0 : Type u := {j : β // ∃ i, e i = j}
  let sec : α0 → α := fun j => Classical.choose j.2
  have hsec : ∀ j : α0, e (sec j) = j.1 := fun j => Classical.choose_spec j.2
  have hα0 : #α0 < μ := (Cardinal.mk_subtype_le _).trans_lt hβ
  -- `d` respects the coincidences of `c` (its full type over `X` is that of `c`)
  have hdc : ∀ i i', c i = c i' → d i = d i' := by
    intro i i' hii
    obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩ := hGal
    have h1 : (⟨(c i).1, f1.onVertex (c i).1 (c i).2⟩ : Occurrence K S (W.asSystem hρ top)) =
        ⟨(d i).1, f2.onVertex (d i).1 (d i).2⟩ := hval (Sum.inr i)
    have h2 : (⟨(c i').1, f1.onVertex (c i').1 (c i').2⟩ : Occurrence K S (W.asSystem hρ top)) =
        ⟨(d i').1, f2.onVertex (d i').1 (d i').2⟩ := hval (Sum.inr i')
    rw [hii] at h1
    exact infra_75s_occ_inj f2 (h1.symm.trans h2)
  -- Relative isolation of `tp(b, c'/X)` (Definition 7.4): an isolating fragment `Z ⊆ X`
  obtain ⟨ι, Z, hι, hiso⟩ := hIsoNew
  -- the old image and the source list have the same diagram over `Z`
  let t1 : GaloisTypeRep K S W hμ X := asTuple f hf (seqJoint b (fun j : α0 => c' j.1))
  let t2 : GaloisTypeRep K S W hμ X := ⟨μ, hμ, N, g, hg, bIdx ⊕ α0, seqJoint b' (fun j => d (sec j))⟩
  have hGal0 : SameGaloisType t1 t2 (Equiv.refl _) (Equiv.refl _) := by
    obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩ := hGal
    refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, ?_⟩
    rintro (i | j)
    · exact hval (Sum.inl i)
    · have h : (⟨(c (sec j)).1, f1.onVertex (c (sec j)).1 (c (sec j)).2⟩ :
          Occurrence K S (W.asSystem hρ top)) =
          ⟨(d (sec j)).1, f2.onVertex (d (sec j)).1 (d (sec j)).2⟩ := hval (Sum.inr (sec j))
      show (⟨(c' j.1).1, f1.onVertex (c' j.1).1 (c' j.1).2⟩ :
          Occurrence K S (W.asSystem hρ top)) =
          ⟨(d (sec j)).1, f2.onVertex (d (sec j)).1 (d (sec j)).2⟩
      rw [← hsec j, hce]
      exact h
  have hbα0 : #(bIdx ⊕ α0) < μ := by
    rw [mk_sum, lift_id, lift_id]; exact add_lt_of_lt hinf hb hα0
  have hjoint : #((bIdx ⊕ α0) ⊕ ι) < μ := by
    rw [mk_sum, lift_id, lift_id]; exact add_lt_of_lt hinf hbα0 hι
  have hD0 := infra_79s_diagramEq_of_sameGalois hGal0 Z hjoint hjoint
  -- saturation in `N` extends this bounded match to `(b, c', Z)`
  obtain ⟨w, hw⟩ := infra_75s_sat_pull hW N Y _ _ c' hjoint hβ (W.diagram_symm _ _ _ _ hD0)
  have hwY := W.diagram_symm _ _ _ _ hw
  have hlen : #(((bIdx ⊕ α0) ⊕ ι) ⊕ β) < μ := by
    rw [mk_sum, lift_id, lift_id]; exact add_lt_of_lt hinf hjoint hβ
  -- the extension agrees with the old image
  have hwe : ∀ i, w (e i) = d i := by
    intro i
    obtain ⟨θ, -, hθ⟩ := (W.diagram_iso Y N _ _ hlen).1 hwY
    have h' : w (e i) = d (sec ⟨e i, i, rfl⟩) := by
      have a := hθ (Sum.inr (e i))
      have b2 := hθ (Sum.inl (Sum.inl (Sum.inr ⟨e i, i, rfl⟩)))
      exact a.trans b2.symm
    rw [h']
    apply hdc
    rw [← hce, ← hce i, hsec]
  refine ⟨w, hwe, ?_⟩
  -- relative isolation makes its full type over `X` correct
  refine hiso ⟨μ, hμ, N, g, hg, bIdx ⊕ β, seqJoint b' w⟩ (Equiv.refl _) rfl ?_ ?_
  · obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩ := hGal
    exact ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, fun i => hval (Sum.inl i)⟩
  · let π : (bIdx ⊕ β) ⊕ ι → ((bIdx ⊕ α0) ⊕ ι) ⊕ β
      | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl (Sum.inl i))
      | Sum.inl (Sum.inr j) => Sum.inr j
      | Sum.inr z => Sum.inl (Sum.inr z)
    have hπ : Function.Injective π := by
      rintro ((i | j) | z) ((i' | j') | z') h <;> simp_all [π]
    exact infra_75s_dEq_sub hwY π hπ (by rintro ((i | j) | z) <;> rfl)
      (by rintro ((i | j) | z) <;> rfl)


/-- **Recursion step (Prop 7.5 proof, aec.tex 2900).** At closed levels, if `Y` is
all-dominated over `X + b` and the image `d` of a bounded list `c` in a level-`μ` extension `N`
has the correct full type over `X` jointly with `b ↦ b'`, then `d` extends to an image `d'` of
any larger bounded list `c'`, again with the correct full type. -/
theorem infra_75s_es_step {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X Y : W.Object μ hμ)
        (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
        (hf : W.permitted (X := X) (Y := Y) f) {bIdx : Type u}
        (b : bIdx → Occurrence K S (W.asSystem hμ Y)), #bIdx < μ →
        AllDominated f hf bIdx b →
        ∀ (N : W.Object μ hμ)
          (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ N))
          (hg : W.permitted (X := X) (Y := N) g)
          (b' : bIdx → Occurrence K S (W.asSystem hμ N)) {α β : Type u}
          (c : α → Occurrence K S (W.asSystem hμ Y)) (c' : β → Occurrence K S (W.asSystem hμ Y))
          (e : α → β), (∀ i, c' (e i) = c i) → #β < μ →
          ∀ d : α → Occurrence K S (W.asSystem hμ N),
          SameGaloisType (asTuple f hf (seqJoint b c))
            (⟨μ, hμ, N, g, hg, bIdx ⊕ α, seqJoint b' d⟩ : GaloisTypeRep K S W hμ X)
            (Equiv.refl _) (Equiv.refl _) →
          ∃ d' : β → Occurrence K S (W.asSystem hμ N), (∀ i, d' (e i) = d i) ∧
            SameGaloisType (asTuple f hf (seqJoint b c'))
              (⟨μ, hμ, N, g, hg, bIdx ⊕ β, seqJoint b' d'⟩ : GaloisTypeRep K S W hμ X)
              (Equiv.refl _) (Equiv.refl _) := by
  refine ⟨T5, ⟨subset_rfl, hT5.2.1, hT5.2.2⟩, ?_⟩
  intro μ _ hμ X Y f hf bIdx b hb hAll N g hg b' α β c c' e hce hβ d hGal
  exact infra_75s_es_step_iso W hW hμ X Y f hf b hb N g hg b' c c' e hce hβ (hAll β c' hβ) d hGal


/-- **The recursion along nested lists (Prop 7.5 proof, aec.tex 2900: "Suppose the image of c_n
has already been chosen with the correct full type over X. ... Saturation in N extends this bounded
match ... Relative isolation makes its full type over X correct"; reused by Lemma 8.3, aec.tex
3391).** Along nested bounded lists `c n`, each with `tp(b, c n/X)` isolated relative to `b`, a
realization `b'` of `tp(b/X)` in `N` extends to nested images `d n` with the correct full types.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): the recursion of `infra_75s_embed_same`,
stated once for both Proposition 7.5 and Lemma 8.3. -/
theorem infra_75s_es_recursion {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) (X Y N : W.Object μ hμ)
    (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y)) (hf : W.permitted (X := X) (Y := Y) f)
    (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ N)) (hg : W.permitted (X := X) (Y := N) g)
    {bIdx : Type u} (b : bIdx → Occurrence K S (W.asSystem hμ Y))
    (b' : bIdx → Occurrence K S (W.asSystem hμ N)) (hb : #bIdx < μ)
    {α : ℕ → Type u} (c : ∀ n, α n → Occurrence K S (W.asSystem hμ Y)) (e : ∀ n, α n → α (n + 1))
    (hcard : ∀ n, #(α n) < μ) (hce : ∀ n i, c (n + 1) (e n i) = c n i)
    (hisoN : ∀ n, IsRelativelyIsolated (uIdx := bIdx) (cIdx := α n)
      (asTuple f hf (seqJoint b (c n))) (Equiv.refl _))
    (hGal : SameGaloisType (asTuple f hf b)
      (⟨μ, hμ, N, g, hg, bIdx, b'⟩ : GaloisTypeRep K S W hμ X) (Equiv.refl bIdx) (Equiv.refl bIdx)) :
    ∃ d : ∀ n, α n → Occurrence K S (W.asSystem hμ N), (∀ n i, d (n + 1) (e n i) = d n i) ∧
      ∀ n, SameGaloisType (asTuple f hf (seqJoint b (c n)))
        (⟨μ, hμ, N, g, hg, bIdx ⊕ α n, seqJoint b' (d n)⟩ : GaloisTypeRep K S W hμ X)
        (Equiv.refl _) (Equiv.refl _) := by
  classical
  let Stage : ℕ → Type u := fun n => {d : α n → Occurrence K S (W.asSystem hμ N) //
      SameGaloisType (asTuple f hf (seqJoint b (c n)))
        (⟨μ, hμ, N, g, hg, bIdx ⊕ α n, seqJoint b' d⟩ : GaloisTypeRep K S W hμ X)
        (Equiv.refl _) (Equiv.refl _)}
  -- Stage 0: "the correct full type over X" of the empty list is tp(b/X) = tp(b'/X).
  have h0 : SameGaloisType
      (asTuple f hf (seqJoint b (PEmpty.elim : PEmpty.{u+1} → Occurrence K S (W.asSystem hμ Y))))
      (⟨μ, hμ, N, g, hg, bIdx ⊕ PEmpty.{u+1},
        seqJoint b' (PEmpty.elim : PEmpty.{u+1} → Occurrence K S (W.asSystem hμ N))⟩ :
          GaloisTypeRep K S W hμ X) (Equiv.refl _) (Equiv.refl _) := by
    rcases hGal with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, hv⟩
    refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, ?_⟩
    rintro (i | i)
    · exact hv i
    · exact i.elim
  have d0ex := infra_75s_es_step_iso W hW hμ X Y f hf b hb N g hg b'
    (PEmpty.elim : PEmpty.{u+1} → Occurrence K S (W.asSystem hμ Y)) (c 0)
    (PEmpty.elim : PEmpty.{u+1} → α 0) (fun i => i.elim) (hcard 0) (hisoN 0) PEmpty.elim h0
  let D0 : Stage 0 := ⟨Classical.choose d0ex, (Classical.choose_spec d0ex).2⟩
  have stepEx := fun n (s : Stage n) =>
    infra_75s_es_step_iso W hW hμ X Y f hf b hb N g hg b' (c n) (c (n + 1)) (e n) (hce n)
      (hcard (n + 1)) (hisoN (n + 1)) s.1 s.2
  let step : ∀ n, Stage n → Stage (n + 1) := fun n s =>
    ⟨Classical.choose (stepEx n s), (Classical.choose_spec (stepEx n s)).2⟩
  let D : ∀ n, Stage n := fun n => Nat.rec (motive := Stage) D0 step n
  exact ⟨fun n => (D n).1, fun n i => (Classical.choose_spec (stepEx n (D n))).1 i,
    fun n => (D n).2⟩
end
end AEC
end

/-! ### From infra_75s_es_lists -/
section
/-!
- result: Proposition 7.5 (1), arbitrary working scheme
- step: the exhausting lists and the union-to-arrow criterion
- excerpt: aec.tex 2900 "Choose increasing bounded lists c_n, n < ω, exhausting Y; include b, the prescribed initial data, and exhaustions of every vertex by smaller strong submodels. ... Taking the union gives a map on all of Y fixing X: whenever an entry of X occurs in a list, its equality with the corresponding parameter is part of its full type. The strong-submodel exhaustions and the map criterion in the working package show that this map is an arrow."
- note: piece of `infra_75s_embed_same`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Finitely many vertices: stages of size `< µ` at each vertex give a joint stage of size `< µ`. -/
theorem infra_75s_stage_card {S : SystemShape.{u}} {μ : Cardinal.{u}} (hμinf : ℵ₀ ≤ μ)
    (M : S.Vertex → Type u) (hM : ∀ v, #(M v) < μ) : #(Σ v, M v) < μ := by
  classical
  haveI := S.vertexFinite
  let κ : Cardinal.{u} := ⨆ v : S.Vertex, #(M v)
  have hsup : κ < μ := by
    rcases isEmpty_or_nonempty S.Vertex with hv | hv
    · simpa [κ, ciSup_of_empty, hv] using (aleph0_pos.trans_le hμinf)
    · obtain ⟨v0, hv0⟩ := exists_eq_ciSup_of_finite (f := fun v : S.Vertex => #(M v))
      exact (show κ = #(M v0) from hv0.symm) ▸ hM v0
  have hsum : #(Σ v : S.Vertex, M v) ≤ #S.Vertex * κ := by
    rw [mk_sigma]
    refine (sum_le_sum (fun v : S.Vertex => #(M v)) (fun _ => κ)
        (fun v => le_ciSup (f := fun w : S.Vertex => #(M w))
          (Set.finite_range _).bddAbove v)).trans ?_
    exact (sum_const' (ι := S.Vertex) κ).le
  exact hsum.trans_lt (mul_lt_of_lt hμinf ((lt_aleph0_of_finite _).trans_le hμinf) hsup)

/-- Equal occurrences at one vertex have equal entries. -/
theorem infra_75s_occ_snd {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {X : SystemObject K S} {v : S.Vertex} {a b : (X.obj v).carrier}
    (h : (⟨v, a⟩ : Occurrence K S X) = ⟨v, b⟩) : a = b :=
  eq_of_heq (Sigma.mk.inj_iff.mp h).2


/-- **Lists and union (Prop 7.5 proof, aec.tex 2900).** At closed levels, every `Y` over `X` has
increasing bounded lists `c_n` (`n < ω`) exhausting `Y` (chosen to contain exhaustions of every
vertex by smaller strong submodels) such that any compatible family of images `d_n` in a level-`μ`
extension `N` of `X`, each with "the correct full type over X" jointly with `b ↦ b'`, unions to a
permitted arrow `Y → N` over `X`. -/
theorem infra_75s_es_lists {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X Y : W.Object μ hμ)
        (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
        (hf : W.permitted (X := X) (Y := Y) f),
        ∃ (α : ℕ → Type u) (c : ∀ n, α n → Occurrence K S (W.asSystem hμ Y))
          (e : ∀ n, α n → α (n + 1)),
          (∀ n, #(α n) < μ) ∧ (∀ n i, c (n + 1) (e n i) = c n i) ∧
          (∀ o, ∃ n i, c n i = o) ∧
          ∀ (N : W.Object μ hμ)
            (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ N))
            (hg : W.permitted (X := X) (Y := N) g) {bIdx : Type u}
            (b : bIdx → Occurrence K S (W.asSystem hμ Y))
            (b' : bIdx → Occurrence K S (W.asSystem hμ N))
            (d : ∀ n, α n → Occurrence K S (W.asSystem hμ N)),
            (∀ n i, d (n + 1) (e n i) = d n i) →
            (∀ n, SameGaloisType (asTuple f hf (seqJoint b (c n)))
              (⟨μ, hμ, N, g, hg, bIdx ⊕ α n, seqJoint b' (d n)⟩ : GaloisTypeRep K S W hμ X)
              (Equiv.refl _) (Equiv.refl _)) →
            ∃ h : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hμ N),
              W.permitted (X := Y) (Y := N) h ∧
              SystemArrow.comp f h = g ∧
              (∀ n i, h.mapOcc (c n i) = d n i) ∧
              ∀ i, h.mapOcc (b i) = b' i := by
  classical
  have hT55 : EligibleSubclass T5 T5 := ⟨subset_rfl, hT5.2.1, hT5.2.2⟩
  refine ⟨eligibleTail {μ ∈ T5 | Ordinal.cof μ.ord = ℵ₀} (Order.succ (lsNumber K)),
    hT55.countableCofinality.tail _, ?_⟩
  rintro μ ⟨⟨-, hcof⟩, hls⟩ hμ X Y f hf
  have hμinf : ℵ₀ ≤ μ := W.eligible_infinite μ hμ
  have hlsμ : lsNumber K < μ := Order.succ_le_iff.mp hls
  -- exhaustions of every vertex by smaller strong submodels (aec.tex 2900)
  have htw : ∀ v : S.Vertex,
      ∃ (M : ℕ → Model K.τ) (j : ∀ n, Language.Embedding K.τ (M n).carrier
          ((W.asSystem hμ Y).obj v).carrier),
        (∀ n, K.Strong (j n)) ∧ (∀ n, Model.card (M n) < μ) ∧
        (∀ n x, ∃ y, j (n + 1) y = j n x) ∧ (∀ b, ∃ n x, j n x = b) ∧
        ∀ a : PEmpty.{u+1}, ∃ x, j 0 x = a.elim := fun v =>
    exists_strong_tower ((W.asSystem hμ Y).inK v) hμinf hcof hlsμ (W.vertex_card hμ Y v)
      (fun a : PEmpty.{u+1} => a.elim)
      (by rw [Cardinal.mk_eq_zero]; exact lt_of_lt_of_le Cardinal.aleph0_pos hμinf)
  choose M j hj hMc hmono hcov _h0 using htw
  choose ι hι using hmono
  have hup : ∀ v n k, n ≤ k → ∀ x, ∃ y, j v k y = j v n x := by
    intro v n k hnk
    induction k, hnk using Nat.le_induction with
    | base => exact fun x => ⟨x, rfl⟩
    | succ k _ ih =>
      intro x
      obtain ⟨y, hy⟩ := ih x
      exact ⟨ι v k y, (hι v k y).trans hy⟩
  let α : ℕ → Type u := fun n => Σ v : S.Vertex, (M v n).carrier
  let c : ∀ n, α n → Occurrence K S (W.asSystem hμ Y) := fun n i => ⟨i.1, j i.1 n i.2⟩
  let e : ∀ n, α n → α (n + 1) := fun n i => ⟨i.1, ι i.1 n i.2⟩
  have hcard : ∀ n, #(α n) < μ := fun n =>
    infra_75s_stage_card hμinf (fun v => (M v n).carrier) (fun v => hMc v n)
  have hce : ∀ n i, c (n + 1) (e n i) = c n i := fun n i => by
    show (⟨i.1, j i.1 (n + 1) (ι i.1 n i.2)⟩ : Occurrence K S (W.asSystem hμ Y)) = ⟨i.1, j i.1 n i.2⟩
    rw [hι]
  have hcv : ∀ o, ∃ n i, c n i = o := by
    rintro ⟨v, y⟩
    obtain ⟨n, x, hx⟩ := hcov v y
    exact ⟨n, ⟨v, x⟩, by show (⟨v, j v n x⟩ : Occurrence K S (W.asSystem hμ Y)) = ⟨v, y⟩; rw [hx]⟩
  refine ⟨α, c, e, hcard, hce, hcv, ?_⟩
  intro N g hg bIdx b b' d hd hGal
  -- each stage is matched by a structural isomorphism `Y ≃ N` (one-level diagram criterion)
  have hGalc : ∀ n, SameGaloisType (asTuple f hf (c n))
      (⟨μ, hμ, N, g, hg, α n, d n⟩ : GaloisTypeRep K S W hμ X) (Equiv.refl _) (Equiv.refl _) := by
    intro n
    obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩ := hGal n
    exact ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, fun k => hval (Sum.inr k)⟩
  have hDn : ∀ n, W.DiagramEq (X := Y) (Y := N) (c n) (d n) := by
    intro n
    have h0 : #(α n ⊕ PEmpty.{u+1}) < μ := by
      simpa using hcard n
    have h := infra_79s_diagramEq_of_sameGalois (hGalc n)
      (PEmpty.elim : PEmpty.{u+1} → Occurrence K S (W.asSystem hμ X)) h0 h0
    exact infra_75s_dEq_sub h Sum.inl Sum.inl_injective (fun k => rfl) (fun k => rfl)
  have hφex : ∀ n, ∃ φ : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hμ N),
      W.IsStructIso (X := Y) (Y := N) φ ∧
        ∀ i, d n i = ⟨(c n i).1, φ.onVertex (c n i).1 (c n i).2⟩ := fun n =>
    (W.diagram_iso Y N (c n) (d n) (hcard n)).1 (hDn n)
  choose φ hφiso hφ using hφex
  have hφv : ∀ n v x, (⟨v, (φ n).onVertex v (j v n x)⟩ : Occurrence K S (W.asSystem hμ N)) =
      d n ⟨v, x⟩ := fun n v x => (hφ n ⟨v, x⟩).symm
  -- the stage maps cohere
  have hcoh : ∀ v n x y, j v (n + 1) y = j v n x →
      (φ (n + 1)).onVertex v (j v (n + 1) y) = (φ n).onVertex v (j v n x) := by
    intro v n x y hxy
    have h1 := hφv (n + 1) v (ι v n x)
    have h2 := hφv n v x
    have h3 : d (n + 1) (e n ⟨v, x⟩) = d n ⟨v, x⟩ := hd n ⟨v, x⟩
    have hyι : j v (n + 1) y = j v (n + 1) (ι v n x) := hxy.trans (hι v n x).symm
    rw [hyι]
    exact infra_75s_occ_snd (h1.trans (h3.trans h2.symm))
  -- glue at every vertex (union of a countable strong exhaustion, Lemma 2.1)
  have hglue : ∀ v, ∃ F : Language.Embedding K.τ ((W.asSystem hμ Y).obj v).carrier
      ((W.asSystem hμ N).obj v).carrier, K.Strong F ∧
        ∀ n x, F (j v n x) = (φ n).onVertex v (j v n x) := fun v =>
    exists_strong_of_nat_exhaustion ((W.asSystem hμ Y).inK v) ((W.asSystem hμ N).inK v)
      (M v) (j v) (hj v) (fun n x => ⟨ι v n x, hι v n x⟩) (hcov v)
      (fun n => ((φ n).onVertex v).comp (j v n))
      (fun n => K.strong_trans _ _ (hj v n) ((φ n).onVertex_strong v))
      (fun n x y hxy => hcoh v n x y hxy)
  choose F hF hFj using hglue
  have hFφ : ∀ v k y, (∃ x, j v k x = y) → F v y = (φ k).onVertex v y := by
    rintro v k _ ⟨x, rfl⟩
    exact hFj v k x
  let h : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hμ N) :=
    { onVertex := F
      onVertex_strong := hF
      comm := by
        intro v w hvw
        ext y
        obtain ⟨n, x, rfl⟩ := hcov v y
        obtain ⟨m, x', hx'⟩ := hcov w ((W.asSystem hμ Y).edge hvw (j v n x))
        obtain ⟨y1, hy1⟩ := hup v n (max n m) (le_max_left _ _) x
        obtain ⟨y2, hy2⟩ := hup w m (max n m) (le_max_right _ _) x'
        have e1 := hFφ w (max n m) ((W.asSystem hμ Y).edge hvw (j v n x)) ⟨y2, hy2.trans hx'⟩
        have e2 := hFφ v (max n m) (j v n x) ⟨y1, hy1⟩
        have e3 := DFunLike.congr_fun ((φ (max n m)).comm hvw) (j v n x)
        simp only [Language.Embedding.comp_apply] at e3 ⊢
        rw [e1, e2, e3] }
  have hhc : ∀ n i, h.mapOcc (c n i) = d n i := by
    rintro n ⟨v, x⟩
    show (⟨v, F v (j v n x)⟩ : Occurrence K S (W.asSystem hμ N)) = d n ⟨v, x⟩
    rw [hFj]
    exact hφv n v x
  refine ⟨h, ?_, ?_, hhc, ?_⟩
  · -- the map criterion of the working package (Definition 5.2(4))
    refine hW.2.2.2.1.exhaustion Y N h c hcard (fun n => ⟨e n, hce n⟩) hcv (fun n => ?_)
    have hfun : (fun i => (⟨(c n i).1, h.onVertex (c n i).1 (c n i).2⟩ :
        Occurrence K S (W.asSystem hμ N))) = d n := funext fun i => hhc n i
    rw [hfun]
    exact hDn n
  · -- the union fixes `X`: equality with a parameter is part of the full type
    apply SystemArrow.ext
    intro v
    ext x
    show F v (f.onVertex v x) = g.onVertex v x
    obtain ⟨n, x0, hx0⟩ := hcov v (f.onVertex v x)
    obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩ := hGal n
    have hv : (⟨v, f1.onVertex v (j v n x0)⟩ : Occurrence K S (W.asSystem hρ top)) =
        ⟨(d n ⟨v, x0⟩).1, f2.onVertex (d n ⟨v, x0⟩).1 (d n ⟨v, x0⟩).2⟩ :=
      hval (Sum.inr ⟨v, x0⟩)
    rw [← hφv n v x0] at hv
    have hv' := infra_75s_occ_snd hv
    have hc := DFunLike.congr_fun (hcomm v) x
    simp only [Language.Embedding.comp_apply] at hc
    change f1.onVertex v (f.onVertex v x) = f2.onVertex v (g.onVertex v x) at hc
    have hFx : F v (f.onVertex v x) = (φ n).onVertex v (j v n x0) := by
      rw [← hx0]; exact hFj v n x0
    rw [hFx]
    apply (f2.onVertex v).injective
    exact hv'.symm.trans ((congrArg (f1.onVertex v) hx0).trans hc)
  · -- `b ↦ b'`
    intro i
    obtain ⟨n, k, hk⟩ := hcv (b i)
    obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩ := hGal n
    have h1 : (⟨(b i).1, f1.onVertex (b i).1 (b i).2⟩ : Occurrence K S (W.asSystem hρ top)) =
        ⟨(b' i).1, f2.onVertex (b' i).1 (b' i).2⟩ := hval (Sum.inl i)
    have h2 : (⟨(c n k).1, f1.onVertex (c n k).1 (c n k).2⟩ : Occurrence K S (W.asSystem hρ top)) =
        ⟨(d n k).1, f2.onVertex (d n k).1 (d n k).2⟩ := hval (Sum.inr k)
    rw [hk] at h2
    rw [← hk, hhc]
    exact infra_75s_occ_inj f2 (h2.symm.trans h1)

end
end AEC
end

/-! ### From infra_75s_embed_same -/
section
/-!
- result: Proposition 7.5 (1), arbitrary working scheme
- step: the recursive copy construction into a level-μ target
- excerpt: aec.tex 2900 "Choose increasing bounded lists c_n, n < ω, exhausting Y; include b, the prescribed initial data, and exhaustions of every vertex by smaller strong submodels. Suppose the image of c_n has already been chosen with the correct full type over X. Let Z_{n+1} ⊆ X isolate tp(b, c_{n+1}/X). The old image and the source list have the same diagram over Z_{n+1}. Saturation in N extends this bounded match to (b, c_{n+1}, Z_{n+1}). Relative isolation makes its full type over X correct. Taking the union gives a map on all of Y fixing X ... The strong-submodel exhaustions and the map criterion in the working package show that this map is an arrow."
- note: piece of `general_proposition_7_5_scheme_embed`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Proposition 7.5 (1) at one level.** At closed levels of the tail, an object `Y`
all-dominated over `X + b` embeds over `X` into every level-`μ` extension `N` of `X` containing a
realization `b'` of the type of `b`, sending `b` to `b'`.

Interpretation (aec.tex 2888, clause 1): "If an extension N of X contains a tuple b' of the same
type over X" -- the hypothesis is stated directly as `tp(b/X) = tp(b'/X)`, with no intermediate
type `p`; the reduction from a type `p` at level `μ` is done (by transitivity at the closed level
`μ`) in `general_proposition_7_5_scheme_embed`. -/
theorem infra_75s_embed_same {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X Y : W.Object μ hμ) {bIdx : Type u}
        (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
        (hf : W.permitted (X := X) (Y := Y) f)
        (b : bIdx → Occurrence K S (W.asSystem hμ Y)), #bIdx < μ →
        AllDominated f hf bIdx b →
        ∀ (N : W.Object μ hμ)
          (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ N))
          (hg : W.permitted (X := X) (Y := N) g)
          (b' : bIdx → Occurrence K S (W.asSystem hμ N)),
          SameGaloisType (asTuple f hf b) (⟨μ, hμ, N, g, hg, bIdx, b'⟩ : GaloisTypeRep K S W hμ X)
            (Equiv.refl bIdx) (Equiv.refl bIdx) →
          ∃ h : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hμ N),
            W.permitted (X := Y) (Y := N) h ∧
            SystemArrow.comp f h = g ∧
            ∀ i, h.mapOcc (b i) = b' i := by
  classical
  obtain ⟨T1, h1, HL⟩ := infra_75s_es_lists W hW T5 hT5
  obtain ⟨T2, h2, HS⟩ := infra_75s_es_step W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  rintro μ ⟨m1, m2⟩ hμ X Y bIdx f hf b hb hAll N g hg b' hGal
  obtain ⟨α, c, e, hcard, hmono, hcov, hclose⟩ := HL μ m1 hμ X Y f hf
  -- the recursion (`infra_75s_es_recursion`), each new list isolated by all-domination
  obtain ⟨d, hcompat, hd⟩ := infra_75s_es_recursion W hW hμ X Y N f hf g hg b b' hb c e hcard hmono
    (fun n => hAll (α n) (c n) (hcard n)) hGal
  obtain ⟨h, hh, hcomp, -, hbm⟩ :=
    hclose N g hg b b' d hcompat hd
  exact ⟨h, hh, hcomp, hbm⟩

end
end AEC
end
