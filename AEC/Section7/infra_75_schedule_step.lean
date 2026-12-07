module

public import AEC.Section7.infra_75_base_match

/-!
One step of a Proposition 7.5(2) schedule: a Galois match of size below the level stays a match,
and stays below the level, after the one-step images of its entries under the specified arrows
are appended.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_75_edge_index_small {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {μ : Cardinal.{u}} (hinf : ℵ₀ ≤ μ)
    {Y : SystemObject K S} {bIdx ι : Type u}
    (b : bIdx → Occurrence K S Y) (c : ι → Occurrence K S Y)
    (hb : #bIdx < μ) (hι : #ι < μ) :
    let full := seqJoint b c
    let κ := Σ k : bIdx ⊕ ι, {j : S.Vertex // S.specified (full k).1 j}
    #κ < μ ∧ #(ι ⊕ κ) < μ := by
  intro full κ
  have hsum : #(bIdx ⊕ ι) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hinf hb hι
  haveI : Finite S.Vertex := S.vertexFinite
  have hV : #S.Vertex < μ := (Cardinal.lt_aleph0_of_finite S.Vertex).trans_le hinf
  let toProd : κ → (bIdx ⊕ ι) × S.Vertex := fun p => ⟨p.1, p.2.1⟩
  have hinj : Function.Injective toProd := by
    intro p q h
    have hk : p.1 = q.1 := congrArg Prod.fst h
    have hj : p.2.1 = q.2.1 := congrArg Prod.snd h
    cases p with
    | mk k s =>
      cases q with
      | mk k' s' =>
        cases hk
        cases s with
        | mk j hs =>
          cases s' with
          | mk j' hs' =>
            cases hj
            rfl
  have hprod : #((bIdx ⊕ ι) × S.Vertex) < μ := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.mul_lt_of_lt hinf hsum hV
  have hκ : #κ < μ := lt_of_le_of_lt (Cardinal.mk_le_of_injective hinj) hprod
  refine ⟨hκ, ?_⟩
  rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
  exact Cardinal.add_lt_of_lt hinf hι hκ

/-- Appending every one-step edge image keeps the match and the size bound. -/
theorem infra_75_append_edges {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    (hinf : ℵ₀ ≤ μ)
    {X Y Y₂ : W.Object μ hμ}
    (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (hincl : W.permitted (X := X) (Y := Y) incl)
    (incl₂ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y₂))
    (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
    {bIdx ι : Type u}
    (b : bIdx → Occurrence K S (W.asSystem hμ Y))
    (b₂ : bIdx → Occurrence K S (W.asSystem hμ Y₂))
    (c : ι → Occurrence K S (W.asSystem hμ Y))
    (c₂ : ι → Occurrence K S (W.asSystem hμ Y₂))
    (hb : #bIdx < μ) (hι : #ι < μ)
    (hmatch : SameGaloisType (asTuple incl hincl (seqJoint b c))
      (asTuple incl₂ hincl₂ (seqJoint b₂ c₂)) (Equiv.refl _) (Equiv.refl _)) :
    let full := seqJoint b c
    let κ := Σ k : bIdx ⊕ ι, {j : S.Vertex // S.specified (full k).1 j}
    let edgeY : κ → Occurrence K S (W.asSystem hμ Y) :=
      fun p => ⟨p.2.1, (W.asSystem hμ Y).edge p.2.2 (full p.1).2⟩
    let full₂ := seqJoint b₂ c₂
    let hvtx : ∀ k, (full k).1 = (full₂ k).1 :=
      sameGalois_vertex incl hincl incl₂ hincl₂ full full₂ hmatch
    let edgeY₂ : κ → Occurrence K S (W.asSystem hμ Y₂) :=
      fun p => ⟨p.2.1,
        (W.asSystem hμ Y₂).edge (show S.specified (full₂ p.1).1 p.2.1 from hvtx p.1 ▸ p.2.2)
          (full₂ p.1).2⟩
    #κ < μ ∧ #(ι ⊕ κ) < μ ∧
      SameGaloisType
        (asTuple incl hincl (seqJoint b (seqJoint c edgeY)))
        (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ edgeY₂)))
        (Equiv.refl _) (Equiv.refl _) := by
  intro full κ edgeY full₂ hvtx edgeY₂
  refine ⟨(infra_75_edge_index_small (Y := W.asSystem hμ Y) hinf b c hb hι).1,
    (infra_75_edge_index_small (Y := W.asSystem hμ Y) hinf b c hb hι).2, ?_⟩
  simpa [full, κ, edgeY, full₂, hvtx, edgeY₂] using
    match_append_edges W incl hincl incl₂ hincl₂ b b₂ c c₂ hmatch

/-- Appending any tuple from the base, pushed along both arrows, keeps the match and the
size bound. Old entries stay at `Sum.inl`. -/
theorem infra_75_append_base_chunk {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    (hinf : ℵ₀ ≤ μ)
    {X Y Y₂ : W.Object μ hμ}
    (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (hincl : W.permitted (X := X) (Y := Y) incl)
    (incl₂ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y₂))
    (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
    {bIdx ι κ : Type u}
    (b : bIdx → Occurrence K S (W.asSystem hμ Y))
    (b₂ : bIdx → Occurrence K S (W.asSystem hμ Y₂))
    (c : ι → Occurrence K S (W.asSystem hμ Y))
    (c₂ : ι → Occurrence K S (W.asSystem hμ Y₂))
    (p : κ → Occurrence K S (W.asSystem hμ X))
    (hι : #ι < μ) (hκ : #κ < μ)
    (hmatch : SameGaloisType (asTuple incl hincl (seqJoint b c))
      (asTuple incl₂ hincl₂ (seqJoint b₂ c₂)) (Equiv.refl _) (Equiv.refl _)) :
    let push : κ → Occurrence K S (W.asSystem hμ Y) :=
      fun i => ⟨(p i).1, incl.onVertex (p i).1 (p i).2⟩
    let push₂ : κ → Occurrence K S (W.asSystem hμ Y₂) :=
      fun i => ⟨(p i).1, incl₂.onVertex (p i).1 (p i).2⟩
    #(ι ⊕ κ) < μ ∧
      SameGaloisType
        (asTuple incl hincl (seqJoint b (seqJoint c push)))
        (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ push₂)))
        (Equiv.refl _) (Equiv.refl _) ∧
      ∀ i, seqJoint c push (Sum.inl i) = c i ∧
        seqJoint c₂ push₂ (Sum.inl i) = c₂ i := by
  intro push push₂
  refine ⟨?_, match_append_base W incl hincl incl₂ hincl₂ b b₂ c c₂ hmatch p, ?_⟩
  · rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hinf hι hκ
  · intro i
    exact ⟨rfl, rfl⟩

/-- A forth step appends a chosen bounded list from the first object and returns some matching
list on the second. Old entries stay at `Sum.inl`. -/
theorem infra_75_append_forth {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (T : Set Cardinal.{u}) (hT : EligibleSubclass W.eligible T)
    (hforth : ForthStep W T hT) {μ : Cardinal.{u}} (hμT : μ ∈ T)
    (hinf : ℵ₀ ≤ μ)
    {X Y Y₂ : W.Object μ (hT.1 hμT)}
    (incl : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (hincl : W.permitted (X := X) (Y := Y) incl)
    (incl₂ : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y₂))
    (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
    {bIdx ι κ : Type u}
    (b : bIdx → Occurrence K S (W.asSystem _ Y))
    (b₂ : bIdx → Occurrence K S (W.asSystem _ Y₂))
    (hb : #bIdx < μ)
    (hAll : AllDominated incl hincl bIdx b)
    (hAll₂ : AllDominated incl₂ hincl₂ bIdx b₂)
    (hGal : SameGaloisType (asTuple incl hincl b) (asTuple incl₂ hincl₂ b₂)
      (Equiv.refl bIdx) (Equiv.refl bIdx))
    (c : ι → Occurrence K S (W.asSystem _ Y))
    (c₂ : ι → Occurrence K S (W.asSystem _ Y₂))
    (d : κ → Occurrence K S (W.asSystem _ Y))
    (hι : #ι < μ) (hκ : #κ < μ)
    (hmatch : SameGaloisType (asTuple incl hincl (seqJoint b c))
      (asTuple incl₂ hincl₂ (seqJoint b₂ c₂)) (Equiv.refl _) (Equiv.refl _)) :
    ∃ e : κ → Occurrence K S (W.asSystem _ Y₂),
      #(ι ⊕ κ) < μ ∧
        SameGaloisType
          (asTuple incl hincl (seqJoint b (seqJoint c d)))
          (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ e)))
          (Equiv.refl _) (Equiv.refl _) ∧
        ∀ i, seqJoint c d (Sum.inl i) = c i ∧ seqJoint c₂ e (Sum.inl i) = c₂ i := by
  obtain ⟨e, he⟩ :=
    hforth μ hμT incl hincl incl₂ hincl₂ b b₂ hb hAll hAll₂ hGal c c₂ d hι hκ hmatch
  refine ⟨e, ?_, he, fun i => ⟨rfl, rfl⟩⟩
  rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
  exact Cardinal.add_lt_of_lt hinf hι hκ

/-- A back step appends a chosen bounded list from the second object and returns some matching
list on the first. Old entries stay at `Sum.inl`. -/
theorem infra_75_append_back {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (T : Set Cardinal.{u}) (hT : EligibleSubclass W.eligible T)
    (hback : BackStep W T hT) {μ : Cardinal.{u}} (hμT : μ ∈ T)
    (hinf : ℵ₀ ≤ μ)
    {X Y Y₂ : W.Object μ (hT.1 hμT)}
    (incl : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (hincl : W.permitted (X := X) (Y := Y) incl)
    (incl₂ : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y₂))
    (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
    {bIdx ι κ : Type u}
    (b : bIdx → Occurrence K S (W.asSystem _ Y))
    (b₂ : bIdx → Occurrence K S (W.asSystem _ Y₂))
    (hb : #bIdx < μ)
    (hAll : AllDominated incl hincl bIdx b)
    (hAll₂ : AllDominated incl₂ hincl₂ bIdx b₂)
    (hGal : SameGaloisType (asTuple incl hincl b) (asTuple incl₂ hincl₂ b₂)
      (Equiv.refl bIdx) (Equiv.refl bIdx))
    (c : ι → Occurrence K S (W.asSystem _ Y))
    (c₂ : ι → Occurrence K S (W.asSystem _ Y₂))
    (d : κ → Occurrence K S (W.asSystem _ Y₂))
    (hι : #ι < μ) (hκ : #κ < μ)
    (hmatch : SameGaloisType (asTuple incl hincl (seqJoint b c))
      (asTuple incl₂ hincl₂ (seqJoint b₂ c₂)) (Equiv.refl _) (Equiv.refl _)) :
    ∃ e : κ → Occurrence K S (W.asSystem _ Y),
      #(ι ⊕ κ) < μ ∧
        SameGaloisType
          (asTuple incl hincl (seqJoint b (seqJoint c e)))
          (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ d)))
          (Equiv.refl _) (Equiv.refl _) ∧
        ∀ i, seqJoint c e (Sum.inl i) = c i ∧ seqJoint c₂ d (Sum.inl i) = c₂ i := by
  obtain ⟨e, he⟩ :=
    hback μ hμT incl hincl incl₂ hincl₂ b b₂ hb hAll hAll₂ hGal c c₂ d hι hκ hmatch
  refine ⟨e, ?_, he, fun i => ⟨rfl, rfl⟩⟩
  rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
  exact Cardinal.add_lt_of_lt hinf hι hκ

end
end AEC
