module

public import AEC.Section7.Infra75Match
public import AEC.Section2.DirectedLimit
public import AEC.Section6.BoundedProducts
public import AEC.Section4.Prop43BAF
public import AEC.Section7.PrescribedMatch
public import AEC.Section6.ApproximationSequence

@[expose] public section
/-! ### From infra_75_back_empty -/
section
/-!
Adding an empty list of points on the second side of a matched pair leaves the match unchanged.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_75_base_match -/
section
/-!
The two pushforwards of one tuple from the base have the same Galois type, and a Galois match
along a pair of arrows from the base remains a match after those pushforwards are appended.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- `o` lies in the image of `incl`. -/
def InBaseImage {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X Y : W.Object μ hμ}
    (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (o : Occurrence K S (W.asSystem hμ Y)) : Prop :=
  ∃ x : ((W.asSystem hμ X).obj o.1).carrier, o.2 = incl.onVertex o.1 x


/-- Appending base images inside the second summand, which is how a forth step extends
`b` and `c`. -/
theorem match_append_base {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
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
    (hmatch : SameGaloisType (asTuple incl hincl (seqJoint b c))
      (asTuple incl₂ hincl₂ (seqJoint b₂ c₂)) (Equiv.refl _) (Equiv.refl _))
    {κ : Type u} (p : κ → Occurrence K S (W.asSystem hμ X)) :
    SameGaloisType
      (asTuple incl hincl (seqJoint b (seqJoint c
        (fun i => ⟨(p i).1, incl.onVertex (p i).1 (p i).2⟩))))
      (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂
        (fun i => ⟨(p i).1, incl₂.onVertex (p i).1 (p i).2⟩))))
      (Equiv.refl _) (Equiv.refl _) := by
  rcases hmatch with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩
  refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, ?_⟩
  intro j
  cases j with
  | inl i =>
    have hv := hval (Sum.inl i)
    simp only [seqJoint, Equiv.refl_symm] at hv ⊢
    exact hv
  | inr k =>
    cases k with
    | inl i =>
      have hv := hval (Sum.inr i)
      simp only [seqJoint, Equiv.refl_symm] at hv ⊢
      exact hv
    | inr i =>
      have hface :
          f1.onVertex (p i).1 (incl.onVertex (p i).1 (p i).2) =
            f2.onVertex (p i).1 (incl₂.onVertex (p i).1 (p i).2) :=
        congrFun (congrArg DFunLike.coe (hcomm (p i).1)) (p i).2
      unfold asTuple
      simp only [seqJoint, Equiv.refl_symm, Equiv.refl_apply]
      exact congrArg
        (fun z : ((W.asSystem hρ top).obj (p i).1).carrier =>
          (⟨(p i).1, z⟩ : Occurrence K S (W.asSystem hρ top))) hface

/-- Appending an empty list of points leaves a Galois match unchanged. -/
theorem sameGalois_pad_empty {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X Y Y₂ : W.Object μ hμ}
    (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (hincl : W.permitted (X := X) (Y := Y) incl)
    (incl₂ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y₂))
    (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
    {ι κ : Type u} [IsEmpty κ]
    (xs : ι → Occurrence K S (W.asSystem hμ Y))
    (xs₂ : ι → Occurrence K S (W.asSystem hμ Y₂))
    (hmatch : SameGaloisType (asTuple incl hincl xs) (asTuple incl₂ hincl₂ xs₂)
      (Equiv.refl ι) (Equiv.refl ι)) :
    SameGaloisType
      (asTuple incl hincl (seqJoint xs (fun i : κ => IsEmpty.elim ‹IsEmpty κ› i)))
      (asTuple incl₂ hincl₂ (seqJoint xs₂ (fun i : κ => IsEmpty.elim ‹IsEmpty κ› i)))
      (Equiv.refl _) (Equiv.refl _) := by
  rcases hmatch with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩
  refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, ?_⟩
  intro j
  cases j with
  | inl i =>
    have hv := hval i
    simp only [Equiv.refl_symm] at hv ⊢
    exact hv
  | inr i => exact IsEmpty.elim ‹IsEmpty κ› i

/-- The one-step images of a matched list under the specified arrows stay matched.
The amalgam identifies each pair, and both arrows into the amalgam commute with edges. -/
theorem match_append_edges {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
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
      fun p =>
        ⟨p.2.1,
          (W.asSystem hμ Y₂).edge (show S.specified (full₂ p.1).1 p.2.1 from hvtx p.1 ▸ p.2.2)
            (full₂ p.1).2⟩
    SameGaloisType
      (asTuple incl hincl (seqJoint b (seqJoint c edgeY)))
      (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ edgeY₂)))
      (Equiv.refl _) (Equiv.refl _) := by
  intro full κ edgeY full₂ hvtx edgeY₂
  rcases hmatch with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩
  refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, ?_⟩
  intro j
  cases j with
  | inl i =>
    have hv := hval (Sum.inl i)
    simp only [seqJoint, Equiv.refl_symm] at hv ⊢
    exact hv
  | inr k =>
    cases k with
    | inl i =>
      have hv := hval (Sum.inr i)
      simp only [seqJoint, Equiv.refl_symm] at hv ⊢
      exact hv
    | inr p =>
      have hpt := hval p.1
      dsimp [asTuple] at hpt
      change
        (⟨(seqJoint b c p.1).1,
            f1.onVertex (seqJoint b c p.1).1 (seqJoint b c p.1).2⟩ :
          Occurrence K S (W.asSystem hρ top)) =
        ⟨(seqJoint b₂ c₂ p.1).1,
            f2.onVertex (seqJoint b₂ c₂ p.1).1 (seqJoint b₂ c₂ p.1).2⟩ at hpt
      generalize ho : seqJoint b c p.1 = o at hpt
      generalize ho₂ : seqJoint b₂ c₂ p.1 = o₂ at hpt
      rcases o with ⟨v, x⟩
      rcases o₂ with ⟨v₂, y⟩
      have hvtx : v = v₂ := (Sigma.ext_iff.mp hpt).1
      cases hvtx
      have hcarrier : f1.onVertex v x = f2.onVertex v y :=
        eq_of_heq (Sigma.ext_iff.mp hpt).2
      have hs : S.specified v p.2.1 := by
        have hspec := p.2.2
        simpa [full, ho] using hspec
      have hY := DFunLike.congr_fun (f1.comm hs) x
      have hY₂ := DFunLike.congr_fun (f2.comm hs) y
      have hface :
          f1.onVertex p.2.1 ((W.asSystem hμ Y).edge hs x) =
            f2.onVertex p.2.1 ((W.asSystem hμ Y₂).edge hs y) :=
        hY.trans ((congrArg ((W.asSystem hρ top).edge hs) hcarrier).trans hY₂.symm)
      have edge_of_eq {sys : SystemObject K S}
          {o : Occurrence K S sys} {v0 : S.Vertex} {x0 : (sys.obj v0).carrier}
          (heq : o = ⟨v0, x0⟩) {j : S.Vertex}
          (hs0 : S.specified o.1 j) (hs' : S.specified v0 j) :
          sys.edge hs0 o.2 = sys.edge hs' x0 := by
        rcases o with ⟨v1, x1⟩
        have hv1 : v1 = v0 := congrArg Sigma.fst heq
        cases hv1
        have hx1 : x1 = x0 := eq_of_heq (Sigma.ext_iff.mp heq).2
        subst hx1
        exact congrArg (fun h => sys.edge h x1) (Subsingleton.elim hs0 hs')
      have hYL : (W.asSystem hμ Y).edge p.2.2 (full p.1).2 =
          (W.asSystem hμ Y).edge hs x :=
        edge_of_eq (sys := W.asSystem hμ Y) ho p.2.2 hs
      have hs₂ : S.specified (full₂ p.1).1 p.2.1 := hvtx p.1 ▸ p.2.2
      have hYR : (W.asSystem hμ Y₂).edge hs₂ (full₂ p.1).2 =
          (W.asSystem hμ Y₂).edge hs y :=
        edge_of_eq (sys := W.asSystem hμ Y₂) ho₂ hs₂ hs
      have hpush :
          f1.onVertex p.2.1 ((W.asSystem hμ Y).edge p.2.2 (full p.1).2) =
            f2.onVertex p.2.1 ((W.asSystem hμ Y₂).edge hs₂ (full₂ p.1).2) := by
        rw [hYL, hYR]
        exact hface
      unfold asTuple edgeY edgeY₂
      dsimp only [seqJoint, Equiv.refl_symm, Equiv.refl_apply]
      exact congrArg
        (fun z : ((W.asSystem hρ top).obj p.2.1).carrier =>
          (⟨p.2.1, z⟩ : Occurrence K S (W.asSystem hρ top))) hpush

end
end AEC
end

/-! ### From infra_75_equiv_family_commutes -/
section
/-!
# Hole tip `infra_75_equiv_family_commutes`

The vertexwise language isomorphisms of a covered chain commute with the specified arrows
of the two systems. That is the working-package criterion that makes the family a system arrow.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_75_forth_empty -/
section
/-!
Adding an empty list of points to a matched pair of bounded lists leaves the match unchanged.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_75_back_base -/
section
/-!
A back step whose new points already lie on the base arrow is the other base arrow.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_75_forth_base -/
section
/-!
A forth step whose new points already lie on the base arrow is the other base arrow.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_75_local -/
section
/-!
A forth step whose new points are one-step edge images of the current matched list is the
corresponding edge on the other side of that match.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal Classical

/-- `o` is the image of a current matched entry under one specified arrow. -/
def IsEdgeOfMatch {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (Y : SystemObject K S) {idx : Type u}
    (full : idx → Occurrence K S Y) (o : Occurrence K S Y) : Prop :=
  ∃ k : idx, ∃ j : S.Vertex, ∃ hs : S.specified (full k).1 j,
    o = ⟨j, Y.edge hs (full k).2⟩

theorem sameGalois_reindex_tail {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X Y Y₂ : W.Object μ hμ}
    (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (hincl : W.permitted (X := X) (Y := Y) incl)
    (incl₂ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y₂))
    (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
    {bIdx ι κ τ : Type u}
    (b : bIdx → Occurrence K S (W.asSystem hμ Y))
    (b₂ : bIdx → Occurrence K S (W.asSystem hμ Y₂))
    (c : ι → Occurrence K S (W.asSystem hμ Y))
    (c₂ : ι → Occurrence K S (W.asSystem hμ Y₂))
    (f : τ → Occurrence K S (W.asSystem hμ Y))
    (f₂ : τ → Occurrence K S (W.asSystem hμ Y₂))
    (hmatch : SameGaloisType
      (asTuple incl hincl (seqJoint b (seqJoint c f)))
      (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ f₂)))
      (Equiv.refl _) (Equiv.refl _))
    (φ : κ → τ) :
    SameGaloisType
      (asTuple incl hincl (seqJoint b (seqJoint c (f ∘ φ))))
      (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ (f₂ ∘ φ))))
      (Equiv.refl _) (Equiv.refl _) := by
  rcases hmatch with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩
  refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, ?_⟩
  intro t
  cases t with
  | inl i =>
    have hv := hval (Sum.inl i)
    simp only [Equiv.refl_symm] at hv ⊢
    exact hv
  | inr s =>
    cases s with
    | inl i =>
      have hv := hval (Sum.inr (Sum.inl i))
      simp only [Equiv.refl_symm] at hv ⊢
      exact hv
    | inr i =>
      have hv := hval (Sum.inr (Sum.inr (φ i)))
      simp only [Equiv.refl_symm] at hv ⊢
      exact hv

theorem infra_75_forth_edge {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X Y Y₂ : W.Object μ hμ}
    (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (hincl : W.permitted (X := X) (Y := Y) incl)
    (incl₂ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y₂))
    (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
    {bIdx : Type u}
    (b : bIdx → Occurrence K S (W.asSystem hμ Y))
    (b₂ : bIdx → Occurrence K S (W.asSystem hμ Y₂))
    {ι : Type u} (c : ι → Occurrence K S (W.asSystem hμ Y))
    (c₂ : ι → Occurrence K S (W.asSystem hμ Y₂))
    {κ : Type u} (d : κ → Occurrence K S (W.asSystem hμ Y))
    (hedge : ∀ i, IsEdgeOfMatch (W.asSystem hμ Y) (seqJoint b c) (d i))
    (hmatch : SameGaloisType (asTuple incl hincl (seqJoint b c))
      (asTuple incl₂ hincl₂ (seqJoint b₂ c₂)) (Equiv.refl _) (Equiv.refl _)) :
    ∃ e : κ → Occurrence K S (W.asSystem hμ Y₂),
      SameGaloisType (asTuple incl hincl (seqJoint b (seqJoint c d)))
        (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ e)))
        (Equiv.refl _) (Equiv.refl _) := by
  classical
  let full := seqJoint b c
  let full₂ := seqJoint b₂ c₂
  let hvtx : ∀ k, (full k).1 = (full₂ k).1 :=
    sameGalois_vertex incl hincl incl₂ hincl₂ full full₂ hmatch
  let edgeIdx := Σ k : bIdx ⊕ ι, {j : S.Vertex // S.specified (full k).1 j}
  let edgeY : edgeIdx → Occurrence K S (W.asSystem hμ Y) :=
    fun p => ⟨p.2.1, (W.asSystem hμ Y).edge p.2.2 (full p.1).2⟩
  let edgeY₂ : edgeIdx → Occurrence K S (W.asSystem hμ Y₂) :=
    fun p => ⟨p.2.1,
      (W.asSystem hμ Y₂).edge (hvtx p.1 ▸ p.2.2) (full₂ p.1).2⟩
  let φ : κ → edgeIdx := fun i =>
    ⟨Classical.choose (hedge i),
      ⟨Classical.choose (Classical.choose_spec (hedge i)),
        Classical.choose (Classical.choose_spec (Classical.choose_spec (hedge i)))⟩⟩
  have hd : d = edgeY ∘ φ := by
    funext i
    simpa [edgeY, φ] using
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hedge i)))
  have htail :=
    sameGalois_reindex_tail W incl hincl incl₂ hincl₂ b b₂ c c₂ edgeY edgeY₂
      (match_append_edges W incl hincl incl₂ hincl₂ b b₂ c c₂ hmatch) φ
  refine ⟨edgeY₂ ∘ φ, ?_⟩
  rw [hd]
  exact htail

theorem infra_75_back_edge {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X Y Y₂ : W.Object μ hμ}
    (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (hincl : W.permitted (X := X) (Y := Y) incl)
    (incl₂ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y₂))
    (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
    {bIdx : Type u}
    (b : bIdx → Occurrence K S (W.asSystem hμ Y))
    (b₂ : bIdx → Occurrence K S (W.asSystem hμ Y₂))
    {ι : Type u} (c : ι → Occurrence K S (W.asSystem hμ Y))
    (c₂ : ι → Occurrence K S (W.asSystem hμ Y₂))
    {κ : Type u} (d : κ → Occurrence K S (W.asSystem hμ Y₂))
    (hedge : ∀ i, IsEdgeOfMatch (W.asSystem hμ Y₂) (seqJoint b₂ c₂) (d i))
    (hmatch : SameGaloisType (asTuple incl hincl (seqJoint b c))
      (asTuple incl₂ hincl₂ (seqJoint b₂ c₂)) (Equiv.refl _) (Equiv.refl _)) :
    ∃ e : κ → Occurrence K S (W.asSystem hμ Y),
      SameGaloisType (asTuple incl hincl (seqJoint b (seqJoint c e)))
        (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ d)))
        (Equiv.refl _) (Equiv.refl _) := by
  classical
  let full := seqJoint b c
  let full₂ := seqJoint b₂ c₂
  let hvtx : ∀ k, (full k).1 = (full₂ k).1 :=
    sameGalois_vertex incl hincl incl₂ hincl₂ full full₂ hmatch
  let edgeIdx := Σ k : bIdx ⊕ ι, {j : S.Vertex // S.specified (full k).1 j}
  let edgeY : edgeIdx → Occurrence K S (W.asSystem hμ Y) :=
    fun p => ⟨p.2.1, (W.asSystem hμ Y).edge p.2.2 (full p.1).2⟩
  let edgeY₂ : edgeIdx → Occurrence K S (W.asSystem hμ Y₂) :=
    fun p => ⟨p.2.1,
      (W.asSystem hμ Y₂).edge (hvtx p.1 ▸ p.2.2) (full₂ p.1).2⟩
  let φ : κ → edgeIdx := fun i =>
    let k := Classical.choose (hedge i)
    let j := Classical.choose (Classical.choose_spec (hedge i))
    let hs₂ := Classical.choose (Classical.choose_spec (Classical.choose_spec (hedge i)))
    ⟨k, ⟨j, (hvtx k).symm ▸ hs₂⟩⟩
  have hd : d = edgeY₂ ∘ φ := by
    funext i
    have ho := Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (hedge i)))
    simpa [edgeY₂, φ] using ho
  have htail :=
    sameGalois_reindex_tail W incl hincl incl₂ hincl₂ b b₂ c c₂ edgeY edgeY₂
      (match_append_edges W incl hincl incl₂ hincl₂ b b₂ c c₂ hmatch) φ
  refine ⟨edgeY ∘ φ, ?_⟩
  rw [hd]
  exact htail

end
end AEC
end

/-! ### From infra_75_schedule_step -/
section
/-!
One step of a Proposition 7.5(2) schedule: a Galois match of size below the level stays a match,
and stays below the level, after the one-step images of its entries under the specified arrows
are appended.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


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
  have infra_75_edge_index_small {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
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
    have : Finite S.Vertex := S.vertexFinite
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

/-- The occurrences in an object of level `μ` number at most `μ`. -/
theorem infra_75_occ_le {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible)
    (hinf : ℵ₀ ≤ μ) (X : W.Object μ hμ) :
    #(Occurrence K S (W.asSystem hμ X)) ≤ μ := by
  rw [Cardinal.mk_sigma]
  have hpt : (sum fun v => #(((W.asSystem hμ X).obj v).carrier)) =
      sum fun _ : S.Vertex => μ := by
    congr
    funext v
    simpa [Model.card] using W.vertex_card hμ X v
  rw [hpt, Cardinal.sum_const']
  have : Finite S.Vertex := S.vertexFinite
  by_cases hV : Nonempty S.Vertex
  · have hpos : #S.Vertex ≠ 0 := Cardinal.mk_ne_zero_iff.mpr hV
    have hle : #S.Vertex ≤ μ := (Cardinal.lt_aleph0_of_finite S.Vertex).le.trans hinf
    rw [Cardinal.mul_eq_right hinf hle hpos]
  · have hE : IsEmpty S.Vertex := not_nonempty_iff.mp hV
    have h0 : #S.Vertex = 0 := Cardinal.mk_eq_zero_iff.mpr hE
    simp [h0]

/-- Equal occurrences have equal images under a specified arrow. -/
theorem occurrence_edge_eq {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {sys : SystemObject K S} {o o' : Occurrence K S sys} (ho : o = o')
    {j : S.Vertex} (hs : S.specified o.1 j) (hs' : S.specified o'.1 j) :
    sys.edge hs o.2 = sys.edge hs' o'.2 := by
  rcases o with ⟨v, x⟩
  rcases o' with ⟨v', x'⟩
  have hv : v = v' := congrArg Sigma.fst ho
  cases hv
  have hx : x = x' := eq_of_heq (Sigma.ext_iff.mp ho).2
  subst hx
  exact congrArg (fun h => sys.edge h x) (Subsingleton.elim hs hs')

/-- A type of cardinality at most `μ`, with `cf μ = ℵ₀`, is an increasing union of sets of
cardinality below `μ`. -/
theorem infra_75_exhaust {α : Type u} {μ : Cardinal.{u}} (hα : #α ≤ μ)
    (hinf : ℵ₀ ≤ μ) (hcof : Ordinal.cof μ.ord = ℵ₀) :
    ∃ A : ℕ → Set α,
      (∀ n, #(↥(A n)) < μ) ∧ (∀ n, A n ⊆ A (n + 1)) ∧ (∀ x, ∃ n, x ∈ A n) := by
  rcases lt_or_eq_of_le hα with hlt | heq
  · refine ⟨fun _ => Set.univ, ?_, fun _ _ hx => hx, fun x => ⟨0, ⟨⟩⟩⟩
    intro _
    simpa [Cardinal.mk_univ] using hlt
  · obtain ⟨A, hA, hmono, hcov⟩ := exists_countable_set_exhaustion (X := α) heq hinf hcof
    refine ⟨A, ?_, hmono, hcov⟩
    intro n
    simpa using hA n

/-- One schedule stage. The new index is the old one, then the three chunks, then the edge
images. `Sum.inl` four times is the old entry. -/
theorem infra_75_one_stage {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (T : Set Cardinal.{u}) (hT : EligibleSubclass W.eligible T)
    (hforth : ForthStep W T hT) (hback : BackStep W T hT)
    {μ : Cardinal.{u}} (hμT : μ ∈ T) (hinf : ℵ₀ ≤ μ)
    {X Y Y₂ : W.Object μ (hT.1 hμT)}
    (incl : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (hincl : W.permitted (X := X) (Y := Y) incl)
    (incl₂ : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y₂))
    (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
    {bIdx ι κX κY κ₂ : Type u}
    (b : bIdx → Occurrence K S (W.asSystem _ Y))
    (b₂ : bIdx → Occurrence K S (W.asSystem _ Y₂))
    (hb : #bIdx < μ)
    (hAll : AllDominated incl hincl bIdx b)
    (hAll₂ : AllDominated incl₂ hincl₂ bIdx b₂)
    (hGal : SameGaloisType (asTuple incl hincl b) (asTuple incl₂ hincl₂ b₂)
      (Equiv.refl bIdx) (Equiv.refl bIdx))
    (c : ι → Occurrence K S (W.asSystem _ Y))
    (c₂ : ι → Occurrence K S (W.asSystem _ Y₂))
    (hι : #ι < μ)
    (hmatch : SameGaloisType (asTuple incl hincl (seqJoint b c))
      (asTuple incl₂ hincl₂ (seqJoint b₂ c₂)) (Equiv.refl _) (Equiv.refl _))
    (p : κX → Occurrence K S (W.asSystem _ X)) (hκX : #κX < μ)
    (d : κY → Occurrence K S (W.asSystem _ Y)) (hκY : #κY < μ)
    (d₂ : κ₂ → Occurrence K S (W.asSystem _ Y₂)) (hκ₂ : #κ₂ < μ) :
    ∃ (ι' : Type u) (c' : ι' → Occurrence K S (W.asSystem _ Y))
      (c₂' : ι' → Occurrence K S (W.asSystem _ Y₂)),
      #ι' < μ ∧
        SameGaloisType (asTuple incl hincl (seqJoint b c'))
          (asTuple incl₂ hincl₂ (seqJoint b₂ c₂')) (Equiv.refl _) (Equiv.refl _) ∧
        ∃ embed : ι → ι',
          (∀ i, c' (embed i) = c i ∧ c₂' (embed i) = c₂ i) ∧
          (∀ i, ∃ j,
            c' j = ⟨(p i).1, incl.onVertex (p i).1 (p i).2⟩ ∧
            c₂' j = ⟨(p i).1, incl₂.onVertex (p i).1 (p i).2⟩) ∧
          (∀ i, ∃ j, c' j = d i) ∧
          (∀ i, ∃ j, c₂' j = d₂ i) ∧
          ∀ (k : bIdx ⊕ ι) {j : S.Vertex}
            (hs : S.specified (seqJoint b c k).1 j),
            ∃ t,
              c' t = ⟨j, (W.asSystem _ Y).edge hs (seqJoint b c k).2⟩ ∧
              c₂' t = ⟨j, (W.asSystem _ Y₂).edge
                ((sameGalois_vertex incl hincl incl₂ hincl₂ (seqJoint b c) (seqJoint b₂ c₂)
                  hmatch k) ▸ hs)
                (seqJoint b₂ c₂ k).2⟩ := by
  let push : κX → Occurrence K S (W.asSystem _ Y) :=
    fun i => ⟨(p i).1, incl.onVertex (p i).1 (p i).2⟩
  let push₂ : κX → Occurrence K S (W.asSystem _ Y₂) :=
    fun i => ⟨(p i).1, incl₂.onVertex (p i).1 (p i).2⟩
  have hBase :
      #(ι ⊕ κX) < μ ∧
        SameGaloisType
          (asTuple incl hincl (seqJoint b (seqJoint c push)))
          (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ push₂)))
          (Equiv.refl _) (Equiv.refl _) ∧
        ∀ i, seqJoint c push (Sum.inl i) = c i ∧
          seqJoint c₂ push₂ (Sum.inl i) = c₂ i :=
    infra_75_append_base_chunk W hinf incl hincl incl₂ hincl₂ b b₂ c c₂ p hι hκX hmatch
  obtain ⟨eY, hcardY, hgalY, hembedY⟩ :=
    infra_75_append_forth W T hT hforth hμT hinf incl hincl incl₂ hincl₂ b b₂ hb hAll hAll₂
      hGal (seqJoint c push) (seqJoint c₂ push₂) d hBase.1 hκY hBase.2.1
  obtain ⟨e₂, hcardB, hgalB, hembedB⟩ :=
    infra_75_append_back W T hT hback hμT hinf incl hincl incl₂ hincl₂ b b₂ hb hAll hAll₂
      hGal (seqJoint (seqJoint c push) d) (seqJoint (seqJoint c₂ push₂) eY) d₂ hcardY hκ₂ hgalY
  let cB := seqJoint (seqJoint (seqJoint c push) d) e₂
  let cB₂ := seqJoint (seqJoint (seqJoint c₂ push₂) eY) d₂
  let ιB := ((ι ⊕ κX) ⊕ κY) ⊕ κ₂
  have hEdge :=
    infra_75_append_edges W hinf incl hincl incl₂ hincl₂ b b₂ cB cB₂ hb hcardB hgalB
  let κE := Σ k : bIdx ⊕ ιB, {j : S.Vertex // S.specified (seqJoint b cB k).1 j}
  let edgeY : κE → Occurrence K S (W.asSystem _ Y) :=
    fun q => ⟨q.2.1, (W.asSystem _ Y).edge q.2.2 (seqJoint b cB q.1).2⟩
  let full₂ := seqJoint b₂ cB₂
  let hvtx :=
    sameGalois_vertex incl hincl incl₂ hincl₂ (seqJoint b cB) full₂ hgalB
  let edgeY₂ : κE → Occurrence K S (W.asSystem _ Y₂) :=
    fun q => ⟨q.2.1,
      (W.asSystem _ Y₂).edge (show S.specified (full₂ q.1).1 q.2.1 from hvtx q.1 ▸ q.2.2)
        (full₂ q.1).2⟩
  have hUse :
      #κE < μ ∧ #(ιB ⊕ κE) < μ ∧
        SameGaloisType
          (asTuple incl hincl (seqJoint b (seqJoint cB edgeY)))
          (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint cB₂ edgeY₂)))
          (Equiv.refl _) (Equiv.refl _) :=
    hEdge
  refine ⟨ιB ⊕ κE, seqJoint cB edgeY, seqJoint cB₂ edgeY₂, hUse.2.1, hUse.2.2, ?_⟩
  refine ⟨fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inl i))), ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    constructor
    · simp [seqJoint, cB, hembedB, hembedY, hBase]
    · simp [seqJoint, cB₂, hembedB, hembedY, hBase]
  · intro i
    refine ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inr i))), ?_⟩
    constructor
    · simp [seqJoint, cB, push]
    · simp [seqJoint, cB₂, push₂]
  · intro i
    refine ⟨Sum.inl (Sum.inl (Sum.inr i)), ?_⟩
    simp [seqJoint, cB]
  · intro i
    refine ⟨Sum.inl (Sum.inr i), ?_⟩
    simp [seqJoint, cB₂]
  · intro k j hs
    let hv :=
      sameGalois_vertex incl hincl incl₂ hincl₂ (seqJoint b c) (seqJoint b₂ c₂) hmatch k
    let kB : bIdx ⊕ ιB :=
      match k with
      | Sum.inl i => Sum.inl i
      | Sum.inr i => Sum.inr (Sum.inl (Sum.inl (Sum.inl i)))
    have hocc : seqJoint b cB kB = seqJoint b c k := by
      cases k with
      | inl i => rfl
      | inr i =>
        have hstep : cB (Sum.inl (Sum.inl (Sum.inl i))) = c i := by
          unfold cB
          rw [(hembedB (Sum.inl (Sum.inl i))).1]
          rw [(hembedY (Sum.inl i)).1]
          exact (hBase.2.2 i).1
        simpa [seqJoint, kB] using hstep
    have hocc₂ : seqJoint b₂ cB₂ kB = seqJoint b₂ c₂ k := by
      cases k with
      | inl i => rfl
      | inr i =>
        have hstep : cB₂ (Sum.inl (Sum.inl (Sum.inl i))) = c₂ i := by
          unfold cB₂
          rw [(hembedB (Sum.inl (Sum.inl i))).2]
          rw [(hembedY (Sum.inl i)).2]
          exact (hBase.2.2 i).2
        simpa [seqJoint, kB] using hstep
    let hs' : S.specified (seqJoint b cB kB).1 j :=
      (congrArg Sigma.fst hocc).symm ▸ hs
    refine ⟨Sum.inr ⟨kB, ⟨j, hs'⟩⟩, ?_, ?_⟩
    · have hY :=
        occurrence_edge_eq (sys := W.asSystem _ Y) hocc.symm hs hs'
      simp only [seqJoint]
      unfold edgeY
      exact congrArg
        (fun z : ((W.asSystem _ Y).obj j).carrier =>
          (⟨j, z⟩ : Occurrence K S (W.asSystem _ Y))) hY.symm
    · have hs₂ : S.specified (seqJoint b₂ c₂ k).1 j := hv ▸ hs
      have hs₂' : S.specified (seqJoint b₂ cB₂ kB).1 j :=
        (congrArg Sigma.fst hocc₂).symm ▸ hs₂
      have hY₂ :=
        occurrence_edge_eq (sys := W.asSystem _ Y₂) hocc₂.symm hs₂ hs₂'
      have hspec : (hvtx kB ▸ hs') = hs₂' := Subsingleton.elim _ _
      simp only [seqJoint]
      unfold edgeY₂
      rw [hspec]
      exact congrArg
        (fun z : ((W.asSystem _ Y₂).obj j).carrier =>
          (⟨j, z⟩ : Occurrence K S (W.asSystem _ Y₂))) hY₂.symm

end
end AEC
end

/-! ### From infra_75_walk -/
section
/-!
Images of a matched list under a finite chain of specified arrows stay matched. Each arrow of
the chain commutes with the amalgam, so the whole chain does.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal Classical

/-- A finite chain of specified arrows from `v` to `w`. -/
inductive ArrowWalk (S : SystemShape.{u}) : S.Vertex → S.Vertex → Type u where
  | nil {v : S.Vertex} : ArrowWalk S v v
  | cons {v w u : S.Vertex} (h : S.specified v w) (rest : ArrowWalk S w u) : ArrowWalk S v u

def walkImage {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (Y : SystemObject K S) {v w : S.Vertex} :
    ArrowWalk S v w → (Y.obj v).carrier → (Y.obj w).carrier
  | .nil, x => x
  | .cons h rest, x => walkImage Y rest (Y.edge h x)

theorem walkImage_arrow {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {Y Z : SystemObject K S} (f : SystemArrow K S Y Z)
    {v w : S.Vertex} (p : ArrowWalk S v w) (x : (Y.obj v).carrier) :
    f.onVertex w (walkImage Y p x) = walkImage Z p (f.onVertex v x) := by
  induction p with
  | nil => rfl
  | cons h rest ih =>
    have hcomm := DFunLike.congr_fun (f.comm h) x
    simp only [Language.Embedding.comp_apply, walkImage] at hcomm ih ⊢
    rw [ih]
    exact congrArg (walkImage Z rest) hcomm

/-- `o` is the image of a current entry under a finite chain of specified arrows. -/
def IsWalkOfMatch {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (Y : SystemObject K S) {idx : Type u}
    (full : idx → Occurrence K S Y) (o : Occurrence K S Y) : Prop :=
  ∃ k : idx, ∃ w : S.Vertex, ∃ p : ArrowWalk S (full k).1 w,
    o = ⟨w, walkImage Y p (full k).2⟩

theorem onVertex_cast {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {Y Z : SystemObject K S} (f : SystemArrow K S Y Z)
    {v v₂ : S.Vertex} (hv : v = v₂) (z : (Y.obj v₂).carrier) :
    f.onVertex v (cast (congrArg (fun u => (Y.obj u).carrier) hv.symm) z) =
      cast (congrArg (fun u => (Z.obj u).carrier) hv.symm) (f.onVertex v₂ z) := by
  cases hv
  rfl

theorem infra_75_forth_walk {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X Y Y₂ : W.Object μ hμ}
    (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (hincl : W.permitted (X := X) (Y := Y) incl)
    (incl₂ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y₂))
    (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
    {bIdx : Type u}
    (b : bIdx → Occurrence K S (W.asSystem hμ Y))
    (b₂ : bIdx → Occurrence K S (W.asSystem hμ Y₂))
    {ι : Type u} (c : ι → Occurrence K S (W.asSystem hμ Y))
    (c₂ : ι → Occurrence K S (W.asSystem hμ Y₂))
    {κ : Type u} (d : κ → Occurrence K S (W.asSystem hμ Y))
    (hwalk : ∀ i, IsWalkOfMatch (W.asSystem hμ Y) (seqJoint b c) (d i))
    (hmatch : SameGaloisType (asTuple incl hincl (seqJoint b c))
      (asTuple incl₂ hincl₂ (seqJoint b₂ c₂)) (Equiv.refl _) (Equiv.refl _)) :
    ∃ e : κ → Occurrence K S (W.asSystem hμ Y₂),
      SameGaloisType (asTuple incl hincl (seqJoint b (seqJoint c d)))
        (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ e)))
        (Equiv.refl _) (Equiv.refl _) := by
  classical
  rcases hmatch with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩
  let full := seqJoint b c
  let full₂ := seqJoint b₂ c₂
  let pack := (⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩ :
    SameGaloisType (asTuple incl hincl full) (asTuple incl₂ hincl₂ full₂)
      (Equiv.refl _) (Equiv.refl _))
  let hvtx : ∀ k, (full k).1 = (full₂ k).1 :=
    sameGalois_vertex incl hincl incl₂ hincl₂ full full₂ pack
  let Ys := W.asSystem hμ Y
  let Y₂s := W.asSystem hμ Y₂
  let Tops := W.asSystem hρ top
  let kOf := fun i => Classical.choose (hwalk i)
  let wOf := fun i => Classical.choose (Classical.choose_spec (hwalk i))
  let pOf := fun i =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hwalk i)))
  let dR : κ → Occurrence K S Ys :=
    fun i => ⟨wOf i, walkImage Ys (pOf i) (full (kOf i)).2⟩
  let yOf : ∀ i, (Y₂s.obj (full (kOf i)).1).carrier :=
    fun i => cast (congrArg (fun u => (Y₂s.obj u).carrier) (hvtx (kOf i)).symm)
      (full₂ (kOf i)).2
  let e : κ → Occurrence K S Y₂s :=
    fun i => ⟨wOf i, walkImage Y₂s (pOf i) (yOf i)⟩
  have hd : d = dR := by
    funext i
    simpa [dR, kOf, wOf, pOf] using
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hwalk i)))
  have hgoal :
      SameGaloisType (asTuple incl hincl (seqJoint b (seqJoint c dR)))
        (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ e)))
        (Equiv.refl _) (Equiv.refl _) := by
    refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, ?_⟩
    intro t
    cases t with
    | inl i =>
      have hv := hval (Sum.inl i)
      simp only [Equiv.refl_symm] at hv ⊢
      exact hv
    | inr s =>
      cases s with
      | inl i =>
        have hv := hval (Sum.inr i)
        simp only [Equiv.refl_symm] at hv ⊢
        exact hv
      | inr i =>
        unfold asTuple
        simp only [seqJoint, Equiv.refl_symm, Equiv.refl_apply, dR, e]
        have hpt := hval (kOf i)
        dsimp [asTuple] at hpt
        have hv := hvtx (kOf i)
        have hcast : (Tops.obj (full₂ (kOf i)).1).carrier =
            (Tops.obj (full (kOf i)).1).carrier :=
          congrArg (fun u => (Tops.obj u).carrier) hv.symm
        have hstart :
            f1.onVertex (full (kOf i)).1 (full (kOf i)).2 =
              cast hcast (f2.onVertex (full₂ (kOf i)).1 (full₂ (kOf i)).2) := by
          apply eq_of_heq
          exact (Sigma.ext_iff.mp hpt).2.trans (cast_heq hcast _).symm
        have hY :=
          walkImage_arrow (Y := Ys) (Z := Tops) f1 (pOf i) (full (kOf i)).2
        have hY₂ :=
          walkImage_arrow (Y := Y₂s) (Z := Tops) f2 (pOf i) (yOf i)
        have hy :
            f2.onVertex (full (kOf i)).1 (yOf i) =
              cast hcast (f2.onVertex (full₂ (kOf i)).1 (full₂ (kOf i)).2) :=
          onVertex_cast f2 hv (full₂ (kOf i)).2
        have htop :
            walkImage Tops (pOf i) (f1.onVertex (full (kOf i)).1 (full (kOf i)).2) =
              walkImage Tops (pOf i) (f2.onVertex (full (kOf i)).1 (yOf i)) := by
          rw [hstart, hy]
        exact congrArg
          (fun z : (Tops.obj (wOf i)).carrier =>
            (⟨wOf i, z⟩ : Occurrence K S Tops))
          (hY.trans (htop.trans hY₂.symm))
  refine ⟨e, ?_⟩
  rw [hd]
  exact hgoal

theorem infra_75_back_walk {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X Y Y₂ : W.Object μ hμ}
    (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (hincl : W.permitted (X := X) (Y := Y) incl)
    (incl₂ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y₂))
    (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
    {bIdx : Type u}
    (b : bIdx → Occurrence K S (W.asSystem hμ Y))
    (b₂ : bIdx → Occurrence K S (W.asSystem hμ Y₂))
    {ι : Type u} (c : ι → Occurrence K S (W.asSystem hμ Y))
    (c₂ : ι → Occurrence K S (W.asSystem hμ Y₂))
    {κ : Type u} (d : κ → Occurrence K S (W.asSystem hμ Y₂))
    (hwalk : ∀ i, IsWalkOfMatch (W.asSystem hμ Y₂) (seqJoint b₂ c₂) (d i))
    (hmatch : SameGaloisType (asTuple incl hincl (seqJoint b c))
      (asTuple incl₂ hincl₂ (seqJoint b₂ c₂)) (Equiv.refl _) (Equiv.refl _)) :
    ∃ e : κ → Occurrence K S (W.asSystem hμ Y),
      SameGaloisType (asTuple incl hincl (seqJoint b (seqJoint c e)))
        (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ d)))
        (Equiv.refl _) (Equiv.refl _) := by
  classical
  have hsym : SameGaloisType (asTuple incl₂ hincl₂ (seqJoint b₂ c₂))
      (asTuple incl hincl (seqJoint b c)) (Equiv.refl _) (Equiv.refl _) := by
    rcases hmatch with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩
    refine ⟨ρ, hρ, top, f2, f1, hf2, hf1, fun v => (hcomm v).symm, fun i => (hval i).symm⟩
  obtain ⟨e, he⟩ :=
    infra_75_forth_walk W incl₂ hincl₂ incl hincl b₂ b c₂ c d hwalk hsym
  rcases he with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩
  exact ⟨e, ρ, hρ, top, f2, f1, hf2, hf1, fun v => (hcomm v).symm, fun i => (hval i).symm⟩

end
end AEC
end

/-! ### From infra_75_equiv_family_iso -/
section
/-!
# Hole tip `infra_75_equiv_family_iso`

A family of language isomorphisms, one per vertex, coming from a covered chain of partial
matches, is a structural isomorphism of the two systems over the base and fixes the
bounded data, once the family commutes with the specified arrows.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The only recognition of structural isomorphisms needed at the union of the
back-and-forth: the bijection commutes with two permitted inclusions of the same base. -/
def RecognizesIsoOverBase {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) : Prop :=
  ∀ {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X Y Z : W.Object μ hμ}
    (i : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (j : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Z))
    (f : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hμ Z)),
    W.permitted X Y i → W.permitted X Z j → SystemArrow.comp i f = j →
    (∀ v, Function.Bijective (f.onVertex v)) → W.IsStructIso Y Z f



end
end AEC
end

/-! ### From infra_75_match_schedule -/
section
/-!
Choose increasing bounded lists cₙ, n < ω, exhausting the two objects; include b, the prescribed initial data, and exhaustions of every vertex by smaller strong submodels. The construction therefore continues in both directions and its union is an onto structural isomorphism.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal Classical

/-- Cast an edge across an equality of its source vertex. -/
theorem edge_cast {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {sys : SystemObject K S} {o : Occurrence K S sys} {i j : S.Vertex}
    (hk : o.1 = i) (hs : S.specified i j) :
    sys.edge hs (cast (congrArg (fun w => (sys.obj w).carrier) hk) o.2) =
      sys.edge (hk.symm ▸ hs) o.2 := by
  rcases o with ⟨v, x⟩
  dsimp at hk
  cases hk
  exact congrArg (fun h => sys.edge h x) (Subsingleton.elim _ _)

/-- Cast an edge on the second object across the vertex identification and the target vertex. -/
theorem edge_cast₂ {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {sys₂ : SystemObject K S} {v v₂ i j : S.Vertex} {y : (sys₂.obj v₂).carrier}
    (hv : v = v₂) (hk : v = i) (hs : S.specified i j) :
    sys₂.edge hs
        (cast (congrArg (fun w => (sys₂.obj w).carrier) (hv.symm.trans hk)) y) =
      sys₂.edge (hv ▸ (hk.symm ▸ hs)) y := by
  cases hk
  cases hv
  exact congrArg (fun h => sys₂.edge h y) (Subsingleton.elim _ _)

/-- One finite stage of a match schedule. -/
structure ScheduleRow {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible)
    {X Y Y₂ : W.Object μ hμ}
    (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (hincl : W.permitted (X := X) (Y := Y) incl)
    (incl₂ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y₂))
    (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
    {bIdx : Type u}
    (b : bIdx → Occurrence K S (W.asSystem hμ Y))
    (b₂ : bIdx → Occurrence K S (W.asSystem hμ Y₂)) where
  ι : Type u
  c : ι → Occurrence K S (W.asSystem hμ Y)
  c₂ : ι → Occurrence K S (W.asSystem hμ Y₂)
  cardι : #ι < μ
  gal : SameGaloisType (asTuple incl hincl (seqJoint b c))
    (asTuple incl₂ hincl₂ (seqJoint b₂ c₂)) (Equiv.refl _) (Equiv.refl _)

/-- What one stage adds to the previous list. -/
structure StageStep {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible)
    {X Y Y₂ : W.Object μ hμ}
    (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (hincl : W.permitted (X := X) (Y := Y) incl)
    (incl₂ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y₂))
    (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
    {bIdx : Type u}
    (b : bIdx → Occurrence K S (W.asSystem hμ Y))
    (b₂ : bIdx → Occurrence K S (W.asSystem hμ Y₂))
    (prev next : ScheduleRow W hμ incl hincl incl₂ hincl₂ b b₂)
    {κX κY κ₂ : Type u}
    (p : κX → Occurrence K S (W.asSystem hμ X))
    (d : κY → Occurrence K S (W.asSystem hμ Y))
    (d₂ : κ₂ → Occurrence K S (W.asSystem hμ Y₂)) where
  embed : prev.ι → next.ι
  embed_c : ∀ i, next.c (embed i) = prev.c i
  embed_c₂ : ∀ i, next.c₂ (embed i) = prev.c₂ i
  hitX : ∀ i, ∃ j,
    next.c j = ⟨(p i).1, incl.onVertex (p i).1 (p i).2⟩ ∧
    next.c₂ j = ⟨(p i).1, incl₂.onVertex (p i).1 (p i).2⟩
  hitY : ∀ i, ∃ j, next.c j = d i
  hitY₂ : ∀ i, ∃ j, next.c₂ j = d₂ i
  hitE : ∀ (k : bIdx ⊕ prev.ι) {j : S.Vertex}
      (hs : S.specified (seqJoint b prev.c k).1 j),
      ∃ t,
        next.c t = ⟨j, (W.asSystem hμ Y).edge hs (seqJoint b prev.c k).2⟩ ∧
        next.c₂ t = ⟨j, (W.asSystem hμ Y₂).edge
          ((sameGalois_vertex incl hincl incl₂ hincl₂ (seqJoint b prev.c) (seqJoint b₂ prev.c₂)
            prev.gal k) ▸ hs)
          (seqJoint b₂ prev.c₂ k).2⟩

theorem infra_75_match_schedule {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (_hW : IsWorkingPackage W)
    (T : Set Cardinal.{u}) (hT : EligibleSubclass W.eligible T)
    (hcof : ∀ μ, μ ∈ T → Ordinal.cof μ.ord = ℵ₀)
    (hforth : ForthStep W T hT) (hback : BackStep W T hT)
    {μ : Cardinal.{u}} (hμT : μ ∈ T)
    {X Y Y₂ : W.Object μ (EligibleSubclass.mem_source hT hμT)}
    (incl : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (hincl : W.permitted (X := X) (Y := Y) incl)
    (incl₂ : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y₂))
    (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
    {bIdx : Type u}
    (b : bIdx → Occurrence K S (W.asSystem _ Y))
    (b₂ : bIdx → Occurrence K S (W.asSystem _ Y₂))
    (_hb : #bIdx < μ)
    (hAll : AllDominated incl hincl bIdx b)
    (hAll₂ : AllDominated incl₂ hincl₂ bIdx b₂)
    (hGal : SameGaloisType (asTuple incl hincl b) (asTuple incl₂ hincl₂ b₂)
      (Equiv.refl bIdx) (Equiv.refl bIdx)) :
    Nonempty (MatchSchedule W incl hincl incl₂ hincl₂ b b₂) := by
  let hμ : μ ∈ W.eligible := EligibleSubclass.mem_source hT hμT
  have hinf : ℵ₀ ≤ μ := W.eligible_infinite μ hμ
  have hcofμ : Ordinal.cof μ.ord = ℵ₀ := hcof μ hμT
  have hOccX : #(Occurrence K S (W.asSystem hμ X)) ≤ μ :=
    infra_75_occ_le W hμ hinf X
  have hOccY : #(Occurrence K S (W.asSystem hμ Y)) ≤ μ :=
    infra_75_occ_le W hμ hinf Y
  have hOccY₂ : #(Occurrence K S (W.asSystem hμ Y₂)) ≤ μ :=
    infra_75_occ_le W hμ hinf Y₂
  obtain ⟨AX, hAXcard, _, hAXcov⟩ := infra_75_exhaust hOccX hinf hcofμ
  obtain ⟨AY, hAYcard, _, hAYcov⟩ := infra_75_exhaust hOccY hinf hcofμ
  obtain ⟨AY₂, hAY₂card, _, hAY₂cov⟩ := infra_75_exhaust hOccY₂ hinf hcofμ
  let c0 : PEmpty.{u + 1} → Occurrence K S (W.asSystem hμ Y) :=
    fun i => IsEmpty.elim inferInstance i
  let c0₂ : PEmpty.{u + 1} → Occurrence K S (W.asSystem hμ Y₂) :=
    fun i => IsEmpty.elim inferInstance i
  have hgal0 :=
    sameGalois_pad_empty W incl hincl incl₂ hincl₂ b b₂ hGal (κ := PEmpty.{u + 1})
  have hcard0 : #(PEmpty.{u + 1}) < μ := by
    have h0 : #(PEmpty.{u + 1}) = 0 := Cardinal.mk_eq_zero_iff.mpr inferInstance
    simpa [h0] using (Cardinal.aleph0_pos.trans_le hinf)
  let start : ScheduleRow W hμ incl hincl incl₂ hincl₂ b b₂ :=
    { ι := PEmpty.{u + 1}, c := c0, c₂ := c0₂, cardι := hcard0, gal := hgal0 }
  have build (prev : ScheduleRow W hμ incl hincl incl₂ hincl₂ b b₂) (n : ℕ) :
      ∃ next : ScheduleRow W hμ incl hincl incl₂ hincl₂ b b₂,
        Nonempty (StageStep W hμ incl hincl incl₂ hincl₂ b b₂ prev next
          (fun i : ↥(AX n) => (i : Occurrence K S (W.asSystem hμ X)))
          (fun i : ↥(AY n) => (i : Occurrence K S (W.asSystem hμ Y)))
          (fun i : ↥(AY₂ n) => (i : Occurrence K S (W.asSystem hμ Y₂)))) := by
    have hstage :=
      infra_75_one_stage W T hT hforth hback hμT hinf incl hincl incl₂ hincl₂ b b₂ _hb
        hAll hAll₂ hGal prev.c prev.c₂ prev.cardι prev.gal
        (fun i : ↥(AX n) => (i : Occurrence K S (W.asSystem hμ X))) (hAXcard n)
        (fun i : ↥(AY n) => (i : Occurrence K S (W.asSystem hμ Y))) (hAYcard n)
        (fun i : ↥(AY₂ n) => (i : Occurrence K S (W.asSystem hμ Y₂))) (hAY₂card n)
    obtain ⟨ι', c', c₂', hcard, hgal, embed, hembed, hX, hY, hY₂, hE⟩ := hstage
    refine ⟨⟨ι', c', c₂', hcard, hgal⟩, ⟨embed, ?_, ?_, hX, hY, hY₂, hE⟩⟩
    · intro i
      exact (hembed i).1
    · intro i
      exact (hembed i).2
  let stages : ℕ → ScheduleRow W hμ incl hincl incl₂ hincl₂ b b₂ :=
    Nat.rec start (fun n prev => Classical.choose (build prev n))
  have stages_succ (n : ℕ) :
      stages (n + 1) = Classical.choose (build (stages n) n) := by
    simp [stages, Nat.rec_add_one]
  have spec (n : ℕ) : Nonempty (StageStep W hμ incl hincl incl₂ hincl₂ b b₂
      (stages n) (stages (n + 1))
      (fun i : ↥(AX n) => (i : Occurrence K S (W.asSystem hμ X)))
      (fun i : ↥(AY n) => (i : Occurrence K S (W.asSystem hμ Y)))
      (fun i : ↥(AY₂ n) => (i : Occurrence K S (W.asSystem hμ Y₂)))) := by
    have h := Classical.choose_spec (build (stages n) n)
    rw [← stages_succ n] at h
    exact h
  let link (n : ℕ) := Classical.choice (spec n)
  refine ⟨{
    γ := fun n => (stages n).ι
    c := fun n => (stages n).c
    c₂ := fun n => (stages n).c₂
    preserve := ?_
    gal := fun n => (stages n).gal
    coverY := ?_
    coverY₂ := ?_
    coverX := ?_
    edge := ?_
  }⟩
  · intro n k
    cases k with
    | inl i =>
      refine ⟨Sum.inl i, ?_, ?_⟩
      · rfl
      · rfl
    | inr i =>
      refine ⟨Sum.inr ((link n).embed i), ?_, ?_⟩
      · simp [seqJoint, (link n).embed_c]
      · simp [seqJoint, (link n).embed_c₂]
  · intro o
    obtain ⟨n, hn⟩ := hAYcov o
    obtain ⟨j, hj⟩ := (link n).hitY ⟨o, hn⟩
    refine ⟨n + 1, Sum.inr j, ?_⟩
    simpa [seqJoint] using hj
  · intro o
    obtain ⟨n, hn⟩ := hAY₂cov o
    obtain ⟨j, hj⟩ := (link n).hitY₂ ⟨o, hn⟩
    refine ⟨n + 1, Sum.inr j, ?_⟩
    simpa [seqJoint] using hj
  · intro v x
    obtain ⟨n, hn⟩ := hAXcov ⟨v, x⟩
    obtain ⟨j, hj, hj₂⟩ := (link n).hitX ⟨⟨v, x⟩, hn⟩
    refine ⟨n + 1, Sum.inr j, ?_, ?_⟩
    · simpa [seqJoint] using hj
    · simpa [seqJoint] using hj₂
  · intro n k i j hs hk
    have hs0 : S.specified (seqJoint b ((stages n).c) k).1 j := hk.symm ▸ hs
    obtain ⟨t, ht, ht₂⟩ := (link n).hitE k hs0
    refine ⟨Sum.inr t, ?_, ?_⟩
    · have hcast :=
        edge_cast (sys := W.asSystem hμ Y) (o := seqJoint b ((stages n).c) k) hk hs
      simp only [seqJoint] at ht ⊢
      rw [ht]
      exact congrArg
        (fun z : ((W.asSystem hμ Y).obj j).carrier =>
          (⟨j, z⟩ : Occurrence K S (W.asSystem hμ Y))) hcast.symm
    · have hv :=
        sameGalois_vertex incl hincl incl₂ hincl₂
          (seqJoint b ((stages n).c)) (seqJoint b₂ ((stages n).c₂)) (stages n).gal k
      have hcast :=
        edge_cast₂ (sys₂ := W.asSystem hμ Y₂)
          (v := (seqJoint b ((stages n).c) k).1)
          (v₂ := (seqJoint b₂ ((stages n).c₂) k).1)
          (y := (seqJoint b₂ ((stages n).c₂) k).2) hv hk hs
      simp only [seqJoint] at ht₂ ⊢
      rw [ht₂]
      exact congrArg
        (fun z : ((W.asSystem hμ Y₂).obj j).carrier =>
          (⟨j, z⟩ : Occurrence K S (W.asSystem hμ Y₂))) hcast.symm

end
end AEC
end

/-! ### From infra_75_determined -/
section
/-!
A forth or back step whose new points are each either on the base arrow or on a finite chain of
specified arrows from the current match is copied by the other side.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal Classical

theorem infra_75_forth_det {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X Y Y₂ : W.Object μ hμ}
    (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (hincl : W.permitted (X := X) (Y := Y) incl)
    (incl₂ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y₂))
    (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
    {bIdx : Type u}
    (b : bIdx → Occurrence K S (W.asSystem hμ Y))
    (b₂ : bIdx → Occurrence K S (W.asSystem hμ Y₂))
    {ι : Type u} (c : ι → Occurrence K S (W.asSystem hμ Y))
    (c₂ : ι → Occurrence K S (W.asSystem hμ Y₂))
    {κ : Type u} (d : κ → Occurrence K S (W.asSystem hμ Y))
    (hdet : ∀ i, InBaseImage incl (d i) ∨
      IsWalkOfMatch (W.asSystem hμ Y) (seqJoint b c) (d i))
    (hmatch : SameGaloisType (asTuple incl hincl (seqJoint b c))
      (asTuple incl₂ hincl₂ (seqJoint b₂ c₂)) (Equiv.refl _) (Equiv.refl _)) :
    ∃ e : κ → Occurrence K S (W.asSystem hμ Y₂),
      SameGaloisType (asTuple incl hincl (seqJoint b (seqJoint c d)))
        (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ e)))
        (Equiv.refl _) (Equiv.refl _) := by
  classical
  let full := seqJoint b c
  let full₂ := seqJoint b₂ c₂
  let hvtx : ∀ k, (full k).1 = (full₂ k).1 :=
    sameGalois_vertex incl hincl incl₂ hincl₂ full full₂ hmatch
  let Ys := W.asSystem hμ Y
  let Y₂s := W.asSystem hμ Y₂
  let dR : κ → Occurrence K S Ys := fun i =>
    if h : InBaseImage incl (d i) then
      ⟨(d i).1, incl.onVertex (d i).1 (Classical.choose h)⟩
    else
      let hw := Or.resolve_left (hdet i) h
      let k := Classical.choose hw
      let w := Classical.choose (Classical.choose_spec hw)
      let p := Classical.choose (Classical.choose_spec (Classical.choose_spec hw))
      ⟨w, walkImage Ys p (full k).2⟩
  let e : κ → Occurrence K S Y₂s := fun i =>
    if h : InBaseImage incl (d i) then
      ⟨(d i).1, incl₂.onVertex (d i).1 (Classical.choose h)⟩
    else
      let hw := Or.resolve_left (hdet i) h
      let k := Classical.choose hw
      let w := Classical.choose (Classical.choose_spec hw)
      let p := Classical.choose (Classical.choose_spec (Classical.choose_spec hw))
      let y := cast (congrArg (fun u => (Y₂s.obj u).carrier) (hvtx k).symm) (full₂ k).2
      ⟨w, walkImage Y₂s p y⟩
  have hd : d = dR := by
    funext i
    by_cases h : InBaseImage incl (d i)
    · have hdi : d i = ⟨(d i).1, incl.onVertex (d i).1 (Classical.choose h)⟩ := by
        apply Sigma.ext
        · rfl
        · simpa using (Classical.choose_spec h)
      have hdR : dR i = ⟨(d i).1, incl.onVertex (d i).1 (Classical.choose h)⟩ :=
        dite_eq_left h
      exact hdi.trans hdR.symm
    · let hw := Or.resolve_left (hdet i) h
      have hdi := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hw))
      have hdR : dR i =
          ⟨Classical.choose (Classical.choose_spec hw),
            walkImage Ys
              (Classical.choose (Classical.choose_spec (Classical.choose_spec hw)))
              (full (Classical.choose hw)).2⟩ :=
        dite_eq_right h
      exact hdi.trans hdR.symm
  rcases hmatch with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩
  let Tops := W.asSystem hρ top
  refine ⟨e, ?_⟩
  rw [hd]
  refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, ?_⟩
  intro t
  cases t with
  | inl i =>
    have hv := hval (Sum.inl i)
    simp only [Equiv.refl_symm] at hv ⊢
    exact hv
  | inr s =>
    cases s with
    | inl i =>
      have hv := hval (Sum.inr i)
      simp only [Equiv.refl_symm] at hv ⊢
      exact hv
    | inr i =>
      unfold asTuple
      simp only [seqJoint, Equiv.refl_symm, Equiv.refl_apply]
      let push (o : Occurrence K S Ys) : Occurrence K S Tops :=
        ⟨o.1, f1.onVertex o.1 o.2⟩
      let push₂ (o : Occurrence K S Y₂s) : Occurrence K S Tops :=
        ⟨o.1, f2.onVertex o.1 o.2⟩
      by_cases h : InBaseImage incl (d i)
      · have hdR : dR i = ⟨(d i).1, incl.onVertex (d i).1 (Classical.choose h)⟩ :=
          dite_eq_left h
        have he : e i = ⟨(d i).1, incl₂.onVertex (d i).1 (Classical.choose h)⟩ :=
          dite_eq_left h
        have hface :=
          congrFun (congrArg DFunLike.coe (hcomm (d i).1)) (Classical.choose h)
        have hpush := congrArg
          (fun z : (Tops.obj (d i).1).carrier =>
            (⟨(d i).1, z⟩ : Occurrence K S Tops)) hface
        exact (congrArg push hdR).trans (hpush.trans (congrArg push₂ he).symm)
      · let hw := Or.resolve_left (hdet i) h
        let k := Classical.choose hw
        let w := Classical.choose (Classical.choose_spec hw)
        let p := Classical.choose (Classical.choose_spec (Classical.choose_spec hw))
        let y := cast (congrArg (fun u => (Y₂s.obj u).carrier) (hvtx k).symm) (full₂ k).2
        have hdR : dR i = ⟨w, walkImage Ys p (full k).2⟩ := dite_eq_right h
        have he : e i = ⟨w, walkImage Y₂s p y⟩ := dite_eq_right h
        have hpt := hval k
        dsimp [asTuple] at hpt
        have hv := hvtx k
        have hcast : (Tops.obj (full₂ k).1).carrier = (Tops.obj (full k).1).carrier :=
          congrArg (fun u => (Tops.obj u).carrier) hv.symm
        have hstart :
            f1.onVertex (full k).1 (full k).2 =
              cast hcast (f2.onVertex (full₂ k).1 (full₂ k).2) := by
          apply eq_of_heq
          exact (Sigma.ext_iff.mp hpt).2.trans (cast_heq hcast _).symm
        have hY := walkImage_arrow (Y := Ys) (Z := Tops) f1 p (full k).2
        have hY₂ := walkImage_arrow (Y := Y₂s) (Z := Tops) f2 p y
        have hy :
            f2.onVertex (full k).1 y =
              cast hcast (f2.onVertex (full₂ k).1 (full₂ k).2) :=
          onVertex_cast f2 hv (full₂ k).2
        have htop :
            walkImage Tops p (f1.onVertex (full k).1 (full k).2) =
              walkImage Tops p (f2.onVertex (full k).1 y) := by
          rw [hstart, hy]
        have hpush := congrArg
          (fun z : (Tops.obj w).carrier => (⟨w, z⟩ : Occurrence K S Tops))
          (hY.trans (htop.trans hY₂.symm))
        exact (congrArg push hdR).trans (hpush.trans (congrArg push₂ he).symm)

theorem infra_75_back_det {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X Y Y₂ : W.Object μ hμ}
    (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (hincl : W.permitted (X := X) (Y := Y) incl)
    (incl₂ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y₂))
    (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
    {bIdx : Type u}
    (b : bIdx → Occurrence K S (W.asSystem hμ Y))
    (b₂ : bIdx → Occurrence K S (W.asSystem hμ Y₂))
    {ι : Type u} (c : ι → Occurrence K S (W.asSystem hμ Y))
    (c₂ : ι → Occurrence K S (W.asSystem hμ Y₂))
    {κ : Type u} (d : κ → Occurrence K S (W.asSystem hμ Y₂))
    (hdet : ∀ i, InBaseImage incl₂ (d i) ∨
      IsWalkOfMatch (W.asSystem hμ Y₂) (seqJoint b₂ c₂) (d i))
    (hmatch : SameGaloisType (asTuple incl hincl (seqJoint b c))
      (asTuple incl₂ hincl₂ (seqJoint b₂ c₂)) (Equiv.refl _) (Equiv.refl _)) :
    ∃ e : κ → Occurrence K S (W.asSystem hμ Y),
      SameGaloisType (asTuple incl hincl (seqJoint b (seqJoint c e)))
        (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ d)))
        (Equiv.refl _) (Equiv.refl _) := by
  classical
  have hsym : SameGaloisType (asTuple incl₂ hincl₂ (seqJoint b₂ c₂))
      (asTuple incl hincl (seqJoint b c)) (Equiv.refl _) (Equiv.refl _) := by
    rcases hmatch with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩
    refine ⟨ρ, hρ, top, f2, f1, hf2, hf1, fun v => (hcomm v).symm, fun i => (hval i).symm⟩
  obtain ⟨e, he⟩ :=
    infra_75_forth_det W incl₂ hincl₂ incl hincl b₂ b c₂ c d hdet hsym
  rcases he with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩
  exact ⟨e, ρ, hρ, top, f2, f1, hf2, hf1, fun v => (hcomm v).symm, fun i => (hval i).symm⟩

end
end AEC
end

/-! ### From infra_75_forth_freshpoint -/
section
/-!
Extend a matched list by a nonempty list containing a point that lies neither on the base arrow
nor on any finite chain of specified arrows from the current match.

`Y` is all-dominated over `X + b`, so the joint of `b` with the new points is isolated relative
to `b`. The current match gives the same diagram for the old points over the isolating
parameters. Saturation realizes that extended diagram inside `Y₂`, and isolation supplies the
Galois type.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- `SameGaloisType` gives equality of the aligned type-joints over any bounded parameter list.
A vertex supplies the comparison of host levels with the amalgam (`vertex_card`). -/
theorem diagramEq_typeJoint_of_sameGalois
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} (W : WorkingScheme K S)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {base : W.Object μ hμ}
    {t1 t2 : GaloisTypeRep K S W hμ base} {ι : Type u}
    {e1 : t1.idx ≃ ι} {e2 : t2.idx ≃ ι}
    (v : S.Vertex) (h : SameGaloisType t1 t2 e1 e2)
    {β : Type u} (Z : β → Occurrence K S (W.asSystem hμ base))
    (h1 : #(ι ⊕ β) < t1.ν) (h2 : #(ι ⊕ β) < t2.ν) :
    W.DiagramEq (X := t1.host) (Y := t2.host)
      (alignJoint e1 (typeJoint (p := t1) Z))
      (alignJoint e2 (typeJoint (p := t2) Z)) := by
  obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩ := h
  have hρ1 : t1.ν ≤ ρ := by
    have a := W.vertex_card t1.hν t1.host v
    have b := W.vertex_card hρ top v
    rw [← a, ← b]
    exact Cardinal.mk_le_of_injective (f1.onVertex v).injective
  have hρ2 : t2.ν ≤ ρ := by
    have a := W.vertex_card t2.hν t2.host v
    have b := W.vertex_card hρ top v
    rw [← a, ← b]
    exact Cardinal.mk_le_of_injective (f2.onVertex v).injective
  let xs1 := alignJoint e1 (typeJoint (p := t1) Z)
  let xs2 := alignJoint e2 (typeJoint (p := t2) Z)
  have d1 := W.diagram_preserved t1.host top f1 hf1 xs1 h1 (h1.trans_le hρ1)
  have d2 := W.diagram_preserved t2.host top f2 hf2 xs2 h2 (h2.trans_le hρ2)
  have himg : ∀ s,
      (⟨(xs1 s).1, f1.onVertex (xs1 s).1 (xs1 s).2⟩ :
        Occurrence K S (W.asSystem hρ top)) =
      ⟨(xs2 s).1, f2.onVertex (xs2 s).1 (xs2 s).2⟩ := by
    intro s
    cases s with
    | inl i =>
      dsimp [xs1, xs2, alignJoint, typeJoint]
      exact hval i
    | inr b =>
      have hc := DFunLike.congr_fun (hcomm (Z b).1) (Z b).2
      simp only [Language.Embedding.comp_apply] at hc
      dsimp [xs1, xs2, alignJoint, typeJoint]
      apply Sigma.ext
      · rfl
      · exact heq_of_eq hc
  have d2' : W.DiagramEq (X := t2.host) (Y := top) xs2
      (fun s => ⟨(xs1 s).1, f1.onVertex (xs1 s).1 (xs1 s).2⟩) := by
    have hfun :
        (fun s => (⟨(xs2 s).1, f2.onVertex (xs2 s).1 (xs2 s).2⟩ :
          Occurrence K S (W.asSystem hρ top))) =
        fun s => (⟨(xs1 s).1, f1.onVertex (xs1 s).1 (xs1 s).2⟩ :
          Occurrence K S (W.asSystem hρ top)) :=
      funext fun s => (himg s).symm
    rw [hfun] at d2
    exact d2
  exact W.diagram_trans t1.host top t2.host xs1 _ xs2 d1 (W.diagram_symm t2.host top xs2 _ d2')

/-- A diagram realized in any object, extending a bounded list, is realized inside the object
that carries the list. Saturation produces an extension; homogeneity pulls the new points back. -/
theorem realize_extension_in_object
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} (W : WorkingScheme K S)
    (hW : IsWorkingPackage W)
    {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {α β : Type u} (X : W.Object μ hμ) (Y : W.Object ν hν)
    (xs : α → Occurrence K S (W.asSystem hμ X))
    (base : α → Occurrence K S (W.asSystem hν Y))
    (ext : α ⊕ β → Occurrence K S (W.asSystem hν Y))
    (hα : #α < μ) (hβ : #β < μ)
    (hext : ∀ i, ext (Sum.inl i) = base i)
    (hdiag : W.DiagramEq (X := X) (Y := Y) xs base) :
    ∃ zs : α ⊕ β → Occurrence K S (W.asSystem hμ X),
      (∀ i, zs (Sum.inl i) = xs i) ∧ W.DiagramEq (X := X) (Y := Y) zs ext := by
  classical
  have hsum : #(α ⊕ β) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite μ hμ) hα hβ
  obtain ⟨Z, f, zs, hf, hzs1, hzs2⟩ :=
    hW.2.2.1.saturated X Y xs base ext hα hβ hext hdiag
  have hd1 := W.diagram_preserved X Z f hf xs hα hα
  obtain ⟨θ, hθ, hθx⟩ := (W.diagram_iso X Z xs _ hα).1 hd1
  have hbij := W.isStructIso_bijective X Z θ hθ
  choose x hx using fun j : α ⊕ β => (hbij (zs j).1).2 (zs j).2
  let zs' : α ⊕ β → Occurrence K S (W.asSystem hμ X) := fun j => ⟨(zs j).1, x j⟩
  refine ⟨zs', fun i => ?_, ?_⟩
  · have key : ∀ (a : Occurrence K S (W.asSystem hμ Z))
        (y : ((W.asSystem hμ X).obj a.1).carrier) (b : Occurrence K S (W.asSystem hμ X)),
        a = ⟨b.1, θ.onVertex b.1 b.2⟩ → θ.onVertex a.1 y = a.2 →
          (⟨a.1, y⟩ : Occurrence K S (W.asSystem hμ X)) = b := by
      rintro ⟨v, a2⟩ y ⟨v', b2⟩ h hy
      simp only [Sigma.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      have h' := eq_of_heq h
      subst h'
      exact congrArg (Sigma.mk v) ((hbij v).1 hy)
    exact key (zs (Sum.inl i)) (x (Sum.inl i)) (xs i) ((hzs1 i).trans (hθx i)) (hx _)
  · have h6 : W.DiagramEq (X := X) (Y := Z) zs' zs :=
      (W.diagram_iso X Z zs' zs hsum).2
        ⟨θ, hθ, fun j => Sigma.ext rfl (heq_of_eq (hx j).symm)⟩
    exact W.diagram_trans X Z Y zs' zs ext h6 hzs2

/-- Reassociate `(b ⊕ (ι ⊕ κ)) ⊕ ζ` as `((b ⊕ ι) ⊕ ζ) ⊕ κ`, so the new points are the last summand. -/
def forthFreshAssoc {bIdx ι κ ζ : Type u} :
    (bIdx ⊕ (ι ⊕ κ)) ⊕ ζ ≃ ((bIdx ⊕ ι) ⊕ ζ) ⊕ κ where
  toFun
    | Sum.inl (Sum.inl b) => Sum.inl (Sum.inl (Sum.inl b))
    | Sum.inl (Sum.inr (Sum.inl i)) => Sum.inl (Sum.inl (Sum.inr i))
    | Sum.inl (Sum.inr (Sum.inr k)) => Sum.inr k
    | Sum.inr z => Sum.inl (Sum.inr z)
  invFun
    | Sum.inl (Sum.inl (Sum.inl b)) => Sum.inl (Sum.inl b)
    | Sum.inl (Sum.inl (Sum.inr i)) => Sum.inl (Sum.inr (Sum.inl i))
    | Sum.inl (Sum.inr z) => Sum.inr z
    | Sum.inr k => Sum.inl (Sum.inr (Sum.inr k))
  left_inv := by
    intro t
    cases t with
    | inl x =>
      cases x with
      | inl _ => rfl
      | inr y =>
        cases y with
        | inl _ => rfl
        | inr _ => rfl
    | inr _ => rfl
  right_inv := by
    intro t
    cases t with
    | inl x =>
      cases x with
      | inl y =>
        cases y with
        | inl _ => rfl
        | inr _ => rfl
      | inr _ => rfl
    | inr _ => rfl

theorem infra_75_forth_freshpoint {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ hE : EligibleSubclass R T,
      ∀ μ (hμ : μ ∈ T)
        {X Y Y₂ : W.Object μ ((EligibleSubclass.trans hE hR).1 hμ)}
        (incl : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
        (hincl : W.permitted (X := X) (Y := Y) incl)
        (incl₂ : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y₂))
        (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
        {bIdx : Type u}
        (b : bIdx → Occurrence K S (W.asSystem _ Y))
        (b₂ : bIdx → Occurrence K S (W.asSystem _ Y₂))
        (hb : #bIdx < μ)
        (hAll : AllDominated incl hincl bIdx b)
        (hAll₂ : AllDominated incl₂ hincl₂ bIdx b₂)
        (hGal : SameGaloisType (asTuple incl hincl b) (asTuple incl₂ hincl₂ b₂)
          (Equiv.refl bIdx) (Equiv.refl bIdx))
        {ι : Type u} (c : ι → Occurrence K S (W.asSystem _ Y))
        (c₂ : ι → Occurrence K S (W.asSystem _ Y₂))
        {κ : Type u} (d : κ → Occurrence K S (W.asSystem _ Y)),
        #ι < μ → #κ < μ → Nonempty κ →
        (¬ ∀ i, InBaseImage incl (d i) ∨
          IsWalkOfMatch (W.asSystem _ Y) (seqJoint b c) (d i)) →
        SameGaloisType (asTuple incl hincl (seqJoint b c))
          (asTuple incl₂ hincl₂ (seqJoint b₂ c₂)) (Equiv.refl _) (Equiv.refl _) →
        ∃ e : κ → Occurrence K S (W.asSystem _ Y₂),
          SameGaloisType (asTuple incl hincl (seqJoint b (seqJoint c d)))
            (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ e)))
            (Equiv.refl _) (Equiv.refl _) := by
  classical
  let hE : EligibleSubclass R R := ⟨fun _ h => h, hR.2.1, hR.2.2⟩
  refine ⟨R, hE, ?_⟩
  intro μ hμ X Y Y₂ incl hincl incl₂ hincl₂ bIdx b b₂ hb hAll _hAll₂ hGal ι c c₂ κ d
    hι hκ hne _hfresh hmatch
  have hμW : μ ∈ W.eligible := (EligibleSubclass.trans hE hR).1 hμ
  have hinf : ℵ₀ ≤ μ := W.eligible_infinite μ hμW
  have hικ : #(ι ⊕ κ) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hinf hι hκ
  have hiso : IsRelativelyIsolated
      (asTuple incl hincl (seqJoint b (seqJoint c d))) (Equiv.refl (bIdx ⊕ (ι ⊕ κ))) :=
    hAll (ι ⊕ κ) (seqJoint c d) hικ
  obtain ⟨ζ, Z, hζ, hfrag⟩ := IsIsolatingFragment.of_relativelyIsolated hiso
  have hvtx : S.Vertex := (d (Classical.choice hne)).1
  have hold : #((bIdx ⊕ ι) ⊕ ζ) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    have hbi : #(bIdx ⊕ ι) < μ := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      exact Cardinal.add_lt_of_lt hinf hb hι
    exact Cardinal.add_lt_of_lt hinf hbi hζ
  let old := asTuple incl hincl (seqJoint b c)
  let old₂ := asTuple incl₂ hincl₂ (seqJoint b₂ c₂)
  have hDeq : W.DiagramEq (X := Y) (Y := Y₂)
      (alignJoint (Equiv.refl (bIdx ⊕ ι)) (typeJoint (p := old) Z))
      (alignJoint (Equiv.refl (bIdx ⊕ ι)) (typeJoint (p := old₂) Z)) :=
    diagramEq_typeJoint_of_sameGalois W hvtx hmatch Z
      (by
        change #((bIdx ⊕ ι) ⊕ ζ) < μ
        exact hold)
      (by
        change #((bIdx ⊕ ι) ⊕ ζ) < μ
        exact hold)
  let pushY : ζ → Occurrence K S (W.asSystem hμW Y) :=
    fun j => ⟨(Z j).1, incl.onVertex (Z j).1 (Z j).2⟩
  let push₂ : ζ → Occurrence K S (W.asSystem hμW Y₂) :=
    fun j => ⟨(Z j).1, incl₂.onVertex (Z j).1 (Z j).2⟩
  let baseY : (bIdx ⊕ ι) ⊕ ζ → Occurrence K S (W.asSystem hμW Y) :=
    seqJoint (seqJoint b c) pushY
  let base₂ : (bIdx ⊕ ι) ⊕ ζ → Occurrence K S (W.asSystem hμW Y₂) :=
    seqJoint (seqJoint b₂ c₂) push₂
  have hBY : alignJoint (Equiv.refl (bIdx ⊕ ι)) (typeJoint (p := old) Z) = baseY := by
    funext t
    cases t with
    | inl i =>
      cases i with
      | inl _ => rfl
      | inr _ => rfl
    | inr _ => rfl
  have hB₂ : alignJoint (Equiv.refl (bIdx ⊕ ι)) (typeJoint (p := old₂) Z) = base₂ := by
    funext t
    cases t with
    | inl i =>
      cases i with
      | inl _ => rfl
      | inr _ => rfl
    | inr _ => rfl
  have hbaseEq : W.DiagramEq (X := Y₂) (Y := Y) base₂ baseY := by
    rw [← hBY, ← hB₂]
    exact W.diagram_symm Y Y₂ _ _ hDeq
  let ext : ((bIdx ⊕ ι) ⊕ ζ) ⊕ κ → Occurrence K S (W.asSystem hμW Y) :=
    seqJoint baseY d
  have hext : ∀ i, ext (Sum.inl i) = baseY i := fun _ => rfl
  obtain ⟨zs, hzs, hDz⟩ :=
    realize_extension_in_object W hW Y₂ Y base₂ baseY ext hold hκ hext hbaseEq
  let e : κ → Occurrence K S (W.asSystem hμW Y₂) := fun k => zs (Sum.inr k)
  let q := asTuple incl hincl (seqJoint b (seqJoint c d))
  let q₂ := asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ e))
  let eA := forthFreshAssoc (bIdx := bIdx) (ι := ι) (κ := κ) (ζ := ζ)
  have hlistY : ∀ t, (typeJoint (p := q) Z) t = ext (eA t) := by
    intro t
    cases t with
    | inl x =>
      cases x with
      | inl _ => rfl
      | inr y =>
        cases y with
        | inl _ => rfl
        | inr _ => rfl
    | inr _ => rfl
  have hlist₂ : ∀ t, (typeJoint (p := q₂) Z) t = zs (eA t) := by
    intro t
    cases t with
    | inl x =>
      cases x with
      | inl b0 =>
        dsimp [q₂, typeJoint, asTuple, seqJoint, eA, forthFreshAssoc]
        exact (hzs (Sum.inl (Sum.inl b0))).symm
      | inr y =>
        cases y with
        | inl i0 =>
          dsimp [q₂, typeJoint, asTuple, seqJoint, eA, forthFreshAssoc]
          exact (hzs (Sum.inl (Sum.inr i0))).symm
        | inr _ => rfl
    | inr j =>
      dsimp [q₂, typeJoint, asTuple, seqJoint, eA, forthFreshAssoc, base₂, push₂]
      exact (hzs (Sum.inr j)).symm
  have hDjoint : W.DiagramEq (X := Y) (Y := Y₂)
      (typeJoint (p := q) Z) (typeJoint (p := q₂) Z) := by
    have hre := (W.diagram_reindex Y Y₂ eA.symm ext zs).mp (W.diagram_symm Y₂ Y zs ext hDz)
    have hL : typeJoint (p := q) Z = fun t => ext (eA t) := funext hlistY
    have hR : typeJoint (p := q₂) Z = fun t => zs (eA t) := funext hlist₂
    exact hL.symm ▸ hR.symm ▸ hre
  have hmarg : SameGaloisType (q.marginal (Equiv.refl _)) (q₂.marginal (Equiv.refl _))
      (Equiv.refl bIdx) (Equiv.refl bIdx) := by
    rcases hGal with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩
    refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, ?_⟩
    intro i
    have hv := hval i
    simp only [asTuple, seqJoint, GaloisTypeRep.marginal, q, q₂, Equiv.refl_symm,
      Equiv.refl_apply] at hv ⊢
    exact hv
  have hAQ : alignJoint (Equiv.refl q.idx) (typeJoint (p := q) Z) =
      typeJoint (p := q) Z := by
    funext t
    cases t <;> simp [alignJoint, Equiv.refl_symm]
  have hAQ₂ : alignJoint (Equiv.refl q₂.idx) (typeJoint (p := q₂) Z) =
      typeJoint (p := q₂) Z := by
    funext t
    cases t <;> simp [alignJoint, Equiv.refl_symm]
  have hDalg : W.DiagramEq (X := q.host) (Y := q₂.host)
      (alignJoint (Equiv.refl q.idx) (typeJoint (p := q) Z))
      (alignJoint (Equiv.refl q₂.idx) (typeJoint (p := q₂) Z)) :=
    hAQ.symm ▸ hAQ₂.symm ▸ hDjoint
  exact ⟨e, hfrag q₂ (Equiv.refl _) rfl hmarg hDalg⟩

end
end AEC
end

/-! ### From infra_75_match_chain -/
section
/-!
# Hole tip `infra_75_match_chain`

A Galois-matched schedule covers both objects, the base arrow, and the bounded data, and
its one-step arrow images make the union a covered chain.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_75_back_freshpoint -/
section
/-!
Extend a matched list from the second object by a nonempty list containing a point that lies
neither on the base arrow nor on any finite chain of specified arrows from the current match.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_75_forth_beyond -/
section
/-!
Extend a matched list by a nonempty list that is not the image of that list under a finite
chain of specified arrows. Points on the base arrow or on such a chain are copied from the
other side. A point that is neither is a separate tip.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_75_baf_union -/
section
/-!
# Hole tip `infra_75_baf_union`

At a level of countable cofinality, alternating the forth and back steps exhausts both
objects. Each vertex of the covered chain is a language isomorphism, and the working-package
criterion assembles those isomorphisms into the system isomorphism.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem CoveredChain.vertexEquiv {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X Y Y₂ : W.Object μ hμ}
    {incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y)}
    {incl₂ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y₂)}
    {bIdx : Type u}
    {b : bIdx → Occurrence K S (W.asSystem hμ Y)}
    {b₂ : bIdx → Occurrence K S (W.asSystem hμ Y₂)}
    (C : CoveredChain W incl incl₂ b b₂) (v : S.Vertex) :
    ∃ e : ((W.asSystem hμ Y).obj v).carrier ≃[K.τ] ((W.asSystem hμ Y₂).obj v).carrier,
      ∀ n (p : ((W.asSystem hμ Y).obj v).carrier × ((W.asSystem hμ Y₂).obj v).carrier),
        p ∈ C.R v n → e p.1 = p.2 :=
  exists_equiv_of_commonDomain_chain (C.R v) (C.mono v) (C.cd v) (C.tot v) (C.surj v)

theorem infra_75_baf_union {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) (hiso : RecognizesIsoOverBase W)
    (T : Set Cardinal.{u}) (hT : EligibleSubclass W.eligible T)
    (hcof : ∀ μ, μ ∈ T → Ordinal.cof μ.ord = ℵ₀)
    (hforth : ForthStep W T hT) (hback : BackStep W T hT) :
    ∀ μ (hμT : μ ∈ T) {X Y : W.Object μ (EligibleSubclass.mem_source hT hμT)}
      (incl : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
      (hincl : W.permitted (X := X) (Y := Y) incl) {bIdx : Type u}
      (b : bIdx → Occurrence K S (W.asSystem _ Y)),
      #bIdx < μ → AllDominated incl hincl bIdx b →
      ∀ (Y₂ : W.Object μ (EligibleSubclass.mem_source hT hμT))
        (incl₂ : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y₂))
        (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
        (b₂ : bIdx → Occurrence K S (W.asSystem _ Y₂)),
        AllDominated incl₂ hincl₂ bIdx b₂ →
        SameGaloisType (asTuple incl hincl b) (asTuple incl₂ hincl₂ b₂)
          (Equiv.refl bIdx) (Equiv.refl bIdx) →
        ∃ φ : SystemArrow K S (W.asSystem _ Y) (W.asSystem _ Y₂),
          W.IsStructIso (X := Y) (Y := Y₂) φ ∧
          SystemArrow.comp incl φ = incl₂ ∧
          ∀ i, φ.mapOcc (b i) = b₂ i := by
  have infra_75_equiv_family_iso {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
      (W : WorkingScheme K S) (_hW : IsWorkingPackage W) (hiso : RecognizesIsoOverBase W)
      {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
      {X Y Y₂ : W.Object μ hμ}
      (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
      (hincl : W.permitted (X := X) (Y := Y) incl)
      (incl₂ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y₂))
      (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
      {bIdx : Type u}
      (b : bIdx → Occurrence K S (W.asSystem hμ Y))
      (b₂ : bIdx → Occurrence K S (W.asSystem hμ Y₂))
      (C : CoveredChain W incl incl₂ b b₂)
      (e : (v : S.Vertex) → ((W.asSystem hμ Y).obj v).carrier ≃[K.τ]
        ((W.asSystem hμ Y₂).obj v).carrier)
      (he : ∀ v n (p : ((W.asSystem hμ Y).obj v).carrier × ((W.asSystem hμ Y₂).obj v).carrier),
        p ∈ C.R v n → e v p.1 = p.2) :
      ∃ φ : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hμ Y₂),
        W.IsStructIso (X := Y) (Y := Y₂) φ ∧
        SystemArrow.comp incl φ = incl₂ ∧
        ∀ i, φ.mapOcc (b i) = b₂ i := by
    have infra_75_equiv_family_commutes {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
        {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
        {X Y Y₂ : W.Object μ hμ}
        (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
        (incl₂ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y₂))
        {bIdx : Type u}
        (b : bIdx → Occurrence K S (W.asSystem hμ Y))
        (b₂ : bIdx → Occurrence K S (W.asSystem hμ Y₂))
        (C : CoveredChain W incl incl₂ b b₂)
        (e : (v : S.Vertex) → ((W.asSystem hμ Y).obj v).carrier ≃[K.τ]
          ((W.asSystem hμ Y₂).obj v).carrier)
        (he : ∀ v n (p : ((W.asSystem hμ Y).obj v).carrier × ((W.asSystem hμ Y₂).obj v).carrier),
          p ∈ C.R v n → e v p.1 = p.2) :
        ∀ {i j} (h : S.specified i j),
          ((e j).toEmbedding).comp ((W.asSystem hμ Y).edge h) =
            ((W.asSystem hμ Y₂).edge h).comp ((e i).toEmbedding) := by
      intro i j h
      ext x
      obtain ⟨n, z, hz⟩ := C.tot i x
      obtain ⟨m, hm⟩ := C.intertwine h x z ⟨n, hz⟩
      have hx : (e i) x = z := by
        simpa using he i n (x, z) hz
      have hy : (e j) ((W.asSystem hμ Y).edge h x) = (W.asSystem hμ Y₂).edge h z := by
        simpa using he j m
          ((W.asSystem hμ Y).edge h x, (W.asSystem hμ Y₂).edge h z) hm
      simp only [Language.Embedding.comp_apply]
      change (e j) ((W.asSystem hμ Y).edge h x) =
        (W.asSystem hμ Y₂).edge h ((e i) x)
      rw [hy, hx]
    have hcomm : ∀ {i j} (h : S.specified i j),
        ((e j).toEmbedding).comp ((W.asSystem hμ Y).edge h) =
          ((W.asSystem hμ Y₂).edge h).comp ((e i).toEmbedding) :=
      infra_75_equiv_family_commutes incl incl₂ b b₂ C e he
    let φ : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hμ Y₂) :=
      { onVertex := fun v => (e v).toEmbedding
        onVertex_strong := fun v => strong_of_equiv K (e v) ((W.asSystem hμ Y).inK v)
        comm := hcomm }
    have hbase : SystemArrow.comp incl φ = incl₂ := by
      apply SystemArrow.ext
      intro v
      ext x
      obtain ⟨n, hn⟩ := C.base v x
      exact he v n (incl.onVertex v x, incl₂.onVertex v x) hn
    refine ⟨φ, hiso incl incl₂ φ hincl hincl₂ hbase (fun v => (e v).bijective), hbase, ?_⟩
    · intro i
      obtain ⟨hvert, n, hmem⟩ := C.mark i
      have happly := he (b i).1 n
        ((b i).2,
          cast (congrArg (fun v => ((W.asSystem hμ Y₂).obj v).carrier) hvert.symm) (b₂ i).2)
        hmem
      have happly' : (e (b i).1) (b i).2 =
          cast (congrArg (fun v => ((W.asSystem hμ Y₂).obj v).carrier) hvert.symm) (b₂ i).2 :=
        happly
      refine Sigma.ext hvert ?_
      change ((e (b i).1) (b i).2) ≍ (b₂ i).2
      rw [happly']
      exact cast_heq _ _
  have infra_75_match_chain {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
      (W : WorkingScheme K S) (_hW : IsWorkingPackage W)
      (T : Set Cardinal.{u}) (hT : EligibleSubclass W.eligible T)
      (hcof : ∀ μ, μ ∈ T → Ordinal.cof μ.ord = ℵ₀)
      (hforth : ForthStep W T hT) (hback : BackStep W T hT)
      {μ : Cardinal.{u}} (hμT : μ ∈ T)
      {X Y Y₂ : W.Object μ (EligibleSubclass.mem_source hT hμT)}
      (incl : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
      (hincl : W.permitted (X := X) (Y := Y) incl)
      (incl₂ : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y₂))
      (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
      {bIdx : Type u}
      (b : bIdx → Occurrence K S (W.asSystem _ Y))
      (b₂ : bIdx → Occurrence K S (W.asSystem _ Y₂))
      (_hb : #bIdx < μ)
      (hAll : AllDominated incl hincl bIdx b)
      (hAll₂ : AllDominated incl₂ hincl₂ bIdx b₂)
      (hGal : SameGaloisType (asTuple incl hincl b) (asTuple incl₂ hincl₂ b₂)
        (Equiv.refl bIdx) (Equiv.refl bIdx)) :
      Nonempty (CoveredChain W (hμ := EligibleSubclass.mem_source hT hμT) incl incl₂ b b₂) := by
    obtain ⟨M⟩ :=
      infra_75_match_schedule W _hW T hT hcof hforth hback hμT incl hincl incl₂ hincl₂ b b₂
        _hb hAll hAll₂ hGal
    exact ⟨M.toCoveredChain⟩
  classical
  intro μ hμT X Y incl hincl bIdx b hb hAll Y₂ incl₂ hincl₂ b₂ hAll₂ hGal
  obtain ⟨C⟩ :=
    infra_75_match_chain W hW T hT hcof hforth hback hμT (X := X) (Y := Y) (Y₂ := Y₂)
      incl hincl incl₂ hincl₂ (bIdx := bIdx) b b₂ hb hAll hAll₂ hGal
  let e : (v : S.Vertex) → ((W.asSystem _ Y).obj v).carrier ≃[K.τ]
      ((W.asSystem _ Y₂).obj v).carrier :=
    fun v => Classical.choose (C.vertexEquiv v)
  have he : ∀ v n (p : ((W.asSystem _ Y).obj v).carrier × ((W.asSystem _ Y₂).obj v).carrier),
      p ∈ C.R v n → e v p.1 = p.2 :=
    fun v => Classical.choose_spec (C.vertexEquiv v)
  exact infra_75_equiv_family_iso W hW hiso incl hincl incl₂ hincl₂ b b₂ C e he

end
end AEC
end

/-! ### From infra_75_back_beyond -/
section
/-!
Extend a matched list from the second object by a nonempty list that is not the image of that
list under a finite chain of specified arrows. Points on the base arrow or on such a chain are
copied from the other side. A point that is neither is a separate tip.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_75_forth_outer -/
section
/-!
Extend a matched list by a nonempty list that is not made of one-step edge images of that list.
A finite chain of those arrows is copied from the other side. A point outside every such chain
is a separate tip.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_75_forth_outer {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ hE : EligibleSubclass R T,
      ∀ μ (hμ : μ ∈ T)
        {X Y Y₂ : W.Object μ ((EligibleSubclass.trans hE hR).1 hμ)}
        (incl : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
        (hincl : W.permitted (X := X) (Y := Y) incl)
        (incl₂ : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y₂))
        (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
        {bIdx : Type u}
        (b : bIdx → Occurrence K S (W.asSystem _ Y))
        (b₂ : bIdx → Occurrence K S (W.asSystem _ Y₂))
        (hb : #bIdx < μ)
        (hAll : AllDominated incl hincl bIdx b)
        (hAll₂ : AllDominated incl₂ hincl₂ bIdx b₂)
        (hGal : SameGaloisType (asTuple incl hincl b) (asTuple incl₂ hincl₂ b₂)
          (Equiv.refl bIdx) (Equiv.refl bIdx))
        {ι : Type u} (c : ι → Occurrence K S (W.asSystem _ Y))
        (c₂ : ι → Occurrence K S (W.asSystem _ Y₂))
        {κ : Type u} (d : κ → Occurrence K S (W.asSystem _ Y)),
        #ι < μ → #κ < μ → Nonempty κ →
        (¬ ∀ i, InBaseImage incl (d i)) →
        (¬ ∀ i, IsEdgeOfMatch (W.asSystem _ Y) (seqJoint b c) (d i)) →
        SameGaloisType (asTuple incl hincl (seqJoint b c))
          (asTuple incl₂ hincl₂ (seqJoint b₂ c₂)) (Equiv.refl _) (Equiv.refl _) →
        ∃ e : κ → Occurrence K S (W.asSystem _ Y₂),
          SameGaloisType (asTuple incl hincl (seqJoint b (seqJoint c d)))
            (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ e)))
            (Equiv.refl _) (Equiv.refl _) := by
  have infra_75_forth_beyond {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
      (W : WorkingScheme K S) (hW : IsWorkingPackage W)
      (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
      ∃ T, ∃ hE : EligibleSubclass R T,
        ∀ μ (hμ : μ ∈ T)
          {X Y Y₂ : W.Object μ ((EligibleSubclass.trans hE hR).1 hμ)}
          (incl : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
          (hincl : W.permitted (X := X) (Y := Y) incl)
          (incl₂ : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y₂))
          (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
          {bIdx : Type u}
          (b : bIdx → Occurrence K S (W.asSystem _ Y))
          (b₂ : bIdx → Occurrence K S (W.asSystem _ Y₂))
          (hb : #bIdx < μ)
          (hAll : AllDominated incl hincl bIdx b)
          (hAll₂ : AllDominated incl₂ hincl₂ bIdx b₂)
          (hGal : SameGaloisType (asTuple incl hincl b) (asTuple incl₂ hincl₂ b₂)
            (Equiv.refl bIdx) (Equiv.refl bIdx))
          {ι : Type u} (c : ι → Occurrence K S (W.asSystem _ Y))
          (c₂ : ι → Occurrence K S (W.asSystem _ Y₂))
          {κ : Type u} (d : κ → Occurrence K S (W.asSystem _ Y)),
          #ι < μ → #κ < μ → Nonempty κ →
          (¬ ∀ i, InBaseImage incl (d i)) →
          (¬ ∀ i, IsWalkOfMatch (W.asSystem _ Y) (seqJoint b c) (d i)) →
          SameGaloisType (asTuple incl hincl (seqJoint b c))
            (asTuple incl₂ hincl₂ (seqJoint b₂ c₂)) (Equiv.refl _) (Equiv.refl _) →
          ∃ e : κ → Occurrence K S (W.asSystem _ Y₂),
            SameGaloisType (asTuple incl hincl (seqJoint b (seqJoint c d)))
              (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ e)))
              (Equiv.refl _) (Equiv.refl _) := by
    obtain ⟨T, hE, hfresh⟩ := infra_75_forth_freshpoint W hW R hR
    refine ⟨T, hE, ?_⟩
    intro μ hμ X Y Y₂ incl hincl incl₂ hincl₂ bIdx b b₂ hb hAll hAll₂ hGal ι c c₂ κ d
      hι hκ hne _hbase _hwalk hmatch
    by_cases hdet : ∀ i, InBaseImage incl (d i) ∨
        IsWalkOfMatch (W.asSystem _ Y) (seqJoint b c) (d i)
    · exact infra_75_forth_det W incl hincl incl₂ hincl₂ b b₂ c c₂ d hdet hmatch
    · exact hfresh μ hμ incl hincl incl₂ hincl₂ b b₂ hb hAll hAll₂ hGal c c₂ d hι hκ hne
        hdet hmatch
  obtain ⟨T, hE, hbeyond⟩ := infra_75_forth_beyond W hW R hR
  refine ⟨T, hE, ?_⟩
  intro μ hμ X Y Y₂ incl hincl incl₂ hincl₂ bIdx b b₂ hb hAll hAll₂ hGal ι c c₂ κ d
    hι hκ hne hbase _hedge hmatch
  by_cases hwalk : ∀ i, IsWalkOfMatch (W.asSystem _ Y) (seqJoint b c) (d i)
  · exact infra_75_forth_walk W incl hincl incl₂ hincl₂ b b₂ c c₂ d hwalk hmatch
  · exact hbeyond μ hμ incl hincl incl₂ hincl₂ b b₂ hb hAll hAll₂ hGal c c₂ d hι hκ hne
      hbase hwalk hmatch

end
end AEC
end

/-! ### From infra_75_back_outer -/
section
/-!
Extend a matched list by a nonempty list from the second object that is not made of one-step
edge images of that list. A finite chain of those arrows is copied from the other side. A point
outside every such chain is a separate tip.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_75_forth_fresh -/
section
/-!
Extend a matched bounded list by a nonempty list that is not entirely contained in the
image of the base arrow. Edge images of the current match are copied from the other side.
A point outside those edges is a separate tip.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_75_back_fresh -/
section
/-!
Extend a matched bounded list by a nonempty list from the second object that is not entirely
contained in the image of the base arrow. Edge images of the current match are copied from the
other side. A point outside those edges is a separate tip.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_75_back_fresh {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ hE : EligibleSubclass R T,
      ∀ μ (hμ : μ ∈ T)
        {X Y Y₂ : W.Object μ ((EligibleSubclass.trans hE hR).1 hμ)}
        (incl : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
        (hincl : W.permitted (X := X) (Y := Y) incl)
        (incl₂ : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y₂))
        (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
        {bIdx : Type u}
        (b : bIdx → Occurrence K S (W.asSystem _ Y))
        (b₂ : bIdx → Occurrence K S (W.asSystem _ Y₂))
        (hb : #bIdx < μ)
        (hAll : AllDominated incl hincl bIdx b)
        (hAll₂ : AllDominated incl₂ hincl₂ bIdx b₂)
        (hGal : SameGaloisType (asTuple incl hincl b) (asTuple incl₂ hincl₂ b₂)
          (Equiv.refl bIdx) (Equiv.refl bIdx))
        {ι : Type u} (c : ι → Occurrence K S (W.asSystem _ Y))
        (c₂ : ι → Occurrence K S (W.asSystem _ Y₂))
        {κ : Type u} (d : κ → Occurrence K S (W.asSystem _ Y₂)),
        #ι < μ → #κ < μ → Nonempty κ →
        (¬ ∀ i, InBaseImage incl₂ (d i)) →
        SameGaloisType (asTuple incl hincl (seqJoint b c))
          (asTuple incl₂ hincl₂ (seqJoint b₂ c₂)) (Equiv.refl _) (Equiv.refl _) →
        ∃ e : κ → Occurrence K S (W.asSystem _ Y),
          SameGaloisType (asTuple incl hincl (seqJoint b (seqJoint c e)))
            (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ d)))
            (Equiv.refl _) (Equiv.refl _) := by
  have infra_75_back_beyond {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
      (W : WorkingScheme K S) (hW : IsWorkingPackage W)
      (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
      ∃ T, ∃ hE : EligibleSubclass R T,
        ∀ μ (hμ : μ ∈ T)
          {X Y Y₂ : W.Object μ ((EligibleSubclass.trans hE hR).1 hμ)}
          (incl : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
          (hincl : W.permitted (X := X) (Y := Y) incl)
          (incl₂ : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y₂))
          (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
          {bIdx : Type u}
          (b : bIdx → Occurrence K S (W.asSystem _ Y))
          (b₂ : bIdx → Occurrence K S (W.asSystem _ Y₂))
          (hb : #bIdx < μ)
          (hAll : AllDominated incl hincl bIdx b)
          (hAll₂ : AllDominated incl₂ hincl₂ bIdx b₂)
          (hGal : SameGaloisType (asTuple incl hincl b) (asTuple incl₂ hincl₂ b₂)
            (Equiv.refl bIdx) (Equiv.refl bIdx))
          {ι : Type u} (c : ι → Occurrence K S (W.asSystem _ Y))
          (c₂ : ι → Occurrence K S (W.asSystem _ Y₂))
          {κ : Type u} (d : κ → Occurrence K S (W.asSystem _ Y₂)),
          #ι < μ → #κ < μ → Nonempty κ →
          (¬ ∀ i, InBaseImage incl₂ (d i)) →
          (¬ ∀ i, IsWalkOfMatch (W.asSystem _ Y₂) (seqJoint b₂ c₂) (d i)) →
          SameGaloisType (asTuple incl hincl (seqJoint b c))
            (asTuple incl₂ hincl₂ (seqJoint b₂ c₂)) (Equiv.refl _) (Equiv.refl _) →
          ∃ e : κ → Occurrence K S (W.asSystem _ Y),
            SameGaloisType (asTuple incl hincl (seqJoint b (seqJoint c e)))
              (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ d)))
              (Equiv.refl _) (Equiv.refl _) := by
    have infra_75_back_freshpoint {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
        (W : WorkingScheme K S) (hW : IsWorkingPackage W)
        (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
        ∃ T, ∃ hE : EligibleSubclass R T,
          ∀ μ (hμ : μ ∈ T)
            {X Y Y₂ : W.Object μ ((EligibleSubclass.trans hE hR).1 hμ)}
            (incl : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
            (hincl : W.permitted (X := X) (Y := Y) incl)
            (incl₂ : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y₂))
            (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
            {bIdx : Type u}
            (b : bIdx → Occurrence K S (W.asSystem _ Y))
            (b₂ : bIdx → Occurrence K S (W.asSystem _ Y₂))
            (hb : #bIdx < μ)
            (hAll : AllDominated incl hincl bIdx b)
            (hAll₂ : AllDominated incl₂ hincl₂ bIdx b₂)
            (hGal : SameGaloisType (asTuple incl hincl b) (asTuple incl₂ hincl₂ b₂)
              (Equiv.refl bIdx) (Equiv.refl bIdx))
            {ι : Type u} (c : ι → Occurrence K S (W.asSystem _ Y))
            (c₂ : ι → Occurrence K S (W.asSystem _ Y₂))
            {κ : Type u} (d : κ → Occurrence K S (W.asSystem _ Y₂)),
            #ι < μ → #κ < μ → Nonempty κ →
            (¬ ∀ i, InBaseImage incl₂ (d i) ∨
              IsWalkOfMatch (W.asSystem _ Y₂) (seqJoint b₂ c₂) (d i)) →
            SameGaloisType (asTuple incl hincl (seqJoint b c))
              (asTuple incl₂ hincl₂ (seqJoint b₂ c₂)) (Equiv.refl _) (Equiv.refl _) →
            ∃ e : κ → Occurrence K S (W.asSystem _ Y),
              SameGaloisType (asTuple incl hincl (seqJoint b (seqJoint c e)))
                (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ d)))
                (Equiv.refl _) (Equiv.refl _) := by
      obtain ⟨T, hE, hforth⟩ := infra_75_forth_freshpoint W hW R hR
      refine ⟨T, hE, ?_⟩
      intro μ hμ X Y Y₂ incl hincl incl₂ hincl₂ bIdx b b₂ hb hAll hAll₂ hGal ι c c₂ κ d
        hι hκ hne hfresh hmatch
      obtain ⟨e, he⟩ := hforth μ hμ incl₂ hincl₂ incl hincl b₂ b hb hAll₂ hAll
        (SameGaloisType.symm hGal) c₂ c d hι hκ hne hfresh (SameGaloisType.symm hmatch)
      exact ⟨e, SameGaloisType.symm he⟩
    obtain ⟨T, hE, hfresh⟩ := infra_75_back_freshpoint W hW R hR
    refine ⟨T, hE, ?_⟩
    intro μ hμ X Y Y₂ incl hincl incl₂ hincl₂ bIdx b b₂ hb hAll hAll₂ hGal ι c c₂ κ d
      hι hκ hne _hbase _hwalk hmatch
    by_cases hdet : ∀ i, InBaseImage incl₂ (d i) ∨
        IsWalkOfMatch (W.asSystem _ Y₂) (seqJoint b₂ c₂) (d i)
    · exact infra_75_back_det W incl hincl incl₂ hincl₂ b b₂ c c₂ d hdet hmatch
    · exact hfresh μ hμ incl hincl incl₂ hincl₂ b b₂ hb hAll hAll₂ hGal c c₂ d hι hκ hne
        hdet hmatch
  have infra_75_back_outer {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
      (W : WorkingScheme K S) (hW : IsWorkingPackage W)
      (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
      ∃ T, ∃ hE : EligibleSubclass R T,
        ∀ μ (hμ : μ ∈ T)
          {X Y Y₂ : W.Object μ ((EligibleSubclass.trans hE hR).1 hμ)}
          (incl : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
          (hincl : W.permitted (X := X) (Y := Y) incl)
          (incl₂ : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y₂))
          (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
          {bIdx : Type u}
          (b : bIdx → Occurrence K S (W.asSystem _ Y))
          (b₂ : bIdx → Occurrence K S (W.asSystem _ Y₂))
          (hb : #bIdx < μ)
          (hAll : AllDominated incl hincl bIdx b)
          (hAll₂ : AllDominated incl₂ hincl₂ bIdx b₂)
          (hGal : SameGaloisType (asTuple incl hincl b) (asTuple incl₂ hincl₂ b₂)
            (Equiv.refl bIdx) (Equiv.refl bIdx))
          {ι : Type u} (c : ι → Occurrence K S (W.asSystem _ Y))
          (c₂ : ι → Occurrence K S (W.asSystem _ Y₂))
          {κ : Type u} (d : κ → Occurrence K S (W.asSystem _ Y₂)),
          #ι < μ → #κ < μ → Nonempty κ →
          (¬ ∀ i, InBaseImage incl₂ (d i)) →
          (¬ ∀ i, IsEdgeOfMatch (W.asSystem _ Y₂) (seqJoint b₂ c₂) (d i)) →
          SameGaloisType (asTuple incl hincl (seqJoint b c))
            (asTuple incl₂ hincl₂ (seqJoint b₂ c₂)) (Equiv.refl _) (Equiv.refl _) →
          ∃ e : κ → Occurrence K S (W.asSystem _ Y),
            SameGaloisType (asTuple incl hincl (seqJoint b (seqJoint c e)))
              (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ d)))
              (Equiv.refl _) (Equiv.refl _) := by
    obtain ⟨T, hE, hbeyond⟩ := infra_75_back_beyond W hW R hR
    refine ⟨T, hE, ?_⟩
    intro μ hμ X Y Y₂ incl hincl incl₂ hincl₂ bIdx b b₂ hb hAll hAll₂ hGal ι c c₂ κ d
      hι hκ hne hbase _hedge hmatch
    by_cases hwalk : ∀ i, IsWalkOfMatch (W.asSystem _ Y₂) (seqJoint b₂ c₂) (d i)
    · exact infra_75_back_walk W incl hincl incl₂ hincl₂ b b₂ c c₂ d hwalk hmatch
    · exact hbeyond μ hμ incl hincl incl₂ hincl₂ b b₂ hb hAll hAll₂ hGal c c₂ d hι hκ hne
        hbase hwalk hmatch
  obtain ⟨T, hE, houter⟩ := infra_75_back_outer W hW R hR
  refine ⟨T, hE, ?_⟩
  intro μ hμ X Y Y₂ incl hincl incl₂ hincl₂ bIdx b b₂ hb hAll hAll₂ hGal ι c c₂ κ d
    hι hκ hne hbase hmatch
  by_cases hedge : ∀ i, IsEdgeOfMatch (W.asSystem _ Y₂) (seqJoint b₂ c₂) (d i)
  · exact infra_75_back_edge W incl hincl incl₂ hincl₂ b b₂ c c₂ d hedge hmatch
  · exact houter μ hμ incl hincl incl₂ hincl₂ b b₂ hb hAll hAll₂ hGal c c₂ d hι hκ hne
      hbase hedge hmatch

end
end AEC
end

/-! ### From infra_75_forth_pos -/
section
/-!
Extend a matched bounded list by a nonempty bounded list from the first all-dominated object.
Points already on the base arrow are copied by the other base arrow. A point outside that
image is a separate tip.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_75_back_pos -/
section
/-!
Extend a matched bounded list by a nonempty bounded list from the second all-dominated object.
Points already on the base arrow are copied by the other base arrow. A point outside that
image is a separate tip.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_75_forth -/
section
/-!
Extend a matched bounded list by a bounded list from the first all-dominated object.
An empty list leaves the match unchanged. A nonempty list is a separate tip.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_75_forth {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ hE : EligibleSubclass R T, ForthStep W T (EligibleSubclass.trans hE hR) := by
  have infra_75_forth_pos {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
      (W : WorkingScheme K S) (hW : IsWorkingPackage W)
      (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
      ∃ T, ∃ hE : EligibleSubclass R T,
        ∀ μ (hμ : μ ∈ T)
          {X Y Y₂ : W.Object μ ((EligibleSubclass.trans hE hR).1 hμ)}
          (incl : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
          (hincl : W.permitted (X := X) (Y := Y) incl)
          (incl₂ : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y₂))
          (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
          {bIdx : Type u}
          (b : bIdx → Occurrence K S (W.asSystem _ Y))
          (b₂ : bIdx → Occurrence K S (W.asSystem _ Y₂))
          (hb : #bIdx < μ)
          (hAll : AllDominated incl hincl bIdx b)
          (hAll₂ : AllDominated incl₂ hincl₂ bIdx b₂)
          (hGal : SameGaloisType (asTuple incl hincl b) (asTuple incl₂ hincl₂ b₂)
            (Equiv.refl bIdx) (Equiv.refl bIdx))
          {ι : Type u} (c : ι → Occurrence K S (W.asSystem _ Y))
          (c₂ : ι → Occurrence K S (W.asSystem _ Y₂))
          {κ : Type u} (d : κ → Occurrence K S (W.asSystem _ Y)),
          #ι < μ → #κ < μ → Nonempty κ →
          SameGaloisType (asTuple incl hincl (seqJoint b c))
            (asTuple incl₂ hincl₂ (seqJoint b₂ c₂)) (Equiv.refl _) (Equiv.refl _) →
          ∃ e : κ → Occurrence K S (W.asSystem _ Y₂),
            SameGaloisType (asTuple incl hincl (seqJoint b (seqJoint c d)))
              (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ e)))
              (Equiv.refl _) (Equiv.refl _) := by
    have infra_75_forth_base {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
        (W : WorkingScheme K S) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
        {X Y Y₂ : W.Object μ hμ}
        (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
        (hincl : W.permitted (X := X) (Y := Y) incl)
        (incl₂ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y₂))
        (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
        {bIdx : Type u}
        (b : bIdx → Occurrence K S (W.asSystem hμ Y))
        (b₂ : bIdx → Occurrence K S (W.asSystem hμ Y₂))
        {ι : Type u} (c : ι → Occurrence K S (W.asSystem hμ Y))
        (c₂ : ι → Occurrence K S (W.asSystem hμ Y₂))
        {κ : Type u} (d : κ → Occurrence K S (W.asSystem hμ Y))
        (himg : ∀ i, InBaseImage incl (d i))
        (hmatch : SameGaloisType (asTuple incl hincl (seqJoint b c))
          (asTuple incl₂ hincl₂ (seqJoint b₂ c₂)) (Equiv.refl _) (Equiv.refl _)) :
        ∃ e : κ → Occurrence K S (W.asSystem hμ Y₂),
          SameGaloisType (asTuple incl hincl (seqJoint b (seqJoint c d)))
            (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ e)))
            (Equiv.refl _) (Equiv.refl _) := by
      classical
      choose x hx using himg
      let p : κ → Occurrence K S (W.asSystem hμ X) := fun i => ⟨(d i).1, x i⟩
      let e : κ → Occurrence K S (W.asSystem hμ Y₂) :=
        fun i => ⟨(p i).1, incl₂.onVertex (p i).1 (p i).2⟩
      have hd : d = fun i => ⟨(p i).1, incl.onVertex (p i).1 (p i).2⟩ := by
        funext i
        apply Sigma.ext
        · rfl
        · simpa [p] using hx i
      have hgoal :=
        match_append_base W incl hincl incl₂ hincl₂ b b₂ c c₂ hmatch p
      refine ⟨e, ?_⟩
      rw [hd]
      exact hgoal
    have infra_75_forth_fresh {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
        (W : WorkingScheme K S) (hW : IsWorkingPackage W)
        (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
        ∃ T, ∃ hE : EligibleSubclass R T,
          ∀ μ (hμ : μ ∈ T)
            {X Y Y₂ : W.Object μ ((EligibleSubclass.trans hE hR).1 hμ)}
            (incl : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
            (hincl : W.permitted (X := X) (Y := Y) incl)
            (incl₂ : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y₂))
            (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
            {bIdx : Type u}
            (b : bIdx → Occurrence K S (W.asSystem _ Y))
            (b₂ : bIdx → Occurrence K S (W.asSystem _ Y₂))
            (hb : #bIdx < μ)
            (hAll : AllDominated incl hincl bIdx b)
            (hAll₂ : AllDominated incl₂ hincl₂ bIdx b₂)
            (hGal : SameGaloisType (asTuple incl hincl b) (asTuple incl₂ hincl₂ b₂)
              (Equiv.refl bIdx) (Equiv.refl bIdx))
            {ι : Type u} (c : ι → Occurrence K S (W.asSystem _ Y))
            (c₂ : ι → Occurrence K S (W.asSystem _ Y₂))
            {κ : Type u} (d : κ → Occurrence K S (W.asSystem _ Y)),
            #ι < μ → #κ < μ → Nonempty κ →
            (¬ ∀ i, InBaseImage incl (d i)) →
            SameGaloisType (asTuple incl hincl (seqJoint b c))
              (asTuple incl₂ hincl₂ (seqJoint b₂ c₂)) (Equiv.refl _) (Equiv.refl _) →
            ∃ e : κ → Occurrence K S (W.asSystem _ Y₂),
              SameGaloisType (asTuple incl hincl (seqJoint b (seqJoint c d)))
                (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ e)))
                (Equiv.refl _) (Equiv.refl _) := by
      obtain ⟨T, hE, houter⟩ := infra_75_forth_outer W hW R hR
      refine ⟨T, hE, ?_⟩
      intro μ hμ X Y Y₂ incl hincl incl₂ hincl₂ bIdx b b₂ hb hAll hAll₂ hGal ι c c₂ κ d
        hι hκ hne hbase hmatch
      by_cases hedge : ∀ i, IsEdgeOfMatch (W.asSystem _ Y) (seqJoint b c) (d i)
      · exact infra_75_forth_edge W incl hincl incl₂ hincl₂ b b₂ c c₂ d hedge hmatch
      · exact houter μ hμ incl hincl incl₂ hincl₂ b b₂ hb hAll hAll₂ hGal c c₂ d hι hκ hne
          hbase hedge hmatch
    obtain ⟨T, hE, hfresh⟩ := infra_75_forth_fresh W hW R hR
    refine ⟨T, hE, ?_⟩
    intro μ hμ X Y Y₂ incl hincl incl₂ hincl₂ bIdx b b₂ hb hAll hAll₂ hGal ι c c₂ κ d
      hι hκ hne hmatch
    by_cases himg : ∀ i, InBaseImage incl (d i)
    · exact infra_75_forth_base W incl hincl incl₂ hincl₂ b b₂ c c₂ d himg hmatch
    · exact hfresh μ hμ incl hincl incl₂ hincl₂ b b₂ hb hAll hAll₂ hGal c c₂ d hι hκ hne
        himg hmatch
  have infra_75_forth_empty {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
      (W : WorkingScheme K S) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
      {X Y Y₂ : W.Object μ hμ}
      (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
      (hincl : W.permitted (X := X) (Y := Y) incl)
      (incl₂ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y₂))
      (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
      {bIdx : Type u}
      (b : bIdx → Occurrence K S (W.asSystem hμ Y))
      (b₂ : bIdx → Occurrence K S (W.asSystem hμ Y₂))
      {ι : Type u} (c : ι → Occurrence K S (W.asSystem hμ Y))
      (c₂ : ι → Occurrence K S (W.asSystem hμ Y₂))
      {κ : Type u} (d : κ → Occurrence K S (W.asSystem hμ Y))
      (hempty : IsEmpty κ)
      (hmatch : SameGaloisType (asTuple incl hincl (seqJoint b c))
        (asTuple incl₂ hincl₂ (seqJoint b₂ c₂)) (Equiv.refl _) (Equiv.refl _)) :
      ∃ e : κ → Occurrence K S (W.asSystem hμ Y₂),
        SameGaloisType (asTuple incl hincl (seqJoint b (seqJoint c d)))
          (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ e)))
          (Equiv.refl _) (Equiv.refl _) := by
    let e : κ → Occurrence K S (W.asSystem hμ Y₂) := fun k => hempty.elim k
    refine ⟨e, ?_⟩
    rcases hmatch with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩
    refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, ?_⟩
    simp only [seqJoint, Equiv.refl_symm] at hval ⊢
    intro j
    cases j with
    | inl i =>
      exact hval (Sum.inl i)
    | inr k =>
      cases k with
      | inl i =>
        exact hval (Sum.inr i)
      | inr k =>
        exact hempty.elim k
  obtain ⟨T, hE, hpos⟩ := infra_75_forth_pos W hW R hR
  refine ⟨T, hE, ?_⟩
  intro μ hμ X Y Y₂ incl hincl incl₂ hincl₂ bIdx b b₂ hb hAll hAll₂ hGal ι c c₂ κ d hι hκ hmatch
  by_cases hempty : IsEmpty κ
  · exact infra_75_forth_empty W incl hincl incl₂ hincl₂ b b₂ c c₂ d hempty hmatch
  · have hne : Nonempty κ := not_isEmpty_iff.mp hempty
    exact hpos μ hμ incl hincl incl₂ hincl₂ b b₂ hb hAll hAll₂ hGal c c₂ d hι hκ hne hmatch

end
end AEC
end

/-! ### From infra_75_back -/
section
/-!
Extend a matched bounded list by a bounded list from the second all-dominated object.
An empty list leaves the match unchanged. A nonempty list is a separate tip.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_75_back {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ hE : EligibleSubclass R T, BackStep W T (EligibleSubclass.trans hE hR) := by
  have infra_75_back_pos {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
      (W : WorkingScheme K S) (hW : IsWorkingPackage W)
      (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
      ∃ T, ∃ hE : EligibleSubclass R T,
        ∀ μ (hμ : μ ∈ T)
          {X Y Y₂ : W.Object μ ((EligibleSubclass.trans hE hR).1 hμ)}
          (incl : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
          (hincl : W.permitted (X := X) (Y := Y) incl)
          (incl₂ : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y₂))
          (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
          {bIdx : Type u}
          (b : bIdx → Occurrence K S (W.asSystem _ Y))
          (b₂ : bIdx → Occurrence K S (W.asSystem _ Y₂))
          (hb : #bIdx < μ)
          (hAll : AllDominated incl hincl bIdx b)
          (hAll₂ : AllDominated incl₂ hincl₂ bIdx b₂)
          (hGal : SameGaloisType (asTuple incl hincl b) (asTuple incl₂ hincl₂ b₂)
            (Equiv.refl bIdx) (Equiv.refl bIdx))
          {ι : Type u} (c : ι → Occurrence K S (W.asSystem _ Y))
          (c₂ : ι → Occurrence K S (W.asSystem _ Y₂))
          {κ : Type u} (d : κ → Occurrence K S (W.asSystem _ Y₂)),
          #ι < μ → #κ < μ → Nonempty κ →
          SameGaloisType (asTuple incl hincl (seqJoint b c))
            (asTuple incl₂ hincl₂ (seqJoint b₂ c₂)) (Equiv.refl _) (Equiv.refl _) →
          ∃ e : κ → Occurrence K S (W.asSystem _ Y),
            SameGaloisType (asTuple incl hincl (seqJoint b (seqJoint c e)))
              (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ d)))
              (Equiv.refl _) (Equiv.refl _) := by
    have infra_75_back_base {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
        (W : WorkingScheme K S) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
        {X Y Y₂ : W.Object μ hμ}
        (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
        (hincl : W.permitted (X := X) (Y := Y) incl)
        (incl₂ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y₂))
        (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
        {bIdx : Type u}
        (b : bIdx → Occurrence K S (W.asSystem hμ Y))
        (b₂ : bIdx → Occurrence K S (W.asSystem hμ Y₂))
        {ι : Type u} (c : ι → Occurrence K S (W.asSystem hμ Y))
        (c₂ : ι → Occurrence K S (W.asSystem hμ Y₂))
        {κ : Type u} (d : κ → Occurrence K S (W.asSystem hμ Y₂))
        (himg : ∀ i, InBaseImage incl₂ (d i))
        (hmatch : SameGaloisType (asTuple incl hincl (seqJoint b c))
          (asTuple incl₂ hincl₂ (seqJoint b₂ c₂)) (Equiv.refl _) (Equiv.refl _)) :
        ∃ e : κ → Occurrence K S (W.asSystem hμ Y),
          SameGaloisType (asTuple incl hincl (seqJoint b (seqJoint c e)))
            (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ d)))
            (Equiv.refl _) (Equiv.refl _) := by
      classical
      choose x hx using himg
      let p : κ → Occurrence K S (W.asSystem hμ X) := fun i => ⟨(d i).1, x i⟩
      let e : κ → Occurrence K S (W.asSystem hμ Y) :=
        fun i => ⟨(p i).1, incl.onVertex (p i).1 (p i).2⟩
      have hd : d = fun i => ⟨(p i).1, incl₂.onVertex (p i).1 (p i).2⟩ := by
        funext i
        apply Sigma.ext
        · rfl
        · simpa [p] using hx i
      have hgoal :=
        match_append_base W incl hincl incl₂ hincl₂ b b₂ c c₂ hmatch p
      refine ⟨e, ?_⟩
      rw [hd]
      exact hgoal
    obtain ⟨T, hE, hfresh⟩ := infra_75_back_fresh W hW R hR
    refine ⟨T, hE, ?_⟩
    intro μ hμ X Y Y₂ incl hincl incl₂ hincl₂ bIdx b b₂ hb hAll hAll₂ hGal ι c c₂ κ d
      hι hκ hne hmatch
    by_cases himg : ∀ i, InBaseImage incl₂ (d i)
    · exact infra_75_back_base W incl hincl incl₂ hincl₂ b b₂ c c₂ d himg hmatch
    · exact hfresh μ hμ incl hincl incl₂ hincl₂ b b₂ hb hAll hAll₂ hGal c c₂ d hι hκ hne
        himg hmatch
  have infra_75_back_empty {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
      (W : WorkingScheme K S) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
      {X Y Y₂ : W.Object μ hμ}
      (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
      (hincl : W.permitted (X := X) (Y := Y) incl)
      (incl₂ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y₂))
      (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
      {bIdx : Type u}
      (b : bIdx → Occurrence K S (W.asSystem hμ Y))
      (b₂ : bIdx → Occurrence K S (W.asSystem hμ Y₂))
      {ι : Type u} (c : ι → Occurrence K S (W.asSystem hμ Y))
      (c₂ : ι → Occurrence K S (W.asSystem hμ Y₂))
      {κ : Type u} (d : κ → Occurrence K S (W.asSystem hμ Y₂))
      (hempty : IsEmpty κ)
      (hmatch : SameGaloisType (asTuple incl hincl (seqJoint b c))
        (asTuple incl₂ hincl₂ (seqJoint b₂ c₂)) (Equiv.refl _) (Equiv.refl _)) :
      ∃ e : κ → Occurrence K S (W.asSystem hμ Y),
        SameGaloisType (asTuple incl hincl (seqJoint b (seqJoint c e)))
          (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ d)))
          (Equiv.refl _) (Equiv.refl _) := by
    let e : κ → Occurrence K S (W.asSystem hμ Y) := fun k => hempty.elim k
    refine ⟨e, ?_⟩
    rcases hmatch with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩
    refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, ?_⟩
    simp only [seqJoint, Equiv.refl_symm] at hval ⊢
    intro j
    cases j with
    | inl i =>
      exact hval (Sum.inl i)
    | inr k =>
      cases k with
      | inl i =>
        exact hval (Sum.inr i)
      | inr k =>
        exact hempty.elim k
  obtain ⟨T, hE, hpos⟩ := infra_75_back_pos W hW R hR
  refine ⟨T, hE, ?_⟩
  intro μ hμ X Y Y₂ incl hincl incl₂ hincl₂ bIdx b b₂ hb hAll hAll₂ hGal ι c c₂ κ d hι hκ hmatch
  by_cases hempty : IsEmpty κ
  · exact infra_75_back_empty W incl hincl incl₂ hincl₂ b b₂ c c₂ d hempty hmatch
  · have hne : Nonempty κ := not_isEmpty_iff.mp hempty
    exact hpos μ hμ incl hincl incl₂ hincl₂ b b₂ hb hAll hAll₂ hGal c c₂ d hι hκ hne hmatch

end
end AEC
end

/-! ### From infra_75_iso_core -/
section
/-!
# Hole tip `infra_75_iso_core`

The back-and-forth of Proposition 7.5(2). Eligible subclasses contain a subclass of
countable cofinality. On that subclass the forth and back steps are available, and their
union is the isomorphism.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_75_iso_arbitrary -/
section
/-!
# Hole tip `infra_75_iso_arbitrary`

Proposition 7.5(2) for an arbitrary working scheme. Section 8 packaging
(`StationaryPrescription`, `Section8Arrows`) is not part of this statement.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Proposition 7.5(2)** for an arbitrary working scheme.

Let `Y` be all-dominated over `X + b` at a sufficiently closed eligible level `μ`.
Two all-dominated objects over the same data are isomorphic over those data, and the
isomorphism may retain a prescribed bounded tuple match.

The isomorphism test is needed only for a bijection over the common base.
The first conjunct retains the mark; the second retains the extra match (`seqJoint`). -/
theorem infra_75_iso_arbitrary {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (_hW : IsWorkingPackage W) (hiso : RecognizesIsoOverBase W)
    (hElig : EligibleSubclass W.eligible W.eligible) :
    ∃ T, ∃ hT : EligibleSubclass W.eligible T,
      ∀ μ (hμT : μ ∈ T) {X Y : W.Object μ (EligibleSubclass.mem_source hT hμT)}
        (incl : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
        (hincl : W.permitted (X := X) (Y := Y) incl) {bIdx : Type u}
        (b : bIdx → Occurrence K S (W.asSystem _ Y)),
        #bIdx < μ → AllDominated incl hincl bIdx b →
        (∀ (Y₂ : W.Object μ (EligibleSubclass.mem_source hT hμT))
          (incl₂ : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y₂))
          (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
          (b₂ : bIdx → Occurrence K S (W.asSystem _ Y₂)),
          AllDominated incl₂ hincl₂ bIdx b₂ →
          SameGaloisType (asTuple incl hincl b) (asTuple incl₂ hincl₂ b₂)
            (Equiv.refl bIdx) (Equiv.refl bIdx) →
          ∃ φ : SystemArrow K S (W.asSystem _ Y) (W.asSystem _ Y₂),
            W.IsStructIso (X := Y) (Y := Y₂) φ ∧
            SystemArrow.comp incl φ = incl₂ ∧
            ∀ i, φ.mapOcc (b i) = b₂ i) ∧
        (∀ {xIdx : Type u} (x : xIdx → Occurrence K S (W.asSystem _ Y)),
          #xIdx < μ →
          ∀ (Y₂ : W.Object μ (EligibleSubclass.mem_source hT hμT))
            (incl₂ : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y₂))
            (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
            (b₂ : bIdx → Occurrence K S (W.asSystem _ Y₂))
            (x₂ : xIdx → Occurrence K S (W.asSystem _ Y₂)),
            AllDominated incl₂ hincl₂ bIdx b₂ →
            SameGaloisType (asTuple incl hincl (seqJoint b x))
              (asTuple incl₂ hincl₂ (seqJoint b₂ x₂))
              (Equiv.refl _) (Equiv.refl _) →
            ∃ φ : SystemArrow K S (W.asSystem _ Y) (W.asSystem _ Y₂),
              W.IsStructIso (X := Y) (Y := Y₂) φ ∧
              SystemArrow.comp incl φ = incl₂ ∧
              (∀ i, φ.mapOcc (b i) = b₂ i) ∧
              ∀ j, φ.mapOcc (x j) = x₂ j) := by
  have infra_75_iso_core {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
      (W : WorkingScheme K S) (_hW : IsWorkingPackage W) (hiso : RecognizesIsoOverBase W)
      (hElig : EligibleSubclass W.eligible W.eligible) :
      ∃ T, ∃ hT : EligibleSubclass W.eligible T,
        ∀ μ (hμT : μ ∈ T) {X Y : W.Object μ (EligibleSubclass.mem_source hT hμT)}
          (incl : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
          (hincl : W.permitted (X := X) (Y := Y) incl) {bIdx : Type u}
          (b : bIdx → Occurrence K S (W.asSystem _ Y)),
          #bIdx < μ → AllDominated incl hincl bIdx b →
          ∀ (Y₂ : W.Object μ (EligibleSubclass.mem_source hT hμT))
            (incl₂ : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y₂))
            (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
            (b₂ : bIdx → Occurrence K S (W.asSystem _ Y₂)),
            AllDominated incl₂ hincl₂ bIdx b₂ →
            SameGaloisType (asTuple incl hincl b) (asTuple incl₂ hincl₂ b₂)
              (Equiv.refl bIdx) (Equiv.refl bIdx) →
            ∃ φ : SystemArrow K S (W.asSystem _ Y) (W.asSystem _ Y₂),
              W.IsStructIso (X := Y) (Y := Y₂) φ ∧
              SystemArrow.comp incl φ = incl₂ ∧
              ∀ i, φ.mapOcc (b i) = b₂ i := by
    let Tω : Set Cardinal.{u} := {μ ∈ W.eligible | Ordinal.cof μ.ord = ℵ₀}
    have hω : EligibleSubclass W.eligible Tω := EligibleSubclass.countableCofinality hElig
    obtain ⟨Tf, hEf, hforth⟩ := infra_75_forth W _hW Tω hω
    have hEfW : EligibleSubclass W.eligible Tf := EligibleSubclass.trans hEf hω
    obtain ⟨Tb, hEb, hback⟩ := infra_75_back W _hW Tf hEfW
    have hEbW : EligibleSubclass W.eligible Tb := EligibleSubclass.trans hEb hEfW
    have hcof : ∀ μ, μ ∈ Tb → Ordinal.cof μ.ord = ℵ₀ := fun μ hμ => (hEf.1 (hEb.1 hμ)).2
    have hforthB : ForthStep W Tb hEbW := by
      intro μ hμ X Y Y₂ incl hincl incl₂ hincl₂ bIdx b b₂ hb hAll hAll₂ hGal ι c c₂ κ d hι hκ hmatch
      exact hforth μ (hEb.1 hμ) incl hincl incl₂ hincl₂ b b₂ hb hAll hAll₂ hGal c c₂ d hι hκ hmatch
    exact ⟨Tb, hEbW, infra_75_baf_union W _hW hiso Tb hEbW hcof hforthB hback⟩
  obtain ⟨T, hT, hcore⟩ := infra_75_iso_core W _hW hiso hElig
  refine ⟨T, hT, fun μ hμT X Y incl hincl bIdx b hb hAll => ?_⟩
  refine ⟨hcore μ hμT incl hincl b hb hAll, ?_⟩
  intro xIdx x hx Y₂ incl₂ hincl₂ b₂ x₂ hAll₂ hGal
  have hμ0 : ℵ₀ ≤ μ := W.eligible_infinite μ (EligibleSubclass.mem_source hT hμT)
  have hbx : #(bIdx ⊕ xIdx) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hμ0 hb hx
  obtain ⟨φ, hiso, hcomp, hmap⟩ :=
    hcore μ hμT incl hincl (seqJoint b x) hbx (hAll.append hμ0 x hx)
      Y₂ incl₂ hincl₂ (seqJoint b₂ x₂) (hAll₂.append hμ0 x₂ hx) hGal
  refine ⟨φ, hiso, hcomp, ?_, ?_⟩
  · intro i
    simpa [seqJoint] using hmap (Sum.inl i)
  · intro j
    simpa [seqJoint] using hmap (Sum.inr j)

end
end AEC
end
