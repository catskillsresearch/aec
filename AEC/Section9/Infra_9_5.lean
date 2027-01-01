module

public import AEC.Section8.Infra_82_s0
public import AEC.Section7.Infra_79s_s0_a
public import AEC.Section9.ResultsSupport
public import AEC.Section9.MarkLayout

@[expose] public section
/-! ### From infra_9_5_base_iso -/
section
/-!
- result: Lemma 9.5 (Joint diagrams on the boundary), successor step
- source: source/openai-tex/build/sections/09-marked-boundaries.tex:504-512
- step: Base homogeneity replaces the base arrow `e` by an isomorphism agreeing with it on a
  bounded list; relative isolation then carries the type claim along the isomorphism.
- excerpt: "To pass from this type equality to the full pair diagrams, retain an arbitrary bounded
  tuple a from the lower face X⁻. The marginal of b⁺ over X⁺ is the prescribed free lift from
  e(X⁻). Relative isolation of the source type of (b⁻, v) … Base homogeneity gives an
  isomorphism X⁻ ≃ X⁺ matching a and these lists with their images under e, since e preserves
  their joint bounded diagram. The transport assertion … says that this isomorphism carries the
  whole source type to the type of (b⁺, h(v))."
- proof: the isolating fragment `Z` of `tp(b⁻, v / X⁻)` (Definition 7.4, all-domination of the
  pair) is the bounded list the paper's approximation lists compute the type from. Base
  homogeneity (`diagram_preserved`, `diagram_iso`) gives an isomorphism `e'` agreeing with `e` on
  `a` and `Z`. Along `e'` the mark marginal is the prescribed one (`P.CommutesWithIso`, positional
  matching; `infra_82_mark_type_iso_general`), and the diagram over `Z` is that of the type claim
  along `e` (`infra_79s_diagramEq_of_sameGalois`). Relative isolation then gives the type along
  `e'`. This uses the paper's ingredients (relative isolation of the source type, base
  homogeneity, the prescribed mark marginal) and stays over `X⁻` instead of computing the free
  lift over `X⁺` by Theorem 6.10; the conclusion is the same.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Base homogeneity at one level: a permitted arrow between two objects at the same level
agrees on any bounded list with a structural isomorphism. -/
theorem infra_9_5_iso_extending {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {A : W.Object μ hμ} {B : W.Object ν hν} (hlev : μ = ν)
    (e : SystemArrow K S (W.asSystem hμ A) (W.asSystem hν B))
    (he : W.permitted (X := A) (Y := B) e)
    {α : Type u} (xs : α → Occurrence K S (W.asSystem hμ A)) (hα : #α < μ) :
    ∃ (e' : SystemArrow K S (W.asSystem hμ A) (W.asSystem hν B))
      (he' : W.permitted (X := A) (Y := B) e'),
      (∀ v, Function.Bijective (e'.onVertex v)) ∧ ∀ i, e'.mapOcc (xs i) = e.mapOcc (xs i) := by
  subst hlev
  have hd := W.diagram_preserved A B e he xs hα hα
  obtain ⟨f, hf, hfx⟩ := (W.diagram_iso A B xs _ hα).1 hd
  exact ⟨f, W.structural_iso A B f hf, W.isStructIso_bijective A B f hf, fun i => (hfx i).symm⟩

/-- **Lemma 9.5, successor step: replacing the base arrow by an isomorphism.** Over a working
package with a prescription commuting with isomorphisms, at sufficiently closed levels: if the
type of `(v, b⁻)` over `X⁻` equals the restriction along `e : X⁻ → X⁺` of the type of
`(v', b⁺)` (marks matched by position), then for every bounded tuple `a` of `X⁻` some
isomorphism `e' : X⁻ ≃ X⁺` agreeing with `e` on `a` carries the same type equality. -/
theorem infra_9_5_base_iso {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalInUnboundedlyMany K] (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) (hiso : P.CommutesWithIso)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, EligibleSubclass R T ∧
      ∀ (M N : MarkedPair K S W P), M.μ ∈ T → M.μ = N.μ →
        ∀ (e : SystemArrow K S (W.asSystem M.hμ M.X) (W.asSystem N.hμ N.X))
          (he : W.permitted (X := M.X) (Y := N.X) e)
          {ι : Type u} (t : ι → Occurrence K S (W.asSystem M.hμ M.Y))
          (t' : ι → Occurrence K S (W.asSystem N.hμ N.Y)), #ι < M.μ →
          SameGaloisType (asTuple M.incl M.incl_arrow (Sum.elim t M.b))
            (markedJointOver M N e he (M.realEq.trans (((P.arity M.hμ M.X).trans
              (P.arity N.hμ N.X).symm).trans N.realEq.symm)) t')
            (Equiv.refl _) (Equiv.refl _) →
          ∀ {β : Type u} (a : β → Occurrence K S (W.asSystem M.hμ M.X)), #β < M.μ →
          ∃ (e' : SystemArrow K S (W.asSystem M.hμ M.X) (W.asSystem N.hμ N.X))
            (he' : W.permitted (X := M.X) (Y := N.X) e'),
            (∀ v, Function.Bijective (e'.onVertex v)) ∧
            (∀ j, e'.mapOcc (a j) = e.mapOcc (a j)) ∧
            SameGaloisType (asTuple M.incl M.incl_arrow (Sum.elim t M.b))
              (markedJointOver M N e' he' (M.realEq.trans (((P.arity M.hμ M.X).trans
                (P.arity N.hμ N.X).symm).trans N.realEq.symm)) t')
              (Equiv.refl _) (Equiv.refl _) := by
  obtain ⟨T, hT, hamalg⟩ := infra_79s_amalgam_subclass W hpack R hR
  refine ⟨T, hT, ?_⟩
  intro M N hMT hlev e he ι t t' hι hTC β a hβ
  let σ : M.bIdx ≃ N.bIdx := M.realEq.trans
    (((P.arity M.hμ M.X).trans (P.arity N.hμ N.X).symm).trans N.realEq.symm)
  have hinf : ℵ₀ ≤ M.μ := W.eligible_infinite M.μ M.hμ
  have hb : #M.bIdx < M.μ := by
    haveI : Finite M.bIdx := Finite.of_equiv _ (M.realEq.trans (P.arity M.hμ M.X)).symm
    exact (Cardinal.lt_aleph0_of_finite _).trans_le hinf
  -- relative isolation of `tp(b⁻, v / X⁻)` (Definition 7.4)
  obtain ⟨γ, Z, hγ, H⟩ := M.dominated ι t hι
  -- base homogeneity: an isomorphism agreeing with `e` on `a` and on the fragment
  have hβγ : #(β ⊕ γ) < M.μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hinf hβ hγ
  obtain ⟨e', he', hbij, hagree⟩ := infra_9_5_iso_extending hlev e he (Sum.elim a Z) hβγ
  refine ⟨e', he', hbij, fun j => hagree (Sum.inl j), ?_⟩
  -- the competitor `(b⁺, v')`, read over `X⁻` along `e'`
  let q' : GaloisTypeRep K S W M.hμ M.X :=
    ⟨N.μ, N.hμ, N.Y, SystemArrow.comp e' N.incl, W.comp e' N.incl he' N.incl_arrow,
      M.bIdx ⊕ ι, seqJoint (fun j => N.b (σ j)) t'⟩
  -- the mark marginal along `e'` is the prescribed one
  have hmark : SameGaloisType (asTuple M.incl M.incl_arrow M.b)
      (infra_82_markOverIso M N e' he' σ) (Equiv.refl _) (Equiv.refl _) := by
    obtain ⟨ρ, hρ, Zt, f, g, hf, hg, sq, vals⟩ :=
      infra_82_mark_type_iso_general hpack P hiso M N hlev (hamalg M.μ hMT M.hμ) e' he' hbij
    refine ⟨ρ, hρ, Zt, f, g, hf, hg, sq, fun i => ?_⟩
    have hv := vals (σ i)
    change f.mapOcc (M.b (σ.symm (σ i))) = g.mapOcc (N.b (σ i)) at hv
    rw [show σ.symm (σ i) = i from σ.symm_apply_apply i] at hv
    exact hv
  have hmarg : SameGaloisType
      ((asTuple M.incl M.incl_arrow (seqJoint M.b t)).marginal (Equiv.refl _))
      (q'.marginal (Equiv.refl _)) (Equiv.refl M.bIdx) (Equiv.refl M.bIdx) := by
    obtain ⟨ρ, hρ, Zt, f, g, hf, hg, sq, vals⟩ := hmark
    exact ⟨ρ, hρ, Zt, f, g, hf, hg, sq, vals⟩
  -- the diagram over the fragment, from the type claim along `e`
  have hjoint : #((ι ⊕ M.bIdx) ⊕ γ) < M.μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_sum, Cardinal.lift_id,
      Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hinf (Cardinal.add_lt_of_lt hinf hι hb) hγ
  have hD := infra_79s_diagramEq_of_sameGalois hTC Z hjoint
    (by change _ < N.μ; rw [← hlev]; exact hjoint)
  let π : (M.bIdx ⊕ ι) ⊕ γ ≃ (ι ⊕ M.bIdx) ⊕ γ :=
    Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _)
  have hdiag : W.DiagramEq (X := M.Y) (Y := q'.host)
      (alignJoint (Equiv.refl _)
        (typeJoint (p := asTuple M.incl M.incl_arrow (seqJoint M.b t)) Z))
      (alignJoint (Equiv.refl _) (typeJoint (p := q') Z)) := by
    refine infra_79s_dEq_transport hD π (fun x => ?_) (fun x => ?_)
    · rcases x with (j | i) | k <;> rfl
    · rcases x with (j | i) | k
      · rfl
      · rfl
      · change (⟨(Z k).1, N.incl.onVertex (Z k).1 (e'.onVertex (Z k).1 (Z k).2)⟩ :
            Occurrence K S (W.asSystem N.hμ N.Y)) =
          ⟨(Z k).1, N.incl.onVertex (Z k).1 (e.onVertex (Z k).1 (Z k).2)⟩
        have hk := hagree (Sum.inr k)
        change (⟨(Z k).1, e'.onVertex (Z k).1 (Z k).2⟩ :
            Occurrence K S (W.asSystem N.hμ N.X)) = ⟨(Z k).1, e.onVertex (Z k).1 (Z k).2⟩ at hk
        rw [eq_of_heq (Sigma.mk.inj hk).2]
  -- relative isolation identifies the two types
  obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, hv⟩ :=
    H q' (Equiv.refl _) hlev.symm hmarg hdiag
  refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, fun i => ?_⟩
  rcases i with i | j
  · exact hv (Sum.inr i)
  · exact hv (Sum.inl j)

end
end AEC
end

/-! ### From infra_9_5_joint_one -/
section
/-!
# Lemma 9.5 (joint form) in dimension one

aec.tex, "Proof of Lemma 9.5 and Theorem 9.6": "For `n = 1`, its only proper projection is its
base. Theorem 9.3 identifies the full-scheme diagrams on that base with its projected diagrams.
The given base arrow preserves the latter, proving the assertion."

In Lean: for `C_1` produced by `CubeScheme.IteratedIncrement`, every boundary element lies in the
lower layer (the base). The increment's `lower_comparison` identifies `C_1`-diagrams of retained
lists with `C_0`-diagrams of their projections; the boundary map induces a full arrow of `C_0`
(`CubeScheme.Layer.lowerSystemArrow`), which is permitted because the boundary map preserves
the marks of the base, including any named data of the root (`Increment.lower_permitted`), and
permitted arrows preserve bounded diagrams (`WorkingScheme.diagram_preserved`).
-/


namespace AEC
section

universe u

open FirstOrder Cardinal

/-- Move a tagged boundary element along an equality of faces. -/
theorem CubeScheme.boundaryOcc_transport {K : AbstractElementaryClass.{u}} {n : ℕ}
    (C : CubeScheme K n) {μ : Cardinal.{u}} {hμ : μ ∈ C.W.eligible} {J Kf : C.W.Object μ hμ}
    (h : BoundaryMap K (C.faces hμ J) (C.faces hμ Kf)) {s t : Set (Fin n)} (hst : s = t)
    (hs : IsProper s) (ht : IsProper t) (x : ((C.faces hμ J).obj s).carrier) :
    ∃ y : ((C.faces hμ J).obj t).carrier, C.boundaryOcc J s x = C.boundaryOcc J t y ∧
      C.boundaryOcc Kf s (h.onFace hs x) = C.boundaryOcc Kf t (h.onFace ht y) := by
  subst hst
  exact ⟨x, rfl, rfl⟩

/-- **Lemma 9.5 (joint form) for `n = 1`**, at every eligible level of the iterated
construction and for every boundary map. -/
theorem infra_9_5_joint_one (K : AbstractElementaryClass.{u}) (D : CubeScheme K 1)
    {W : WorkingScheme K oneVertexShape} {r : StationaryPrescription K _ W}
    {q : StationaryPrescription K _ D.W} (hIter : CubeScheme.IteratedIncrement W r 1 D q) :
    ∀ μ (hμ : μ ∈ D.W.eligible) (J Kf : D.W.Object μ hμ)
      (h : BoundaryMap K (D.faces _ J) (D.faces _ Kf)), h.PreservesMarks D →
      ∀ {α : Type u} (xs : α → BoundaryElt (D.faces _ J)), #α < μ →
        D.W.DiagramEq (X := J) (Y := Kf)
          (fun i => D.boundaryOcc J (xs i).1.1 (xs i).2)
          (fun i => D.boundaryOcc Kf (xs i).1.1 (h.onFace (xs i).1.2 (xs i).2)) := by
  intro μ hμ J Kf h hm α xs hα
  cases hIter with
  | succ prev working step lift iso =>
  cases prev with
  | zero root _ _ =>
  let L := step.lower
  let v0 : (cubeShape.{u} 0).Vertex := ⟨∅⟩
  have hw0 : (L.vmap v0).down = ∅ := by
    rw [L.face]
    simp [CubeScheme.layerFace]
  have hw : IsProper (L.vmap v0).down := by
    rw [hw0]
    exact fun heq => Set.empty_ne_univ heq
  have hy : ∀ i, ∃ y : ((D.faces hμ J).obj (L.vmap v0).down).carrier,
      D.boundaryOcc J (xs i).1.1 (xs i).2 = D.boundaryOcc J _ y ∧
      D.boundaryOcc Kf (xs i).1.1 (h.onFace (xs i).1.2 (xs i).2) =
        D.boundaryOcc Kf _ (h.onFace hw y) := fun i =>
    D.boundaryOcc_transport h ((IsProper.fin_one_eq_empty (xs i).1.2).trans hw0.symm)
      (xs i).1.2 hw (xs i).2
  choose y hy1 hy2 using hy
  rw [show (fun i => D.boundaryOcc J (xs i).1.1 (xs i).2) =
      fun i => D.boundaryOcc J _ (y i) from funext hy1,
    show (fun i => D.boundaryOcc Kf (xs i).1.1 (h.onFace (xs i).1.2 (xs i).2)) =
      fun i => D.boundaryOcc Kf _ (h.onFace hw (y i)) from funext hy2]
  let ys : L.toSchemeProjection.Retained J α := fun i => ⟨v0, y i⟩
  let ys' : L.toSchemeProjection.Retained Kf α := fun i => ⟨v0, h.onFace hw (y i)⟩
  show D.W.DiagramEq (X := J) (Y := Kf) (L.toSchemeProjection.full ys)
    (L.toSchemeProjection.full ys')
  refine (step.lower_comparison J Kf ys ys' hα hα).mpr ?_
  let g := CubeScheme.Layer.lowerSystemArrow (L := L) J Kf h
  have hg : _ := step.lower_permitted working h hm
  have hp := _root_.AEC.WorkingScheme.diagram_preserved _ (L.obj J) (L.obj Kf) g hg
    (L.toSchemeProjection.proj ys) hα hα
  have hproj : L.toSchemeProjection.proj ys' = fun i =>
      ⟨(L.toSchemeProjection.proj ys i).1,
        g.onVertex (L.toSchemeProjection.proj ys i).1 (L.toSchemeProjection.proj ys i).2⟩ := by
    funext i
    refine Sigma.ext rfl (heq_of_eq ?_)
    change (L.iso Kf v0) (h.onFace hw (y i)) =
      (L.iso Kf v0) (h.onFace hw ((L.iso J v0).symm (L.iso J v0 (y i))))
    exact congrArg (fun z => L.iso Kf v0 (h.onFace hw z)) (Language.Equiv.symm_apply_apply _ _).symm
  rw [hproj]
  exact hp

end
end AEC
end
