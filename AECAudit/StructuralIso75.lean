module

public import AECAudit.AuditedDefs
public import AECAudit.EqPattern
public import AEC.Section7.GeneralPackage

@[expose] public section

/-!
# Why `general_proposition_7_5` needs `IsOrdinaryScheme`

In the single-model scheme of pure sets, keep the same objects, arrows, presentations and
diagrams, but designate as structural only those bijections with a fixed point on the common
carrier. This is invisible on bounded lists: a matching bijection can be changed off the
lists to fix a fresh point. The resulting `WorkingScheme` is still a working package, but it
is **not ordinary**: bijective arrows need not be structural. English Prop 7.5’s “isomorphism”
for unmarked schemes is bijectivity, so the Lean statement carries `IsOrdinaryScheme W`.
-/

namespace AEC.Audit

universe u
open Cardinal FirstOrder

private theorem singleEligible {K : AbstractElementaryClass.{u}} (P : SingleModelData K) :
    EligibleSubclass P.eligible P.eligible := by
  refine ⟨Set.Subset.rfl, P.exists_ge, ⟨?_⟩⟩
  intro f hf hs
  change (⨆ n, f n) ∈ P.eligible
  have hle (n : ℕ) := le_ciSup (f := f) bddAbove_of_small n
  have hi := (P.aleph0_le (hf 0)).trans (hle 0)
  have below {θ} (hθ : θ < ⨆ n, f n) := (lt_ciSup_iff' (f := f) bddAbove_of_small).mp hθ
  refine ⟨⟨⟨hi, ⟨(aleph0_pos.trans_le hi).ne', ?_⟩, ?_⟩, ?_⟩, (hf 0).2.trans_le (hle 0)⟩
  · intro θ hθ
    obtain ⟨n, hn⟩ := below hθ
    exact ((hf n).1.working.strongLimit.isStrongPrelimit hn).trans_le (hle n)
  · rw [Ordinal.iSup_ord]
    exact cof_iSup_nat_of_strictMono _ (fun _ _ h => ord_lt_ord.mpr (hs h))
  · intro g hg
    refine ⟨fun θ hθ hθμ => ?_⟩
    obtain ⟨n, hn⟩ := below hθμ
    exact (((hf n).1.closed g hg).below θ hθ hn).trans_le (hle n)

private noncomputable abbrev Sets := allSetsAEC.{u}

private def HasFix {μ : Cardinal.{u}} {X Y : SMObject Sets μ}
    (f : SystemArrow Sets oneVertexShape (X.system) (Y.system)) : Prop :=
  ∃ x, f.onVertex PUnit.unit x = x

private theorem matchWithFix (P : SingleModelData Sets) {μ : Cardinal.{u}} {hμ : μ ∈ P.eligible}
    (X Y : SMObject Sets μ) {α : Type u}
    (xs : α → Occurrence Sets oneVertexShape X.system) (ys : α → Occurrence Sets oneVertexShape Y.system)
    (hα : #α < μ) (hd : P.scheme.DiagramEq (hμ := hμ) (hν := hμ) X Y xs ys) :
    ∃ f : SystemArrow Sets oneVertexShape X.system Y.system,
      (P.scheme.IsStructIso (hμ := hμ) X Y f ∧ HasFix f) ∧ ∀ i, ys i = f.mapOcc (xs i) := by
  classical
  obtain ⟨g, hg, hm⟩ := (P.scheme.diagram_iso X Y xs ys hα).1 hd
  let F := g.onVertex PUnit.unit
  have hF (i : α) : Y.val (ys i) = F (X.val (xs i)) := congrArg Y.val (hm i)
  let U := Set.range (X.val ∘ xs) ∪ Set.range (Y.val ∘ ys)
  have hU : #U < μ := (mk_union_le _ _).trans_lt (add_lt_of_lt (P.aleph0_le hμ)
    (mk_range_le.trans_lt hα) (mk_range_le.trans_lt hα))
  obtain ⟨z, hz⟩ : ∃ z, z ∉ U := by
    by_contra! h
    rw [show U = Set.univ from Set.eq_univ_of_forall h, mk_univ] at hU
    exact (X.card.ge.not_gt hU)
  let s := Equiv.swap (F z) z
  let g' : SystemArrow Sets oneVertexShape X.system Y.system := oneVertexArrow (K := Sets) (hM := X.mem) (hN := Y.mem)
    (embOf (M := X.model) (N := Y.model) (fun x => s (F x)) (s.injective.comp F.injective)) trivial
  refine ⟨g', ⟨fun _ => s.bijective.comp (hg PUnit.unit), z, Equiv.swap_apply_left ..⟩, fun i => ?_⟩
  refine (Y.occ_val _).symm.trans ((congrArg Y.occ ?_).trans (Y.occ_val _))
  change Y.val (ys i) = s (F (X.val (xs i)))
  rw [← hF i]
  apply (Equiv.swap_apply_of_ne_of_ne ?_ ?_).symm
  · intro h
    exact hz (Or.inl ⟨i, F.injective ((hF i).symm.trans h)⟩)
  · intro h
    exact hz (Or.inr ⟨i, h⟩)

private noncomputable def fixScheme (P : SingleModelData Sets) : WorkingScheme Sets oneVertexShape :=
  { P.scheme with
    IsStructIso := fun {_} {hμ} X Y f => P.scheme.IsStructIso (hμ := hμ) X Y f ∧ HasFix f
    isStructIso_bijective := fun _ _ _ h => h.1
    isStructIso_refl := fun {μ} {hμ} X =>
      ⟨P.scheme.isStructIso_refl (hμ := hμ) X, (mk_ne_zero_iff.mp
        ((mk_ord_toType μ).trans_ne (aleph0_pos.trans_le (P.aleph0_le hμ)).ne')).some, rfl⟩
    structural_iso := fun _ _ _ _ => trivial
    diagram_iso := fun {_ _} {hμ} X Y xs ys hα =>
      ⟨fun hd => matchWithFix P (hμ := hμ) X Y xs ys hα hd, fun ⟨f, hf, hm⟩ =>
        (P.scheme.diagram_iso (hμ := hμ) X Y xs ys hα).2 ⟨f, hf.1, hm⟩⟩ }

private theorem fixPackage (P : SingleModelData Sets.{u}) : IsWorkingPackage (fixScheme P) := by
  obtain ⟨u, d, s, ex⟩ := P.isWorkingPackage.core
  refine isWorkingPackage_of_core (W := fixScheme P)
    ⟨⟨@u.union⟩, ⟨@d.downward⟩, ⟨@s.saturated⟩, ⟨@ex.exhaustion⟩⟩ ?_
  obtain ⟨fs, pres, e, hedge, harr, honto, hnat⟩ := P.hasTermPresentations.present
  refine ⟨⟨fs⟩, fs, @pres, @e, @hedge, @harr, ?_, @hnat⟩
  intro μ hμ X
  obtain ⟨I, _, _, _, hc, _, _⟩ := honto hμ X
  have he : #PEmpty.{u+1} < μ := by
    rw [mk_pempty]; exact aleph0_pos.trans_le (P.aleph0_le hμ)
  obtain ⟨f, hf, -⟩ := matchWithFix P (hμ := hμ) (pres hμ I hc) X _ _ he
    (P.scheme.diagram_empty (hμ := hμ) (hν := hμ) _ _)
  exact ⟨I, inferInstance, inferInstance, inferInstance, hc, f, hf⟩

private theorem existsDerangement {α : Type u} (h : ℵ₀ ≤ #α) :
    ∃ e : α ≃ α, ∀ x, e x ≠ x := by
  obtain ⟨d⟩ : Nonempty (α ≃ α ⊕ α) := Cardinal.eq.mp (by simp [mk_sum, add_eq_self h])
  refine ⟨(d.trans (Equiv.sumComm α α)).trans d.symm, fun x hx => ?_⟩
  have h' : (Equiv.sumComm α α) (d x) = d x := by simpa using congrArg d hx
  generalize d x = y at h'
  cases y <;> cases h'

/-- Package-legal fixed-point strengthening of `IsStructIso` is not an ordinary scheme: a
fixed-point-free derangement of an infinite carrier is bijective but not structural. -/
theorem fixScheme_not_ordinary (P : SingleModelData Sets.{u}) :
    ¬ IsOrdinaryScheme (fixScheme P) := by
  classical
  intro hord
  obtain ⟨μ, hle, hμP⟩ := P.exists_ge ℵ₀
  let W := fixScheme P
  let hμ : μ ∈ W.eligible := hμP
  let X : W.Object μ hμ := ⟨eStr _, trivial⟩
  have hinf : ℵ₀ ≤ #μ.ord.ToType := (P.aleph0_le hμP).trans_eq (mk_ord_toType μ).symm
  obtain ⟨d, hd⟩ := existsDerangement hinf
  let f : SystemArrow Sets oneVertexShape (W.asSystem hμ X) (W.asSystem hμ X) :=
    oneVertexArrow (K := Sets) (embOf (M := X.model) (N := X.model) d d.injective) trivial
  have hbij : ∀ v, Function.Bijective (f.onVertex v) := fun _ => d.bijective
  have hstruct : W.IsStructIso (X := X) (Y := X) f := (hord X X f).mpr hbij
  obtain ⟨z, hz⟩ := hstruct.2
  exact hd z hz

/-- Sanity: `fixScheme` remains a working package, so the obstruction is specifically
ordinariness, not Def 5.2 package legality. -/
theorem fixScheme_is_working_package (P : SingleModelData Sets.{u}) :
    IsWorkingPackage (fixScheme P) :=
  fixPackage P

end AEC.Audit
