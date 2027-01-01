module

public import AEC.Section8.Lemma84Layout
public import AEC.Section7.Infra_79s_s0_b
public import AEC.Section7.RelativeIsolation
public import AEC.Section8.Lemma84Route
public import AEC.Section8.TiedAlongGeneral
public import AEC.Section6.BoundedProducts
public import AEC.Section6.Infra_67s
public import AEC.Section7.AllDominated
public import AEC.Section6.ApproximationSequence
public import AEC.Section8.Infra_82_s0
public import AEC.Section7.Infra_72s
public import AEC.Section6.Infra_610s_b_b
public import AEC.Section8.Infra_83_s3
public import AEC.Section8.Lemma83GeneralChartPresentation
public import AEC.Section7.GeneralIsolation
public import AEC.Section5.NamedWorkingScheme
public import AEC.Section7.Infra_79s_s0_a
public import AEC.Section6.Results
public import AEC.Section5.EligibleSubclass
public import AEC.Section7.infra_galois_transport_permitted
public import AEC.Section8.DDFixed
public import AEC.Section8.Infra_83_s0
public import AEC.Section8.Lemma83GeneralChartsT
public import AEC.Section7.GeneralDesignatedTesting
public import AEC.Section7.GeneralPackage
public import AEC.Section6.FreeExtension
public import AEC.Section5.PackageClauses
public import AEC.Section7.Infra_72
public import AEC.Section8.Infra_83_s1

@[expose] public section
/-! ### From infra_84_T_section -/
section
/-!
- result: Lemma 8.4, internal lemma
- source: source/openai-tex/build/sections/07-isolation.tex:11-12
- step: the T reading, hosted at the larger level, has a section at the level of A_{H'}.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- REPAIR OF STUB DECOMPOSITION (aec.tex 2802 "A type over an object at a smaller eligible
level is computed in a section of that level"; aec.tex 2916 "The type tp(w/A) is a small-level
type, computed by taking a level-ν section containing A and w"). The reading of `(b, u)` in
`Tt` over `A_{H'}` is hosted at `F.μ`. `infra_79s_tuple_section` supplies a host at the level
of `A_{H'}` (`F.M.μ` by `B.hlev'`). The section arrow into `Tt`, against the identity on `Tt`,
is the Galois witness. The arrow is returned so a same-level amalgam can be pushed into `Tt`
by Corollary 6.7.
The second conjunct is the `T'` reading through `iso`. Not the joint with a tuple `z`. -/
theorem infra_84_T_section {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalInUnboundedlyMany K] {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    (hpack : IsWorkingPackage W) {F : Infra84Frame W P} (B : Infra84Built F)
    {ι : Type u} (u : ι → Occurrence K S (W.asSystem F.M.hμ F.M.Y))
    (_hu : #ι < F.ν) :
    let qT :=
      (⟨F.μ, F.hμ, F.Tt, F.cT, F.hcT, F.M.bIdx ⊕ ι,
          Sum.elim (fun j => F.uT.mapOcc (F.M.b j)) (fun i => F.uT.mapOcc (u i))⟩ :
        GaloisTypeRep K S W F.hμ F.C).restrict B.jAH B.hjAH
    let qT' :=
      (⟨F.μ, F.hμ, F.Tt', F.cT', F.hcT', F.M.bIdx ⊕ ι,
          Sum.elim (fun j => F.uT'.mapOcc (F.iso.onY.mapOcc (F.M.b j)))
            (fun i => F.uT'.mapOcc (F.iso.onY.mapOcc (u i)))⟩ :
        GaloisTypeRep K S W F.hμ F.C).restrict B.jAH B.hjAH
    ∃ (hostS hostS' : W.Object B.base.μ B.base.hμ)
      (incl : SystemArrow K S (W.asSystem B.base.hμ B.AH) (W.asSystem B.base.hμ hostS))
      (incl' : SystemArrow K S (W.asSystem B.base.hμ B.AH) (W.asSystem B.base.hμ hostS'))
      (hincl : W.permitted (X := B.AH) (Y := hostS) incl)
      (hincl' : W.permitted (X := B.AH) (Y := hostS') incl')
      (jS : SystemArrow K S (W.asSystem B.base.hμ hostS) (W.asSystem F.hμ F.Tt))
      (jS' : SystemArrow K S (W.asSystem B.base.hμ hostS') (W.asSystem F.hμ F.Tt'))
      (hjS : W.permitted (X := hostS) (Y := F.Tt) jS)
      (hjS' : W.permitted (X := hostS') (Y := F.Tt') jS')
      (val : (F.M.bIdx ⊕ ι) → Occurrence K S (W.asSystem B.base.hμ hostS))
      (val' : (F.M.bIdx ⊕ ι) → Occurrence K S (W.asSystem B.base.hμ hostS')),
      SystemArrow.comp incl jS = qT.incl ∧
      SystemArrow.comp incl' jS' = qT'.incl ∧
      (∀ i, jS.mapOcc (val i) = qT.val i) ∧
      (∀ i, jS'.mapOcc (val' i) = qT'.val i) ∧
      SameGaloisType qT
        (⟨B.base.μ, B.base.hμ, hostS, incl, hincl, F.M.bIdx ⊕ ι, val⟩ :
          GaloisTypeRep K S W B.base.hμ B.AH)
        (Equiv.refl (F.M.bIdx ⊕ ι)) (Equiv.refl (F.M.bIdx ⊕ ι)) ∧
      SameGaloisType qT'
        (⟨B.base.μ, B.base.hμ, hostS', incl', hincl', F.M.bIdx ⊕ ι, val'⟩ :
          GaloisTypeRep K S W B.base.hμ B.AH)
        (Equiv.refl (F.M.bIdx ⊕ ι)) (Equiv.refl (F.M.bIdx ⊕ ι)) := by
  classical
  have hlev : B.base.μ = F.ν := B.hlev'.trans F.hM
  have hle : B.base.μ ≤ F.μ := le_of_lt (hlev.symm ▸ F.hνμ)
  have hidx : #(F.M.bIdx ⊕ ι) ≤ B.base.μ := by
    have hbFin : #F.M.bIdx < ℵ₀ := by
      haveI : Finite F.M.bIdx :=
        Finite.of_equiv (Fin P.n) (F.M.realEq.trans (P.arity F.M.hμ F.M.X)).symm
      exact Cardinal.lt_aleph0_of_finite _
    have hι : #ι < B.base.μ := hlev.symm ▸ _hu
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact (Cardinal.add_lt_of_lt (W.eligible_infinite _ B.base.hμ)
      (lt_of_lt_of_le hbFin (W.eligible_infinite _ B.base.hμ)) hι).le
  let qT :=
    (⟨F.μ, F.hμ, F.Tt, F.cT, F.hcT, F.M.bIdx ⊕ ι,
        Sum.elim (fun j => F.uT.mapOcc (F.M.b j)) (fun i => F.uT.mapOcc (u i))⟩ :
      GaloisTypeRep K S W F.hμ F.C).restrict B.jAH B.hjAH
  let qT' :=
    (⟨F.μ, F.hμ, F.Tt', F.cT', F.hcT', F.M.bIdx ⊕ ι,
        Sum.elim (fun j => F.uT'.mapOcc (F.iso.onY.mapOcc (F.M.b j)))
          (fun i => F.uT'.mapOcc (F.iso.onY.mapOcc (u i)))⟩ :
      GaloisTypeRep K S W F.hμ F.C).restrict B.jAH B.hjAH
  have hidxT : #qT.idx ≤ B.base.μ := by
    change #(F.M.bIdx ⊕ ι) ≤ B.base.μ
    exact hidx
  have hidxT' : #qT'.idx ≤ B.base.μ := by
    change #(F.M.bIdx ⊕ ι) ≤ B.base.μ
    exact hidx
  obtain ⟨hostS, jS, incl, val, hjS, hincl, hc, hval⟩ :=
    infra_79s_tuple_section hpack F.Tt qT.incl qT.incl_arrow qT.val hle hidxT
  obtain ⟨hostS', jS', incl', val', hjS', hincl', hc', hval'⟩ :=
    infra_79s_tuple_section hpack F.Tt' qT'.incl qT'.incl_arrow qT'.val hle hidxT'
  refine ⟨hostS, hostS', incl, incl', hincl, hincl', jS, jS', hjS, hjS', val, val',
    hc, hc', hval, hval', ?_, ?_⟩
  · refine ⟨F.μ, F.hμ, F.Tt, SystemArrow.refl _, jS,
      W.structural_iso _ _ _ (W.isStructIso_refl _), hjS, ?_, ?_⟩
    · intro v
      have hright := congrArg (fun g => g.onVertex v) hc
      change (jS.onVertex v).comp (incl.onVertex v) = qT.incl.onVertex v at hright
      have hleft : ((SystemArrow.refl _).onVertex v).comp (qT.incl.onVertex v) =
          qT.incl.onVertex v :=
        Language.Embedding.refl_comp _
      exact hleft.trans hright.symm
    · intro i
      have hv := hval i
      change (⟨(qT.val i).1, ((SystemArrow.refl _).onVertex (qT.val i).1) (qT.val i).2⟩ :
          Occurrence K S (W.asSystem F.hμ F.Tt)) =
        ⟨(val i).1, jS.onVertex (val i).1 (val i).2⟩
      change qT.val i = jS.mapOcc (val i)
      exact hv.symm
  · refine ⟨F.μ, F.hμ, F.Tt', SystemArrow.refl _, jS',
      W.structural_iso _ _ _ (W.isStructIso_refl _), hjS', ?_, ?_⟩
    · intro v
      have hright := congrArg (fun g => g.onVertex v) hc'
      change (jS'.onVertex v).comp (incl'.onVertex v) = qT'.incl.onVertex v at hright
      have hleft : ((SystemArrow.refl _).onVertex v).comp (qT'.incl.onVertex v) =
          qT'.incl.onVertex v :=
        Language.Embedding.refl_comp _
      exact hleft.trans hright.symm
    · intro i
      have hv := hval' i
      change (⟨(qT'.val i).1, ((SystemArrow.refl _).onVertex (qT'.val i).1) (qT'.val i).2⟩ :
          Occurrence K S (W.asSystem F.hμ F.Tt')) =
        ⟨(val' i).1, jS'.onVertex (val' i).1 (val' i).2⟩
      change qT'.val i = jS'.mapOcc (val' i)
      exact hv.symm

end
end AEC
end

/-! ### From infra_84_align_common -/
section
/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:428-446
- step: One equivalence aligns both joint lists with the layout list.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The shared reindex from the concatenated joint index to the empty-parameter joint index
used by `infra_79s_diagramEq_of_sameGalois`. -/
def infra84AlignE (ι bIdx β : Type u) :
    (ι ⊕ bIdx) ⊕ β ≃ ((ι ⊕ bIdx) ⊕ β) ⊕ PEmpty.{u + 1} :=
  (Equiv.sumEmpty ((ι ⊕ bIdx) ⊕ β) PEmpty.{u + 1}).symm

/-- Both joint lists, composed with one equivalence `e`, equal the layout list composed with
that same `e`. The equivalence is built at the index `(ι ⊕ bIdx) ⊕ β`, not at either tuple's
`.idx` field. -/
theorem infra_84_align_common {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {F : Infra84Frame W P} (B : Infra84Built F)
    {ι β : Type u} (u : ι → Occurrence K S (W.asSystem F.M.hμ F.M.Y))
    (z : β → Occurrence K S (W.asSystem B.base.hμ B.AH)) :
    let e := infra84AlignE ι F.M.bIdx β
    let Z : PEmpty.{u + 1} → Occurrence K S (W.asSystem B.base.hμ B.AH) := fun p => p.elim
    (alignJoint (Equiv.refl ((ι ⊕ F.M.bIdx) ⊕ β))
        (typeJoint (p := B.jointT u z) Z)) ∘ e = (B.jointT u z).val ∧
    (alignJoint (Equiv.refl ((ι ⊕ F.M.bIdx) ⊕ β))
        (typeJoint (p := B.jointUH u z) Z)) ∘ e = (B.jointUH u z).val ∧
    (alignJoint (Equiv.refl ((ι ⊕ F.M.bIdx) ⊕ β))
        (typeJoint (p := B.jointT' u z) Z)) ∘ e = (B.jointT' u z).val := by
  intro e Z
  refine ⟨?_, ?_, ?_⟩
  · funext k
    rcases k with ((i | j) | z)
    all_goals
      unfold e
      simp [infra84AlignE, alignJoint, typeJoint, Equiv.sumEmpty_symm_apply, Equiv.refl_symm]
  · funext k
    rcases k with ((i | j) | z)
    all_goals
      unfold e
      simp [infra84AlignE, alignJoint, typeJoint, Equiv.sumEmpty_symm_apply, Equiv.refl_symm]
  · funext k
    rcases k with ((i | j) | z)
    all_goals
      unfold e
      simp [infra84AlignE, alignJoint, typeJoint, Equiv.sumEmpty_symm_apply, Equiv.refl_symm]

end
end AEC
end

/-! ### From infra_84_bound_general -/
section
/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:437-454
- step: Proposition 6.3's bound, with ν closed under the testing and placement costs.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.4 proof, aec.tex 3415): "Proposition 6.3 gives a bound depending on the
candidate arity and the fixed template, not on H, H' or V." aec.tex 3417: "Close ν under the
testing and placement costs for this fixed layout." -/
theorem infra_84_bound_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (_hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K] :
    Infra84Bound W := by
  intro T5 hT5
  obtain ⟨TT⟩ := infra_72_testing_tail W _hW T5 hT5
  refine ⟨TT.g, TT.T, ⟨?_, TT.subclass.2.1⟩, TT.subclass.1, ?_⟩
  · intro μ hμ
    exact hT5.1 (TT.subclass.1 hμ)
  · intro μ hμ σ hσ hσμ
    exact (TT.mem hμ).2.2 σ hσ hσμ

end
end AEC
end

/-! ### From infra_84_built_V -/
section
/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:411-412
- step: Include the questioned tuple from C over A in a level-ν subobject V ≤ C.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (aec.tex 3407): "Given a questioned bounded tuple from C, include it over A in a
level-ν subobject V ≤ C." `iAV` then `jVC` is `A → C`, and every entry of the questioned
`C`-tuple is in the image of `jVC`. This is `infra_84_subobject_general`, not the joint-type
comparison. -/
theorem infra_84_built_V {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    (hsub : Infra84Subobject W) (F : Infra84Frame W P) : Nonempty (Infra84Hull F) := by
  have hle : F.M.μ ≤ F.μ := F.hM.symm ▸ F.hνμ.le
  have hlt : #F.questC < F.ν := by
    refine lt_of_le_of_lt ?_ F.hquest
    exact le_add_self
  have hcard : #F.questC ≤ F.M.μ := (F.hM.symm ▸ hlt).le
  obtain ⟨V, i, j, hi, hj, hcomp, hcov⟩ :=
    hsub hle F.C F.M.X F.aC F.haC F.ZC hcard
  refine ⟨{
    V := V, iAV := i, hiAV := hi, jVC := j, hjVC := hj, hcomp := hcomp
    hcover := ?_
  }⟩
  intro a
  obtain ⟨y, hy⟩ := hcov a
  exact ⟨y, hy⟩

end
end AEC
end

/-! ### From infra_84_built_marg -/
section
/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:429-430
- step: The marginal of b over A_{H'} is the prescribed free extension.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (aec.tex 3412): "the marginal of b over A_{H'} is the prescribed free extension."
Inside `U_{H'}` this is the marked pair at `H'` (`Lemma83Conclusion`). Inside `T` it is `b/C`,
the prescribed extension, restricted along `A_{H'} → C` (`P.TiedAlongGeneral`,
`infra_82_sameGalois_restrict_general`). The same holds in `T'` through `U ≃ U'`. This is the
marginal of the mark, not the joint type of a tuple `u` with a tuple of `A_{H'}`. -/
theorem infra_84_built_marg {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    (hpack : IsWorkingPackage W) (hTA : P.TiedAlongGeneral) {F : Infra84Frame W P}
    (B : Infra84Built F) (hap : General.AmalgamationAt W F.hμ) : Infra84Marg B := by
  have hμle : F.M.μ ≤ F.μ := F.hM.symm ▸ F.hνμ.le
  have hpν : (P.assign B.base.hμ B.AH).ν ≤ F.μ := by
    rw [P.assign_level]
    exact B.hlev'.symm ▸ hμle
  have one
      {Tt : W.Object F.μ F.hμ}
      (cT : SystemArrow K S (W.asSystem F.hμ F.C) (W.asSystem F.hμ Tt))
      (hcT : W.permitted (X := F.C) (Y := Tt) cT)
      (val : F.M.bIdx → Occurrence K S (W.asSystem F.hμ Tt))
      (e : F.M.bIdx ≃ (P.assign F.hμ F.C).idx)
      (hb : SameGaloisType
        (⟨F.μ, F.hμ, Tt, cT, hcT, F.M.bIdx, val⟩ : GaloisTypeRep K S W F.hμ F.C)
        (P.assign F.hμ F.C) e (Equiv.refl _)) :
      ∃ e1 : F.M.bIdx ≃ (P.assign B.base.hμ B.AH).idx,
        SameGaloisType
          ((⟨F.μ, F.hμ, Tt, cT, hcT, F.M.bIdx, val⟩ : GaloisTypeRep K S W F.hμ F.C).restrict
            B.jAH B.hjAH)
          (P.assign B.base.hμ B.AH) e1 (Equiv.refl _) := by
    let bC : GaloisTypeRep K S W F.hμ F.C := ⟨F.μ, F.hμ, Tt, cT, hcT, F.M.bIdx, val⟩
    let r1 := (P.assign F.hμ F.C).restrict B.jAH B.hjAH
    have hr1 : r1.ν = F.μ := by
      show (P.assign F.hμ F.C).ν = F.μ
      exact P.assign_level F.hμ F.C
    have hres := infra_79s_sameGalois_restrict B.jAH B.hjAH hb
    obtain ⟨hTied, -⟩ := hTA B.AH F.C B.jAH B.hjAH
    have htrans := infra_79s_trans_at hpack hap hr1 hpν (le_refl F.μ) hTied
      (SameGaloisType.symm hres)
    let eTA := (P.arity B.base.hμ B.AH).trans (P.arity F.hμ F.C).symm
    refine ⟨e.trans eTA.symm, ?_⟩
    exact infra_79s_sameGalois_reindex (SameGaloisType.symm htrans) eTA.symm
      (e.trans eTA.symm) (Equiv.refl _)
      (fun j => Equiv.symm_trans_apply e eTA.symm j)
      (fun j => (Equiv.symm_apply_apply eTA j).symm)
  obtain ⟨e, hb⟩ := F.hb
  obtain ⟨e', hb'⟩ := F.hb'
  have hT := one F.cT F.hcT (fun j => F.uT.mapOcc (F.M.b j)) e hb
  have hT' := one F.cT' F.hcT' (fun j => F.uT'.mapOcc (F.iso.onY.mapOcc (F.M.b j))) e' hb'
  refine ⟨?_, ?_⟩
  · obtain ⟨e1, h⟩ := hT
    exact ⟨e1, h⟩
  · obtain ⟨e1, h⟩ := hT'
    exact ⟨e1, h⟩

end
end AEC
end

/-! ### From infra_84_built_strip -/
section
/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:409-422
- step: Append a strip to H and take the pair-template value at H'.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (aec.tex 3407): "Present (A, U, b) as F^b(H) on a well-order of size ν. ... Append a
universal strip to H, retaining size ν, to obtain H'." The value `(A_{H'}, U_{H'}, b_{H'})` is a
marked pair. The template arrow induced by `H ↪o H'` (`Lemma83Conclusion`, order-embedding
clause) puts `U_H` inside `U_{H'}` over `A_H → A_{H'}` and carries `b` to `b_{H'}`.
`H'` is `H` followed by the universal strip. This is not the joint-type comparison. -/
theorem infra_84_built_strip {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    (D : Lemma83Data W P) (_hstrip : Infra84Strip) (F : Infra84Frame W P)
    (hν : F.ν ∈ D.T) (hM : F.M.μ ∈ D.T) :
    ∃ (I : Type u) (_ : LinearOrder I) (_ : WellFoundedLT I) (_ : Nonempty I)
      (hI : #I ∈ D.T), #I = F.ν ∧
      ∃ (pres : MarkedArrow K S W P F.M (D.val I hI)),
        (∀ v, Function.Bijective (pres.onX.onVertex v)) ∧
        (∀ v, Function.Bijective (pres.onY.onVertex v)) ∧
        ∃ (_ : WellFoundedLT (stripAppend I (RetFiber F.M.μ))),
          ∃ (hI' : #(stripAppend I (RetFiber F.M.μ)) ∈ D.T),
            #(stripAppend I (RetFiber F.M.μ)) = F.ν ∧
            ∃ (step : MarkedArrow K S W P (D.val I hI)
                (D.val (stripAppend I (RetFiber F.M.μ)) hI')),
              (∀ v x, step.onX.onVertex v (D.eX I hI v x) =
                D.eX (stripAppend I (RetFiber F.M.μ)) hI' v
                  ((D.template.onOrder (stripInl I (RetFiber F.M.μ))).onVertex (Sum.inl v) x)) ∧
              ∀ v x, step.onY.onVertex v (D.eY I hI v x) =
                D.eY (stripAppend I (RetFiber F.M.μ)) hI' v
                  ((D.template.onOrder (stripInl I (RetFiber F.M.μ))).onVertex (Sum.inr v) x) := by
  obtain ⟨I, linI, wfI, neI, hI, hcard, pres, hbx, hby⟩ := D.present F.M hM
  letI := linI
  letI := wfI
  letI := neI
  have hcardν : #I = F.ν := hcard.trans F.hM
  have hinf : ℵ₀ ≤ F.M.μ := W.eligible_infinite _ F.M.hμ
  have hcardM : #I = F.M.μ := hcard
  haveI : WellFoundedLT (RetFiber F.M.μ) := inferInstance
  haveI : WellFoundedLT (stripAppend I (RetFiber F.M.μ)) := inferInstance
  haveI : Nonempty (stripAppend I (RetFiber F.M.μ)) :=
    stripAppend_nonempty I (RetFiber F.M.μ)
  have hcard' : #(stripAppend I (RetFiber F.M.μ)) = F.ν :=
    (stripAppend_card hinf hcardM).trans F.hM
  have hI' : #(stripAppend I (RetFiber F.M.μ)) ∈ D.T := hcard'.symm ▸ hν
  refine ⟨I, linI, wfI, neI, hI, hcardν, pres, hbx, hby, ?_, hI', hcard', ?_⟩
  · exact inferInstance
  · exact @Lemma83Data.arrows K S W P D I (stripAppend I (RetFiber F.M.μ))
      linI wfI neI inferInstance inferInstance inferInstance
      (stripInl I (RetFiber F.M.μ)) hI hI'

end
end AEC
end

/-! ### From infra_84_constructor_chart_terms_general -/
section
/-!
Term-level consequences of the constructor's strip chart: the two sides are generated
by their template charts, and the inclusion from the upper base is the template edge.
-/


namespace AEC
section

universe u

open FirstOrder Cardinal

theorem Infra84Built.exists_AH_templateTerm {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {F : Infra84Frame W P} (B : Infra84Built F) (v : S.Vertex)
    (a : ((W.asSystem B.base.hμ B.AH).obj v).carrier) :
    ∃ t : ((@TermTemplate.present K S.doubled B.D.template B.H' B.linH' B.neH').obj
      (Sum.inl v)).carrier,
      @Lemma83Data.eX K S W P B.D B.H' B.linH' B.wfH' B.neH' B.hH' v t = a := by
  letI : LinearOrder B.H' := B.linH'
  letI : WellFoundedLT B.H' := B.wfH'
  letI : Nonempty B.H' := B.neH'
  simpa [Infra84Built.AH, Infra84Built.base] using
    (B.D.eX B.H' B.hH' v).surjective a


/-- In the canonical strip construction, both layout legs are read in the same
`D.template` Y-chart at `I'`. The U-range is the transported Y-chart over `f`; the
AH-range is the template edge applied to the X-chart over `I'`. -/
theorem infra84_canonical_two_leg_ranges {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    (D : Lemma83Data W P) {M : MarkedPair K S W P}
    {I I' : Type u} [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    [LinearOrder I'] [WellFoundedLT I'] [Nonempty I']
    (hI : #I ∈ D.T) (hI' : #I' ∈ D.T) (f : I ↪o I')
    (pres : MarkedArrow K S W P M (D.val I hI))
    (hpresY : ∀ v, Function.Bijective (pres.onY.onVertex v))
    (step : MarkedArrow K S W P (D.val I hI) (D.val I' hI'))
    (hstepY : ∀ v x, step.onY.onVertex v (D.eY I hI v x) =
      D.eY I' hI' v
        ((D.template.onOrder f).onVertex (Sum.inr v) x)) :
    (∀ (v : S.Vertex) (u : ((W.asSystem M.hμ M.Y).obj v).carrier),
      ∃ t : ((D.template.present I).obj (Sum.inr v)).carrier,
      (SystemArrow.comp pres.onY step.onY).onVertex v u =
        D.eY I' hI' v ((D.template.onOrder f).onVertex (Sum.inr v) t)) ∧
    (∀ (v : S.Vertex) (t : ((D.template.present I).obj (Sum.inr v)).carrier), ∃ u,
      (SystemArrow.comp pres.onY step.onY).onVertex v u =
        D.eY I' hI' v ((D.template.onOrder f).onVertex (Sum.inr v) t)) ∧
    (∀ (v : S.Vertex)
      (a : ((W.asSystem (D.val I' hI').hμ (D.val I' hI').X).obj v).carrier),
      ∃ x : ((D.template.present I').obj (Sum.inl v)).carrier,
        (D.val I' hI').incl.onVertex v a =
          D.eY I' hI' v
            ((D.template.present I').edge
              (show S.doubled.specified (Sum.inl v) (Sum.inr v) from rfl) x)) ∧
    (∀ (v : S.Vertex) (x : ((D.template.present I').obj (Sum.inl v)).carrier), ∃ a,
      (D.val I' hI').incl.onVertex v a =
        D.eY I' hI' v
          ((D.template.present I').edge
            (show S.doubled.specified (Sum.inl v) (Sum.inr v) from rfl) x)) := by
  have htransport (v : S.Vertex) (u : ((W.asSystem M.hμ M.Y).obj v).carrier)
      (x : ((D.template.present I).obj (Sum.inr v)).carrier)
      (hu : pres.onY.onVertex v u = D.eY I hI v x) :
      (SystemArrow.comp pres.onY step.onY).onVertex v u =
        D.eY I' hI' v
          ((D.template.onOrder f).onVertex (Sum.inr v) x) := by
    change step.onY.onVertex v (pres.onY.onVertex v u) = _
    rw [hu]
    exact hstepY v x
  have hedge (v : S.Vertex) (x : ((D.template.present I').obj (Sum.inl v)).carrier) :
      (D.val I' hI').incl.onVertex v (D.eX I' hI' v x) =
        D.eY I' hI' v
          ((D.template.present I').edge
            (show S.doubled.specified (Sum.inl v) (Sum.inr v) from rfl) x) :=
    (D.values I' hI').2.1 v x
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v u
    let x := (D.eY I hI v).symm (pres.onY.onVertex v u)
    refine ⟨x, ?_⟩
    calc
      _ = (SystemArrow.comp pres.onY step.onY).onVertex v
          u := rfl
      _ = _ := htransport v u x ((D.eY I hI v).apply_symm_apply _).symm
  · intro v t
    obtain ⟨u, hu⟩ := (hpresY v).2 (D.eY I hI v t)
    refine ⟨u, ?_⟩
    calc
      _ = (SystemArrow.comp pres.onY step.onY).onVertex v
          u := rfl
      _ = _ := htransport v u t hu
  · intro v a
    let x := (D.eX I' hI' v).symm a
    refine ⟨x, ?_⟩
    calc
      _ = (D.val I' hI').incl.onVertex v (D.eX I' hI' v x) :=
        congrArg ((D.val I' hI').incl.onVertex v)
          ((D.eX I' hI' v).apply_symm_apply _).symm
      _ = _ := hedge v x
  · intro v x
    refine ⟨D.eX I' hI' v x, ?_⟩
    exact hedge v x

end
end AEC
end

/-! ### From infra_84_cor67_general -/
section
/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:418-419
- step: Corollary 6.7 embeds A_{H'} into C over the copy of V.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.4 proof, aec.tex 3407): "Corollary 6.7 then embeds A_{H'} into C over this
copy of V." aec.tex 2664: "Let ν < µ be sufficiently closed eligible levels. If A → B are ν-objects
and A → N is an arrow into a µ-object, then there is an arrow B → N extending the given arrow
on A." -/
theorem infra_84_cor67_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (_hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K] :
    Infra84Cor67 W :=
  fun T5 hT5 => infra_67s_realize_larger W _hW T5 hT5

end
end AEC
end

/-! ### From infra_84_embed_general -/
section
/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:416-417
- step: The presentation-invariant universal-strip result embeds V over A into A_{H'}.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.4 proof, aec.tex 3407): "The presentation-invariant universal-strip result
embeds V over A into A_{H'}." That result is Proposition 6.15 (aec.tex 2761). -/
theorem infra_84_embed_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (_hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K] :
    Infra84Embed W := by
  intro T5 hT5
  obtain ⟨TT⟩ := infra_72_testing_tail W _hW T5 hT5
  refine ⟨TT, ?_⟩
  intro ν hνT hν J _ _ _ hJ hJp B f hf
  exact infra_67s_strip_embed _hW TT hνT hν J hJ hJp B f hf

end
end AEC
end

/-! ### From infra_84_iso_over_A -/
section
/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:428-429
- step: A bounded tuple of U, together with b, is isolated over A.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (aec.tex 3412): "each bounded tuple of U, together with b, is isolated over A".
The marked pair's `dominated` field is Definition 7.4: `tp(b, u / A)` is isolated relative to
`b`. The index order is `(b, u)`, the mark first. This is one isolated type, not the joint
type with a tuple of `A_{H'}`. -/
theorem infra_84_iso_over_A {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} (F : Infra84Frame W P)
    {ι : Type u} (u : ι → Occurrence K S (W.asSystem F.M.hμ F.M.Y)) (hu : #ι < F.ν) :
    IsRelativelyIsolated (uIdx := F.M.bIdx) (cIdx := ι)
      (asTuple F.M.incl F.M.incl_arrow (seqJoint F.M.b u)) (Equiv.refl (F.M.bIdx ⊕ ι)) :=
  F.M.dominated ι u (F.hM.symm ▸ hu)

end
end AEC
end

/-! ### From infra_84_joint_C_marg -/
section
/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:401-419
- step: The marginal of b over C is the mixed free lift of b/A.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- REPAIR OF STUB DECOMPOSITION (aec.tex 3405 "b/C and b′/C are the prescribed free
extensions"). `Infra84Frame.hb` is only `SameGaloisType` with `P.assign` of `C`.
`StationaryPrescription.along` is the untied `IsFreeLift` of the assignment, which does not
give `General.IsTiedFreeMixed`. The tied reading is `P.TiedAlongGeneral` (aec.tex 3303 "for
every arrow X → X', including an arrow between eligible levels, p_{X'} is the free extension
of p_X"), already a hypothesis of `lemma_8_4`. With `MarkedPair.realizes` and the commuting
square `hsq`, `infra_82_mark_tied_general` is the marginal. No new mixed-transport stub. -/
theorem infra_84_joint_C_marg {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    (hTA : P.TiedAlongGeneral) (F : Infra84Frame W P) :
    General.IsTiedFreeMixed F.aC
      (asTuple F.M.incl F.M.incl_arrow F.M.b)
      (⟨F.μ, F.hμ, F.Tt, F.cT, F.hcT, F.M.bIdx, fun j => F.uT.mapOcc (F.M.b j)⟩ :
        GaloisTypeRep K S W F.hμ F.C)
      (Equiv.refl F.M.bIdx) := by
  obtain ⟨e, hb⟩ := F.hb
  have hle : F.M.μ ≤ F.μ := F.hM.symm ▸ F.hνμ.le
  exact infra_82_mark_tied_general P hTA hle F.M.incl F.M.incl_arrow F.cT F.hcT F.aC F.haC
    F.uT F.huT F.hsq F.M.b (fun j => F.uT.mapOcc (F.M.b j)) (Equiv.refl _) F.M.realEq
    F.M.realizes e hb (fun i => by simp only [Equiv.refl_apply])


end
end AEC
end

/-! ### From infra_84_joint_U_ext -/
section
/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:428-446
- step: The layout extends tp(b, u/A) along A → A_{H'}.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- REPAIR OF STUB DECOMPOSITION (aec.tex 3411–3412). The tuple of `(b, u)` in `U_{H'}`
restricts along `A → A_{H'}` to `tp(b, u/A)`. The arrow is the template arrow
(`presIso.onX ≫ step.onX`), and the values are the images under the `Y`-clause of that
arrow. -/
theorem infra_84_joint_U_ext {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {F : Infra84Frame W P} (B : Infra84Built F)
    {ι : Type u} (u : ι → Occurrence K S (W.asSystem F.M.hμ F.M.Y))
    (_hu : #ι < F.ν) :
    SameGaloisType
      (asTuple F.M.incl F.M.incl_arrow (seqJoint F.M.b u))
      ((⟨F.M.μ, F.M.hμ, B.UH, B.layA, B.hlayA, F.M.bIdx ⊕ ι,
          Sum.elim (fun j => B.layU.mapOcc (F.M.b j)) (fun i => B.layU.mapOcc (u i))⟩ :
          GaloisTypeRep K S W B.base.hμ B.AH).restrict B.aAH B.haAH)
      (Equiv.refl _) (Equiv.refl _) := by
  refine ⟨F.M.μ, F.M.hμ, B.UH, B.layU, SystemArrow.refl _, B.hlayU,
    W.structural_iso _ _ (SystemArrow.refl _) (W.isStructIso_refl _), ?_, ?_⟩
  · intro v
    ext x
    have hglue := congrFun (congrArg (fun f => f.onVertex v) B.hglue) x
    simp only [SystemArrow.comp, SystemArrow.refl, Language.Embedding.comp_apply,
      Language.Embedding.refl_apply] at hglue ⊢
    exact hglue
  · intro i
    cases i with
    | inl j => rfl
    | inr i => rfl

end
end AEC
end

/-! ### From infra_84_ready_subclass -/
section
/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:386-391
- step: Lemma 7.2, the strip, and Corollary 6.7 hold on one eligible subclass.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- REPAIR OF STUB DECOMPOSITION (not of the paper). aec.tex 3399: "Let ν < µ be sufficiently
closed levels where Lemma 8.3 holds." aec.tex 3417: "Close ν under the testing and placement
costs for this fixed layout." `Infra84Ready` holds at every level of `E` and for every pair
of levels in `E`, not on a proper subtail. The pieces are `infra_72s_ret_subclass` (after
`eligibleTail` at `succ (succ ℵ₀)`), `infra_72s_tied_of_isolated_mixed`, the strip testing
tail `TT.subclass`, and Corollary 6.7. Each of those is already an `EligibleSubclass`, or is
one by `infra_general_tail_closed_under_subclass` and `EligibleSubclass.tail`.
REPAIR OF STUB DECOMPOSITION (aec.tex 3412 "Lemma 7.2 determines its joint type";
aec.tex 2710 "There is a specified actual type p_B over B, called its free lift").
The class is then cut by `infra_610s_unique`'s tail (`EligibleSubclass.inter`), and the
other clauses restrict along the inclusion. -/
theorem infra_84_ready_subclass {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalInUnboundedlyMany K] (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    (hElig : EligibleSubclass W.eligible W.eligible) :
    ∃ E, EligibleSubclass W.eligible E ∧ Infra84Ready W W.eligible E := by
  classical
  obtain ⟨TT⟩ := infra_72_testing_tail W hW W.eligible hElig
  have hTT : EligibleSubclass W.eligible TT.T := TT.subclass
  obtain ⟨T67, hE67, h67raw⟩ := infra_67s_realize_larger W hW TT.T hTT
  have h67W : EligibleSubclass W.eligible T67 := EligibleSubclass.trans hE67 hTT
  obtain ⟨Tm, hTm, hmixed⟩ := infra_72s_tied_of_isolated_mixed W hW T67 h67W
  have hTmW : EligibleSubclass W.eligible Tm := EligibleSubclass.trans hTm h67W
  obtain ⟨Tr, hEr, hTrTm, hret⟩ := infra_72s_ret_subclass W hW Tm hTmW
  let E0 := eligibleTail Tr (Order.succ (Order.succ ℵ₀))
  have hE0 : EligibleSubclass W.eligible E0 := hEr.tail _
  obtain ⟨Tu, hTu, huniq⟩ := infra_610s_unique W hW W.eligible hElig
  let E := E0 ∩ Tu
  have hE : EligibleSubclass W.eligible E := EligibleSubclass.inter hE0 hTu
  refine ⟨E, hE, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro μ hμE σ _hσ _hσμ hμe A q uIdx cIdx e hq _hcard hlen hiso B f hf qB eB hqB he hm
    have hμ0 : μ ∈ E0 := hμE.1
    have hμTr : μ ∈ Tr := hμ0.1
    have hsame : hμe = hEr.1 hμTr := proof_irrel _ _
    subst hsame
    obtain ⟨β, Z, hZ⟩ := IsIsolatingFragment.of_relativelyIsolated hiso
    obtain ⟨hap, hretr⟩ := hret μ hμTr
    have hσ0 : Order.succ ℵ₀ < μ := (Order.lt_succ (Order.succ ℵ₀)).trans_le hμ0.2
    exact ⟨General.isolation_free hW f hf eB hq hqB he (hretr A) (le_refl ℵ₀) hσ0 hlen,
      β, Z, hZ, General.isolation_restrict hW hap f hf e eB hq hqB hlen Z hZ he hm⟩
  · intro ν μ hνE hμE _hνμ σ _hσ hν _hμ A B f hf q qB eB _uIdx _cIdx e _wι Z
      hνμ' _hcard hidx hq hqb hfrag he hmarg
    exact hmixed A B f hf q qB eB e hνμ' (hTrTm hνE.1.1) (hTrTm hμE.1.1) hidx hq hqb
      (IsRelativelyIsolated.of_fragment hfrag) he hmarg
  · refine ⟨TT, ?_⟩
    intro μ hμE
    exact hE67.1 (hTm.1 (hTrTm hμE.1.1))
  · intro ν μ hνE hμE hν hμ hνμ A B N f i hf hi
    exact h67raw ν μ (hTm.1 (hTrTm hνE.1.1)) (hTm.1 (hTrTm hμE.1.1)) hν hμ hνμ A B N f i hf hi
  · intro ν μ hνE hμE hν hμ hle A B f hf p qB qB' eB eB' hp hidx hq hq' hTF hTF'
    exact huniq ν μ hνE.2 hμE.2 hν hμ hle f hf p qB qB' eB eB' hp hidx hq hq' hTF hTF'

end
end AEC
end

/-! ### From infra_84_strip_general -/
section
/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:413-414
- step: Append a universal strip to H, retaining size ν, to obtain H'.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.4 proof, aec.tex 3407): "Append a universal strip to H, retaining size ν, to
obtain H'." -/
theorem infra_84_strip_general : Infra84Strip.{u} := by
  intro J _ _ ν hν hJ
  exact ⟨stripAppend J (RetFiber ν), inferInstance, stripAppend_nonempty J (RetFiber ν),
    stripInl J (RetFiber ν), stripAppend_card hν hJ⟩

end
end AEC
end

/-! ### From infra_84_strip_iso -/
section
namespace AEC

universe u

open FirstOrder Cardinal

/-- In the pullback presentation used for the strip, the base chart is realized by a
permitted arrow of the original scheme. Retain the actual realization from Lemma 8.3:
an arbitrary bijective identification of the carriers could move a distinguished name. -/
theorem infra_84_strip_iso {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    {D : Template83G W P R DD SL Hc} (chart : Template83ChartBaseTerms D)
    {T : Set Cardinal.{u}} (hT : Tail W.eligible T) (hLang : ∀ μ ∈ T, SL.L.card < μ)
    {μ : Cardinal.{u}} (hμ : μ ∈ T) (I : Type u) [LinearOrder I] [WellFoundedLT I]
    [Nonempty I] [Fact (IsPadded I)] (hcard : #I = μ) (hI : #I ∈ D.T) :
    let N := chPullNaturalPresentation Hc SL.fs SL.pres T hT hLang
    ∃ a : SystemArrow K S (W.asSystem (hT.1 hμ) (N.pres hμ I hcard))
        (W.asSystem (D.hT.1 hI) (D.X I hI)),
      (∀ v, Function.Bijective (a.onVertex v)) ∧
      (∀ v x, a.onVertex v (N.e hμ I hcard v (chart.chartBaseTerm I hI v x)) =
        D.eX I hI v x) ∧ W.permitted _ (D.X I hI) a := by
  subst μ
  obtain ⟨a, ha, hpt⟩ := chart.baseTerm_realizes I hI
  refine ⟨a, ?_, hpt, ha⟩
  intro v
  refine ⟨(a.onVertex v).injective, ?_⟩
  intro y
  obtain ⟨x, rfl⟩ := (D.eX I hI v).surjective y
  exact ⟨_, hpt v x⟩

end AEC
end

/-! ### From infra_84_subobject_general -/
section
/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:411-412
- step: Include a questioned bounded tuple from C over A in a level-ν subobject V ≤ C.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.4 proof, aec.tex 3407): "Given a questioned bounded tuple from C, include it
over A in a level-ν subobject V ≤ C." -/
theorem infra_84_subobject_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) : Infra84Subobject W := by
  classical
  intro μ ν hμ hν hνμ C A f hf ι t hι
  have hinf : ℵ₀ ≤ ν := W.eligible_infinite ν hν
  let joint : Occurrence K S (W.asSystem hν A) ⊕ ι → Occurrence K S (W.asSystem hμ C) :=
    Sum.elim f.mapOcc t
  have hcard : #(Occurrence K S (W.asSystem hν A) ⊕ ι) ≤ ν := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact (add_le_add (General.cardOcc A) hι).trans (add_eq_self hinf).le
  obtain ⟨V, j, hj, hcov⟩ := hpack.2.1.downward hμ hν C
    (Occurrence K S (W.asSystem hν A) ⊕ ι) joint hνμ hcard
  have hr : ∀ a, ∃ b, f.mapOcc a = j.mapOcc b := by
    intro a
    obtain ⟨y, hy⟩ := hcov (Sum.inl a)
    exact ⟨y, hy⟩
  obtain ⟨i, hi, hic⟩ := General.factorImage f j hf hj hr
  refine ⟨V, i, j, hi, hj, hic, ?_⟩
  intro a
  obtain ⟨y, hy⟩ := hcov (Sum.inr a)
  exact ⟨y, hy⟩

end
end AEC
end

/-! ### From infra_84_thin_scheme_general -/
section
/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:448-460
- step: A witness of size at most k(σ) is a joint test of size < ν.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- A joint test of size at most `k`, with `k < ν`, is a joint test of size `< ν`.
Closing `ν` under `k` (aec.tex 3417) keeps the witness inside the tests the lemma
quantifies. This is not Lemma 8.4. -/
theorem infra_84_thin_scheme_general {c k ν : Cardinal.{u}} (hle : c ≤ k) (hk : k < ν) :
    c < ν :=
  hle.trans_lt hk

end
end AEC
end

/-! ### From infra_84_joint_diag -/
section
/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:428-446
- step: Equal joint types give equal diagrams, including overlap.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (aec.tex 3411, 3413): the joint bounded diagrams are the diagrams of layout (8),
and "an additional actual overlap is not ignored." Equal Galois types of the concatenated
lists give equal diagrams of those lists. The concatenation is one list, so an equality
between the `U`-part and the `A_{H'}`-part is part of the diagram. Sections 4 and 6 have no
`theorem` converting `SameGaloisType` to `DiagramEq`; the any-scheme tool is
`infra_79s_diagramEq_of_sameGalois` (Section 7). -/
theorem infra_84_joint_diag {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {F : Infra84Frame W P} (B : Infra84Built F)
    {ι β : Type u} (u : ι → Occurrence K S (W.asSystem F.M.hμ F.M.Y))
    (hu : #ι < F.ν)
    (z : β → Occurrence K S (W.asSystem B.base.hμ B.AH))
    (hz : #β < F.ν)
    (hT : SameGaloisType (B.jointT u z) (B.jointUH u z) (Equiv.refl _) (Equiv.refl _))
    (hT' : SameGaloisType (B.jointT' u z) (B.jointUH u z) (Equiv.refl _) (Equiv.refl _)) :
    W.DiagramEq (X := F.Tt) (Y := B.UH) (B.jointT u z).val (B.jointUH u z).val ∧
      W.DiagramEq (X := F.Tt') (Y := B.UH) (B.jointT' u z).val (B.jointUH u z).val := by
  obtain ⟨hTfun, hUHfun, hT'fun⟩ := infra_84_align_common B u z
  let e := infra84AlignE ι F.M.bIdx β
  have hinf : ℵ₀ ≤ F.ν := W.eligible_infinite _ F.hν
  have hb : #F.M.bIdx < ℵ₀ := by
    haveI : Finite F.M.bIdx :=
      Finite.of_equiv _ (F.M.realEq.trans (P.arity F.M.hμ F.M.X)).symm
    exact Cardinal.lt_aleph0_of_finite _
  have hσ : #((ι ⊕ F.M.bIdx) ⊕ β) < F.ν := by
    have hιb : #(ι ⊕ F.M.bIdx) < F.ν := by
      rw [mk_sum, lift_id, lift_id]
      exact add_lt_of_lt hinf hu (hb.trans_le hinf)
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt hinf hιb hz
  have hempty : #(((ι ⊕ F.M.bIdx) ⊕ β) ⊕ PEmpty.{u + 1}) = #((ι ⊕ F.M.bIdx) ⊕ β) :=
    Cardinal.mk_congr (Equiv.sumEmpty ((ι ⊕ F.M.bIdx) ⊕ β) PEmpty.{u + 1})
  have hboundν : #(((ι ⊕ F.M.bIdx) ⊕ β) ⊕ PEmpty.{u + 1}) < F.ν := hempty ▸ hσ
  have hboundμ : #(((ι ⊕ F.M.bIdx) ⊕ β) ⊕ PEmpty.{u + 1}) < F.μ := hboundν.trans F.hνμ
  let Z : PEmpty.{u + 1} → Occurrence K S (W.asSystem B.base.hμ B.AH) := fun p => p.elim
  have hidxT : (B.jointT u z).idx = ((ι ⊕ F.M.bIdx) ⊕ β) := rfl
  have hidxT' : (B.jointT' u z).idx = ((ι ⊕ F.M.bIdx) ⊕ β) := rfl
  have d := infra_79s_diagramEq_of_sameGalois hT Z
    (by rw [hidxT, show (B.jointT u z).ν = F.μ from rfl]; exact hboundμ)
    (by rw [hidxT, show (B.jointUH u z).ν = F.M.μ from rfl, F.hM]; exact hboundν)
  have d' := infra_79s_diagramEq_of_sameGalois hT' Z
    (by rw [hidxT', show (B.jointT' u z).ν = F.μ from rfl]; exact hboundμ)
    (by rw [hidxT', show (B.jointUH u z).ν = F.M.μ from rfl, F.hM]; exact hboundν)
  exact ⟨
    infra_79s_dEq_transport d e (fun b => (congrFun hTfun b).symm) (fun b => (congrFun hUHfun b).symm),
    infra_79s_dEq_transport d' e (fun b => (congrFun hT'fun b).symm)
      (fun b => (congrFun hUHfun b).symm)⟩

end
end AEC
end

/-! ### From infra_84_joint_C -/
section
/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:428-446
- step: Inside T, the joint with the mark is the mixed free lift over C.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- interpretation (aec.tex 3405 "b/C and b'/C are the prescribed free extensions", and
3412 "each bounded tuple of U, together with b, is isolated over A"). `F.ready.mixed` is
Lemma 7.2 at the ready levels. The extension along `uT` is the host transport, and `hsq`
rewrites `M.incl ≫ uT` to `aC ≫ cT` by `congrArg` on the whole inclusion. The marginal
hypothesis is the mark. -/
theorem infra_84_joint_C {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalInUnboundedlyMany K] {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    (hpack : IsWorkingPackage W) {F : Infra84Frame W P} (B : Infra84Built F)
    {ι : Type u} (u : ι → Occurrence K S (W.asSystem F.M.hμ F.M.Y))
    (hu : #ι < F.ν)
    (hiso : IsRelativelyIsolated (uIdx := F.M.bIdx) (cIdx := ι)
      (asTuple F.M.incl F.M.incl_arrow (seqJoint F.M.b u)) (Equiv.refl (F.M.bIdx ⊕ ι)))
    (hmarg : General.IsTiedFreeMixed F.aC
      (asTuple F.M.incl F.M.incl_arrow F.M.b)
      (⟨F.μ, F.hμ, F.Tt, F.cT, F.hcT, F.M.bIdx, fun j => F.uT.mapOcc (F.M.b j)⟩ :
        GaloisTypeRep K S W F.hμ F.C)
      (Equiv.refl F.M.bIdx)) :
    General.IsTiedFreeMixed F.aC
      (asTuple F.M.incl F.M.incl_arrow (seqJoint F.M.b u))
      (⟨F.μ, F.hμ, F.Tt, F.cT, F.hcT, F.M.bIdx ⊕ ι,
        Sum.elim (fun j => F.uT.mapOcc (F.M.b j)) (fun i => F.uT.mapOcc (u i))⟩ :
        GaloisTypeRep K S W F.hμ F.C)
      (Equiv.refl (F.M.bIdx ⊕ ι)) := by
  classical
  obtain ⟨wι, Ziso, hfrag⟩ := IsIsolatingFragment.of_relativelyIsolated hiso
  let q := asTuple F.M.incl F.M.incl_arrow (seqJoint F.M.b u)
  let qB : GaloisTypeRep K S W F.hμ F.C :=
    ⟨F.μ, F.hμ, F.Tt, F.cT, F.hcT, F.M.bIdx ⊕ ι,
      Sum.elim (fun j => F.uT.mapOcc (F.M.b j)) (fun i => F.uT.mapOcc (u i))⟩
  have hExt : SameGaloisType q (qB.restrict F.aC F.haC)
      (Equiv.refl _) (Equiv.refl _) := by
    have htr := infra_galois_transport_permitted F.M.incl F.M.incl_arrow F.uT F.huT
      (seqJoint F.M.b u)
    rcases htr with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, hv⟩
    refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, ?_, ?_⟩
    · intro v
      have hc' := hc v
      exact hc'.trans (congrArg (fun emb => (f2.onVertex v).comp emb)
        (congrArg (fun g => g.onVertex v) F.hsq))
    · intro i
      have hv' := hv i
      have hval : (⟨(seqJoint F.M.b u i).1,
          F.uT.onVertex (seqJoint F.M.b u i).1 (seqJoint F.M.b u i).2⟩ :
          Occurrence K S (W.asSystem F.hμ F.Tt)) = qB.val i := by
        cases i with
        | inl j =>
          simp [qB, seqJoint, SystemArrow.mapOcc]
          rfl
        | inr k =>
          simp [qB, seqJoint, SystemArrow.mapOcc]
          rfl
      let φ (x : Occurrence K S (W.asSystem F.hμ F.Tt)) :
          Occurrence K S (W.asSystem hρ top) :=
        ⟨x.1, f2.onVertex x.1 x.2⟩
      exact hv'.trans (congrArg φ hval)
  have hbFin : #F.M.bIdx < ℵ₀ := by
    haveI : Finite F.M.bIdx :=
      Finite.of_equiv (Fin P.n) (F.M.realEq.trans (P.arity F.M.hμ F.M.X)).symm
    exact Cardinal.lt_aleph0_of_finite _
  have hι : #ι < F.M.μ := F.hM.symm ▸ hu
  have hlen : #q.idx < F.M.μ := by
    change #(F.M.bIdx ⊕ ι) < F.M.μ
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite _ F.M.hμ)
      (hbFin.trans_le (W.eligible_infinite _ F.M.hμ)) hι
  have hmem : F.M.μ ∈ F.T := F.hM.symm ▸ F.hνT
  have hle : F.M.μ ≤ F.μ := F.hM.symm ▸ F.hνμ.le
  have h72 := F.ready.mixed F.M.μ F.μ hmem F.hμT hle
    (max ℵ₀ #q.idx) (le_max_left _ _)
  have hsrc : q.marginal (Equiv.refl (F.M.bIdx ⊕ ι)) =
      asTuple F.M.incl F.M.incl_arrow F.M.b := by
    unfold GaloisTypeRep.marginal
    congr
  have htgt : qB.marginal ((Equiv.refl (F.M.bIdx ⊕ ι)).symm.trans (Equiv.refl (F.M.bIdx ⊕ ι))) =
      (⟨F.μ, F.hμ, F.Tt, F.cT, F.hcT, F.M.bIdx, fun j => F.uT.mapOcc (F.M.b j)⟩ :
        GaloisTypeRep K S W F.hμ F.C) := by
    unfold GaloisTypeRep.marginal
    congr
  have hmarg' : General.IsTiedFreeMixed F.aC
      (q.marginal (Equiv.refl (F.M.bIdx ⊕ ι)))
      (qB.marginal ((Equiv.refl (F.M.bIdx ⊕ ι)).symm.trans (Equiv.refl (F.M.bIdx ⊕ ι))))
      (Equiv.refl F.M.bIdx) := by
    cases hsrc
    cases htgt
    exact hmarg
  exact h72 F.M.hμ F.hμ F.M.X F.C F.aC F.haC q qB (Equiv.refl _)
    (Equiv.refl (F.M.bIdx ⊕ ι)) Ziso hle (le_max_right _ _) hlen rfl rfl
    hfrag hExt hmarg'


end
end AEC
end

/-! ### From infra_84_layout_tiedFree -/
section
/-!
- result: Lemma 8.4, internal lemma
- source: source/openai-tex/build/sections/08-marked-increments.tex:428-446
- step: the layout tuple is tied-free along A → A_{H'}, the same arrow as the T reading.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- REPAIR OF STUB DECOMPOSITION (aec.tex 3412 "Lemma 7.2 determines its joint type";
aec.tex 2710 "There is a specified actual type p_B over B, called its free lift").
The layout tuple in `U_{H'}` is `IsTiedFreeMixed` along `aAH`. `hTA` is the tied reading
of the prescribed extension, already assumed by `infra_84_built`. The mark is that reading
(`infra_82_mark_tied_general`) once `F.M.μ` is identified with the level of `A_{H'}`;
`infra_84_joint_U_ext` is the extension of `(b, u)`, and `F.ready.mixed` is Lemma 7.2.
It is not the joint with a tuple `z`. -/
theorem infra_84_layout_tiedFree {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalInUnboundedlyMany K] {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    (hpack : IsWorkingPackage W) (hTA : P.TiedAlongGeneral)
    {F : Infra84Frame W P} (B : Infra84Built F)
    {ι : Type u} (u : ι → Occurrence K S (W.asSystem F.M.hμ F.M.Y))
    (hu : #ι < F.ν)
    (hiso : IsRelativelyIsolated (uIdx := F.M.bIdx) (cIdx := ι)
      (asTuple F.M.incl F.M.incl_arrow (seqJoint F.M.b u)) (Equiv.refl (F.M.bIdx ⊕ ι))) :
    General.IsTiedFreeMixed B.aAH
      (asTuple F.M.incl F.M.incl_arrow (seqJoint F.M.b u))
      (⟨F.M.μ, F.M.hμ, B.UH, B.layA, B.hlayA, F.M.bIdx ⊕ ι,
          Sum.elim (fun j => B.layU.mapOcc (F.M.b j)) (fun i => B.layU.mapOcc (u i))⟩ :
        GaloisTypeRep K S W B.base.hμ B.AH)
      (Equiv.refl (F.M.bIdx ⊕ ι)) := by
  classical
  have hext := infra_84_joint_U_ext B u hu
  obtain ⟨e1, hfree⟩ := B.hfree
  suffices key :
      ∀ (κ : Cardinal.{u}) (hκ : κ = B.base.μ) (hκe : κ ∈ W.eligible)
        (X Y UH : W.Object κ hκe)
        (incl : SystemArrow K S (W.asSystem hκe X) (W.asSystem hκe Y))
        (hincl : W.permitted (X := X) (Y := Y) incl)
        (layU : SystemArrow K S (W.asSystem hκe Y) (W.asSystem hκe UH))
        (hlayU : W.permitted (X := Y) (Y := UH) layU)
        (aX : SystemArrow K S (W.asSystem hκe X) (W.asSystem B.base.hμ B.AH))
        (haX : W.permitted (X := X) (Y := B.AH) aX)
        (layA : SystemArrow K S (W.asSystem B.base.hμ B.AH) (W.asSystem hκe UH))
        (hlayA : W.permitted (X := B.AH) (Y := UH) layA),
        SystemArrow.comp incl layU = SystemArrow.comp aX layA →
        ∀ (b : F.M.bIdx → Occurrence K S (W.asSystem hκe Y))
          (u0 : ι → Occurrence K S (W.asSystem hκe Y))
          (eA : F.M.bIdx ≃ (P.assign hκe X).idx),
          SameGaloisType (asTuple incl hincl b) (P.assign hκe X) eA (Equiv.refl _) →
          SameGaloisType
            (⟨κ, hκe, UH, layA, hlayA, F.M.bIdx, fun j => layU.mapOcc (b j)⟩ :
              GaloisTypeRep K S W B.base.hμ B.AH)
            (P.assign B.base.hμ B.AH) e1 (Equiv.refl _) →
          IsRelativelyIsolated (uIdx := F.M.bIdx) (cIdx := ι)
            (asTuple incl hincl (seqJoint b u0)) (Equiv.refl (F.M.bIdx ⊕ ι)) →
          SameGaloisType
            (asTuple incl hincl (seqJoint b u0))
            ((⟨κ, hκe, UH, layA, hlayA, F.M.bIdx ⊕ ι,
                Sum.elim (fun j => layU.mapOcc (b j)) (fun i => layU.mapOcc (u0 i))⟩ :
              GaloisTypeRep K S W B.base.hμ B.AH).restrict aX haX)
            (Equiv.refl _) (Equiv.refl _) →
          General.IsTiedFreeMixed aX
            (asTuple incl hincl (seqJoint b u0))
            (⟨κ, hκe, UH, layA, hlayA, F.M.bIdx ⊕ ι,
                Sum.elim (fun j => layU.mapOcc (b j)) (fun i => layU.mapOcc (u0 i))⟩ :
              GaloisTypeRep K S W B.base.hμ B.AH)
            (Equiv.refl (F.M.bIdx ⊕ ι)) by
    exact key F.M.μ B.hlev'.symm F.M.hμ F.M.X F.M.Y B.UH F.M.incl F.M.incl_arrow
      B.layU B.hlayU B.aAH B.haAH B.layA B.hlayA B.hglue F.M.b u F.M.realEq F.M.realizes
      hfree hiso hext
  intro κ hκ hκe X Y UH incl hincl layU hlayU aX haX layA hlayA hglue b u0 eA hA hB hiso0 hext0
  subst hκ
  have hp : hκe = B.base.hμ := proof_irrel hκe B.base.hμ
  subst hp
  have hmark := infra_82_mark_tied_general P hTA (le_refl B.base.μ) incl hincl layA hlayA
    aX haX layU hlayU hglue b (fun j => layU.mapOcc (b j)) (Equiv.refl F.M.bIdx) eA hA e1 hB
    (fun i => rfl)
  let q := asTuple incl hincl (seqJoint b u0)
  let qB : GaloisTypeRep K S W B.base.hμ B.AH :=
    ⟨B.base.μ, B.base.hμ, UH, layA, hlayA, F.M.bIdx ⊕ ι,
      Sum.elim (fun j => layU.mapOcc (b j)) (fun i => layU.mapOcc (u0 i))⟩
  have hsrc : q.marginal (Equiv.refl (F.M.bIdx ⊕ ι)) = asTuple incl hincl b := by
    unfold GaloisTypeRep.marginal
    congr
  have htgt : qB.marginal
      ((Equiv.refl (F.M.bIdx ⊕ ι)).symm.trans (Equiv.refl (F.M.bIdx ⊕ ι))) =
      asTuple layA hlayA (fun j => layU.mapOcc (b j)) := by
    unfold GaloisTypeRep.marginal
    congr
  have hmarg' : General.IsTiedFreeMixed aX
      (q.marginal (Equiv.refl (F.M.bIdx ⊕ ι)))
      (qB.marginal ((Equiv.refl (F.M.bIdx ⊕ ι)).symm.trans (Equiv.refl (F.M.bIdx ⊕ ι))))
      (Equiv.refl F.M.bIdx) := by
    cases hsrc
    cases htgt
    exact hmark
  have hbFin : #F.M.bIdx < ℵ₀ := by
    haveI : Finite F.M.bIdx := Finite.of_equiv (Fin P.n) (eA.trans (P.arity B.base.hμ X)).symm
    exact Cardinal.lt_aleph0_of_finite _
  have hlen : #q.idx < B.base.μ := by
    change #(F.M.bIdx ⊕ ι) < B.base.μ
    have hι : #ι < B.base.μ := by
      have hιM : #ι < F.ν := hu
      have : F.ν = B.base.μ := F.hM.symm.trans B.hlev'.symm
      exact this ▸ hιM
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite _ B.base.hμ)
      (hbFin.trans_le (W.eligible_infinite _ B.base.hμ)) hι
  have hmem : B.base.μ ∈ F.T := B.hlev'.symm ▸ (F.hM.symm ▸ F.hνT)
  obtain ⟨wι', Z, hZ⟩ := IsIsolatingFragment.of_relativelyIsolated hiso0
  exact F.ready.mixed B.base.μ B.base.μ hmem hmem (le_refl _) (max ℵ₀ #q.idx) (le_max_left _ _)
    B.base.hμ B.base.hμ X B.AH aX haX q qB (Equiv.refl _) (Equiv.refl (F.M.bIdx ⊕ ι)) Z
    (le_refl _) (le_max_right _ _) hlen rfl rfl hZ hext0 hmarg'

end
end AEC
end

/-! ### From infra_84_tail -/
section
/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:391-399
- step: Chain the Lemma 8.3 tail through Lemma 7.2, the strip, and Corollary 6.7.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The 8.3 data together with the concrete evaluation that generated it. Keeping this source
construction preserves the base chart `JH` and its natural presentation for the 8.4 strip step. -/
structure Infra84TailData {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (DD : DistinguishedData W) where
  E : Set Cardinal.{u}
  hE : EligibleSubclass W.eligible E
  R : Set Cardinal.{u}
  hRE : R ⊆ E
  source : Template83Construction W P R DD
  chart : Template83ChartProvenance source.data
  presentIso : ∀ M N : MarkedPair K S W P, M.μ ∈ source.data.T → M.μ = N.μ →
    ∃ arr : MarkedArrow K S W P M N,
      (∀ v, Function.Bijective (arr.onX.onVertex v)) ∧
      ∀ v, Function.Bijective (arr.onY.onVertex v)
  ready : Infra84Ready W W.eligible source.data.T

/-- Forget the construction details only after the presentation source is retained separately. -/
noncomputable def Infra84TailData.toLemma83Data {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {DD : DistinguishedData W} (B : Infra84TailData W P DD) (hpack : IsWorkingPackage W)
    (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso) : Lemma83Data W P := by
  let C := B.source
  let val := fun (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] hI =>
    C.data.val C.vertexLS C.boundedArity C.allDominated I hI
  let eX := fun (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] hI =>
    C.data.eX I hI
  let eY := fun (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] hI =>
    C.data.eY I hI
  let hV := C.data.values C.vertexLS C.boundedArity C.allDominated
  refine {
    template := C.data.F
    T := C.data.T
    hT := C.data.hT
    val := val
    eX := eX
    eY := eY
    values := hV.1
    arrows := infra_83_order_arrows W P hpack harr hiso C.data.F C.data.T val eX eY hV
    present := fun M hM => ?_
  }
  have hinf : ℵ₀ ≤ M.μ := W.eligible_infinite M.μ M.hμ
  have hcard : #(M.μ.ord.ToType) = M.μ := Cardinal.mk_ord_toType M.μ
  haveI : Nonempty (M.μ.ord.ToType) := by
    rw [← Cardinal.mk_ne_zero_iff, hcard]
    exact (Cardinal.aleph0_pos.trans_le hinf).ne'
  have hI : #(M.μ.ord.ToType) ∈ C.data.T := by
    rw [hcard]
    exact hM
  refine ⟨M.μ.ord.ToType, inferInstance, inferInstance, inferInstance, hI, hcard, ?_⟩
  have hlev : M.μ = (val _ hI).μ := ((hV.1 _ hI).1.trans hcard).symm
  exact B.presentIso M (val _ hI) hM hlev

/-- REPAIR OF STUB DECOMPOSITION (not of the paper). aec.tex 3399: "Let ν < µ be sufficiently
closed levels where Lemma 8.3 holds." aec.tex 3417: "Close ν under the testing and placement
costs for this fixed layout." `infra_84_ready_subclass` supplies an eligible subclass `E`
on which `Infra84Ready` holds at every level. `D` is the Lemma 8.3 data of
`infra_83_values_general` with that class as `R`, so `D.T ⊆ E`, and readiness restricts
to `D.T`. Frame-level statements still take whatever `D` they are given. -/
theorem infra_84_tail {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalInUnboundedlyMany K] (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    {DD : DistinguishedData W} (harr : Section8Arrows W DD) (hfix : DDFixedPres W DD)
    {P : StationaryPrescription K S W} (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (hcompIso : ComponentwiseIso W) (hElig : EligibleSubclass W.eligible W.eligible) :
    Nonempty (Infra84TailData W P DD) := by
  classical
  obtain ⟨E, hE, hreadyE⟩ := infra_84_ready_subclass W hW hElig
  obtain ⟨Tiso, hTiso, hIso⟩ :=
    infra_83_value_iso W P hW harr hiso hcompIso hElig E hE
  have hTisoW : EligibleSubclass W.eligible Tiso := EligibleSubclass.trans hTiso hE
  obtain ⟨R, hRTiso, source, hchart⟩ :=
    infra_83_construction_general W P hW harr hfix hiso hTA hcompIso hElig Tiso hTisoW
  have hsourceE : R ⊆ E := fun μ hμ => hTiso.1 (hRTiso hμ)
  have hready : Infra84Ready W W.eligible source.data.T := {
    same := fun μ hμ σ hσ hσμ =>
      hreadyE.same μ (hsourceE (source.data.hTR hμ)) σ hσ hσμ
    mixed := fun ν μ hν hμ hνμ σ hσ =>
      hreadyE.mixed ν μ (hsourceE (source.data.hTR hν))
        (hsourceE (source.data.hTR hμ)) hνμ σ hσ
    hembed := by
      obtain ⟨TT, hsub⟩ := hreadyE.hembed
      exact ⟨TT, fun μ hμ => hsub (hsourceE (source.data.hTR hμ))⟩
    h67 := fun hνT hμT hν hμ hνμ A B N f i hf hi =>
      hreadyE.h67 (hsourceE (source.data.hTR hνT))
        (hsourceE (source.data.hTR hμT)) hν hμ hνμ A B N f i hf hi
    unique := fun ν μ hνT hμT hν hμ hle A B f hf p qB qB' eB eB' hp hidx hq hq' hTF hTF' =>
      hreadyE.unique ν μ (hsourceE (source.data.hTR hνT))
        (hsourceE (source.data.hTR hμT)) hν hμ hle f hf p qB qB' eB eB' hp hidx hq hq' hTF hTF'
  }
  exact ⟨{
    E := E
    hE := hE
    R := R
    hRE := hsourceE
    source := source
    chart := hchart.chart
    presentIso := fun M N hM hMN => hIso M N (hRTiso (source.data.hTR hM)) hMN
    ready := hready
  }⟩

end
end AEC
end

/-! ### From infra_84_built_embed -/
section
/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:409-422
- step: Embed V into A_{H'} over A, and A_{H'} into C over V.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Transport a universal-strip square across presentation isomorphisms without losing its
commutation with the chosen template arrow. -/
theorem infra84_embed_triangle_transport {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {N N' M A A' V : SystemObject K S}
    (p : SystemArrow K S N M) (hp : ∀ v, Function.Surjective (p.onVertex v))
    (q : SystemArrow K S M A) (step : SystemArrow K S A A')
    (k₀ : SystemArrow K S N A) (k₁ : SystemArrow K S N' A')
    (u : SystemArrow K S N N')
    (hpk₀ : SystemArrow.comp p q = k₀)
    (hstep : SystemArrow.comp k₀ step = SystemArrow.comp u k₁)
    (iAV : SystemArrow K S M V) (g : SystemArrow K S V N')
    (hstrip : SystemArrow.comp (SystemArrow.comp p iAV) g = u) :
    SystemArrow.comp iAV (SystemArrow.comp g k₁) =
      SystemArrow.comp q step := by
  have hcancel : SystemArrow.comp p (SystemArrow.comp iAV (SystemArrow.comp g k₁)) =
      SystemArrow.comp p (SystemArrow.comp q step) := by
    apply SystemArrow.ext
    intro v
    ext x
    have hstripV := congrArg (fun a => a.onVertex v x) hstrip
    have hstepV := congrArg (fun a => a.onVertex v x) hstep
    have hpk₀V := congrArg (fun a => a.onVertex v x) hpk₀
    change k₁.onVertex v (g.onVertex v (iAV.onVertex v (p.onVertex v x))) =
      step.onVertex v (q.onVertex v (p.onVertex v x))
    have hstripV' : g.onVertex v (iAV.onVertex v (p.onVertex v x)) =
        u.onVertex v x := by
      simpa [SystemArrow.comp, Language.Embedding.comp_apply] using hstripV
    have hstepV' : step.onVertex v (k₀.onVertex v x) =
        k₁.onVertex v (u.onVertex v x) := by
      simpa [SystemArrow.comp, Language.Embedding.comp_apply] using hstepV
    have hpk₀V' : q.onVertex v (p.onVertex v x) = k₀.onVertex v x := by
      simpa [SystemArrow.comp, Language.Embedding.comp_apply] using hpk₀V
    calc
      _ = k₁.onVertex v (u.onVertex v x) := congrArg (k₁.onVertex v) hstripV'
      _ = step.onVertex v (k₀.onVertex v x) := hstepV'.symm
      _ = step.onVertex v (q.onVertex v (p.onVertex v x)) :=
        congrArg (step.onVertex v) hpk₀V'.symm
  apply SystemArrow.ext
  intro v
  ext x
  obtain ⟨y, hy⟩ := hp v x
  have hx := congrArg (fun a => a.onVertex v y) hcancel
  simpa [SystemArrow.comp, Language.Embedding.comp_apply, hy] using hx

/-- Apply Proposition 6.15 to a presentation isomorphic to the chosen base, then transport its
embedding along a target presentation map that commutes with the chosen template step. -/
theorem infra84_built_embed_aligned {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackageCore W)
    {R : Set Cardinal.{u}} (TT : Infra72TestingTail W R)
    {ν : Cardinal.{u}} (hνT : ν ∈ TT.T)
    (hν : ν ∈ W.eligible) (J : Type u) [LinearOrder J] [Nonempty J] [WellFoundedLT J]
    (hJ : #J = ν) (hJp : #(stripAppend J (RetFiber ν)) = ν)
    (M V : W.Object ν hν)
    {νA νA' : Cardinal.{u}} {hA : νA ∈ W.eligible} {hA' : νA' ∈ W.eligible}
    (A : W.Object νA hA) (A' : W.Object νA' hA')
    (p : SystemArrow K S (W.asSystem hν (TT.N.pres hν J hJ)) (W.asSystem hν M))
    (hp : ∀ v, Function.Bijective (p.onVertex v))
    (hpPerm : W.permitted (X := TT.N.pres hν J hJ) (Y := M) p)
    (q : SystemArrow K S (W.asSystem hν M) (W.asSystem hA A))
    (step : SystemArrow K S (W.asSystem hA A) (W.asSystem hA' A'))
    (k₀ : SystemArrow K S (W.asSystem hν (TT.N.pres hν J hJ)) (W.asSystem hA A))
    (k₁ : SystemArrow K S
      (W.asSystem hν (TT.N.pres hν (stripAppend J (RetFiber ν)) hJp))
      (W.asSystem hA' A'))
    (hk₁ : W.permitted
      (X := TT.N.pres hν (stripAppend J (RetFiber ν)) hJp) (Y := A') k₁)
    (u : SystemArrow K S
      (W.asSystem hν (TT.N.pres hν J hJ))
      (W.asSystem hν (TT.N.pres hν (stripAppend J (RetFiber ν)) hJp)))
    (hu : W.permitted
      (X := TT.N.pres hν J hJ)
      (Y := TT.N.pres hν (stripAppend J (RetFiber ν)) hJp) u)
    (huN : ∀ v x, u.onVertex v ((TT.N.e hν J hJ v) x) =
      (TT.N.e hν (stripAppend J (RetFiber ν)) hJp v)
        ((W.template.onOrder (stripInl J (RetFiber ν))).onVertex v x))
    (hpk₀ : SystemArrow.comp p q = k₀)
    (hstep : SystemArrow.comp k₀ step = SystemArrow.comp u k₁)
    (iAV : SystemArrow K S (W.asSystem hν M) (W.asSystem hν V))
    (hiAV : W.permitted (X := M) (Y := V) iAV) :
    ∃ emb : SystemArrow K S (W.asSystem hν V) (W.asSystem hA' A'),
      W.permitted (X := V) (Y := A') emb ∧
      SystemArrow.comp iAV emb = SystemArrow.comp q step := by
  let f := SystemArrow.comp p iAV
  have hf : W.permitted (X := TT.N.pres hν J hJ) (Y := V) f :=
    W.comp p iAV hpPerm hiAV
  obtain ⟨g, hg, hgN⟩ := infra_67s_strip_embed_core hW TT hνT hν J hJ hJp V f hf
  have hstrip : SystemArrow.comp f g = u := by
    apply SystemArrow.ext
    intro v
    ext y
    obtain ⟨x, hx⟩ := (TT.N.e hν J hJ v).surjective y
    have h1 := hgN v x
    have h2 := huN v x
    rw [← hx]
    change g.onVertex v (f.onVertex v ((TT.N.e hν J hJ v) x)) =
      u.onVertex v ((TT.N.e hν J hJ v) x)
    rw [h1, h2]
  let emb := SystemArrow.comp g k₁
  have hemb : W.permitted (X := V) (Y := A') emb := W.comp g k₁ hg hk₁
  have htriangle := infra84_embed_triangle_transport p (fun v => (hp v).2)
    q step k₀ k₁ u hpk₀ hstep
    iAV g hstrip
  exact ⟨emb, hemb, htriangle⟩


end
end AEC
end

/-! ### From infra_84_joint_restrict -/
section
/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:428-446
- step: Restrict the free lift over C along A_{H'} → C.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (aec.tex 3412) read with the factorization `A → A_{H'} → C`. A mixed tied-free
extension over `C` restricts along `A_{H'} → C` to a same-level tied-free extension over
`A_{H'}`. The single-model form of this restriction is `infra_72_tiedFree_restrict_factor`. -/
theorem infra_84_joint_restrict {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalInUnboundedlyMany K] {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {F : Infra84Frame W P} (B : Infra84Built F)
    {ι : Type u} (u : ι → Occurrence K S (W.asSystem F.M.hμ F.M.Y))
    (hu : #ι < F.ν)
    (hC : General.IsTiedFreeMixed F.aC
      (asTuple F.M.incl F.M.incl_arrow (seqJoint F.M.b u))
      (⟨F.μ, F.hμ, F.Tt, F.cT, F.hcT, F.M.bIdx ⊕ ι,
        Sum.elim (fun j => F.uT.mapOcc (F.M.b j)) (fun i => F.uT.mapOcc (u i))⟩ :
        GaloisTypeRep K S W F.hμ F.C)
      (Equiv.refl (F.M.bIdx ⊕ ι)))
    (hfact : SystemArrow.comp B.aAH B.jAH = F.aC) :
    General.IsTiedFreeMixed B.aAH
      (asTuple F.M.incl F.M.incl_arrow (seqJoint F.M.b u))
      ((⟨F.μ, F.hμ, F.Tt, F.cT, F.hcT, F.M.bIdx ⊕ ι,
        Sum.elim (fun j => F.uT.mapOcc (F.M.b j)) (fun i => F.uT.mapOcc (u i))⟩ :
        GaloisTypeRep K S W F.hμ F.C).restrict B.jAH B.hjAH)
      (Equiv.refl (F.M.bIdx ⊕ ι)) := by
  have hlev : F.M.μ ≤ F.μ := F.hM.symm ▸ F.hνμ.le
  have hνν' : F.M.μ ≤ B.base.μ := le_of_eq B.hlev'.symm
  have hν'μ : B.base.μ ≤ F.μ := B.hlev'.symm ▸ hlev
  have hι : #ι < F.M.μ := F.hM.symm ▸ hu
  have hidx : #(F.M.bIdx ⊕ ι) < F.M.μ := by
    haveI : Finite F.M.bIdx :=
      Finite.of_equiv _ (F.M.realEq.trans (P.arity F.M.hμ F.M.X)).symm
    have hb : #F.M.bIdx < ℵ₀ := Cardinal.lt_aleph0_of_finite _
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt (W.eligible_infinite _ F.M.hμ) (hb.trans_le (W.eligible_infinite _ F.M.hμ)) hι
  exact infra_72s_tiedFree_restrict_factor hνν' hν'μ F.aC F.haC B.aAH B.haAH
    B.jAH B.hjAH hfact (asTuple F.M.incl F.M.incl_arrow (seqJoint F.M.b u))
    (⟨F.μ, F.hμ, F.Tt, F.cT, F.hcT, F.M.bIdx ⊕ ι,
      Sum.elim (fun j => F.uT.mapOcc (F.M.b j)) (fun i => F.uT.mapOcc (u i))⟩ :
      GaloisTypeRep K S W F.hμ F.C)
    (Equiv.refl _) hidx hC

end
end AEC
end

/-! ### From infra_84_strip_language -/
section
namespace AEC

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
  {W : WorkingScheme K S} {P : StationaryPrescription K S W}

namespace Lemma83Data

variable (D : Lemma83Data W P) (fs : D.template.FiniteSupport)

abbrev StripLabel := Σ v, fs.Lab v
abbrev stripArity (l : D.StripLabel fs) := fs.arity l.1 l.2

/-- Evaluate both sorts in the *same* upper object. An X label is read across
the specified inclusion; it is not an unrelated choice of a Y representative. -/
def stripOcc {I : Type u} [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ D.T) (t : EMTerm (D.StripLabel fs) (D.stripArity fs) I) :
    Occurrence K S (W.asSystem (D.val I hI).hμ (D.val I hI).Y) := by
  obtain ⟨⟨v, l⟩, pos, inc⟩ := t
  cases v with
  | inl v =>
    exact (D.val I hI).incl.mapOcc ⟨v, D.eX I hI v (fs.realize _ ⟨l, pos, inc⟩)⟩
  | inr v => exact ⟨v, D.eY I hI v (fs.realize _ ⟨l, pos, inc⟩)⟩

theorem stripOcc_surjective {I : Type u} [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ D.T) : Function.Surjective (D.stripOcc fs hI) := by
  rintro ⟨v, x⟩
  obtain ⟨t, ht⟩ := fs.realize_surjective (Sum.inr v) ((D.eY I hI v).symm x)
  refine ⟨⟨⟨Sum.inr v, t.label⟩, t.pos, t.increasing⟩, ?_⟩
  exact Sigma.ext rfl (heq_of_eq ((congrArg (D.eY I hI v) ht).trans
    ((D.eY I hI v).apply_symm_apply x)))

/-- Reading a strip term commutes with the marked-pair arrow induced by an
order embedding, including X labels read through the inclusion. -/
theorem stripOcc_along {I J : Type u} [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    [LinearOrder J] [WellFoundedLT J] [Nonempty J] (hI : #I ∈ D.T) (hJ : #J ∈ D.T)
    (f : I ↪o J) (a : MarkedArrow K S W P (D.val I hI) (D.val J hJ))
    (hX : ∀ v x, a.onX.onVertex v (D.eX I hI v x) =
      D.eX J hJ v ((D.template.onOrder f).onVertex (Sum.inl v) x))
    (hY : ∀ v x, a.onY.onVertex v (D.eY I hI v x) =
      D.eY J hJ v ((D.template.onOrder f).onVertex (Sum.inr v) x))
    (t : EMTerm (D.StripLabel fs) (D.stripArity fs) I) :
    a.onY.mapOcc (D.stripOcc fs hI t) =
      D.stripOcc fs hJ (EMTerm.along f t) := by
  obtain ⟨⟨v, l⟩, pos, inc⟩ := t
  cases v with
  | inl v =>
    change (SystemArrow.comp (D.val I hI).incl a.onY).mapOcc
        ⟨v, D.eX I hI v (fs.realize _ ⟨l, pos, inc⟩)⟩ = _
    rw [a.comm]
    change (D.val J hJ).incl.mapOcc
        ⟨v, a.onX.onVertex v (D.eX I hI v (fs.realize _ ⟨l, pos, inc⟩))⟩ =
      (D.val J hJ).incl.mapOcc
        ⟨v, D.eX J hJ v (fs.realize _ ⟨l, f ∘ pos, f.strictMono.comp inc⟩)⟩
    apply congrArg (D.val J hJ).incl.mapOcc
    apply congrArg (fun x => (⟨v, x⟩ :
      Occurrence K S (W.asSystem (D.val J hJ).hμ (D.val J hJ).X)))
    rw [hX]
    exact congrArg (D.eX J hJ v) (fs.realize_map f (Sum.inl v) ⟨l, pos, inc⟩)
  | inr v =>
    change (⟨v, a.onY.onVertex v (D.eY I hI v (fs.realize _ ⟨l, pos, inc⟩))⟩ :
      Occurrence K S (W.asSystem (D.val J hJ).hμ (D.val J hJ).Y)) =
      ⟨v, D.eY J hJ v (fs.realize _ ⟨l, f ∘ pos, f.strictMono.comp inc⟩)⟩
    apply congrArg (fun x => (⟨v, x⟩ :
      Occurrence K S (W.asSystem (D.val J hJ).hμ (D.val J hJ).Y)))
    rw [hY]
    exact congrArg (D.eY J hJ v) (fs.realize_map f (Sum.inr v) ⟨l, pos, inc⟩)

/-- A bounded joint list is preserved when all its positions move along an
order embedding between eligible well-orders. -/
theorem stripDiagram_along {I J : Type u} [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    [LinearOrder J] [WellFoundedLT J] [Nonempty J] (hI : #I ∈ D.T) (hJ : #J ∈ D.T)
    (f : I ↪o J) {γ : Type u} (t : γ → EMTerm (D.StripLabel fs) (D.stripArity fs) I)
    (hγI : #γ < #I) (hγJ : #γ < #J) :
    W.DiagramEq (X := (D.val I hI).Y) (Y := (D.val J hJ).Y)
      (D.stripOcc fs hI ∘ t) (D.stripOcc fs hJ ∘ fun i => EMTerm.along f (t i)) := by
  obtain ⟨a, hX, hY⟩ := D.arrows I J f hI hJ
  have h := W.diagram_preserved (D.val I hI).Y (D.val J hJ).Y a.onY a.onY_arrow
    (D.stripOcc fs hI ∘ t) (by simpa [(D.values I hI).1] using hγI)
    (by simpa [(D.values J hJ).1] using hγJ)
  convert h using 1
  funext i
  exact (D.stripOcc_along fs hI hJ f a hX hY (t i)).symm

/-- Y labels use only the old segment. X labels may use all of `H'`,
since the second parameter object is the entire `A_{H'}`. -/
def stripParts : Set (Set (D.StripLabel fs) × Set (Fin 2)) :=
  {({l | l.1.isRight}, {0}), ({l | l.1.isLeft}, Set.univ)}

/-- The reusable Lemma 8.3 certificate. It mentions neither a layout nor a candidate:
bounded lists of doubled-template terms compute actual upper-object diagrams. -/
structure StripLanguage (D : Lemma83Data W P) where
  fs : D.template.FiniteSupport
  rel : NatRel (D.StripLabel fs) (D.stripArity fs)
  diagram : ∀ {I J : Type u} [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    [LinearOrder J] [WellFoundedLT J] [Nonempty J] (hI : #I ∈ D.T) (hJ : #J ∈ D.T)
    {γ : Type u} (t : γ → EMTerm _ (D.stripArity fs) I)
    (s : γ → EMTerm _ (D.stripArity fs) J), #γ < #I → #γ < #J →
      (rel.R t s ↔ W.DiagramEq (X := (D.val I hI).Y) (Y := (D.val J hJ).Y)
        (D.stripOcc fs hI ∘ t) (D.stripOcc fs hJ ∘ s))

end Lemma83Data

/-- Each half of the doubled template uses its chart's finite-stage labels.
For an edge crossing the two halves, compare the two placements of the joint
finite support using the commuting square of the template arrow. -/
private theorem fbT_positiveFiniteSupport {R : Set Cardinal.{u}} {SL : SampleLang83G W P R}
    (Hc : Hulls83G SL) :
    ∃ fs : (Charts83G.FbT Hc).FiniteSupport, ∀ v l, 0 < fs.arity v l := by
  classical
  let F := Charts83G.FbT Hc
  let kind : S.doubled.Vertex → Fin 3 := Sum.elim (fun _ => 0) (fun _ => 1)
  let vertex : S.doubled.Vertex → S.Vertex := Sum.elim id id
  let Lab (v : S.doubled.Vertex) := Charts83G.ChPullLabelT Hc (kind v) SL.fs (vertex v)
  let ar (v) (l : Lab v) := l.stage + 1
  let read {I : Type u} [LinearOrder I] [Nonempty I] (v : S.doubled.Vertex) :
      EMTerm (Lab v) (ar v) I → ((F.present I).obj v).carrier := by
    cases v with
    | inl v => exact Charts83G.chPullRealizeT Hc 0 SL.fs v
    | inr v => exact Charts83G.chPullRealizeT Hc 1 SL.fs v
  have move {I J : Type u} [LinearOrder I] [LinearOrder J] [Nonempty I] [Nonempty J]
      (f : I ↪o J) (v) (t : EMTerm (Lab v) (ar v) I) :
      (F.onOrder f).onVertex v (read v t) = read v (EMTerm.along f t) := by
    cases v with
    | inl v => exact Charts83G.chPullRealize_mapT Hc 0 SL.fs f v t
    | inr v => exact Charts83G.chPullRealize_mapT Hc 1 SL.fs f v t
  refine ⟨{
    Lab := Lab, arity := ar, realize := read
    realize_surjective := ?_, realize_map := move
    pattern_vertex := ?_, pattern_edge := ?_
  }, fun _ _ => Nat.succ_pos _⟩
  · intro I _ _ v
    cases v with
    | inl v => exact Charts83G.chPullRealize_surjectiveT Hc 0 SL.fs v
    | inr v => exact Charts83G.chPullRealize_surjectiveT Hc 1 SL.fs v
  · intro I _ _ v
    cases v with
    | inl v => exact (Charts83G.chPullFST Hc 0 SL.fs).pattern_vertex (I := I) v
    | inr v => exact (Charts83G.chPullFST Hc 1 SL.fs).pattern_vertex (I := I) v
  · intro I _ _ i j h a b p p' q q' hp hp' hq hq' hpat
    let xs := Sum.elim p q
    let ys := Sum.elim p' q'
    have heq : ∀ z w, xs z = xs w ↔ ys z = ys w := by
      rintro (k | k) (l | l)
      · exact hp.injective.eq_iff.trans hp'.injective.eq_iff.symm
      · exact (hpat k l).1
      · exact eq_comm.trans ((hpat l k).1.trans eq_comm)
      · exact hq.injective.eq_iff.trans hq'.injective.eq_iff.symm
    have hlt : ∀ z w, xs z < xs w ↔ ys z < ys w := by
      rintro (k | k) (l | l)
      · exact hp.lt_iff_lt.trans hp'.lt_iff_lt.symm
      · exact (hpat k l).2.1
      · exact (hpat l k).2.2
      · exact hq.lt_iff_lt.trans hq'.lt_iff_lt.symm
    obtain ⟨e, he⟩ := Charts83G.finiteConfig_orderIso xs ys heq hlt
    let U := Finset.univ.image xs
    let coord (z) : ↥U := ⟨xs z, Finset.mem_image_of_mem xs (Finset.mem_univ z)⟩
    let : Nonempty ↥U := ⟨coord (.inl 0)⟩
    let ta : EMTerm (Lab i) (ar i) ↥U := ⟨a, fun k => coord (.inl k), fun _ _ hk => hp hk⟩
    let tb : EMTerm (Lab j) (ar j) ↥U := ⟨b, fun k => coord (.inr k), fun _ _ hk => hq hk⟩
    have placed (f : ↥U ↪o I) :
        (F.present I).edge h (read i (EMTerm.along f ta)) = read j (EMTerm.along f tb) ↔
          (F.present ↥U).edge h (read i ta) = read j tb := by
      rw [← move f i ta, ← move f j tb]
      have hc := DFunLike.congr_fun ((F.onOrder f).comm h) (read i ta)
      simp only [Language.Embedding.comp_apply] at hc
      rw [← hc]
      exact ((F.onOrder f).onVertex j).injective.eq_iff
    let g := e.toOrderEmbedding.trans (OrderEmbedding.subtype (· ∈ Finset.univ.image ys))
    have ha : EMTerm.along g ta = ⟨a, p', hp'⟩ :=
      EMTerm.ext_of_label_eq rfl fun k => congrArg Subtype.val (he (.inl k))
    have hb : EMTerm.along g tb = ⟨b, q', hq'⟩ :=
      EMTerm.ext_of_label_eq rfl fun k => congrArg Subtype.val (he (.inr k))
    have hg := placed g
    rw [ha, hb] at hg
    exact (placed (OrderEmbedding.subtype (· ∈ U))).trans hg.symm

/-- The retained template is the doubled chart construction, so its
positive-arity finite support is available on arbitrary linear orders. -/
theorem infra_84_source_strip_finite_support [CategoricalInUnboundedlyMany K]
    {DD : DistinguishedData W} (source : Infra84TailData W P DD)
    (hpack : IsWorkingPackage W) (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso) :
    ∃ fs : (source.toLemma83Data hpack harr hiso).template.FiniteSupport,
      ∀ v l, 0 < fs.arity v l := by
  change ∃ fs : source.source.data.F.FiniteSupport, ∀ v l, 0 < fs.arity v l
  rw [source.chart.template_eq]
  exact fbT_positiveFiniteSupport source.source.hulls

/-- The Y chart's natural presentation, restricted to the source tail. -/
noncomputable def infra_84_source_strip_y_presentation {DD : DistinguishedData W}
    (source : Infra84TailData W P DD) :=
  (Charts83G.chPullNaturalPresentationT source.source.hulls 1 source.source.samples.fs
    source.source.samples.pres source.source.data.T source.source.data.hT
    (fun μ hμ => (source.source.data.hTL μ hμ).2.1)).toNaturalPresentation

/-- Translate doubled-template labels to Y-chart terms, naturally in the
horizontal order. The X case must include the template's X-to-Y edge. -/
structure Infra84StripTranslation (D : Lemma83Data W P) (fs : D.template.FiniteSupport)
    {Tm : TermTemplate K S} (ys : Tm.FiniteSupport) where
  term : ∀ {I : Type u} [LinearOrder I],
    EMTerm (D.StripLabel fs) (D.stripArity fs) I →
      EMTerm (General.SigLab (W := W.withTemplate Tm) ys)
        (General.sigArity (W := W.withTemplate Tm) ys) I
  along : ∀ {I J : Type u} [LinearOrder I] [LinearOrder J] (f : I ↪o J)
    (t : EMTerm (D.StripLabel fs) (D.stripArity fs) I),
    term (EMTerm.along f t) = EMTerm.along f (term t)

/-- Pull a natural relation back along a natural translation of individual terms. -/
def Infra84StripTranslation.pullRel {D : Lemma83Data W P} {fs : D.template.FiniteSupport}
    {Tm : TermTemplate K S} {ys : Tm.FiniteSupport} (tr : Infra84StripTranslation D fs ys)
    (rel : NatRel (General.SigLab (W := W.withTemplate Tm) ys)
      (General.sigArity (W := W.withTemplate Tm) ys)) :
    NatRel (D.StripLabel fs) (D.stripArity fs) where
  R t s := rel.R (fun i => tr.term (t i)) (fun i => tr.term (s i))
  of_along t s e e' h := by
    apply rel.of_along (fun i => tr.term (t i)) (fun i => tr.term (s i)) e e'
    simpa only [tr.along] using h
  along t s e e' h := by
    have h' := rel.along (fun i => tr.term (t i)) (fun i => tr.term (s i)) e e' h
    simpa only [tr.along] using h'
  reindex t s ι h := rel.reindex (fun i => tr.term (t i)) (fun i => tr.term (s i)) ι h

/-- Every well-order is padded by its entire underlying set. -/
theorem infra_84_wellOrder_padded (I : Type u) [LinearOrder I] [WellFoundedLT I] :
    IsPadded I :=
  ⟨⟨Set.univ, Cardinal.mk_univ, subtype_wf_of_isWF (Set.isWF_univ_iff.2 wellFounded_lt)⟩⟩

/-- On each eligible well-order the translation is realized by a permitted
arrow from the actual upper object to the Y-chart presentation. -/
def Infra84StripRealizes [CategoricalInUnboundedlyMany K]
    {DD : DistinguishedData W} (source : Infra84TailData W P DD)
    (hpack : IsWorkingPackage W) (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso)
    (fs : (source.toLemma83Data hpack harr hiso).template.FiniteSupport)
    (tr : Infra84StripTranslation (source.toLemma83Data hpack harr hiso) fs
      (Charts83G.chPullFST source.source.hulls 1 source.source.samples.fs)) : Prop :=
  ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ (source.toLemma83Data hpack harr hiso).T),
    let D := source.toLemma83Data hpack harr hiso
    let N := infra_84_source_strip_y_presentation source
    letI : Fact (IsPadded I) := ⟨infra_84_wellOrder_padded I⟩
    ∃ a : SystemArrow K S (W.asSystem (D.val I hI).hμ (D.val I hI).Y)
        (W.asSystem (D.hT.1 hI) (N.pres hI I rfl)),
      W.permitted (X := (D.val I hI).Y) (Y := N.pres hI I rfl) a ∧
      ∀ t, a.mapOcc (D.stripOcc fs hI t) = N.occ hI I rfl (tr.term t)

/-- Choose Y-chart representatives on each label's finite input order, then
substitute positions. The retained upper-chart identification gives naturality
and realizes the translation by a permitted arrow on eligible well-orders. -/
theorem infra_84_source_strip_translation [CategoricalInUnboundedlyMany K]
    {DD : DistinguishedData W} (source : Infra84TailData W P DD)
    (hpack : IsWorkingPackage W) (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso)
    (fs : (source.toLemma83Data hpack harr hiso).template.FiniteSupport)
    (hpositive : ∀ v l, 0 < fs.arity v l) :
    ∃ tr : Infra84StripTranslation (source.toLemma83Data hpack harr hiso) fs
      (Charts83G.chPullFST source.source.hulls 1 source.source.samples.fs),
      Infra84StripRealizes source hpack harr hiso fs tr := by
  classical
  let D := source.toLemma83Data hpack harr hiso
  let Tm := Charts83G.chPullTemplateT source.source.hulls 1
  let ys := Charts83G.chPullFST source.source.hulls 1 source.source.samples.fs
  obtain ⟨chart⟩ := source.chart.upperTerms
  let read : ∀ {I : Type u} [LinearOrder I] [Nonempty I],
      EMTerm (D.StripLabel fs) (D.stripArity fs) I →
        Occurrence K S (Tm.present I) := by
    intro I _ _
    rintro ⟨⟨v, l⟩, pos, inc⟩
    cases v with
    | inl v =>
      exact ⟨v, chart.upperTerm I v ((D.template.present I).edge
        (show S.doubled.specified (Sum.inl v) (Sum.inr v) from rfl)
        (fs.realize _ ⟨l, pos, inc⟩))⟩
    | inr v => exact ⟨v, chart.upperTerm I v (fs.realize _ ⟨l, pos, inc⟩)⟩
  have read_along {I J : Type u} [LinearOrder I] [Nonempty I]
      [LinearOrder J] [Nonempty J] (f : I ↪o J)
      (t : EMTerm (D.StripLabel fs) (D.stripArity fs) I) :
      read (EMTerm.along f t) = (Tm.onOrder f).mapOcc (read t) := by
    obtain ⟨⟨v, l⟩, pos, inc⟩ := t
    cases v with
    | inl v =>
      have hc := DFunLike.congr_fun ((D.template.onOrder f).comm
        (show S.doubled.specified (Sum.inl v) (Sum.inr v) from rfl))
        (fs.realize _ ⟨l, pos, inc⟩)
      simp only [Language.Embedding.comp_apply] at hc
      apply congrArg (fun x => (⟨v, x⟩ : Occurrence K S (Tm.present J)))
      exact ((congrArg (fun x => chart.upperTerm J v ((D.template.present J).edge
          (show S.doubled.specified (Sum.inl v) (Sum.inr v) from rfl) x))
        (fs.realize_map f (Sum.inl v) ⟨l, pos, inc⟩).symm).trans
        (congrArg (chart.upperTerm J v) hc.symm)).trans
        (chart.upperTerm_natural I J f v _)
    | inr v =>
      apply congrArg (fun x => (⟨v, x⟩ : Occurrence K S (Tm.present J)))
      exact (congrArg (chart.upperTerm J v)
        (fs.realize_map f (Sum.inr v) ⟨l, pos, inc⟩).symm).trans
        (chart.upperTerm_natural I J f v _)
  let eval : ∀ {I : Type u} [LinearOrder I] [Nonempty I],
      EMTerm (General.SigLab (W := W.withTemplate Tm) ys)
        (General.sigArity (W := W.withTemplate Tm) ys) I →
        Occurrence K S (Tm.present I) :=
    fun t => ⟨t.label.1, ys.realize t.label.1 (General.sigTerm t)⟩
  have eval_along {I J : Type u} [LinearOrder I] [Nonempty I]
      [LinearOrder J] [Nonempty J] (f : I ↪o J)
      (t : EMTerm (General.SigLab (W := W.withTemplate Tm) ys)
        (General.sigArity (W := W.withTemplate Tm) ys) I) :
      eval (EMTerm.along f t) = (Tm.onOrder f).mapOcc (eval t) := by
    exact congrArg (fun x => (⟨t.label.1, x⟩ : Occurrence K S (Tm.present J)))
      (ys.realize_map f t.label.1 (General.sigTerm t)).symm
  let seed (l : D.StripLabel fs) :
      EMTerm (D.StripLabel fs) (D.stripArity fs)
        (ULift.{u} (Fin (D.stripArity fs l))) :=
    ⟨l, ULift.up, fun _ _ h => h⟩
  let (l : D.StripLabel fs) : Nonempty (ULift.{u} (Fin (D.stripArity fs l))) :=
    ⟨⟨⟨0, hpositive l.1 l.2⟩⟩⟩
  have hrep (l : D.StripLabel fs) :
      ∃ s : EMTerm (General.SigLab (W := W.withTemplate Tm) ys)
        (General.sigArity (W := W.withTemplate Tm) ys)
        (ULift.{u} (Fin (D.stripArity fs l))), eval s = read (seed l) := by
    obtain ⟨s, hs⟩ := ys.realize_surjective (read (seed l)).1 (read (seed l)).2
    refine ⟨⟨⟨(read (seed l)).1, s.label⟩, s.pos, s.increasing⟩, ?_⟩
    exact congrArg (fun x => (⟨(read (seed l)).1, x⟩ :
      Occurrence K S (Tm.present (ULift.{u} (Fin (D.stripArity fs l)))))) hs
  choose rep hrep using hrep
  let posMap {I : Type u} [LinearOrder I]
      (t : EMTerm (D.StripLabel fs) (D.stripArity fs) I) :
      ULift.{u} (Fin (D.stripArity fs t.label)) ↪o I :=
    OrderEmbedding.ofStrictMono (fun a => t.pos a.down) (fun _ _ h => t.increasing h)
  let tr : Infra84StripTranslation D fs ys := {
    term := fun t => EMTerm.along (posMap t) (rep t.label)
    along := fun f t => rfl }
  have hterm {I : Type u} [LinearOrder I] [Nonempty I]
      (t : EMTerm (D.StripLabel fs) (D.stripArity fs) I) :
      eval (tr.term t) = read t := by
    change eval (EMTerm.along (posMap t) (rep t.label)) = _
    exact (eval_along (posMap t) (rep t.label)).trans
      ((congrArg (Tm.onOrder (posMap t)).mapOcc (hrep t.label)).trans
        (read_along (posMap t) (seed t.label)).symm)
  refine ⟨tr, ?_⟩
  intro I _ _ _ hI
  let : Fact (IsPadded I) := ⟨infra_84_wellOrder_padded I⟩
  let N := infra_84_source_strip_y_presentation source
  obtain ⟨a, ha, he⟩ := chart.upperTerm_realizes I hI
  refine ⟨a, ha, ?_⟩
  intro t
  let embed (x : Occurrence K S (Tm.present I)) :
      Occurrence K S (W.asSystem (D.hT.1 hI) (N.pres hI I rfl)) :=
    ⟨x.1, N.e hI I rfl x.1 x.2⟩
  have ht := congrArg embed (hterm t)
  change N.occ hI I rfl (tr.term t) = embed (read t) at ht
  refine Eq.trans ?_ ht.symm
  obtain ⟨⟨v, l⟩, pos, inc⟩ := t
  cases v with
  | inl v =>
    change (⟨v, a.onVertex v ((D.val I hI).incl.onVertex v
      (D.eX I hI v (fs.realize _ ⟨l, pos, inc⟩)))⟩ : Occurrence K S
      (W.asSystem (D.hT.1 hI) (N.pres hI I rfl))) = _
    rw [(D.values I hI).2.1]
    exact congrArg (fun x => (⟨v, x⟩ : Occurrence K S
      (W.asSystem (D.hT.1 hI) (N.pres hI I rfl)))) (he v _)
  | inr v =>
    exact congrArg (fun x => (⟨v, x⟩ : Occurrence K S
      (W.asSystem (D.hT.1 hI) (N.pres hI I rfl)))) (he v _)

/-- Calibrate a bounded joint list in the actual upper object against the
translated list in the concrete Y-chart presentation. This is a joint diagram
statement, including X terms read through the inclusion. -/
theorem infra_84_source_strip_reading [CategoricalInUnboundedlyMany K]
    {DD : DistinguishedData W} (source : Infra84TailData W P DD)
    (hpack : IsWorkingPackage W) (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso)
    (fs : (source.toLemma83Data hpack harr hiso).template.FiniteSupport)
    (tr : Infra84StripTranslation (source.toLemma83Data hpack harr hiso) fs
      (Charts83G.chPullFST source.source.hulls 1 source.source.samples.fs))
    (htr : Infra84StripRealizes source hpack harr hiso fs tr)
    {I : Type u} [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ (source.toLemma83Data hpack harr hiso).T)
    {γ : Type u} (t : γ → EMTerm _ ((source.toLemma83Data hpack harr hiso).stripArity fs) I)
    (hγ : #γ < #I) :
    let D := source.toLemma83Data hpack harr hiso
    let N := infra_84_source_strip_y_presentation source
    letI : Fact (IsPadded I) := ⟨infra_84_wellOrder_padded I⟩
    W.DiagramEq (X := (D.val I hI).Y) (Y := N.pres hI I rfl)
      (D.stripOcc fs hI ∘ t) (fun i => N.occ hI I rfl (tr.term (t i))) := by
  let _ : Fact (IsPadded I) := ⟨infra_84_wellOrder_padded I⟩
  obtain ⟨a, ha, hterm⟩ := htr I hI
  have hd := W.diagram_preserved _ _ a ha
    ((source.toLemma83Data hpack harr hiso).stripOcc fs hI ∘ t)
    (by simpa [((source.toLemma83Data hpack harr hiso).values I hI).1] using hγ) hγ
  have heq : (fun i => a.mapOcc ((source.toLemma83Data hpack harr hiso).stripOcc fs hI (t i))) =
      (fun i => (infra_84_source_strip_y_presentation source).occ hI I rfl (tr.term (t i))) :=
    funext fun i => hterm (t i)
  change W.DiagramEq _ _ _ (fun i => a.mapOcc
    ((source.toLemma83Data hpack harr hiso).stripOcc fs hI (t i))) at hd
  rw [heq] at hd
  exact hd

/-- Calibration may be performed after moving the whole joint list along an
order embedding, without changing its diagram in the actual upper object. -/
theorem infra_84_source_strip_reading_along [CategoricalInUnboundedlyMany K]
    {DD : DistinguishedData W} (source : Infra84TailData W P DD)
    (hpack : IsWorkingPackage W) (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso)
    (fs : (source.toLemma83Data hpack harr hiso).template.FiniteSupport)
    (tr : Infra84StripTranslation (source.toLemma83Data hpack harr hiso) fs
      (Charts83G.chPullFST source.source.hulls 1 source.source.samples.fs))
    (htr : Infra84StripRealizes source hpack harr hiso fs tr)
    {I J : Type u} [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    [LinearOrder J] [WellFoundedLT J] [Nonempty J]
    (hI : #I ∈ (source.toLemma83Data hpack harr hiso).T)
    (hJ : #J ∈ (source.toLemma83Data hpack harr hiso).T) (f : I ↪o J)
    {γ : Type u} (t : γ → EMTerm _ ((source.toLemma83Data hpack harr hiso).stripArity fs) I)
    (hγI : #γ < #I) (hγJ : #γ < #J) :
    let D := source.toLemma83Data hpack harr hiso
    let N := infra_84_source_strip_y_presentation source
    letI : Fact (IsPadded J) := ⟨infra_84_wellOrder_padded J⟩
    W.DiagramEq (X := (D.val I hI).Y) (Y := N.pres hJ J rfl)
      (D.stripOcc fs hI ∘ t)
      (fun i => N.occ hJ J rfl (EMTerm.along f (tr.term (t i)))) := by
  have hmove := (source.toLemma83Data hpack harr hiso).stripDiagram_along fs hI hJ f t hγI hγJ
  have hread := infra_84_source_strip_reading source hpack harr hiso fs tr htr hJ
    (fun i => EMTerm.along f (t i)) hγJ
  simp only [tr.along] at hread
  exact W.diagram_trans _ _ _ _ _ _ hmove hread

/-- Assemble the strip language from the source's finite support, natural
translation into the Y chart, and bounded joint-diagram calibration. -/
theorem infra_84_source_strip_language [CategoricalInUnboundedlyMany K]
    {DD : DistinguishedData W} (source : Infra84TailData W P DD)
    (hpack : IsWorkingPackage W) (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso) :
    Nonempty (source.toLemma83Data hpack harr hiso).StripLanguage := by
  obtain ⟨fs, hpositive⟩ := infra_84_source_strip_finite_support source hpack harr hiso
  obtain ⟨tr, htr⟩ := infra_84_source_strip_translation source hpack harr hiso fs hpositive
  let D := source.toLemma83Data hpack harr hiso
  let N := infra_84_source_strip_y_presentation source
  refine ⟨⟨fs, tr.pullRel N.natRel, ?_⟩⟩
  intro I J _ _ _ _ _ _ hI hJ γ t s hγI hγJ
  let _ : Fact (IsPadded I) := ⟨infra_84_wellOrder_padded I⟩
  let _ : Fact (IsPadded J) := ⟨infra_84_wellOrder_padded J⟩
  have hreadI := infra_84_source_strip_reading_along source hpack harr hiso fs tr htr
    hI hI (OrderIso.refl I).toOrderEmbedding t hγI hγI
  have hreadJ := infra_84_source_strip_reading_along source hpack harr hiso fs tr htr
    hJ hJ (OrderIso.refl J).toOrderEmbedding s hγJ hγJ
  simp only [EMTerm.along_refl] at hreadI hreadJ
  change N.NatDiag (fun i => tr.term (t i)) (fun i => tr.term (s i)) ↔ _
  constructor
  · intro hn
    have hn' := hn hI hJ I J rfl rfl hγI hγJ
      (OrderIso.refl I).toOrderEmbedding (OrderIso.refl J).toOrderEmbedding
    simp only [EMTerm.along_refl] at hn'
    exact W.diagram_trans _ _ _ _ _ _ hreadI
      (W.diagram_trans _ _ _ _ _ _ hn' (W.diagram_symm _ _ _ _ hreadJ))
  · intro hd
    have hn' := W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ hreadI)
      (W.diagram_trans _ _ _ _ _ _ hd hreadJ)
    apply N.natDiag_of_diagramEq (fun i => tr.term (t i)) (fun i => tr.term (s i))
      hI hJ I J rfl rfl hγI hγJ
      (OrderIso.refl I).toOrderEmbedding (OrderIso.refl J).toOrderEmbedding
    simp only [EMTerm.along_refl]
    change W.DiagramEq (X := N.pres hI I rfl) (Y := N.pres hJ J rfl)
      (fun i => N.occ hI I rfl (tr.term (t i)))
      (fun i => N.occ hJ J rfl (tr.term (s i)))
    exact hn'

end AEC
end

/-! ### From infra_84_built -/
section
/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:409-422
- step: Assemble V, the strip, the embeddings, and the marginal into the layout.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The mark remains a prescribed realization after transporting it through two marked arrows. -/
theorem infra84_marked_realizes_composite
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {M N L : MarkedPair K S W P}
    (f : MarkedArrow K S W P M N) (g : MarkedArrow K S W P N L) :
    ∃ e : M.bIdx ≃ (P.assign L.hμ L.X).idx,
      SameGaloisType
        (⟨L.μ, L.hμ, L.Y, L.incl, L.incl_arrow, M.bIdx,
          fun j => (SystemArrow.comp f.onY g.onY).mapOcc (M.b j)⟩ :
            GaloisTypeRep K S W L.hμ L.X)
        (P.assign L.hμ L.X) e (Equiv.refl _) := by
  let σ := f.markMap.trans g.markMap
  have hmark (j : M.bIdx) :
      (SystemArrow.comp f.onY g.onY).mapOcc (M.b j) = L.b (σ j) := by
    calc
      _ = g.onY.mapOcc (f.onY.mapOcc (M.b j)) := rfl
      _ = g.onY.mapOcc (N.b (f.markMap j)) :=
        congrArg g.onY.mapOcc (f.preserves_mark j)
      _ = L.b (g.markMap (f.markMap j)) := g.preserves_mark (f.markMap j)
      _ = L.b (σ j) := rfl
  let t1 : GaloisTypeRep K S W L.hμ L.X :=
    ⟨L.μ, L.hμ, L.Y, L.incl, L.incl_arrow, M.bIdx,
      fun j => (SystemArrow.comp f.onY g.onY).mapOcc (M.b j)⟩
  let tbase := asTuple L.incl L.incl_arrow L.b
  obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩ := L.realizes
  let e := σ.trans L.realEq
  refine ⟨e, ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, ?_⟩⟩
  intro i
  have hi : e.symm i = σ.symm (L.realEq.symm i) := by
    simp [e]
  have htv : t1.val (σ.symm (L.realEq.symm i)) = tbase.val (L.realEq.symm i) := by
    change (SystemArrow.comp f.onY g.onY).mapOcc
        (M.b (σ.symm (L.realEq.symm i))) = L.b (L.realEq.symm i)
    simpa [σ] using hmark (σ.symm (L.realEq.symm i))
  change f1.mapOcc (t1.val (e.symm i)) = f2.mapOcc ((P.assign L.hμ L.X).val i)
  rw [hi, htv]
  exact hval i

/-- Assemble aec.tex 3407: `V ≤ C`, the Lemma 8.3 value `(A_{H'}, U_{H'}, b_{H'}) = D.val H'`,
the presentation isomorphism `(A, U, b) ≅ D.val H`, the strip arrow `D.val H → D.val H'`,
`V → A_{H'}` over `A`, and `A_{H'} → C` over `V`. The result is one `Infra84Built`, together
with the `T` and `T'` marginals. It does not compare joint types of tuples from `U`.
REPAIR OF STUB DECOMPOSITION (not of the paper): the layout is claimed on a tail contained in
the Lemma 8.3 tail (aec.tex 3399 "sufficiently closed levels where Lemma 8.3 holds") and in an
amalgamation subclass (aec.tex 2643 "At sufficiently closed levels, C has amalgamation"), the
same cut `infra_83_values_general` takes from `infra_79s_amalgam_subclass`. The concrete
`Infra84TailData` is required here rather than the provenance-erased `Lemma83Conclusion`: the
exact base triangle must be transported through the natural chart presentations of the Lemma 8.3
construction. -/
theorem infra_84_built {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalInUnboundedlyMany K] (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W}
    (harr : Section8Arrows W DD) (hfix : DDFixedPres W DD)
    (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (hcompIso : ComponentwiseIso W) (hElig : EligibleSubclass W.eligible W.eligible)
    (source : Infra84TailData W P DD) (hsub : Infra84Subobject W)
    (hstrip : Infra84Strip) (hembed : Infra84Embed W) (h67 : Infra84Cor67 W) :
    ∃ D : Lemma83Data W P, D = source.toLemma83Data hpack harr hiso ∧
      ∃ T, ∃ _hT : Tail W.eligible T, T ⊆ D.T ∧
      EligibleSubclass W.eligible T ∧ T ⊆ source.source.data.T ∧
      (∀ μ, μ ∈ T → ∀ hμ : μ ∈ W.eligible, General.AmalgamationAt W hμ) ∧
      ∀ (F : Infra84Frame W P), F.ν ∈ T → F.μ ∈ T →
        ∃ B : Infra84Built F, B.D = D ∧ Infra84Marg B ∧
          Infra84Built.HasTemplateStep B := by
  let D := source.toLemma83Data hpack harr hiso
  have hDtemplate : D.template = source.source.data.F := by rfl
  let R := source.source.data.T
  have hR : EligibleSubclass W.eligible R := source.source.data.hTEligible
  obtain ⟨R67, hR67, h67R⟩ := h67 R hR
  have hR67W : EligibleSubclass W.eligible R67 :=
    EligibleSubclass.trans hR67 hR
  let SL := source.source.samples
  let Hc := source.source.hulls
  let fs := SL.fs
  let Tpull := eligibleTail R67 (Order.succ SL.L.card)
  have hTpullW : EligibleSubclass W.eligible Tpull := hR67W.tail _
  have hTailpull : Tail W.eligible Tpull :=
    ⟨hTpullW.1, hTpullW.2.1⟩
  have hLang : ∀ μ, μ ∈ Tpull → SL.L.card < μ := by
    intro μ hμ
    exact (Order.lt_succ _).trans_le hμ.2
  let WpullBase := W.restrictEligible Tpull hTailpull.1 hTailpull.2
  let pullTemplate := Charts83G.chPullTemplate Hc
  let Wpull := WpullBase.withTemplate pullTemplate
  let pullN := chPullNaturalPresentation Hc fs SL.pres Tpull hTailpull hLang
  have hWpull : IsWorkingPackageCore Wpull :=
    WorkingScheme.isWorkingPackageCore_withTemplate WpullBase pullTemplate
      (IsWorkingPackageCore.restrictEligible hpack.core Tpull hTailpull.1 hTailpull.2)
  have hRpull : EligibleSubclass Wpull.eligible Tpull := by
    change EligibleSubclass Tpull Tpull
    exact ⟨subset_rfl, hTpullW.2.1, hTpullW.2.2⟩
  let chartTerms := Classical.choice source.chart.baseTerms
  let Realizes := fun (fs' : Wpull.template.FiniteSupport)
      (N : General.NaturalPresentation Wpull fs' (fun J _ => IsPadded J)) =>
    ∀ {μ} (hμ : μ ∈ Tpull) (J : Type u) [LinearOrder J] [WellFoundedLT J] [Nonempty J]
      [Fact (IsPadded J)] (hc : #J = μ) (hJ : #J ∈ D.T),
      ∃ a : SystemArrow K S (W.asSystem (hTailpull.1 hμ) (N.pres hμ J hc))
          (W.asSystem (D.val J hJ).hμ (D.val J hJ).X),
        (∀ v, Function.Bijective (a.onVertex v)) ∧
        (∀ v x, a.onVertex v (N.e hμ J hc v (chartTerms.chartBaseTerm J hJ v x)) =
          D.eX J hJ v x) ∧ W.permitted _ (D.val J hJ).X a
  obtain ⟨TT, hreal⟩ := infra_72_testing_tail_of Wpull hWpull Tpull hRpull
    (Charts83G.chPullFS Hc fs) pullN.toNaturalPresentation Realizes
    (fun hμ J _ _ _ _ hc hJ => infra_84_strip_iso chartTerms hTailpull hLang hμ J hc hJ)
  have hTeligible : EligibleSubclass W.eligible TT.T :=
    EligibleSubclass.trans TT.subclass hTpullW
  have hTail : Tail W.eligible TT.T := ⟨hTeligible.1, hTeligible.2.1⟩
  refine ⟨D, rfl, TT.T, hTail, ?_, hTeligible, ?_, ?_, ?_⟩
  · intro μ hμ
    exact hR67.1 (TT.subclass.1 hμ).1
  · intro μ hμ
    exact hR67.1 (TT.subclass.1 hμ).1
  · intro μ hμ hμW
    exact source.source.amalgamation μ
      (source.source.data.hTR (hR67.1 ((TT.subclass.1 hμ).1))) hμW
  · intro F hνT hμT
    have hνTpull : F.ν ∈ Tpull := TT.subclass.1 hνT
    have hμTpull : F.μ ∈ Tpull := TT.subclass.1 hμT
    have hνR67 : F.ν ∈ R67 := hνTpull.1
    have hμR67 : F.μ ∈ R67 := hμTpull.1
    have hνR : F.ν ∈ R := hR67.1 hνR67
    have hμR : F.μ ∈ R := hR67.1 hμR67
    have hMR : F.M.μ ∈ R := by rw [F.hM]; exact hνR
    obtain ⟨H⟩ := infra_84_built_V hsub F
    obtain ⟨I, linI, wfI, neI, hI, hcardI, presIso, presX, presY,
      wfI', hI', hcardI', step, hstepX, hstepY⟩ :=
      infra_84_built_strip D hstrip F hνR hMR
    letI := linI
    letI := wfI
    letI := neI
    let I' := stripAppend I (RetFiber F.M.μ)
    letI : WellFoundedLT I' := wfI'
    letI : Nonempty I' := stripAppend_nonempty I (RetFiber F.M.μ)
    have hlevI : (D.valOf I linI wfI neI hI).μ = F.ν :=
      ((D.values I hI).1.trans hcardI)
    have hlevI' : (D.valOf I' _ wfI' ‹Nonempty I'› hI').μ = F.ν :=
      ((D.values I' hI').1.trans hcardI')
    haveI : Fact (IsPadded I) := infra_67s_padded_of_wf I
    haveI : Fact (IsPadded I') := infra_67s_padded_of_wf I'
    have hlevIM : (D.valOf I linI wfI neI hI).μ = F.M.μ :=
      hlevI.trans F.hM.symm
    have hlevI'M : (D.valOf I' _ wfI' ‹Nonempty I'› hI').μ = F.M.μ :=
      hlevI'.trans F.hM.symm
    have hνP : F.M.μ ∈ Wpull.eligible := F.hM.symm ▸ hνTpull
    have hcardIM : #I = F.M.μ := hcardI.trans F.hM.symm
    have hcardI'M : #I' = F.M.μ := hcardI'.trans F.hM.symm
    let G : W.Object F.M.μ F.M.hμ := TT.N.pres hνP I hcardIM
    let G' : W.Object F.M.μ F.M.hμ := TT.N.pres hνP I' hcardI'M
    let bI (v) :
        ((source.source.data.F.present I).obj (Sum.inl v)).carrier ≃[K.τ]
          ((pullTemplate.present I).obj v).carrier :=
      chartTerms.chartBaseTerm I hI v
    let bI' (v) :
        ((source.source.data.F.present I').obj (Sum.inl v)).carrier ≃[K.τ]
          ((pullTemplate.present I').obj v).carrier :=
      chartTerms.chartBaseTerm I' hI' v
    let eI_source (v) :=
      (TT.N.e hνP I hcardIM v).comp (bI v)
    let eI : ∀ v, ((D.template.present I).obj (Sum.inl v)).carrier ≃[K.τ]
        ((W.asSystem F.M.hμ G).obj v).carrier := fun v => by
      change ((source.source.data.F.present I).obj (Sum.inl v)).carrier ≃[K.τ]
        ((W.asSystem F.M.hμ G).obj v).carrier
      exact eI_source v
    have eIedge_source : ∀ i j (h : S.specified i j)
        (x : ((source.source.data.F.present I).obj (Sum.inl i)).carrier),
        (W.asSystem F.M.hμ G).edge h (eI_source i x) =
          eI_source j ((source.source.data.F.present I).edge
            (show S.doubled.specified (Sum.inl i) (Sum.inl j) from h) x) := by
      intro i j h x
      change (Wpull.asSystem hνP (TT.N.pres hνP I hcardIM)).edge h
          (eI_source i x) =
        eI_source j ((source.source.data.F.present I).edge
          (show S.doubled.specified (Sum.inl i) (Sum.inl j) from h) x)
      simp only [eI_source, Language.Equiv.comp_apply]
      have hbaseEdge :
          (pullTemplate.present I).edge h (bI i x) =
            bI j ((source.source.data.F.present I).edge
              (show S.doubled.specified (Sum.inl i) (Sum.inl j) from h) x) := by
        exact chartTerms.chartBaseTerm_edge I hI h x
      calc
        _ = TT.N.e hνP I hcardIM j
            ((pullTemplate.present I).edge h (bI i x)) :=
          TT.N.e_edge hνP I hcardIM h (bI i x)
        _ = _ := congrArg (TT.N.e hνP I hcardIM j) hbaseEdge
    have eIedge : ∀ i j (h : S.specified i j)
        (x : ((D.template.present I).obj (Sum.inl i)).carrier),
        (W.asSystem F.M.hμ G).edge h (eI i x) =
          eI j ((D.template.present I).edge
            (show S.doubled.specified (Sum.inl i) (Sum.inl j) from h) x) := by
      change ∀ i j (h : S.specified i j)
        (x : ((source.source.data.F.present I).obj (Sum.inl i)).carrier),
        (W.asSystem F.M.hμ G).edge h (eI i x) =
          eI j ((source.source.data.F.present I).edge
            (show S.doubled.specified (Sum.inl i) (Sum.inl j) from h) x)
      exact eIedge_source
    let eI' : ∀ v, ((D.template.present I').obj (Sum.inl v)).carrier ≃[K.τ]
        ((W.asSystem F.M.hμ G').obj v).carrier := fun v => by
      change ((source.source.data.F.present I').obj (Sum.inl v)).carrier ≃[K.τ]
        ((W.asSystem F.M.hμ G').obj v).carrier
      exact (TT.N.e hνP I' hcardI'M v).comp (bI' v)
    obtain ⟨isoI, hisoIbij, hisoIterm, hisoIperm⟩ := hreal hνP I hcardIM hI
    obtain ⟨isoI', hisoI'bij, hisoI'term, hisoI'perm⟩ := hreal hνP I' hcardI'M hI'
    let stripEmb : I ↪o I' := stripInl I (RetFiber F.M.μ)
    obtain ⟨u, hu, huN⟩ := TT.N.arrow hνP hνP I I' stripEmb hcardIM hcardI'M
    obtain ⟨presInv, hpInv, hInv⟩ :=
      infra_82_inverse_arrow_general presIso.onX presX
    have hpresInvBij : ∀ v, Function.Bijective (presInv.onVertex v) := by
      intro v
      constructor
      · intro x y hxy
        calc
          x = presIso.onX.onVertex v (presInv.onVertex v x) := (hpInv v x).symm
          _ = presIso.onX.onVertex v (presInv.onVertex v y) :=
            congrArg (presIso.onX.onVertex v) hxy
          _ = y := hpInv v y
      · intro x
        exact ⟨presIso.onX.onVertex v x, hInv v x⟩
    let p := SystemArrow.comp isoI presInv
    have hp : ∀ v, Function.Bijective (p.onVertex v) := by
      intro v
      constructor
      · intro x y hxy
        have hxy' : presInv.onVertex v (isoI.onVertex v x) =
            presInv.onVertex v (isoI.onVertex v y) := by
          simpa [p, SystemArrow.comp, Language.Embedding.comp_apply] using hxy
        exact (hisoIbij v).1 ((hpresInvBij v).1 hxy')
      · intro z
        obtain ⟨y, hy⟩ := (hpresInvBij v).2 z
        obtain ⟨x, hx⟩ := (hisoIbij v).2 y
        refine ⟨x, ?_⟩
        change presInv.onVertex v (isoI.onVertex v x) = z
        rw [hx, hy]
    have hpk₀ : SystemArrow.comp p presIso.onX = isoI := by
      apply SystemArrow.ext
      intro v
      ext x
      change presIso.onX.onVertex v
          (presInv.onVertex v (isoI.onVertex v x)) = isoI.onVertex v x
      exact hpInv v (isoI.onVertex v x)
    have hpPerm : W.permitted (X := G) (Y := F.M.X) p :=
      W.coherent p isoI presIso.onX hisoIperm presIso.onX_arrow
        (fun v => congrArg (fun a : SystemArrow K S _ _ => a.onVertex v) hpk₀)
    have hstep : SystemArrow.comp isoI step.onX =
        SystemArrow.comp u isoI' := by
      apply SystemArrow.ext
      intro v
      ext x
      obtain ⟨y, hy⟩ := (eI v).surjective x
      rw [← hy]
      change step.onX.onVertex v (isoI.onVertex v (eI v y)) =
        isoI'.onVertex v (u.onVertex v (eI v y))
      calc
        _ = step.onX.onVertex v (D.eX I hI v y) :=
          congrArg (step.onX.onVertex v) (hisoIterm v y)
        _ = D.eX I' hI' v
            ((D.template.onOrder stripEmb).onVertex (Sum.inl v) y) :=
          by simpa [I', stripEmb] using hstepX v y
        _ = isoI'.onVertex v
            (eI' v ((D.template.onOrder stripEmb).onVertex (Sum.inl v) y)) :=
          (hisoI'term v _).symm
        _ = isoI'.onVertex v
            (TT.N.e hνP I' hcardI'M v
              ((pullTemplate.onOrder stripEmb).onVertex v
              (bI v y))) := by
          simp only [eI', Language.Equiv.comp_apply]
          exact congrArg
            (fun z => isoI'.onVertex v
              (TT.N.e hνP I' hcardI'M v z))
            (by
            exact chartTerms.chartBaseTerm_natural I I' stripEmb hI hI' v y)
        _ = isoI'.onVertex v (u.onVertex v (eI v y)) := by
          change isoI'.onVertex v
              (TT.N.e hνP I' hcardI'M v
                ((pullTemplate.onOrder stripEmb).onVertex v
                  (bI v y))) =
            isoI'.onVertex v
              (u.onVertex v
                (TT.N.e hνP I hcardIM v
                  (bI v y)))
          exact congrArg (isoI'.onVertex v)
            (huN v (bI v y)).symm
    have hνMT : F.M.μ ∈ Tpull := F.hM.symm ▸ hνTpull
    have hνR67M : F.M.μ ∈ R67 := F.hM.symm ▸ hνR67
    have hνMTT : F.M.μ ∈ TT.T := F.hM.symm ▸ hνT
    have hIeligible : (D.valOf I linI wfI neI hI).μ ∈ Wpull.eligible :=
      hlevIM.symm ▸ hνP
    have hI'eligible : (D.valOf I' _ wfI' ‹Nonempty I'› hI').μ ∈ Wpull.eligible :=
      hlevI'M.symm ▸ hνP
    let Mpull : Wpull.Object F.M.μ hνMT := F.M.X
    let Vpull : Wpull.Object F.M.μ hνMT := H.V
    let Apull : Wpull.Object (D.valOf I linI wfI neI hI).μ hIeligible :=
      (D.valOf I linI wfI neI hI).X
    let A'pull : Wpull.Object (D.valOf I' _ wfI' ‹Nonempty I'› hI').μ hI'eligible :=
      (D.valOf I' _ wfI' ‹Nonempty I'› hI').X
    let pPull : SystemArrow K S (Wpull.asSystem hνP G) (Wpull.asSystem hνMT Mpull) := p
    let presXpull : SystemArrow K S (Wpull.asSystem hνMT Mpull)
        (Wpull.asSystem hIeligible Apull) := presIso.onX
    let stepXpull : SystemArrow K S (Wpull.asSystem hIeligible Apull)
        (Wpull.asSystem hI'eligible A'pull) := step.onX
    let isoIpull : SystemArrow K S (Wpull.asSystem hνP G)
        (Wpull.asSystem hIeligible Apull) := isoI
    let isoI'pull : SystemArrow K S (Wpull.asSystem hνP G')
        (Wpull.asSystem hI'eligible A'pull) := isoI'
    let iAVpull : SystemArrow K S (Wpull.asSystem hνMT Mpull)
        (Wpull.asSystem hνMT Vpull) := H.iAV
    have hpPull : ∀ v, Function.Bijective (pPull.onVertex v) := by
      change ∀ v, Function.Bijective (p.onVertex v)
      exact hp
    have hpPermPull : Wpull.permitted (X := G) (Y := Mpull) pPull := by
      simpa [pPull, Mpull, Wpull, WpullBase, WorkingScheme.withTemplate,
        WorkingScheme.restrictEligible] using hpPerm
    have hpk₀Pull : SystemArrow.comp pPull presXpull = isoIpull := by
      simpa [pPull, presXpull, isoIpull, Mpull, Apull, Wpull, WpullBase,
        WorkingScheme.withTemplate, WorkingScheme.restrictEligible, Lemma83Data.valOf] using hpk₀
    have hstepPull : SystemArrow.comp isoIpull stepXpull = SystemArrow.comp u isoI'pull := by
      simpa [isoIpull, stepXpull, isoI'pull, Apull, A'pull, Wpull, WpullBase,
        WorkingScheme.withTemplate, WorkingScheme.restrictEligible, Lemma83Data.valOf] using hstep
    have hisoI'permPull : Wpull.permitted (X := G') (Y := A'pull) isoI'pull := by
      simpa [isoI'pull, A'pull, Wpull, WpullBase, WorkingScheme.withTemplate,
        WorkingScheme.restrictEligible, Lemma83Data.valOf] using hisoI'perm
    have hiAVpull : Wpull.permitted (X := Mpull) (Y := Vpull) iAVpull := by
      simpa [iAVpull, Mpull, Vpull, Wpull, WpullBase, WorkingScheme.withTemplate,
        WorkingScheme.restrictEligible] using H.hiAV
    obtain ⟨emb, hemb, htri⟩ := infra84_built_embed_aligned hWpull TT hνMTT hνMT
      I hcardIM hcardI'M Mpull Vpull
      (νA := (D.valOf I linI wfI neI hI).μ)
      (νA' := (D.valOf I' _ wfI' ‹Nonempty I'› hI').μ)
      (hA := hIeligible) (hA' := hI'eligible)
      Apull A'pull
      pPull hpPull hpPermPull presXpull
      stepXpull isoIpull isoI'pull hisoI'permPull u hu huN hpk₀Pull hstepPull
      iAVpull hiAVpull
    let valI' := D.valOf I' _ wfI' ‹Nonempty I'› hI'
    have hlevValI' : valI'.μ = F.M.μ := by
      change (D.valOf I' _ wfI' ‹Nonempty I'› hI').μ = F.M.μ
      exact hlevI'M
    let idxM : {κ : Cardinal.{u} // κ ∈ W.eligible} := ⟨F.M.μ, F.M.hμ⟩
    let idxI' : {κ : Cardinal.{u} // κ ∈ W.eligible} := ⟨valI'.μ, valI'.hμ⟩
    have hidx : idxM = idxI' := Subtype.ext hlevValI'.symm
    let objType : {κ : Cardinal.{u} // κ ∈ W.eligible} → Type u :=
      fun i => W.Object i.1 i.2
    have hobjType : objType idxM = objType idxI' := congrArg objType hidx
    let valI'XAtM : W.Object F.M.μ F.M.hμ := Eq.mp hobjType.symm valI'.X
    let objPackage : Type (u + 1) :=
      Σ i : {κ : Cardinal.{u} // κ ∈ W.eligible}, W.Object i.1 i.2
    let targetM : objPackage := ⟨idxM, valI'XAtM⟩
    let targetI' : objPackage := ⟨idxI', valI'.X⟩
    have htarget : targetM = targetI' := by
      apply Sigma.ext hidx
      change HEq (Eq.mp hobjType.symm valI'.X) valI'.X
      exact eqRec_heq (φ := fun T : Type u => T) hobjType.symm valI'.X
    let sysOf : objPackage → SystemObject K S := fun q =>
      W.asSystem q.1.2 q.2
    let embType : objPackage → Type u := fun q =>
      SystemArrow K S (W.asSystem F.M.hμ H.V) (sysOf q)
    let embPermType : objPackage → Type u := fun q =>
      { f : embType q // W.permitted (X := H.V) (Y := q.2) f }
    let baseArrowType : objPackage → Type u := fun q =>
      SystemArrow K S (W.asSystem F.M.hμ F.M.X) (sysOf q)
    let embTriangleType : objPackage → Type u := fun q =>
      { p : embPermType q × baseArrowType q //
        SystemArrow.comp H.iAV p.1.1 = p.2 ∧
          p.2 ≍ SystemArrow.comp presIso.onX step.onX }
    let embRaw : embType targetI' := emb
    have hembRaw : W.permitted (X := H.V) (Y := valI'.X) embRaw := by
      simpa [embRaw, Vpull, A'pull, valI', Wpull, WpullBase, WorkingScheme.withTemplate,
        WorkingScheme.restrictEligible] using hemb
    let embTriangleRaw : embTriangleType targetI' :=
      ⟨⟨⟨embRaw, hembRaw⟩, SystemArrow.comp presIso.onX step.onX⟩,
        (by
          convert htri using 1 <;> rfl), heq_of_eq rfl⟩
    have hEmbTriangleType : embTriangleType targetM = embTriangleType targetI' :=
      congrArg embTriangleType htarget
    let embTriangleM : embTriangleType targetM :=
      Eq.mp hEmbTriangleType.symm embTriangleRaw
    obtain ⟨jAH, hjAH, hcor⟩ :=
      h67R F.M.μ F.μ hνR67M hμR67 F.M.hμ F.hμ (F.hM.symm ▸ F.hνμ) H.V
        valI'XAtM F.C embTriangleM.1.1.1 H.jVC embTriangleM.1.1.2 H.hjVC
    let jType : objPackage → Type u := fun q =>
      SystemArrow K S (sysOf q) (W.asSystem F.hμ F.C)
    let jPermType : objPackage → Type u := fun q =>
      { j : jType q // W.permitted (X := q.2) (Y := F.C) j }
    let corBuiltType : objPackage → Type u := fun q =>
      { p : embTriangleType q × jPermType q //
        SystemArrow.comp p.1.1.1 p.2.1 = H.jVC }
    let corBuiltM : corBuiltType targetM :=
      ⟨⟨embTriangleM, ⟨jAH, hjAH⟩⟩, hcor⟩
    have hCorBuiltType : corBuiltType targetM = corBuiltType targetI' :=
      congrArg corBuiltType htarget
    let corBuiltRaw : corBuiltType targetI' := Eq.mp hCorBuiltType corBuiltM
    let embBuilt : embType targetI' := corBuiltRaw.1.1.1.1.1
    let hembBuilt : W.permitted (X := H.V) (Y := valI'.X) embBuilt :=
      corBuiltRaw.1.1.1.1.2
    have htriBuilt : SystemArrow.comp H.iAV embBuilt =
        SystemArrow.comp presIso.onX step.onX :=
      corBuiltRaw.1.1.2.1.trans (eq_of_heq corBuiltRaw.1.1.2.2)
    let jAHBuilt := corBuiltRaw.1.2.1
    let hjAHBuilt := corBuiltRaw.1.2.2
    let hcorBuilt := corBuiltRaw.2
    let idxYI' : {κ : Cardinal.{u} // κ ∈ W.eligible} := ⟨valI'.μ, valI'.hμ⟩
    let targetYI' : objPackage := ⟨idxYI', valI'.Y⟩
    let targetYM : objPackage :=
      ⟨idxM, Eq.mp hobjType.symm valI'.Y⟩
    have htargetY : targetYM = targetYI' := by
      apply Sigma.ext hidx
      change HEq (Eq.mp hobjType.symm valI'.Y) valI'.Y
      exact eqRec_heq (φ := fun T : Type u => T) hobjType.symm valI'.Y
    let sysYOf : objPackage → SystemObject K S := fun q =>
      W.asSystem q.1.2 q.2
    let layUType : objPackage → Type u := fun q =>
      { f : SystemArrow K S (W.asSystem F.M.hμ F.M.Y) (sysYOf q) //
        W.permitted (X := F.M.Y) (Y := q.2) f }
    let layAType : objPackage → Type u := fun q =>
      { f : SystemArrow K S (W.asSystem valI'.hμ valI'.X) (sysYOf q) //
        W.permitted (X := valI'.X) (Y := q.2) f }
    let layoutType : objPackage → Type u := fun q =>
      { p : layUType q × layAType q //
        (SystemArrow.comp F.M.incl p.1.1 =
          SystemArrow.comp (SystemArrow.comp presIso.onX step.onX) p.2.1) ∧
        (∃ e1 : F.M.bIdx ≃
            (P.assign valI'.hμ valI'.X).idx,
          SameGaloisType
            (⟨q.1.1, q.1.2, q.2, p.2.1, p.2.2, F.M.bIdx,
              fun j => p.1.1.mapOcc (F.M.b j)⟩ :
              GaloisTypeRep K S W valI'.hμ valI'.X)
            (P.assign valI'.hμ valI'.X) e1 (Equiv.refl _))}
    let layUraw := SystemArrow.comp presIso.onY step.onY
    let layAraw := valI'.incl
    have hlayUraw : W.permitted (X := F.M.Y) (Y := valI'.Y) layUraw :=
      W.comp presIso.onY step.onY presIso.onY_arrow step.onY_arrow
    have hlayAraw : W.permitted (X := valI'.X) (Y := valI'.Y) layAraw :=
      valI'.incl_arrow
    have hglueRaw : SystemArrow.comp F.M.incl layUraw =
        SystemArrow.comp (SystemArrow.comp presIso.onX step.onX) layAraw := by
      rw [← SystemArrow.comp_assoc, presIso.comm, SystemArrow.comp_assoc, step.comm,
        ← SystemArrow.comp_assoc]
      rfl
    have hfreeRaw := infra84_marked_realizes_composite presIso step
    let layoutRaw : layoutType targetYI' :=
      ⟨⟨⟨layUraw, hlayUraw⟩, ⟨layAraw, hlayAraw⟩⟩, hglueRaw, hfreeRaw⟩
    have hLayoutType : layoutType targetYM = layoutType targetYI' :=
      congrArg layoutType htargetY
    let layoutM : layoutType targetYM := Eq.mp hLayoutType.symm layoutRaw
    let UH := targetYM.2
    let layU := layoutM.1.1.1
    let hlayU := layoutM.1.1.2
    let layA := layoutM.1.2.1
    let hlayA := layoutM.1.2.2
    let hglue := layoutM.2.1
    let hfree := layoutM.2.2
    have hAmalgamation : General.AmalgamationAt W F.hμ :=
      source.source.amalgamation F.μ
        (source.source.data.hTR (hR67.1 hμR67)) F.hμ
    refine ⟨{
      V := H.V
      iAV := H.iAV
      hiAV := H.hiAV
      jVC := H.jVC
      hjVC := H.hjVC
      hV := H.hcomp
      hcover := H.hcover
      D := D
      H := I
      linH := linI
      wfH := wfI
      neH := neI
      hH := hI
      hcardH := hcardI
      presIso := presIso
      presX := presX
      presY := presY
      H' := I'
      linH' := inferInstance
      wfH' := wfI'
      neH' := ‹Nonempty I'›
      hH' := hI'
      hcardH' := hcardI'
      stripEmb := stripEmb
      stripDecomp := OrderIso.refl _
      stripEmb_decomp := fun _ => rfl
      stripFiber := stripInr I (RetFiber F.M.μ)
      stripFiber_decomp := fun _ => rfl
      step := step
      hlev' := hlevI'.trans F.hM.symm
      emb := embBuilt
      hemb := hembBuilt
      htri := htriBuilt
      jAH := jAHBuilt
      hjAH := hjAHBuilt
      hcor := hcorBuilt
      UH := UH
      layU := layU
      hlayU := hlayU
      layA := layA
      hlayA := hlayA
      hglue := hglue
      hfree := hfree
      hUH := eqRec_heq (φ := fun T : Type u => T) hobjType.symm valI'.Y
    }, ?_, ?_, ?_⟩
    · rfl
    · exact infra_84_built_marg hpack hTA _ hAmalgamation
    · refine ⟨?_, ?_⟩
      · intro v x
        exact hstepX v x
      · intro v x
        exact hstepY v x

end
end AEC
end

/-! ### From infra_84_joint_params -/
section
/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:428-446
- step: Equal types over A_{H'} give equal joint types with a tuple of A_{H'}.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (aec.tex 3413): "It includes equalities between the two parts of the layout."
Equal Galois types of `(b, u)` over `A_{H'}`, one read in `T` and one in `U_{H'}`, give equal
types of the joint with any bounded tuple `z` of `A_{H'}`. -/
theorem infra_84_joint_params {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {F : Infra84Frame W P} (B : Infra84Built F)
    {ι : Type u} (u : ι → Occurrence K S (W.asSystem F.M.hμ F.M.Y))
    (hu : #ι < F.ν)
    {β : Type u} (z : β → Occurrence K S (W.asSystem B.base.hμ B.AH))
    (hz : #β < F.ν)
    (hTU : SameGaloisType
      ((⟨F.μ, F.hμ, F.Tt, F.cT, F.hcT, F.M.bIdx ⊕ ι,
        Sum.elim (fun j => F.uT.mapOcc (F.M.b j)) (fun i => F.uT.mapOcc (u i))⟩ :
        GaloisTypeRep K S W F.hμ F.C).restrict B.jAH B.hjAH)
      (⟨F.M.μ, F.M.hμ, B.UH, B.layA, B.hlayA, F.M.bIdx ⊕ ι,
        Sum.elim (fun j => B.layU.mapOcc (F.M.b j)) (fun i => B.layU.mapOcc (u i))⟩ :
        GaloisTypeRep K S W B.base.hμ B.AH)
      (Equiv.refl _) (Equiv.refl _)) :
    SameGaloisType (B.jointT u z) (B.jointUH u z) (Equiv.refl _) (Equiv.refl _) := by
  classical
  rcases hTU with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩
  refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, ?_⟩
  intro i
  cases i with
  | inl s =>
      cases s with
      | inl a => exact hval (Sum.inr a)
      | inr j => exact hval (Sum.inl j)
  | inr k =>
      have hpush := DFunLike.congr_fun (hcomm (z k).1) (z k).2
      simp only [Infra84Built.jointT, Infra84Built.jointUH, SystemArrow.comp,
        SystemArrow.mapOcc, Language.Embedding.comp_apply, Equiv.refl_symm, Equiv.refl_apply]
        at hpush ⊢
      exact Sigma.ext rfl (heq_of_eq hpush)

/-- The same joint, read in `T'` through `U ≃ U'`. -/
theorem infra_84_joint_params_prime {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {F : Infra84Frame W P} (B : Infra84Built F)
    {ι : Type u} (u : ι → Occurrence K S (W.asSystem F.M.hμ F.M.Y))
    (hu : #ι < F.ν)
    {β : Type u} (z : β → Occurrence K S (W.asSystem B.base.hμ B.AH))
    (hz : #β < F.ν)
    (hTU : SameGaloisType
      ((⟨F.μ, F.hμ, F.Tt', F.cT', F.hcT', F.M.bIdx ⊕ ι,
        Sum.elim (fun j => F.uT'.mapOcc (F.iso.onY.mapOcc (F.M.b j)))
          (fun i => F.uT'.mapOcc (F.iso.onY.mapOcc (u i)))⟩ :
        GaloisTypeRep K S W F.hμ F.C).restrict B.jAH B.hjAH)
      (⟨F.M.μ, F.M.hμ, B.UH, B.layA, B.hlayA, F.M.bIdx ⊕ ι,
        Sum.elim (fun j => B.layU.mapOcc (F.M.b j)) (fun i => B.layU.mapOcc (u i))⟩ :
        GaloisTypeRep K S W B.base.hμ B.AH)
      (Equiv.refl _) (Equiv.refl _)) :
    SameGaloisType (B.jointT' u z) (B.jointUH u z) (Equiv.refl _) (Equiv.refl _) := by
  classical
  rcases hTU with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩
  refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, ?_⟩
  intro i
  cases i with
  | inl s =>
      cases s with
      | inl a => exact hval (Sum.inr a)
      | inr j => exact hval (Sum.inl j)
  | inr k =>
      have hpush := DFunLike.congr_fun (hcomm (z k).1) (z k).2
      simp only [Infra84Built.jointT', Infra84Built.jointUH, SystemArrow.comp,
        SystemArrow.mapOcc, Language.Embedding.comp_apply, Equiv.refl_symm, Equiv.refl_apply]
        at hpush ⊢
      exact Sigma.ext rfl (heq_of_eq hpush)

end
end AEC
end

/-! ### From infra_84_joint_T -/
section
/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:428-446
- step: Lemma 7.2 gives the joint type inside T.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (aec.tex 3412): "Lemma 7.2 determines its joint type." For a bounded tuple `u` of
`U` and a bounded tuple `z` of `A_{H'}`, the joint type of `(u, b, z)` inside `T` equals its
type in layout (8). REPAIR OF STUB DECOMPOSITION (aec.tex 2710 "There is a specified actual
type p_B over B, called its free lift"). `infra_84_joint_restrict` is the `T` reading as
`IsTiedFreeMixed` along `aAH`. `infra_84_T_section` replaces that reading by one hosted at
`B.base.μ` (aec.tex 2802). `infra_84_layout_tiedFree` is the layout tuple at that same level.
`F.ready.unique` identifies those two lifts. Their witness compresses to the level of
`A_{H'}`, and Corollary 6.7 (`F.ready.h67`) pushes that amalgam into `Tt` along the section
arrow, which is the equality of the `T` reading with the layout. `infra_84_joint_params`
adjoins `z`. `hTA` is the hypothesis already on `infra_84_built`. One `SameGaloisType`,
not the `T'` reading. -/
theorem infra_84_joint_T {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalInUnboundedlyMany K] {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    (_hpack : IsWorkingPackage W) (hTA : P.TiedAlongGeneral)
    {F : Infra84Frame W P} (B : Infra84Built F)
    (_hmarg : Infra84Marg B) {ι : Type u} (u : ι → Occurrence K S (W.asSystem F.M.hμ F.M.Y))
    (hu : #ι < F.ν)
    (_hiso : IsRelativelyIsolated (uIdx := F.M.bIdx) (cIdx := ι)
      (asTuple F.M.incl F.M.incl_arrow (seqJoint F.M.b u)) (Equiv.refl (F.M.bIdx ⊕ ι)))
    {β : Type u} (z : β → Occurrence K S (W.asSystem B.base.hμ B.AH)) (hz : #β < F.ν) :
    SameGaloisType (B.jointT u z) (B.jointUH u z) (Equiv.refl _) (Equiv.refl _) := by
  classical
  have hfact : SystemArrow.comp B.aAH B.jAH = F.aC := by
    apply SystemArrow.ext
    intro v
    have htri := congrArg (fun g => g.onVertex v) B.htri
    have hcor := congrArg (fun g => g.onVertex v) B.hcor
    have hV := congrArg (fun g => g.onVertex v) B.hV
    change (B.emb.onVertex v).comp (B.iAV.onVertex v) = B.aAH.onVertex v at htri
    change (B.jAH.onVertex v).comp (B.emb.onVertex v) = B.jVC.onVertex v at hcor
    change (B.jVC.onVertex v).comp (B.iAV.onVertex v) = F.aC.onVertex v at hV
    change (B.jAH.onVertex v).comp (B.aAH.onVertex v) = F.aC.onVertex v
    rw [← htri, (Language.Embedding.comp_assoc (B.iAV.onVertex v) (B.emb.onVertex v)
      (B.jAH.onVertex v)).symm, hcor, hV]
  have hmargC := infra_84_joint_C_marg hTA F
  have hC := infra_84_joint_C _hpack B u hu _hiso hmargC
  have hrest := infra_84_joint_restrict B u hu hC hfact
  obtain ⟨hostS, -, incl, -, hincl, -, jS, -, hjS, -, val, -, hcS, -, hvS, -, hgal, -⟩ :=
    infra_84_T_section _hpack B u hu
  let p := asTuple F.M.incl F.M.incl_arrow (seqJoint F.M.b u)
  let qS : GaloisTypeRep K S W B.base.hμ B.AH :=
    ⟨B.base.μ, B.base.hμ, hostS, incl, hincl, F.M.bIdx ⊕ ι, val⟩
  let qU : GaloisTypeRep K S W B.base.hμ B.AH :=
    ⟨F.M.μ, F.M.hμ, B.UH, B.layA, B.hlayA, F.M.bIdx ⊕ ι,
      Sum.elim (fun j => B.layU.mapOcc (F.M.b j)) (fun i => B.layU.mapOcc (u i))⟩
  have hidx : #p.idx < F.M.μ := by
    have hι : #ι < F.M.μ := F.hM.symm ▸ hu
    haveI : Finite F.M.bIdx :=
      Finite.of_equiv (Fin P.n) (F.M.realEq.trans (P.arity F.M.hμ F.M.X)).symm
    have hb : #F.M.bIdx < ℵ₀ := Cardinal.lt_aleph0_of_finite _
    change #(F.M.bIdx ⊕ ι) < F.M.μ
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite _ F.M.hμ)
      (hb.trans_le (W.eligible_infinite _ F.M.hμ)) hι
  have hleT : F.M.μ ≤ F.μ := F.hM.symm ▸ F.hνμ.le
  have hleS : F.M.μ ≤ B.base.μ := le_of_eq B.hlev'.symm
  let qT0 :=
    (⟨F.μ, F.hμ, F.Tt, F.cT, F.hcT, F.M.bIdx ⊕ ι,
        Sum.elim (fun j => F.uT.mapOcc (F.M.b j)) (fun i => F.uT.mapOcc (u i))⟩ :
      GaloisTypeRep K S W F.hμ F.C).restrict B.jAH B.hjAH
  have htiedS : General.IsTiedFreeMixed B.aAH p qS (Equiv.refl (F.M.bIdx ⊕ ι)) := by
    have hmove := infra_79s_tiedFreeMixed_right_congr (q := p) (qB := qT0) (qB' := qS)
      B.aAH (Equiv.refl p.idx) (Equiv.refl qT0.idx) hrest hgal hidx hleT hleS
    rw [← Equiv.trans_refl (Equiv.refl (F.M.bIdx ⊕ ι))]
    exact hmove
  have hlay := infra_84_layout_tiedFree _hpack hTA B u hu _hiso
  have hmemM : F.M.μ ∈ F.T := F.hM.symm ▸ F.hνT
  have hmemB : B.base.μ ∈ F.T := B.hlev'.symm ▸ hmemM
  have huniq := F.ready.unique F.M.μ B.base.μ hmemM hmemB F.M.hμ B.base.hμ hleS
    B.aAH B.haAH p qS qU (Equiv.refl _) (Equiv.refl _) rfl hidx rfl B.hlev'.symm htiedS hlay
  rcases huniq with ⟨ρ, hρ, top, fS, fU, hfS, hfU, hcomm, hvalU⟩
  obtain ⟨D, _jD, fU', fS', hfU', hfS', hUj, hSj⟩ :=
    infra_79s_compress _hpack fU fS hfU hfS hleS
  have hlt : B.base.μ < F.μ := B.hlev'.symm ▸ (F.hM.symm ▸ F.hνμ)
  obtain ⟨k, hk, hfk⟩ := F.ready.h67 hmemB F.hμT B.base.hμ F.hμ hlt
    hostS D F.Tt fS' jS hfS' hjS
  have hTU : SameGaloisType qT0 qU (Equiv.refl _) (Equiv.refl _) := by
    refine ⟨F.μ, F.hμ, F.Tt, SystemArrow.refl _, fU'.comp k,
      W.structural_iso _ _ _ (W.isStructIso_refl _), W.comp _ _ hfU' hk, ?_, ?_⟩
    · intro v
      ext x
      change qT0.incl.onVertex v x =
        k.onVertex v (fU'.onVertex v (qU.incl.onVertex v x))
      have hsec := DFunLike.congr_fun (congrArg (fun g => g.onVertex v) hcS) x
      have hpush := DFunLike.congr_fun (congrArg (fun g => g.onVertex v) hfk) (incl.onVertex v x)
      have hfacS := DFunLike.congr_fun (congrArg (fun g => g.onVertex v) hSj) (incl.onVertex v x)
      have hfacU := DFunLike.congr_fun (congrArg (fun g => g.onVertex v) hUj)
        (qU.incl.onVertex v x)
      have hsq := DFunLike.congr_fun (hcomm v) x
      change jS.onVertex v (incl.onVertex v x) = qT0.incl.onVertex v x at hsec
      change k.onVertex v (fS'.onVertex v (incl.onVertex v x)) = jS.onVertex v (incl.onVertex v x)
        at hpush
      change _jD.onVertex v (fS'.onVertex v (incl.onVertex v x)) =
        fS.onVertex v (qS.incl.onVertex v x) at hfacS
      change _jD.onVertex v (fU'.onVertex v (qU.incl.onVertex v x)) =
        fU.onVertex v (qU.incl.onVertex v x) at hfacU
      change fS.onVertex v (qS.incl.onVertex v x) = fU.onVertex v (qU.incl.onVertex v x) at hsq
      change qT0.incl.onVertex v x = k.onVertex v (fU'.onVertex v (qU.incl.onVertex v x))
      have hmid : fS'.onVertex v (incl.onVertex v x) =
          fU'.onVertex v (qU.incl.onVertex v x) := by
        apply (_jD.onVertex v).injective
        exact hfacS.trans (hsq.trans hfacU.symm)
      exact hsec.symm.trans (hpush.symm.trans (congrArg (k.onVertex v) hmid))
    · intro i
      have hv := hvS i
      have htop := hvalU i
      change fS.mapOcc (qS.val i) = fU.mapOcc (qU.val i) at htop
      change qT0.val i = (fU'.comp k).mapOcc (qU.val i)
      rw [SystemArrow.mapOcc_comp]
      have hsec : jS.mapOcc (qS.val i) = qT0.val i := hv
      have hpush : k.mapOcc (fS'.mapOcc (qS.val i)) = jS.mapOcc (qS.val i) := by
        rw [← SystemArrow.mapOcc_comp, hfk]
      have heq : fS'.mapOcc (qS.val i) = fU'.mapOcc (qU.val i) := by
        apply SystemArrow.mapOcc_injective _jD
        rw [← SystemArrow.mapOcc_comp, ← SystemArrow.mapOcc_comp, hSj, hUj]
        exact htop
      rw [← heq, hpush, hsec]
  exact infra_84_joint_params B u hu z hz hTU

/-- For an arbitrary built layout, the joint diagram of `(u, b, z)` is the
diagram obtained by reading the same entries through the two raw strip arrows.
The comparison uses tied-free uniqueness for the `(b, u)` part, then appends
the common `AH` parameters. -/
theorem infra_84_bounded_raw_layout_transfer {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalInUnboundedlyMany K]
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    (hpack : IsWorkingPackage W) (hTA : P.TiedAlongGeneral)
    {F : Infra84Frame W P} (B : Infra84Built F)
    {ι β : Type u} (u : ι → Occurrence K S (W.asSystem F.M.hμ F.M.Y))
    (hu : #ι < F.ν) (z : β → Occurrence K S (W.asSystem B.base.hμ B.AH))
    (hz : #β < F.ν) :
    W.DiagramEq (X := B.base.Y) (Y := B.UH)
      (fun i =>
        match i with
        | Sum.inl (Sum.inl i) => (SystemArrow.comp B.presIso.onY B.step.onY).mapOcc (u i)
        | Sum.inl (Sum.inr j) =>
            (SystemArrow.comp B.presIso.onY B.step.onY).mapOcc (F.M.b j)
        | Sum.inr k => B.base.incl.mapOcc (z k))
      (B.jointUH u z).val := by
  classical
  let rawU := SystemArrow.comp B.presIso.onY B.step.onY
  let p : GaloisTypeRep K S W F.M.hμ F.M.X :=
    asTuple F.M.incl F.M.incl_arrow (seqJoint F.M.b u)
  let qRaw : GaloisTypeRep K S W B.base.hμ B.AH :=
    ⟨B.base.μ, B.base.hμ, B.base.Y, B.base.incl, B.base.incl_arrow,
      F.M.bIdx ⊕ ι, Sum.elim (fun j => rawU.mapOcc (F.M.b j)) (fun i => rawU.mapOcc (u i))⟩
  let qLayout : GaloisTypeRep K S W B.base.hμ B.AH :=
    ⟨F.M.μ, F.M.hμ, B.UH, B.layA, B.hlayA,
      F.M.bIdx ⊕ ι,
      Sum.elim (fun j => B.layU.mapOcc (F.M.b j)) (fun i => B.layU.mapOcc (u i))⟩
  have hRawU : W.permitted (X := F.M.Y) (Y := B.base.Y) rawU :=
    W.comp B.presIso.onY B.step.onY B.presIso.onY_arrow B.step.onY_arrow
  have hRawGlue : SystemArrow.comp F.M.incl rawU =
      SystemArrow.comp B.aAH B.base.incl := by
    change SystemArrow.comp F.M.incl
        (SystemArrow.comp B.presIso.onY B.step.onY) =
      SystemArrow.comp (SystemArrow.comp B.presIso.onX B.step.onX) B.base.incl
    rw [← SystemArrow.comp_assoc, B.presIso.comm, SystemArrow.comp_assoc,
      B.step.comm, ← SystemArrow.comp_assoc]
    rfl
  have hRawExtension :
      SameGaloisType p (qRaw.restrict B.aAH B.haAH)
        (Equiv.refl _) (Equiv.refl _) := by
    refine ⟨B.base.μ, B.base.hμ, B.base.Y, rawU, SystemArrow.refl _,
      hRawU, W.structural_iso _ _ _ (W.isStructIso_refl _), ?_, ?_⟩
    · intro v
      ext x
      change (SystemArrow.comp F.M.incl rawU).onVertex v x =
        (SystemArrow.comp B.aAH B.base.incl).onVertex v x
      exact congrFun (congrArg (fun f => f.onVertex v) hRawGlue) x
    · intro i
      cases i with
      | inl j => rfl
      | inr i => rfl
  obtain ⟨eMark, hMarkRealizes⟩ :=
    infra84_marked_realizes_composite B.presIso B.step
  let rawMarkValues := fun j : F.M.bIdx => rawU.mapOcc (F.M.b j)
  let rawMark : GaloisTypeRep K S W B.base.hμ B.AH :=
    ⟨B.base.μ, B.base.hμ, B.base.Y, B.base.incl, B.base.incl_arrow,
      F.M.bIdx, rawMarkValues⟩
  have hBaseMarkRealizes : SameGaloisType
      (asTuple B.base.incl B.base.incl_arrow rawMarkValues)
      (P.assign B.base.hμ B.AH) eMark (Equiv.refl _) := by
    simpa [asTuple, Infra84Built.base, Infra84Built.AH, rawMarkValues, rawU] using hMarkRealizes
  have hMarkTied := infra_82_mark_tied_general P hTA
    (le_of_eq B.hlev'.symm)
    F.M.incl F.M.incl_arrow B.base.incl B.base.incl_arrow
    B.aAH B.haAH rawU hRawU hRawGlue
    F.M.b rawMarkValues (Equiv.refl F.M.bIdx) F.M.realEq
    F.M.realizes eMark hBaseMarkRealizes
    (fun _ => rfl)
  have hRawMarginal : General.IsTiedFreeMixed B.aAH
      (p.marginal (Equiv.refl (F.M.bIdx ⊕ ι)))
      (qRaw.marginal
        ((Equiv.refl (F.M.bIdx ⊕ ι)).symm.trans (Equiv.refl (F.M.bIdx ⊕ ι))))
      (Equiv.refl F.M.bIdx) := by
    have hsrc : p.marginal (Equiv.refl (F.M.bIdx ⊕ ι)) =
        asTuple F.M.incl F.M.incl_arrow F.M.b := by
      unfold GaloisTypeRep.marginal
      congr
    have htgt : qRaw.marginal
        ((Equiv.refl (F.M.bIdx ⊕ ι)).symm.trans (Equiv.refl (F.M.bIdx ⊕ ι))) =
        rawMark := by
      unfold GaloisTypeRep.marginal
      congr
    cases hsrc
    cases htgt
    exact hMarkTied
  have hMarkFinite : #F.M.bIdx < ℵ₀ := by
    haveI : Finite F.M.bIdx :=
      Finite.of_equiv (Fin P.n) (F.M.realEq.trans (P.arity F.M.hμ F.M.X)).symm
    exact Cardinal.lt_aleph0_of_finite _
  have hιμ : #ι < F.M.μ := F.hM.symm ▸ hu
  have hPμ : #p.idx < F.M.μ := by
    change #(F.M.bIdx ⊕ ι) < F.M.μ
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite _ F.M.hμ)
      (hMarkFinite.trans_le (W.eligible_infinite _ F.M.hμ)) hιμ
  have hmemM : F.M.μ ∈ F.T := F.hM.symm ▸ F.hνT
  have hmemBase : B.base.μ ∈ F.T := B.hlev'.symm ▸ hmemM
  have hRawTied : General.IsTiedFreeMixed B.aAH p qRaw (Equiv.refl _) := by
    obtain ⟨wι, Z, hZ⟩ := IsIsolatingFragment.of_relativelyIsolated
      (infra_84_iso_over_A F u hu)
    exact F.ready.mixed F.M.μ B.base.μ hmemM hmemBase
      (le_of_eq B.hlev'.symm) (max ℵ₀ #p.idx) (le_max_left _ _)
      F.M.hμ B.base.hμ F.M.X B.AH B.aAH B.haAH p qRaw (Equiv.refl _)
      (Equiv.refl _) Z (le_of_eq B.hlev'.symm) (le_max_right _ _) hPμ
      rfl rfl hZ hRawExtension hRawMarginal
  have hLayoutTied := infra_84_layout_tiedFree hpack hTA B u hu
    (infra_84_iso_over_A F u hu)
  have hUnique := F.ready.unique F.M.μ B.base.μ hmemM hmemBase
    F.M.hμ B.base.hμ (le_of_eq B.hlev'.symm) B.aAH B.haAH p qRaw qLayout
    (Equiv.refl _) (Equiv.refl _) rfl hPμ rfl B.hlev'.symm hRawTied hLayoutTied
  have hUniqueRawLayout :
      SameGaloisType qRaw qLayout (Equiv.refl _) (Equiv.refl _) := by
    exact hUnique
  let hWholeLevel : F.M.μ = B.base.μ := B.hlev'.symm
  have hβμ : #β < F.M.μ := F.hM.symm ▸ hz
  have hβBase : #β < B.base.μ := hWholeLevel ▸ hβμ
  have hWhole : #(qRaw.idx ⊕ β) < B.base.μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite _ B.base.hμ)
      (hPμ.trans_le (by rw [← B.hlev']; exact le_rfl)) hβBase
  have hWholeLayout : #(qLayout.idx ⊕ β) < F.M.μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite _ F.M.hμ) hPμ hβμ
  let rawFull : (F.M.bIdx ⊕ ι) ⊕ β → Occurrence K S (W.asSystem B.base.hμ B.base.Y) :=
    fun i => match i with
      | Sum.inl (Sum.inl j) => rawU.mapOcc (F.M.b j)
      | Sum.inl (Sum.inr i) => rawU.mapOcc (u i)
      | Sum.inr k => B.base.incl.mapOcc (z k)
  let layoutFull : (F.M.bIdx ⊕ ι) ⊕ β → Occurrence K S (W.asSystem F.M.hμ B.UH) :=
    fun i => match i with
      | Sum.inl (Sum.inl j) => B.layU.mapOcc (F.M.b j)
      | Sum.inl (Sum.inr i) => B.layU.mapOcc (u i)
      | Sum.inr k => B.layA.mapOcc (z k)
  have hAligned := infra_79s_diagramEq_of_sameGalois hUniqueRawLayout z hWhole hWholeLayout
  have hRawAligned :
      (alignJoint (Equiv.refl qRaw.idx) (typeJoint (p := qRaw) z)) = rawFull := by
    funext i
    cases i with
    | inl i =>
        cases i with
        | inl j => rfl
        | inr i => rfl
    | inr k => rfl
  have hLayoutAligned :
      (alignJoint (Equiv.refl qLayout.idx) (typeJoint (p := qLayout) z)) = layoutFull := by
    funext i
    cases i with
    | inl i =>
        cases i with
        | inl j => rfl
        | inr i => rfl
    | inr k => rfl
  rw [hRawAligned, hLayoutAligned] at hAligned
  let reorder : ((F.M.bIdx ⊕ ι) ⊕ β) ≃ ((ι ⊕ F.M.bIdx) ⊕ β) :=
    Equiv.sumCongr (Equiv.sumComm F.M.bIdx ι) (Equiv.refl β)
  have hReindexed := (W.diagram_reindex B.base.Y B.UH reorder rawFull layoutFull).mp hAligned
  have hRawOrder :
      (fun i => rawFull (reorder.symm i)) =
        (fun i =>
          match i with
          | Sum.inl (Sum.inl i) =>
              (SystemArrow.comp B.presIso.onY B.step.onY).mapOcc (u i)
          | Sum.inl (Sum.inr j) =>
              (SystemArrow.comp B.presIso.onY B.step.onY).mapOcc (F.M.b j)
          | Sum.inr k => B.base.incl.mapOcc (z k)) := by
    funext i
    cases i with
    | inl i =>
        cases i with
        | inl i => rfl
        | inr j => rfl
    | inr k => rfl
  have hLayoutOrder :
      (fun i => layoutFull (reorder.symm i)) = (B.jointUH u z).val := by
    funext i
    cases i with
    | inl i =>
        cases i with
        | inl i => rfl
        | inr j => rfl
    | inr k => rfl
  rw [hRawOrder, hLayoutOrder] at hReindexed
  exact infra_613s_diagramEq_of_eq hReindexed
    (fun i => by
      cases i with
      | inl i =>
          cases i with
          | inl _ => rfl
          | inr _ => rfl
      | inr _ => rfl)
    (fun _ => rfl)

end
end AEC
end

/-! ### From infra_84_joint_Tprime -/
section
/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:428-446
- step: The same joint type inside T', through U ≃ U'.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (aec.tex 3413): "The argument applies both to (8) and to the specified image inside
T'." REPAIR OF STUB DECOMPOSITION (aec.tex 2710 "There is a specified actual type p_B over B,
called its free lift"). `F.htypes` is that image: the joint of `(u, b)` in `Tt` and the joint
of its image under `iso.onY` in `Tt'` are one type over `C`. Read on the index `b` then `u`,
`infra_79s_tiedFreeMixed_right_congr` moves the tied lift from `infra_84_joint_C` onto the
image, and `infra_72s_tiedFree_restrict_factor` brings it down to `A_{H'}`. From there the
assembly is `infra_84_joint_T`: `infra_84_T_section` hosts the image at `B.base.μ`,
`F.ready.unique` identifies that section with the layout tuple, and Corollary 6.7
(`F.ready.h67`) pushes the witness into `Tt'`. `infra_84_joint_params_prime` adjoins `z`.
`hTA` is the hypothesis already on `infra_84_built`. One `SameGaloisType` for `T'`. -/
theorem infra_84_joint_Tprime {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalInUnboundedlyMany K] {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    (_hpack : IsWorkingPackage W) (hTA : P.TiedAlongGeneral)
    {F : Infra84Frame W P} (B : Infra84Built F)
    (_hmarg : Infra84Marg B) {ι : Type u} (u : ι → Occurrence K S (W.asSystem F.M.hμ F.M.Y))
    (hu : #ι < F.ν)
    (_hiso : IsRelativelyIsolated (uIdx := F.M.bIdx) (cIdx := ι)
      (asTuple F.M.incl F.M.incl_arrow (seqJoint F.M.b u)) (Equiv.refl (F.M.bIdx ⊕ ι)))
    {β : Type u} (z : β → Occurrence K S (W.asSystem B.base.hμ B.AH)) (hz : #β < F.ν) :
    SameGaloisType (B.jointT' u z) (B.jointUH u z) (Equiv.refl _) (Equiv.refl _) := by
  classical
  have hfact : SystemArrow.comp B.aAH B.jAH = F.aC := by
    apply SystemArrow.ext
    intro v
    have htri := congrArg (fun g => g.onVertex v) B.htri
    have hcor := congrArg (fun g => g.onVertex v) B.hcor
    have hV := congrArg (fun g => g.onVertex v) B.hV
    change (B.emb.onVertex v).comp (B.iAV.onVertex v) = B.aAH.onVertex v at htri
    change (B.jAH.onVertex v).comp (B.emb.onVertex v) = B.jVC.onVertex v at hcor
    change (B.jVC.onVertex v).comp (B.iAV.onVertex v) = F.aC.onVertex v at hV
    change (B.jAH.onVertex v).comp (B.aAH.onVertex v) = F.aC.onVertex v
    rw [← htri, (Language.Embedding.comp_assoc (B.iAV.onVertex v) (B.emb.onVertex v)
      (B.jAH.onVertex v)).symm, hcor, hV]
  have hmargC := infra_84_joint_C_marg hTA F
  have hC := infra_84_joint_C _hpack B u hu _hiso hmargC
  let p := asTuple F.M.incl F.M.incl_arrow (seqJoint F.M.b u)
  let qT : GaloisTypeRep K S W F.hμ F.C :=
    ⟨F.μ, F.hμ, F.Tt, F.cT, F.hcT, F.M.bIdx ⊕ ι,
      Sum.elim (fun j => F.uT.mapOcc (F.M.b j)) (fun i => F.uT.mapOcc (u i))⟩
  let qImg : GaloisTypeRep K S W F.hμ F.C :=
    ⟨F.μ, F.hμ, F.Tt', F.cT', F.hcT', F.M.bIdx ⊕ ι,
      Sum.elim (fun j => F.uT'.mapOcc (F.iso.onY.mapOcc (F.M.b j)))
        (fun i => F.uT'.mapOcc (F.iso.onY.mapOcc (u i)))⟩
  have himg : SameGaloisType qT qImg (Equiv.refl _) (Equiv.refl _) := by
    rcases F.htypes u hu with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩
    refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, ?_, ?_⟩
    · intro v
      exact hcomm v
    · intro i
      cases i with
      | inl j => exact hval (Sum.inr j)
      | inr k => exact hval (Sum.inl k)
  have hidx : #p.idx < F.M.μ := by
    have hι : #ι < F.M.μ := F.hM.symm ▸ hu
    haveI : Finite F.M.bIdx :=
      Finite.of_equiv (Fin P.n) (F.M.realEq.trans (P.arity F.M.hμ F.M.X)).symm
    have hb : #F.M.bIdx < ℵ₀ := Cardinal.lt_aleph0_of_finite _
    change #(F.M.bIdx ⊕ ι) < F.M.μ
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite _ F.M.hμ)
      (hb.trans_le (W.eligible_infinite _ F.M.hμ)) hι
  have hleT : F.M.μ ≤ F.μ := F.hM.symm ▸ F.hνμ.le
  have htiedImg : General.IsTiedFreeMixed F.aC p qImg (Equiv.refl (F.M.bIdx ⊕ ι)) := by
    have hmove := infra_79s_tiedFreeMixed_right_congr (q := p) (qB := qT) (qB' := qImg)
      F.aC (Equiv.refl p.idx) (Equiv.refl qT.idx) hC himg hidx hleT hleT
    rw [← Equiv.trans_refl (Equiv.refl (F.M.bIdx ⊕ ι))]
    exact hmove
  have hleS : F.M.μ ≤ B.base.μ := le_of_eq B.hlev'.symm
  have hleB : B.base.μ ≤ F.μ := B.hlev'.symm ▸ hleT
  have hrest := infra_72s_tiedFree_restrict_factor hleS hleB F.aC F.haC B.aAH B.haAH
    B.jAH B.hjAH hfact p qImg (Equiv.refl _) hidx htiedImg
  obtain ⟨-, hostS, -, incl, -, hincl, -, jS, -, hjS, -, val, -, hcS, -, hvS, -, hgal⟩ :=
    infra_84_T_section _hpack B u hu
  let qS : GaloisTypeRep K S W B.base.hμ B.AH :=
    ⟨B.base.μ, B.base.hμ, hostS, incl, hincl, F.M.bIdx ⊕ ι, val⟩
  let qU : GaloisTypeRep K S W B.base.hμ B.AH :=
    ⟨F.M.μ, F.M.hμ, B.UH, B.layA, B.hlayA, F.M.bIdx ⊕ ι,
      Sum.elim (fun j => B.layU.mapOcc (F.M.b j)) (fun i => B.layU.mapOcc (u i))⟩
  let qT0 :=
    (⟨F.μ, F.hμ, F.Tt', F.cT', F.hcT', F.M.bIdx ⊕ ι,
        Sum.elim (fun j => F.uT'.mapOcc (F.iso.onY.mapOcc (F.M.b j)))
          (fun i => F.uT'.mapOcc (F.iso.onY.mapOcc (u i)))⟩ :
      GaloisTypeRep K S W F.hμ F.C).restrict B.jAH B.hjAH
  have htiedS : General.IsTiedFreeMixed B.aAH p qS (Equiv.refl (F.M.bIdx ⊕ ι)) := by
    have hmove := infra_79s_tiedFreeMixed_right_congr (q := p) (qB := qT0) (qB' := qS)
      B.aAH (Equiv.refl p.idx) (Equiv.refl qT0.idx) hrest hgal hidx hleT hleS
    rw [← Equiv.trans_refl (Equiv.refl (F.M.bIdx ⊕ ι))]
    exact hmove
  have hlay := infra_84_layout_tiedFree _hpack hTA B u hu _hiso
  have hmemM : F.M.μ ∈ F.T := F.hM.symm ▸ F.hνT
  have hmemB : B.base.μ ∈ F.T := B.hlev'.symm ▸ hmemM
  have huniq := F.ready.unique F.M.μ B.base.μ hmemM hmemB F.M.hμ B.base.hμ hleS
    B.aAH B.haAH p qS qU (Equiv.refl _) (Equiv.refl _) rfl hidx rfl B.hlev'.symm htiedS hlay
  rcases huniq with ⟨ρ, hρ, top, fS, fU, hfS, hfU, hcomm, hvalU⟩
  obtain ⟨D, _jD, fU', fS', hfU', hfS', hUj, hSj⟩ :=
    infra_79s_compress _hpack fU fS hfU hfS hleS
  have hlt : B.base.μ < F.μ := B.hlev'.symm ▸ (F.hM.symm ▸ F.hνμ)
  obtain ⟨k, hk, hfk⟩ := F.ready.h67 hmemB F.hμT B.base.hμ F.hμ hlt
    hostS D F.Tt' fS' jS hfS' hjS
  have hTU : SameGaloisType qT0 qU (Equiv.refl _) (Equiv.refl _) := by
    refine ⟨F.μ, F.hμ, F.Tt', SystemArrow.refl _, fU'.comp k,
      W.structural_iso _ _ _ (W.isStructIso_refl _), W.comp _ _ hfU' hk, ?_, ?_⟩
    · intro v
      ext x
      change qT0.incl.onVertex v x =
        k.onVertex v (fU'.onVertex v (qU.incl.onVertex v x))
      have hsec := DFunLike.congr_fun (congrArg (fun g => g.onVertex v) hcS) x
      have hpush := DFunLike.congr_fun (congrArg (fun g => g.onVertex v) hfk) (incl.onVertex v x)
      have hfacS := DFunLike.congr_fun (congrArg (fun g => g.onVertex v) hSj) (incl.onVertex v x)
      have hfacU := DFunLike.congr_fun (congrArg (fun g => g.onVertex v) hUj)
        (qU.incl.onVertex v x)
      have hsq := DFunLike.congr_fun (hcomm v) x
      change jS.onVertex v (incl.onVertex v x) = qT0.incl.onVertex v x at hsec
      change k.onVertex v (fS'.onVertex v (incl.onVertex v x)) = jS.onVertex v (incl.onVertex v x)
        at hpush
      change _jD.onVertex v (fS'.onVertex v (incl.onVertex v x)) =
        fS.onVertex v (qS.incl.onVertex v x) at hfacS
      change _jD.onVertex v (fU'.onVertex v (qU.incl.onVertex v x)) =
        fU.onVertex v (qU.incl.onVertex v x) at hfacU
      change fS.onVertex v (qS.incl.onVertex v x) = fU.onVertex v (qU.incl.onVertex v x) at hsq
      change qT0.incl.onVertex v x = k.onVertex v (fU'.onVertex v (qU.incl.onVertex v x))
      have hmid : fS'.onVertex v (incl.onVertex v x) =
          fU'.onVertex v (qU.incl.onVertex v x) := by
        apply (_jD.onVertex v).injective
        exact hfacS.trans (hsq.trans hfacU.symm)
      exact hsec.symm.trans (hpush.symm.trans (congrArg (k.onVertex v) hmid))
    · intro i
      have hv := hvS i
      have htop := hvalU i
      change fS.mapOcc (qS.val i) = fU.mapOcc (qU.val i) at htop
      change qT0.val i = (fU'.comp k).mapOcc (qU.val i)
      rw [SystemArrow.mapOcc_comp]
      have hsec : jS.mapOcc (qS.val i) = qT0.val i := hv
      have hpush : k.mapOcc (fS'.mapOcc (qS.val i)) = jS.mapOcc (qS.val i) := by
        rw [← SystemArrow.mapOcc_comp, hfk]
      have heq : fS'.mapOcc (qS.val i) = fU'.mapOcc (qU.val i) := by
        apply SystemArrow.mapOcc_injective _jD
        rw [← SystemArrow.mapOcc_comp, ← SystemArrow.mapOcc_comp, hSj, hUj]
        exact htop
      rw [← heq, hpush, hsec]
  exact infra_84_joint_params_prime B u hu z hz hTU

end
end AEC
end

/-! ### From infra_84_layout_type_general -/
section
/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:424-435
- step: Assemble the layout and the joint-type comparisons.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- A layout tail together with the built-layout comparison available at every frame on it. -/
structure Infra84LayoutTail {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalInUnboundedlyMany K] (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    {DD : DistinguishedData W} (source : Infra84TailData W P DD) where
  T : Set Cardinal.{u}
  hT : Tail W.eligible T
  eligible : EligibleSubclass W.eligible T
  source_subset : T ⊆ source.source.data.T
  D : Lemma83Data W P
  template_subset : T ⊆ D.T
  language : Nonempty D.StripLanguage
  built : ∀ (F : Infra84Frame W P), F.ν ∈ T → F.μ ∈ T →
    ∃ B : Infra84Built F, B.D = D ∧ Infra84Built.HasTemplateStep B ∧
      ∀ {ι : Type u} (u : ι → Occurrence K S (W.asSystem F.M.hμ F.M.Y)), #ι < F.ν →
      ∀ {β : Type u} (z : β → Occurrence K S (W.asSystem B.base.hμ B.AH)), #β < F.ν →
        SameGaloisType (B.jointT u z) (B.jointUH u z) (Equiv.refl _) (Equiv.refl _) ∧
        SameGaloisType (B.jointT' u z) (B.jointUH u z) (Equiv.refl _) (Equiv.refl _) ∧
        W.DiagramEq (X := F.Tt) (Y := B.UH) (B.jointT u z).val (B.jointUH u z).val ∧
        W.DiagramEq (X := F.Tt') (Y := B.UH) (B.jointT' u z).val (B.jointUH u z).val

/-- English (aec.tex 3411–3413): the joint bounded diagrams of `U` and `A_{H'}` inside `T` are
the diagrams of layout (8) inside `U_{H'}`, and the same holds in `T'` through `U ≃ U'`. The
joint is one concatenated list, so an overlap of the two parts is part of the comparison.
REPAIR OF STUB DECOMPOSITION (not of the paper): the previous statement quantified over every
frame. The paper claims this at sufficiently closed levels where Lemma 8.3 holds (aec.tex
3399, 3407), so the comparisons are stated on a tail. The assembly is the layout from
`infra_84_built` and the three comparison steps; it is the only stub that states all four
conjuncts together. -/
theorem infra_84_layout_type_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalInUnboundedlyMany K] (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W}
    (harr : Section8Arrows W DD) (hfix : DDFixedPres W DD)
    (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (hcompIso : ComponentwiseIso W) (hElig : EligibleSubclass W.eligible W.eligible)
    (source : Infra84TailData W P DD)
    (hsub : Infra84Subobject W) (hstrip : Infra84Strip)
    (hembed : Infra84Embed W) (h67 : Infra84Cor67 W) :
    Nonempty (Infra84LayoutTail W P source) := by
  obtain ⟨D, rfl, T, hT, hTD, hEligible, hSourceSubset, -, hF⟩ :=
    infra_84_built W P hpack harr hfix hiso hTA hcompIso hElig source hsub hstrip hembed h67
  refine ⟨⟨T, hT, hEligible, hSourceSubset, _, hTD,
    infra_84_source_strip_language source hpack harr hiso, ?_⟩⟩
  intro F hν hμ
  obtain ⟨B, hD, hmarg, hstep⟩ := hF F hν hμ
  refine ⟨B, hD, hstep, ?_⟩
  intro ι u hu β z hz
  have hiso := infra_84_iso_over_A F u hu
  have hTjoint := infra_84_joint_T hpack hTA B hmarg u hu hiso z hz
  have hT'joint := infra_84_joint_Tprime hpack hTA B hmarg u hu hiso z hz
  have hdiag := infra_84_joint_diag B u hu z hz hTjoint hT'joint
  exact ⟨hTjoint, hT'joint, hdiag.1, hdiag.2⟩

end
end AEC
end

/-! ### From infra_84_questioned_C_factor_general -/
section
/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:409-425
- step: The questioned C-parameters factor through A_{H'}.

The paper first puts the questioned `C`-tuple inside `V`, then embeds `V` into
`A_{H'}` over `A`, and finally maps `A_{H'}` into `C`. This helper records that
factorization at the occurrence level for the assembled layout.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_84_questioned_C_factor_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {F : Infra84Frame W P} (B : Infra84Built F) :
    ∃ z : F.questC → Occurrence K S (W.asSystem B.base.hμ B.AH),
      ∀ i, F.ZC i = B.jAH.mapOcc (z i) := by
  choose y hy using B.hcover
  refine ⟨fun i => B.emb.mapOcc (y i), fun i => ?_⟩
  calc
    F.ZC i = B.jVC.mapOcc (y i) := hy i
    _ = (SystemArrow.comp B.emb B.jAH).mapOcc (y i) := by rw [B.hcor]
    _ = B.jAH.mapOcc (B.emb.mapOcc (y i)) := rfl


end
end AEC
end

/-! ### From infra_84_questioned_small_test_support_general -/
section
/-!
- support for Lemma 8.4's questioned small-test extraction.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The comparison clauses of the layout (aec.tex 3411–3413): for bounded `u` from `U` and `z` from
`A_{H'}`, the joint `(u, b, z)` inside `T` and inside `T'` has the type, and the diagram, of the same
list in layout (8) inside `U_{H'}`. This is exactly what `Infra84LayoutTail.built` provides for the
layout `B`; it is the only link between `B` and the ambients `T`, `T'`. -/
def Infra84Built.Compares {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {F : Infra84Frame W P}
    (B : Infra84Built F) : Prop :=
  ∀ {ι : Type u} (u : ι → Occurrence K S (W.asSystem F.M.hμ F.M.Y)), #ι < F.ν →
    ∀ {β : Type u} (z : β → Occurrence K S (W.asSystem B.base.hμ B.AH)), #β < F.ν →
      SameGaloisType (B.jointT u z) (B.jointUH u z) (Equiv.refl _) (Equiv.refl _) ∧
      SameGaloisType (B.jointT' u z) (B.jointUH u z) (Equiv.refl _) (Equiv.refl _) ∧
      W.DiagramEq (X := F.Tt) (Y := B.UH) (B.jointT u z).val (B.jointUH u z).val ∧
      W.DiagramEq (X := F.Tt') (Y := B.UH) (B.jointT' u z).val (B.jointUH u z).val


/-- The paper's bounded-separation step for Lemma 8.4 (aec.tex:3414–3416): "its second-part
parameters lie in `A_{H'}`, already embedded into `C`; its first-part parameters lie in the
original `U`". A separating test whose first segment lies in `U` and whose second segment lies
in the built `A_{H'}` (read in `C` through `B.jAH`), of total size at most the bound `b`. -/
structure Infra84QuestionedSmallTest {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} {W : WorkingScheme K S}
    {P : StationaryPrescription K S W} (b : Cardinal.{u})
    (F : Infra84Frame W P) (B : Infra84Built F) {α : Type u}
    (v : α → Occurrence K S (W.asSystem F.hμ F.Tt))
    (v' : α → Occurrence K S (W.asSystem F.hμ F.Tt')) where
  ιU' : Type u
  ιAH' : Type u
  ZU' : ιU' → Occurrence K S (W.asSystem F.M.hμ F.M.Y)
  ZAH' : ιAH' → Occurrence K S (W.asSystem B.base.hμ B.AH)
  hbound : #ιU' + #ιAH' ≤ b
  hdis : ¬ W.DiagramEq (X := F.Tt) (Y := F.Tt')
    (F.candT v ZU' (fun i => B.jAH.mapOcc (ZAH' i)))
    (F.candT' v' ZU' (fun i => B.jAH.mapOcc (ZAH' i)))


end
end AEC
end
