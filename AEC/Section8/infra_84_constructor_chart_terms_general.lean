module

public import AEC.Section8.Lemma84Layout

/-!
Term-level consequences of the constructor's strip chart: the two sides are generated
by their template charts, and the inclusion from the upper base is the template edge.
-/

@[expose] public section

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

theorem Infra84Built.exists_U_templateTerm {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {F : Infra84Frame W P} (B : Infra84Built F) (v : S.Vertex)
    (u : ((W.asSystem F.M.hμ F.M.Y).obj v).carrier) :
    ∃ t : ((@TermTemplate.present K S.doubled B.D.template B.H B.linH B.neH).obj
      (Sum.inr v)).carrier,
      @Lemma83Data.eY K S W P B.D B.H B.linH B.wfH B.neH B.hH v t =
        B.presIso.onY.onVertex v u := by
  letI : LinearOrder B.H := B.linH
  letI : WellFoundedLT B.H := B.wfH
  letI : Nonempty B.H := B.neH
  refine ⟨(@Lemma83Data.eY K S W P B.D B.H B.linH B.wfH B.neH B.hH v).symm
    (B.presIso.onY.onVertex v u), ?_⟩
  exact (@Lemma83Data.eY K S W P B.D B.H B.linH B.wfH B.neH B.hH v).apply_symm_apply _

theorem Infra84Built.incl_templateTerm {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {F : Infra84Frame W P} (B : Infra84Built F) (v : S.Vertex)
    (t : ((@TermTemplate.present K S.doubled B.D.template B.H' B.linH' B.neH').obj
      (Sum.inl v)).carrier) :
    B.base.incl.onVertex v
        (@Lemma83Data.eX K S W P B.D B.H' B.linH' B.wfH' B.neH' B.hH' v t) =
      @Lemma83Data.eY K S W P B.D B.H' B.linH' B.wfH' B.neH' B.hH' v
        ((@TermTemplate.present K S.doubled B.D.template B.H' B.linH' B.neH').edge
          (show S.doubled.specified (Sum.inl v) (Sum.inr v) from rfl) t) := by
  letI : LinearOrder B.H' := B.linH'
  letI : WellFoundedLT B.H' := B.wfH'
  letI : Nonempty B.H' := B.neH'
  exact (B.D.values B.H' B.hH').2.1 v t

theorem Infra84Built.stepY_templateTerm {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {F : Infra84Frame W P} (B : Infra84Built F) (hchart : B.HasTemplateStep)
    (v : S.Vertex)
    (t : ((@TermTemplate.present K S.doubled B.D.template B.H B.linH B.neH).obj
      (Sum.inr v)).carrier) :
    B.step.onY.onVertex v
        (@Lemma83Data.eY K S W P B.D B.H B.linH B.wfH B.neH B.hH v t) =
      @Lemma83Data.eY K S W P B.D B.H' B.linH' B.wfH' B.neH' B.hH' v
        ((@TermTemplate.onOrder K S.doubled B.D.template B.H B.H' B.linH B.linH'
          B.neH B.neH' B.stripEmb).onVertex (Sum.inr v) t) := by
  exact hchart.2 v t

end
end AEC
