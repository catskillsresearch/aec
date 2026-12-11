module

public import AEC.Section8.Lemma83GeneralChartsT
public import AEC.Section8.infra_83_XY_natural_general

/-!
Support for the second designated leg of Lemma 8.4: an X-side pulled term can be
represented by a Y-side pulled term over the same order, compatibly with substitutions.
-/

@[expose] public section

namespace AEC
namespace Charts83G
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R}

/-- Every pulled X-term has a Y-term representative over the same horizontal order. -/
theorem chPullXY_termRep (Hc : Hulls83G SL) (fs : W.template.FiniteSupport)
    (ι : XYιT Hc)
    {I : Type u} [LinearOrder I] [Nonempty I] (v : S.Vertex)
    (t : SupportTerm (ChPullLabel Hc fs v) (fun a => a.stage + 1) I) :
    ∃ s : SupportTerm (ChPullLabelT Hc 1 fs v) (fun a => a.stage + 1) I,
      chPullRealizeT Hc 1 fs v s = ι I v (chPullRealize Hc fs v t) := by
  exact chPullRealize_surjectiveT Hc 1 fs v (ι I v (chPullRealize Hc fs v t))

/-- A Y-term representative remains valid after substituting its entire finite stage along
an order embedding. This preserves the support region used to designate the term. -/
theorem chPullXY_termRep_along (Hc : Hulls83G SL) (fs : W.template.FiniteSupport)
    (ι : XYιT Hc)
    (hnat : ∀ (I J : Type u) [LinearOrder I] [Nonempty I] [LinearOrder J] [Nonempty J]
      (f : I ↪o J) v x,
      ι J v ((W.template.onOrder (chMap Hc 0 f)).onVertex v x) =
        (W.template.onOrder (chMap Hc 1 f)).onVertex v (ι I v x))
    {I J : Type u} [LinearOrder I] [Nonempty I] [LinearOrder J] [Nonempty J]
    (f : I ↪o J) (v : S.Vertex)
    (t : SupportTerm (ChPullLabel Hc fs v) (fun a => a.stage + 1) I)
    (s : SupportTerm (ChPullLabelT Hc 1 fs v) (fun a => a.stage + 1) I)
    (hs : chPullRealizeT Hc 1 fs v s = ι I v (chPullRealize Hc fs v t)) :
    chPullRealizeT Hc 1 fs v (SupportTerm.along f s) =
      ι J v (chPullRealize Hc fs v (SupportTerm.along f t)) := by
  calc
    _ = (W.template.onOrder (chMap Hc 1 f)).onVertex v
        (chPullRealizeT Hc 1 fs v s) := by
          change chPullRealizeT Hc 1 fs v
              ⟨s.label, f ∘ s.pos, f.strictMono.comp s.increasing⟩ = _
          exact (chPullRealize_mapT Hc 1 fs f v s).symm
    _ = ι J v ((W.template.onOrder (chMap Hc 0 f)).onVertex v
        (chPullRealize Hc fs v t)) := by
          rw [hs]
          exact (hnat I J f v (chPullRealize Hc fs v t)).symm
    _ = ι J v (chPullRealize Hc fs v (SupportTerm.along f t)) := by
          congr 1
          change (W.template.onOrder (chMap Hc 0 f)).onVertex v
              (chPullRealize Hc fs v t) =
            chPullRealize Hc fs v
              ⟨t.label, f ∘ t.pos, f.strictMono.comp t.increasing⟩
          exact chPullRealize_map Hc fs f v t

end
end Charts83G
end AEC
