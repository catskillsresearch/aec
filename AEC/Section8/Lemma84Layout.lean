module

public import AEC.Section8.Lemma84Route

/-!
One questioned comparison of Lemma 8.4 (aec.tex 3409–3416), and the objects the proof
builds for it: `V ≤ C`, the strip `A_{H'}`, the embedding `V → A_{H'}` over `A`, the
Corollary 6.7 arrow `A_{H'} → C` over `V`, and layout (8) `U_H ∪ A_{H'}` inside `U_{H'}`.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- The data of one Lemma 8.4 comparison, before the layout is built.

Levels `ν < μ`. `M.X` and `M.Y` are `A` and `U` at level `ν`; `C`, `Tt`, `Tt'` are at
level `μ`. `(A, U, b)` sits in `Tt` and its specified image `(A, U', b')` sits in `Tt'`.
`iso` is `U ≃ U'` and fixes `A`. `hb` and `hb'` are the prescribed free extensions over
`C`. `htypes` is equal types over `C` of corresponding bounded tuples of `U` and `U'`,
jointly with the marks. `ZU`, `ZC` is the one questioned joint test from `U` and `C`. -/
structure Infra84Frame {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W) where
  ν : Cardinal.{u}
  μ : Cardinal.{u}
  hν : ν ∈ W.eligible
  hμ : μ ∈ W.eligible
  hνμ : ν < μ
  M : MarkedPair K S W P
  M' : MarkedPair K S W P
  hM : M.μ = ν
  hM' : M'.μ = ν
  iso : MarkedArrow K S W P M M'
  isoX : ∀ v, Function.Bijective (iso.onX.onVertex v)
  isoY : ∀ v, Function.Bijective (iso.onY.onVertex v)
  C : W.Object μ hμ
  Tt : W.Object μ hμ
  Tt' : W.Object μ hμ
  aC : SystemArrow K S (W.asSystem M.hμ M.X) (W.asSystem hμ C)
  aC' : SystemArrow K S (W.asSystem M'.hμ M'.X) (W.asSystem hμ C)
  cT : SystemArrow K S (W.asSystem hμ C) (W.asSystem hμ Tt)
  cT' : SystemArrow K S (W.asSystem hμ C) (W.asSystem hμ Tt')
  uT : SystemArrow K S (W.asSystem M.hμ M.Y) (W.asSystem hμ Tt)
  uT' : SystemArrow K S (W.asSystem M'.hμ M'.Y) (W.asSystem hμ Tt')
  haC : W.permitted (X := M.X) (Y := C) aC
  haC' : W.permitted (X := M'.X) (Y := C) aC'
  hcT : W.permitted (X := C) (Y := Tt) cT
  hcT' : W.permitted (X := C) (Y := Tt') cT'
  huT : W.permitted (X := M.Y) (Y := Tt) uT
  huT' : W.permitted (X := M'.Y) (Y := Tt') uT'
  hfix : SystemArrow.comp iso.onX aC' = aC
  hsq : SystemArrow.comp M.incl uT = SystemArrow.comp aC cT
  hsq' : SystemArrow.comp M'.incl uT' = SystemArrow.comp aC' cT'
  hb : ∃ e, SameGaloisType
    (⟨μ, hμ, Tt, cT, hcT, M.bIdx, fun j => uT.mapOcc (M.b j)⟩ : TupleOver K S W hμ C)
    (P.assign hμ C) e (Equiv.refl _)
  hb' : ∃ e, SameGaloisType
    (⟨μ, hμ, Tt', cT', hcT', M.bIdx, fun j => uT'.mapOcc (iso.onY.mapOcc (M.b j))⟩ :
      TupleOver K S W hμ C)
    (P.assign hμ C) e (Equiv.refl _)
  htypes : ∀ {ι : Type u} (t : ι → Occurrence K S (W.asSystem M.hμ M.Y)), #ι < ν →
    SameGaloisType
      (⟨μ, hμ, Tt, cT, hcT, ι ⊕ M.bIdx,
        Sum.elim (fun i => uT.mapOcc (t i)) (fun j => uT.mapOcc (M.b j))⟩ :
        TupleOver K S W hμ C)
      (⟨μ, hμ, Tt', cT', hcT', ι ⊕ M.bIdx,
        Sum.elim (fun i => uT'.mapOcc (iso.onY.mapOcc (t i)))
          (fun j => uT'.mapOcc (iso.onY.mapOcc (M.b j)))⟩ :
        TupleOver K S W hμ C)
      (Equiv.refl _) (Equiv.refl _)
  questU : Type u
  questC : Type u
  ZU : questU → Occurrence K S (W.asSystem M.hμ M.Y)
  ZC : questC → Occurrence K S (W.asSystem hμ C)
  hquest : #questU + #questC < ν

/-- The joint list of a candidate `v` with a test from `U` and `C`, read in `T`. -/
abbrev Infra84Frame.candT {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} (F : Infra84Frame W P)
    {α ιU ιC : Type u} (v : α → Occurrence K S (W.asSystem F.hμ F.Tt))
    (ZU : ιU → Occurrence K S (W.asSystem F.M.hμ F.M.Y))
    (ZC : ιC → Occurrence K S (W.asSystem F.hμ F.C)) :
    α ⊕ (ιU ⊕ ιC) → Occurrence K S (W.asSystem F.hμ F.Tt) :=
  Sum.elim v (Sum.elim (fun i => F.uT.mapOcc (ZU i)) (fun i => F.cT.mapOcc (ZC i)))

/-- The same joint, read in `T'` through the specified map `U ≃ U'`. -/
abbrev Infra84Frame.candT' {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} (F : Infra84Frame W P)
    {α ιU ιC : Type u} (v' : α → Occurrence K S (W.asSystem F.hμ F.Tt'))
    (ZU : ιU → Occurrence K S (W.asSystem F.M.hμ F.M.Y))
    (ZC : ιC → Occurrence K S (W.asSystem F.hμ F.C)) :
    α ⊕ (ιU ⊕ ιC) → Occurrence K S (W.asSystem F.hμ F.Tt') :=
  Sum.elim v' (Sum.elim (fun i => F.uT'.mapOcc (F.iso.onY.mapOcc (ZU i)))
    (fun i => F.cT'.mapOcc (ZC i)))

/-- Objects built for the questioned test (aec.tex 3407–3411). `V` contains the `C`-part
over `A`. `AH` is `A_{H'}`. `emb` is `V → A_{H'}` over `A`, and `jAH` is Corollary 6.7's
`A_{H'} → C` over `V`. `UH` is `U_{H'}`, with layout (8) the two arrows `layU`, `layA`
glued over `A`. `hfree` is "the marginal of `b` over `A_{H'}` is the prescribed free
extension." -/
structure Infra84Built {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} (F : Infra84Frame W P) where
  V : W.Object F.M.μ F.M.hμ
  iAV : SystemArrow K S (W.asSystem F.M.hμ F.M.X) (W.asSystem F.M.hμ V)
  hiAV : W.permitted (X := F.M.X) (Y := V) iAV
  jVC : SystemArrow K S (W.asSystem F.M.hμ V) (W.asSystem F.hμ F.C)
  hjVC : W.permitted (X := V) (Y := F.C) jVC
  hV : SystemArrow.comp iAV jVC = F.aC
  hcover : ∀ a, ∃ y : Occurrence K S (W.asSystem F.M.hμ V), F.ZC a = jVC.mapOcc y
  AH : W.Object F.M.μ F.M.hμ
  emb : SystemArrow K S (W.asSystem F.M.hμ V) (W.asSystem F.M.hμ AH)
  hemb : W.permitted (X := V) (Y := AH) emb
  aAH : SystemArrow K S (W.asSystem F.M.hμ F.M.X) (W.asSystem F.M.hμ AH)
  haAH : W.permitted (X := F.M.X) (Y := AH) aAH
  htri : SystemArrow.comp iAV emb = aAH
  jAH : SystemArrow K S (W.asSystem F.M.hμ AH) (W.asSystem F.hμ F.C)
  hjAH : W.permitted (X := AH) (Y := F.C) jAH
  hcor : SystemArrow.comp emb jAH = jVC
  UH : W.Object F.M.μ F.M.hμ
  layU : SystemArrow K S (W.asSystem F.M.hμ F.M.Y) (W.asSystem F.M.hμ UH)
  hlayU : W.permitted (X := F.M.Y) (Y := UH) layU
  layA : SystemArrow K S (W.asSystem F.M.hμ AH) (W.asSystem F.M.hμ UH)
  hlayA : W.permitted (X := AH) (Y := UH) layA
  hglue : SystemArrow.comp F.M.incl layU = SystemArrow.comp aAH layA
  hfree : ∃ e1 : F.M.bIdx ≃ (P.assign F.M.hμ AH).idx,
    SameGaloisType
      (⟨F.M.μ, F.M.hμ, UH, layA, hlayA, F.M.bIdx, fun j => layU.mapOcc (F.M.b j)⟩ :
        TupleOver K S W F.M.hμ AH)
      (P.assign F.M.hμ AH) e1 (Equiv.refl _)

/-- `(u, b)` with a tuple `z` of `A_{H'}`, read in `T` over `A_{H'}`. -/
def Infra84Built.jointT {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {F : Infra84Frame W P} (B : Infra84Built F) {ι β : Type u}
    (u : ι → Occurrence K S (W.asSystem F.M.hμ F.M.Y))
    (z : β → Occurrence K S (W.asSystem F.M.hμ B.AH)) :
    TupleOver K S W F.M.hμ B.AH :=
  ⟨F.μ, F.hμ, F.Tt, SystemArrow.comp B.jAH F.cT, W.comp B.jAH F.cT B.hjAH F.hcT,
    (ι ⊕ F.M.bIdx) ⊕ β,
    Sum.elim
      (Sum.elim (fun i => F.uT.mapOcc (u i)) (fun j => F.uT.mapOcc (F.M.b j)))
      (fun k => F.cT.mapOcc (B.jAH.mapOcc (z k)))⟩

/-- The same joint, read in `T'` through `U ≃ U'`. -/
def Infra84Built.jointT' {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {F : Infra84Frame W P} (B : Infra84Built F) {ι β : Type u}
    (u : ι → Occurrence K S (W.asSystem F.M.hμ F.M.Y))
    (z : β → Occurrence K S (W.asSystem F.M.hμ B.AH)) :
    TupleOver K S W F.M.hμ B.AH :=
  ⟨F.μ, F.hμ, F.Tt', SystemArrow.comp B.jAH F.cT', W.comp B.jAH F.cT' B.hjAH F.hcT',
    (ι ⊕ F.M.bIdx) ⊕ β,
    Sum.elim
      (Sum.elim (fun i => F.uT'.mapOcc (F.iso.onY.mapOcc (u i)))
        (fun j => F.uT'.mapOcc (F.iso.onY.mapOcc (F.M.b j))))
      (fun k => F.cT'.mapOcc (B.jAH.mapOcc (z k)))⟩

/-- The same joint, read in layout (8) inside `U_{H'}`. The list is one concatenation, so
an overlap of the `U`-part with the `A_{H'}`-part is part of the type. -/
def Infra84Built.jointUH {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {F : Infra84Frame W P} (B : Infra84Built F) {ι β : Type u}
    (u : ι → Occurrence K S (W.asSystem F.M.hμ F.M.Y))
    (z : β → Occurrence K S (W.asSystem F.M.hμ B.AH)) :
    TupleOver K S W F.M.hμ B.AH :=
  ⟨F.M.μ, F.M.hμ, B.UH, B.layA, B.hlayA, (ι ⊕ F.M.bIdx) ⊕ β,
    Sum.elim
      (Sum.elim (fun i => B.layU.mapOcc (u i)) (fun j => B.layU.mapOcc (F.M.b j)))
      (fun k => B.layA.mapOcc (z k))⟩

end
end AEC
