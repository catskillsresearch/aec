module

public import AEC.Section8.MarkedPair
public import AEC.Section7.GeneralPresentationF

/-!
# Fixed distinguished data in the presentations (Definition 5.2(2))

REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper; definition fidelity to Definition 5.2(2)).
English, Definition 5.2(2) (aec.tex 2103): "Its elements are represented by labels applied to finite
increasing lists from I ... Fixed distinguished data are included in this request"; aec.tex 4072:
"All distinguished data here already belong to the parameter model ... adding them as constants".
Reading: the distinguished data of a presentation `F(I)` are the realizations of fixed labels on the
empty list, indexed by a type independent of `I`, each named by its own label (as constants). The
data `DistinguishedData` is not part of `WorkingScheme`, so this is a separate compatibility
structure for a presentation `N`, and `DDFixedPres` (one presentation with fixed data) is a standing
assumption of Section 8 next to `Section8Arrows` (discharged in Section 9 by `CubeScheme.IsMarked`).
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- A label of arity `0` applied to the empty list. -/
def SupportTerm.ofArityZero {lab : Type u} {arity : lab → ℕ} {I : Type u} [LinearOrder I]
    (l : lab) (h : arity l = 0) : SupportTerm lab arity I :=
  ⟨l, fun a => (Fin.cast h a).elim0, fun a => (Fin.cast h a).elim0⟩

/-- **Fixed distinguished data of a presentation** (Definition 5.2(2), aec.tex 2103, 4072): the data
of every `N.pres I` are the realizations of the fixed `0`-ary labels `lab0 j` at vertex `vtx j`,
`j : ι`, with `ι` independent of `I` and the data labels `label j` injective. -/
structure DDFixed {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}
    (DD : DistinguishedData W) {fs : W.template.FiniteSupport}
    {Adm : ∀ (J : Type u) [LinearOrder J], Prop} (N : General.NaturalPresentation W fs Adm) :
    Type (u + 1) where
  ι : Type u
  label : ι → DD.Label
  label_inj : Function.Injective label
  vtx : ι → S.Vertex
  lab0 : ∀ j, fs.Lab (vtx j)
  arity0 : ∀ j, fs.arity (vtx j) (lab0 j) = 0
  dat : ∀ {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) (I : Type u) [LinearOrder I] [Nonempty I]
    [Fact (Adm I)] (hI : #I = μ), ∃ σ : DD.idx (N.pres hμ I hI) ≃ ι, ∀ i,
      DD.lab _ i = label (σ i) ∧
      DD.dat _ i = ⟨vtx (σ i), N.e hμ I hI _ (fs.realize _ (SupportTerm.ofArityZero _ (arity0 (σ i))))⟩

/-- **Standing assumption of Section 8 (Definition 5.2(2))**: the scheme has a padded natural
presentation whose distinguished data are fixed. -/
def DDFixedPres {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} (W : WorkingScheme K S)
    (DD : DistinguishedData W) : Prop :=
  ∃ (fs : W.template.FiniteSupport) (N : General.NaturalPresentation W fs (fun J _ => IsPadded J)),
    Nonempty (DDFixed DD N)

/-- With no distinguished data every presentation has fixed data. -/
theorem ddFixedPres_none {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) : DDFixedPres W (DistinguishedData.none W) := by
  obtain ⟨fs, ⟨N⟩⟩ := General.general_presentationData_F W hW
  exact ⟨fs, N, ⟨{
    ι := PEmpty
    label := fun j => j.elim
    label_inj := fun j => j.elim
    vtx := fun j => j.elim
    lab0 := fun j => j.elim
    arity0 := fun j => j.elim
    dat := fun _ _ _ _ _ _ => ⟨Equiv.refl _, fun i => i.elim⟩ }⟩⟩

end
end AEC
