module

public import AEC.Section5.PackageClauses
public import AEC.Section5.NamedWorkingScheme

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: aec.tex:3414
- step: A bounded test over the layout has a local realization in U_{H'}.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.4 proof, aec.tex 3414): "For a bounded candidate tuple in either
ambient, each bounded test over the layout has a local realization in U_{H'}, by mixed
diagram saturation in C."

`UH` is the layout host `U_{H'}` and `C` is the object in which the mixed diagram is
witnessed. `xs` is the part of the candidate already placed in the layout; `ext` is the
bounded test, extending `base`. The realization is Definition 5.2(3) at the level of
`U_{H'}`: an extension of the layout host whose diagram matches the test. The same
clause covers a candidate read in `T` or in `T'`, since both are witnessed in `C`. -/
theorem infra_84_local_real_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hsat : IsSaturated W)
    {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    (UH : W.Object ν hν) (C : W.Object μ hμ)
    {α β : Type u} (xs : α → Occurrence K S (W.asSystem hν UH))
    (base : α → Occurrence K S (W.asSystem hμ C))
    (ext : α ⊕ β → Occurrence K S (W.asSystem hμ C))
    (hα : #α < ν) (hβ : #β < ν)
    (hext : ∀ i, ext (Sum.inl i) = base i)
    (hdiag : W.DiagramEq (X := UH) (Y := C) xs base) :
    ∃ (Z : W.Object ν hν)
      (f : SystemArrow K S (W.asSystem hν UH) (W.asSystem hν Z))
      (zs : α ⊕ β → Occurrence K S (W.asSystem hν Z)),
      W.permitted (X := UH) (Y := Z) f ∧
      (∀ i, zs (Sum.inl i) = f.mapOcc (xs i)) ∧
      W.DiagramEq (X := Z) (Y := C) zs ext :=
  hsat.saturated UH C xs base ext hα hβ hext hdiag

end
end AEC
