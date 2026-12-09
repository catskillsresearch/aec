module

public import AEC.Section8.Lemma83GeneralStages

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: AEC/Section8/text.md:42
- step: in an expanded sample the chart orders are linear orders on the chart sorts.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The chart sorts of the evaluation (3346 "sorts for the orders and charts"): kind `0` is the
chart `J`, kind `1` the chart `Z`, kind `2` the `W` part of the chart `J + W`. -/
def SampleLangData83G.InK {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    (D : SampleLangData83G W P R) {M : Type u} [D.L.Structure M] (t : Fin 3) (x : M) : Prop :=
  Language.Structure.RelMap (D.isChart t) ![x] ∧
    (t = 2 → ¬ Language.Structure.RelMap (D.isChart 0) ![x])

/-- The chart order of kind `t` (3346 "sorts for the orders"). -/
def SampleLangData83G.LtK {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    (D : SampleLangData83G W P R) {M : Type u} [D.L.Structure M] (t : Fin 3) (x y : M) : Prop :=
  Language.Structure.RelMap (D.chartLt t) ![x, y]

/-- English (Lemma 8.3 proof, 3346): "Expand a sample by sorts for the orders and charts". In an
admissible structure (an expanded sample, `SL.expands`) each chart order is a strict linear order
on its chart sort: the chart sorts are the images of `J`, `Z` and `J + W` with their orders
(`SampleLangData83G.Expands`).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): first leaf of the evaluation template
(`infra_83_eval_template_general`); the chart orders `J_H, Z_H, W_H` are read off these sorts. -/
theorem infra_83_chart_order_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    (SL : SampleLang83G W P R) (M : Type u) [SL.L.Structure M] (hM : SL.Adm M) (t : Fin 3) :
    IsStrictTotalOrder {x : M // SL.InK t x} (fun a b => SL.LtK t a.1 b.1) := by
  sorry

end
end AEC
