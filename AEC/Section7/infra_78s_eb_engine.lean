module

public import AEC.Section7.infra_78s_matrix

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the engine of the ρ⁺ recursion — from a seed stage, a successor operator and unions at limits, the continuous matrix of stages whose every successor step is an instance of the operator
- excerpt: aec.tex 2948-2956 "We construct continuous pairs X_i ≤ Y_i (i ≤ ρ^+) at level κ, with a single fixed b in all the upper objects. ... For i < ρ^+, we also keep increasing continuous sets R_i ⊆ X_i, S_i ⊆ Y_i, R_i ⊆ S_i, |R_i|, |S_i| ≤ ρ, with I_p ⊆ R_i and b ⊆ S_i."
- note: piece of `infra_78s_eb_matrix`; general-scheme counterpart of the single-model MatrixEngine / MatrixRecursion (stage data `Infra78Stage`, stage arrows `infra_78_StageArr`, limit specification `infra_78_LimSpec`). The stage data `General.Stage78` is one column of `General.Matrix78`; `General.StageArr78` is one step of its chain; `General.IsUnion78` is the continuity of a union stage over a chain of stages. Planned proof: transfinite recursion on `(ρ⁺).ord.ToType` (`WellFounded.fix`) carrying the coherent chain of stages below each stage, as in `infra_78_pairMatrix`. Stub (Dec 8).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **A stage of the Prop 7.8 matrix** (one column of `General.Matrix78`): a pair `X_i ≤ Y_i` at
level `κ`, the arrow `X → X_i`, the mark `b` in `Y_i`, the bookkeeping sets and invariant (5). -/
structure General.Stage78 (W : WorkingScheme K S) {μ κ : Cardinal.{u}} (hμ : μ ∈ W.eligible)
    (hκ : κ ∈ W.eligible) (X : W.Object μ hμ) (p : TupleOver K S W hμ X)
    (seq : ApproximationSequence p) (ρ : Cardinal.{u}) where
  Xo : W.Object κ hκ
  Yo : W.Object κ hκ
  j : SystemArrow K S (W.asSystem hκ Xo) (W.asSystem hκ Yo)
  j_arrow : W.permitted (X := Xo) (Y := Yo) j
  ι : SystemArrow K S (W.asSystem hμ X) (W.asSystem hκ Xo)
  ι_arrow : W.permitted (X := X) (Y := Xo) ι
  b : p.idx → Occurrence K S (W.asSystem hκ Yo)
  R : Set (Occurrence K S (W.asSystem hκ Xo))
  Sb : Set (Occurrence K S (W.asSystem hκ Yo))
  R_card : #R ≤ ρ
  S_card : #Sb ≤ ρ
  R_sub_S : j.mapOcc '' R ⊆ Sb
  anchors : ∀ a k, ι.mapOcc (seq.family a k) ∈ R
  b_mem : ∀ a, b a ∈ Sb
  mark_type : SameGaloisType p ((asTuple j j_arrow b).restrict ι ι_arrow)
    (Equiv.refl _) (Equiv.refl _)
  inv5 : General.IsTiedFreeMixed ι p (asTuple j j_arrow b) (Equiv.refl _)

variable {W : WorkingScheme K S} {μ κ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
  {hκ : κ ∈ W.eligible} {X : W.Object μ hμ} {p : TupleOver K S W hμ X}
  {seq : ApproximationSequence p} {ρ : Cardinal.{u}}

/-- **A step between stages**: compatible arrows of the pairs, fixing `X → X_i` and `b`, carrying
the bookkeeping sets forward. -/
structure General.StageArr78 (s t : General.Stage78 W hμ hκ X p seq ρ) where
  fX : SystemArrow K S (W.asSystem hκ s.Xo) (W.asSystem hκ t.Xo)
  fY : SystemArrow K S (W.asSystem hκ s.Yo) (W.asSystem hκ t.Yo)
  hfX : W.permitted (X := s.Xo) (Y := t.Xo) fX
  hfY : W.permitted (X := s.Yo) (Y := t.Yo) fY
  sq : SystemArrow.comp fX t.j = SystemArrow.comp s.j fY
  ι_comp : SystemArrow.comp s.ι fX = t.ι
  b_comp : ∀ a, t.b a = fY.mapOcc (s.b a)
  R_mono : fX.mapOcc '' s.R ⊆ t.R
  S_mono : fY.mapOcc '' s.Sb ⊆ t.Sb

/-- A coherent chain of stages indexed by a preorder. -/
structure General.StageChain78 (W : WorkingScheme K S) {μ κ : Cardinal.{u}} (hμ : μ ∈ W.eligible)
    (hκ : κ ∈ W.eligible) (X : W.Object μ hμ) (p : TupleOver K S W hμ X)
    (seq : ApproximationSequence p) (ρ : Cardinal.{u}) (I : Type u) [Preorder I] where
  st : I → General.Stage78 W hμ hκ X p seq ρ
  arr : ∀ a b, a ≤ b → General.StageArr78 (st a) (st b)
  compX : ∀ a b c (h1 : a ≤ b) (h2 : b ≤ c),
    SystemArrow.comp (arr a b h1).fX (arr b c h2).fX = (arr a c (h1.trans h2)).fX
  compY : ∀ a b c (h1 : a ≤ b) (h2 : b ≤ c),
    SystemArrow.comp (arr a b h1).fY (arr b c h2).fY = (arr a c (h1.trans h2)).fY

/-- `u` with the arrows `g` is a **union** of the chain `C` ("At limits use the working scheme's
unions"): the arrows are compatible and every element of the pair and of the bookkeeping sets comes
from some stage of the chain. -/
def General.IsUnion78 {I : Type u} [Preorder I]
    (C : General.StageChain78 W hμ hκ X p seq ρ I) (u : General.Stage78 W hμ hκ X p seq ρ)
    (g : ∀ a, General.StageArr78 (C.st a) u) : Prop :=
  (∀ a b (h : a ≤ b), SystemArrow.comp (C.arr a b h).fX (g b).fX = (g a).fX) ∧
  (∀ a b (h : a ≤ b), SystemArrow.comp (C.arr a b h).fY (g b).fY = (g a).fY) ∧
  (∀ x : Occurrence K S (W.asSystem hκ u.Xo), ∃ a y, (g a).fX.mapOcc y = x) ∧
  (∀ x : Occurrence K S (W.asSystem hκ u.Yo), ∃ a y, (g a).fY.mapOcc y = x) ∧
  (∀ x ∈ u.R, ∃ a, ∃ y ∈ (C.st a).R, (g a).fX.mapOcc y = x) ∧
  (∀ x ∈ u.Sb, ∃ a, ∃ y ∈ (C.st a).Sb, (g a).fY.mapOcc y = x)

namespace General.Matrix78

/-- The stage `i` of a matrix. -/
def stage (M : General.Matrix78 W hμ hκ X p seq ρ) (i : (Order.succ ρ).ord.ToType) :
    General.Stage78 W hμ hκ X p seq ρ where
  Xo := M.Xs i
  Yo := M.Ys i
  j := M.j i
  j_arrow := M.j_arrow i
  ι := M.ι i
  ι_arrow := M.ι_arrow i
  b := M.b i
  R := M.R i
  Sb := M.Sb i
  R_card := M.R_card i
  S_card := M.S_card i
  R_sub_S := M.R_sub_S i
  anchors := M.anchors i
  b_mem := M.b_mem i
  mark_type := M.mark_type i
  inv5 := M.inv5 i

/-- The step `i ≤ k` of a matrix. -/
def arr (M : General.Matrix78 W hμ hκ X p seq ρ) (i k : (Order.succ ρ).ord.ToType) (h : i ≤ k) :
    General.StageArr78 (M.stage i) (M.stage k) where
  fX := M.stX i k h
  fY := M.stY i k h
  hfX := M.stX_arrow i k h
  hfY := M.stY_arrow i k h
  sq := M.j_sq i k h
  ι_comp := M.ι_comp i k h
  b_comp := M.b_comp i k h
  R_mono := M.R_mono i k h
  S_mono := M.S_mono i k h

end General.Matrix78

/-- **The engine.** A seed stage, a successor operator and unions at limit stages give a matrix whose
every successor step is an instance of the operator. -/
theorem infra_78s_eb_engine (hρ : ℵ₀ ≤ ρ) (s0 : General.Stage78 W hμ hκ X p seq ρ)
    (Succ : ∀ s t : General.Stage78 W hμ hκ X p seq ρ, General.StageArr78 s t → Prop)
    (hsucc : ∀ s, ∃ t, ∃ f : General.StageArr78 s t, Succ s t f)
    (hlim : ∀ k : (Order.succ ρ).ord.ToType, Order.IsSuccLimit k →
      ∀ C : General.StageChain78 W hμ hκ X p seq ρ {a // a < k},
        ∃ u, ∃ g : ∀ a, General.StageArr78 (C.st a) u, General.IsUnion78 C u g) :
    ∃ M : General.Matrix78 W hμ hκ X p seq ρ,
      (∀ (i k : (Order.succ ρ).ord.ToType) (hk : i ⋖ k), Succ (M.stage i) (M.stage k) (M.arr i k hk.le)) ∧
      ∀ i : (Order.succ ρ).ord.ToType, ∃ k, i ⋖ k := by
  sorry

end
end AEC
