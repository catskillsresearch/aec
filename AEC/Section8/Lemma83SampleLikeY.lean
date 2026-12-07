module

public import AEC.Section8.Lemma83SampleLike
public import Aesop.BuiltinRules

@[expose] public section

/-!
# Lemma 8.3 for the Prop 5.6 scheme: `Y_k ≅ F(Z_k)`

The admitted class is further strengthened by the `Y`-side sample data: a `τ`-embedding
`e₀ : F(Z) → L` with `Y = range e₀` (through `g`) closed under the `Y`-language, chart
generation for `Y`, the `Y`-chart relation naming the transported chart points, and `X ⊆ Y`.
Then every `Y`-piece is `τ`-isomorphic to `F` of its chart.
-/

universe u

open Cardinal FirstOrder FirstOrder.Language

namespace AEC

variable {K : AbstractElementaryClass.{u}}

/-- The `Y`-language funMap of a `pairLangM3`-structure. -/
abbrev yFun (E : OrderPresentation K) (n : ℕ) {N : Type u} [(LS83.pairLangM3 E n).Structure N]
    {k : ℕ} (f : (LS83.pairLangM2 E n).Functions k) (x : Fin k → N) : N :=
  @Structure.funMap _ _ ((psiM E n).reduct N) k f x

/-- `Y`-chart predicate. -/
def chartYM (E : OrderPresentation K) (n : ℕ) {N : Type u} [(LS83.pairLangM3 E n).Structure N]
    (x : N) : Prop :=
  Structure.RelMap (L := LS83.pairLangM3 E n) (Sum.inr (Sum.inl ⟨⟨1⟩, rfl⟩)) ![x]

/-- `Y`-chart order in a `pairLangM3`-structure. -/
def chartLtYM (E : OrderPresentation K) (n : ℕ) {N : Type u} [(LS83.pairLangM3 E n).Structure N]
    (x y : N) : Prop :=
  Structure.RelMap (L := LS83.pairLangM3 E n) (Sum.inr (Sum.inr ⟨⟨1⟩, rfl⟩)) ![x, y]

/-- `L`-chart predicate (sort `2`). -/
def chartLM (E : OrderPresentation K) (n : ℕ) {N : Type u} [(LS83.pairLangM3 E n).Structure N]
    (x : N) : Prop :=
  Structure.RelMap (L := LS83.pairLangM3 E n) (Sum.inr (Sum.inl ⟨⟨2⟩, rfl⟩)) ![x]

/-- `L`-chart order (sort `2`). -/
def chartLtLM (E : OrderPresentation K) (n : ℕ) {N : Type u} [(LS83.pairLangM3 E n).Structure N]
    (x y : N) : Prop :=
  Structure.RelMap (L := LS83.pairLangM3 E n) (Sum.inr (Sum.inr ⟨⟨2⟩, rfl⟩)) ![x, y]

/-- The `i`-th `L`-coordinate function `rep_i` of a `pairLangM3`-structure. -/
abbrev lRepFun (E : OrderPresentation K) (n : ℕ) {N : Type u} [(LS83.pairLangM3 E n).Structure N]
    (i : ℕ) (x : N) : N :=
  Structure.funMap (L := LS83.pairLangM3 E n)
    (show (LS83.pairLangM3 E n).Functions 1 from Sum.inr ⟨⟨i⟩, rfl⟩) ![x]

/-- The full-label function of a `pairLangM3`-structure (labels of `E(J⁺)`). -/
abbrev lLabFun (E : OrderPresentation K) (n : ℕ) {N : Type u} [(LS83.pairLangM3 E n).Structure N]
    {m : ℕ} (a : (Lab83.labLang E).Functions m) (y : Fin m → N) : N :=
  Structure.funMap (L := LS83.pairLangM3 E n)
    (show (LS83.pairLangM3 E n).Functions m from Sum.inl (Sum.inr a)) y

/-- The `L`-link clauses of a `pairLangM3`-structure `N` read through `g : N ≃ E(J⁺)` (see
`LLink83`); independent of the marked pair. -/
def LLink0 (E : OrderPresentation K) (n : ℕ) {N : Type u} [(LS83.pairLangM3 E n).Structure N]
    {Jp : Type u} [LinearOrder Jp] [Nonempty Jp] (g : N ≃ (E.obj Jp).carrier) : Prop :=
  (∀ x, chartLM E n x ↔ ∃ j, E.skeleton j = g x) ∧
  (∀ x y, chartLtLM E n x y ↔ ∃ j j', j < j' ∧ E.skeleton j = g x ∧ E.skeleton j' = g y) ∧
  (∀ (i : ℕ) (x : N), g (lRepFun E n i x) =
    Lab83.repFun (OrderIso.refl Jp).toOrderEmbedding i (g x)) ∧
  (∀ {m} (a : (Lab83.labLang E).Functions m) (y : Fin m → N),
    g (lLabFun E n a y) = Lab83.labFun a (g ∘ y)) ∧
  (∀ {k} (f : K.τ.Functions k) (x : Fin k → N),
    g (@Structure.funMap _ _ ((tauRed E n).reduct N) k f x) = Structure.funMap f (g ∘ x)) ∧
  ∀ {k} (r : K.τ.Relations k) (x : Fin k → N),
    (@Structure.RelMap _ _ ((tauRed E n).reduct N) k r x ↔ Structure.RelMap r (g ∘ x))

/-- **Sample-like structures, `L`-side data** (sort `2`): some `J⁺` and `g : N ≃ E(J⁺)` with the
`L`-chart clauses. Paper: the chart of `L = F(J + W)` with its representation and coordinate
functions. (A conjunct of `YSampleLike`, which is the `Y`/`L` side of the admitted class.) -/
def LSampleLike (E : OrderPresentation K) (n : ℕ) (N : Type u)
    [(LS83.pairLangM3 E n).Structure N] : Prop :=
  ∃ (Jp : Type u) (_ : LinearOrder Jp) (_ : Nonempty Jp) (g : N ≃ (E.obj Jp).carrier),
    LLink0 E n g

/-- **`X ⊆ L` naturality of a sample-like structure** (sort `0` inside sort `2`; paper, proof of
Lemma 8.3: "Proposition 6.15 ... puts `Y` over `X` into `L = F(J + W)`", "`X_H = F(J_H)`,
`L_H = F(J_H + W_H)`"). The `X`-chart points are `L`-chart points, the `X`-chart order is the
restriction of the `L`-chart order, and the `X`-labels on `X`-chart points are the `L`-labels; the
`L`-chart points that are not `X`-chart points (`W`) form a convex region of the `L`-chart order
("Insert into `J` a fresh convex strip"). This is
what makes the `X`-piece `X_H = F(J_H)` the sub-piece `F(J_H) ⊆ F(J_H + W_H)` of `L_H`, naturally in
the supports. (g-free: the chart predicates, the chart orders and the label functions of the
language.) -/
def XLLink0 (E : OrderPresentation K) (n : ℕ) (N : Type u)
    [(LS83.pairLangM3 E n).Structure N] : Prop :=
  (∀ x : N, chartXM E n x → chartLM E n x) ∧
  (∀ x y : N, chartLtXM E n x y → chartLtLM E n x y) ∧
  (∀ {m} (a : (Lab83.labLang E).Functions m) (y : Fin m → N),
    (∀ i, chartXM E n (y i)) → xFun E n (Sum.inl (Sum.inr a)) y = lLabFun E n a y) ∧
  ∀ x y z : N, chartLtLM E n x y → chartLtLM E n y z → ¬ chartXM E n x → ¬ chartXM E n z →
    ¬ chartXM E n y

/-- **Sample-like structures, `Y`-side data.** -/
def YSampleLike (E : OrderPresentation K) (n : ℕ) (N : Type u)
    [(LS83.pairLangM3 E n).Structure N] : Prop :=
  ∃ (Z Jp : Type u) (_ : LinearOrder Z) (_ : Nonempty Z) (_ : LinearOrder Jp) (_ : Nonempty Jp)
    (e₀ : (E.obj Z).carrier ↪[K.τ] (E.obj Jp).carrier) (g : N ≃ (E.obj Jp).carrier),
    (∀ {k} (f : (LS83.pairLangM2 E n).Functions k) (x : Fin k → N),
      (∀ i, g (x i) ∈ Set.range e₀) → g (yFun E n f x) ∈ Set.range e₀) ∧
    (∀ (T : Set (E.obj Jp).carrier) [Nonempty (Lab83.chartT e₀ T)],
      (∀ {k} (f : (LS83.pairLangM2 E n).Functions k) (x : Fin k → N), (∀ i, g (x i) ∈ T) →
        g (yFun E n f x) ∈ T) →
      T ∩ Set.range e₀ =
        Set.range (e₀ ∘ E.map (OrderEmbedding.subtype (fun z => z ∈ Lab83.chartT e₀ T)))) ∧
    (∀ x, chartYM E n x ↔ ∃ z, e₀ (E.skeleton z) = g x) ∧
    (∀ x, chartXM E n x → g x ∈ Set.range e₀) ∧
    (∀ {k} (f : K.τ.Functions k) (x : Fin k → N),
      g (@Structure.funMap _ _ ((tauRed E n).reduct N) k f x) = Structure.funMap f (g ∘ x)) ∧
    (∀ {k} (r : K.τ.Relations k) (x : Fin k → N),
      (@Structure.RelMap _ _ ((tauRed E n).reduct N) k r x ↔ Structure.RelMap r (g ∘ x))) ∧
    (∀ x y, chartLtYM E n x y ↔
      ∃ z z', z < z' ∧ e₀ (E.skeleton z) = g x ∧ e₀ (E.skeleton z') = g y) ∧
    (∀ {m} (a : (Lab83.labLang E).Functions m) (y : Fin m → N) (z : Fin m → (E.obj Z).carrier),
      (∀ i, g (y i) = e₀ (z i)) →
        g (yFun E n (Sum.inr (Sum.inl (Sum.inl a))) y) = e₀ (Lab83.labFun a z)) ∧
    LSampleLike E n N ∧ XLLink0 E n N

/-- **`Y_H ≅ F(Z_H)` in a sample-like structure** (set level, through `g`). -/
theorem yHull_eq_chart (E : OrderPresentation K) (n : ℕ) {N : Type u}
    [(LS83.pairLangM3 E n).Structure N] {Z Jp : Type u} [LinearOrder Z] [Nonempty Z]
    [LinearOrder Jp] [Nonempty Jp] (e₀ : (E.obj Z).carrier → (E.obj Jp).carrier)
    (g : N ≃ (E.obj Jp).carrier)
    (hY : ∀ {k} (f : (LS83.pairLangM2 E n).Functions k) (x : Fin k → N),
      (∀ i, g (x i) ∈ Set.range e₀) → g (yFun E n f x) ∈ Set.range e₀)
    (hchart : ∀ (T : Set (E.obj Jp).carrier) [Nonempty (Lab83.chartT e₀ T)],
      (∀ {k} (f : (LS83.pairLangM2 E n).Functions k) (x : Fin k → N), (∀ i, g (x i) ∈ T) →
        g (yFun E n f x) ∈ T) →
      T ∩ Set.range e₀ =
        Set.range (e₀ ∘ E.map (OrderEmbedding.subtype (fun z => z ∈ Lab83.chartT e₀ T))))
    {ι : Type} (v : ι → N) (hv : ∀ i, g (v i) ∈ Set.range e₀) (i₀ : ι) (z₀ : Z)
    (h₀ : e₀ (E.skeleton z₀) = g (v i₀)) :
    ∃ (T : Set (E.obj Jp).carrier) (_ : Nonempty (Lab83.chartT e₀ T)),
      g '' Set.range (@Hull83.hullVal _ _ ((psiM E n).reduct N) ι v) =
        Set.range (e₀ ∘ E.map (OrderEmbedding.subtype (fun z => z ∈ Lab83.chartT e₀ T))) := by
  letI := (psiM E n).reduct N
  set S := Set.range (Hull83.hullVal (L := LS83.pairLangM2 E n) v)
  have hS : S = Set.range fun t : (LS83.pairLangM2 E n).Term ι => t.realize v := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.out, (Hull83.hullVal_out v x).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨Quotient.mk _ t, rfl⟩
  have hcl : ∀ {k} (f : (LS83.pairLangM2 E n).Functions k) (x : Fin k → N),
      (∀ i, x i ∈ S) → yFun E n f x ∈ S := by
    intro k f x hx
    rw [hS] at hx ⊢
    choose t ht using hx
    exact ⟨Term.func f t, by simp only [Term.realize, ht]⟩
  have hsub : g '' S ⊆ Set.range e₀ := by
    rw [hS]
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    induction t with
    | var i => exact hv i
    | func f ts ih => exact hY f _ ih
  have hne : Nonempty (Lab83.chartT e₀ (g '' S)) := by
    refine ⟨⟨z₀, ?_⟩⟩
    show e₀ (E.skeleton z₀) ∈ g '' S
    rw [h₀, hS]
    exact ⟨_, ⟨Term.var i₀, rfl⟩, rfl⟩
  have hcl' : ∀ {k} (f : (LS83.pairLangM2 E n).Functions k) (x : Fin k → N),
      (∀ i, g (x i) ∈ g '' S) → g (yFun E n f x) ∈ g '' S := by
    intro k f x hx
    refine ⟨_, hcl f x fun i => ?_, rfl⟩
    obtain ⟨y, hy, hyx⟩ := hx i
    rwa [← g.injective hyx]
  refine ⟨g '' S, hne, ?_⟩
  rw [← hchart (g '' S) hcl', Set.inter_eq_left.mpr hsub]

theorem thetaM_one' (E : OrderPresentation K) (n : ℕ) {N : Type u}
    [(LS83.pairLangM3 E n).Structure N] (x : N) :
    (thetaM E n 1).Realize (fun _ => x) ↔ chartYM E n x :=
  thetaM_one E n x

/-- The pair formulas: increasing `J`-coordinates are in `X`-chart order, increasing
`Z`-coordinates in `Y`-chart order. -/
def rhoM (E : OrderPresentation K) (n : ℕ) : Fin 3 → (LS83.pairLangM3 E n).Formula (Fin 2) :=
  ![Relations.formula₂ (Sum.inr (Sum.inr ⟨⟨0⟩, rfl⟩)) (Term.var 0) (Term.var 1),
    Relations.formula₂ (Sum.inr (Sum.inr ⟨⟨1⟩, rfl⟩)) (Term.var 0) (Term.var 1),
    Relations.formula₂ (Sum.inr (Sum.inr ⟨⟨2⟩, rfl⟩)) (Term.var 0) (Term.var 1)]

theorem rhoM_zero (E : OrderPresentation K) (n : ℕ) {N : Type u}
    [(LS83.pairLangM3 E n).Structure N] (x y : N) :
    (rhoM E n 0).Realize ![x, y] ↔ chartLtXM E n x y := by
  simp only [rhoM, Matrix.cons_val_zero, chartLtXM]
  show Structure.RelMap _ _ ↔ _
  apply iff_of_eq
  congr 1
  funext i
  fin_cases i <;> rfl

theorem rhoM_one (E : OrderPresentation K) (n : ℕ) {N : Type u}
    [(LS83.pairLangM3 E n).Structure N] (x y : N) :
    (rhoM E n 1).Realize ![x, y] ↔ chartLtYM E n x y := by
  simp only [rhoM, Matrix.cons_val_one, chartLtYM]
  show Structure.RelMap _ _ ↔ _
  apply iff_of_eq
  congr 1
  funext i
  fin_cases i <;> rfl

theorem rhoM_two (E : OrderPresentation K) (n : ℕ) {N : Type u}
    [(LS83.pairLangM3 E n).Structure N] (x y : N) :
    (rhoM E n 2).Realize ![x, y] ↔
      Structure.RelMap (L := LS83.pairLangM3 E n) (Sum.inr (Sum.inr ⟨⟨2⟩, rfl⟩)) ![x, y] := by
  simp only [rhoM, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  show Structure.RelMap _ _ ↔ _
  apply iff_of_eq
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The admitted class with both `X`- and `Y`-side sample data. -/
abbrev pairMAdmittedS2 (E : OrderPresentation K) (n : ℕ) (N : Type u)
    [(LS83.pairLangM3 E n).Structure N] : Prop :=
  pairMAdmittedS E n N ∧ YSampleLike E n N

/-- The binary `ret` symbol of the marked full language. -/
abbrev retM3 (E : OrderPresentation K) (n : ℕ) : (LS83.pairLangM3 E n).Functions 2 :=
  Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr PUnit.unit)))))

/-- **The `L`-chart of a ret-sample (Lemma 8.3: `L_H = F(J_H + W_H)`).** Paper (proof of Lemma 8.3,
"The samples and their language"): "For each element of a chart choose a representing label and its
finite list of positions. Representation tags record the label arity; coordinate functions have
default values outside their arity", for the chart of `L = F(J + W)` as for those of `X` and `Y`.
The sort-`2` chart points of `N` are all skeleton points of `E(J⁺)`, ordered as `J⁺`; the `L`-labels
act as the labels of `E(J⁺)` and the `L`-coordinate functions `rep_i` give the `i`-th position of the
chosen representation (`Lab83.repFun` for the identity embedding). -/
def LLink83 (P : SingleModelData K) (Pr : StationaryPrescription K oneVertexShape P.scheme)
    {N : Type u} [(LS83.pairLangM3 P.E Pr.n).Structure N] {Jp : Type u} [LinearOrder Jp]
    [Nonempty Jp] (g : N ≃ (P.E.obj Jp).carrier) : Prop :=
  LLink0 P.E Pr.n g

/-- **The `Y`-chart link of a ret-sample (Lemma 8.3: `Y_H ≃ F(Z_H)` inside `L_H = F(J_H + W_H)`).**
The chart points of the `Y`-sort of `N` are the points `F(ι(skeleton z))` of the copy of the `Y`
of the marked pair inside `E(J⁺)`: so the `Y`-chart points lie in `F[M.Y]` (the range of `F`),
their chart order is the order of `Z`, and the `Y`-language labels act on them as the labels of
`E(Z)`. This ties the `Y`-sample data (`YSampleLike`, chart `e₀ = F ∘ ι`) to the *same* `J⁺`, `g`
and `F` as the `X`-side and the retraction family. -/
def YLink83 (P : SingleModelData K) (Pr : StationaryPrescription K oneVertexShape P.scheme)
    {N : Type u} [(LS83.pairLangM3 P.E Pr.n).Structure N] {Jp : Type u} [LinearOrder Jp]
    [Nonempty Jp] (g : N ≃ (P.E.obj Jp).carrier) (M : MarkedPair K oneVertexShape P.scheme Pr)
    (F : Language.Embedding K.τ ((P.scheme.asSystem M.hμ M.Y).obj PUnit.unit).carrier
      (P.E.obj Jp).carrier) : Prop :=
  ∃ (Z : Type u) (_ : LinearOrder Z) (_ : Nonempty Z)
    (ι : (P.E.obj Z).carrier ≃[K.τ] ((P.scheme.asSystem M.hμ M.Y).obj PUnit.unit).carrier),
    (∀ x, chartYM P.E Pr.n x ↔ ∃ z, F (ι (P.E.skeleton z)) = g x) ∧
    (∀ x y, chartLtYM P.E Pr.n x y ↔
      ∃ z z', z < z' ∧ F (ι (P.E.skeleton z)) = g x ∧ F (ι (P.E.skeleton z')) = g y) ∧
    ∀ {m} (a : (Lab83.labLang P.E).Functions m) (y : Fin m → N) (z : Fin m → (P.E.obj Z).carrier),
      (∀ i, g (y i) = F (ι (z i))) →
        g (yFun P.E Pr.n (Sum.inr (Sum.inl (Sum.inl a))) y) = F (ι (Lab83.labFun a z))

/-- **Ret-sample-like structures**: `ret` evaluates a Cor 6.16 retraction family of a marked
pair whose `X`-copy is `F(J)` inside `N ≃ E(J⁺)`; this `X`-copy is the `X`-sort of `N` (its
chart points are the `X`-chart, it is closed under the `X`-language, and `X`-closed sets meet it
in `F` of their chart). -/
def RetSampleLike (P : SingleModelData K) (Pr : StationaryPrescription K oneVertexShape P.scheme)
    (N : Type u) [(LS83.pairLangM3 P.E Pr.n).Structure N] : Prop :=
  ∃ (M : MarkedPair K oneVertexShape P.scheme Pr) (J Jp : Type u) (_ : LinearOrder J)
    (_ : Nonempty J) (_ : LinearOrder Jp) (_ : Nonempty Jp) (emb : J ↪o Jp)
    (g : N ≃ (P.E.obj Jp).carrier)
    (eX : Language.Embedding K.τ (P.E.obj J).carrier
      ((P.scheme.asSystem M.hμ M.X).obj PUnit.unit).carrier)
    (F : Language.Embedding K.τ ((P.scheme.asSystem M.hμ M.Y).obj PUnit.unit).carrier
      (P.E.obj Jp).carrier)
    (R : ApproximateRetraction K oneVertexShape P.scheme M.hμ M.X M.Y M.incl)
    (code : R.index → (P.E.obj J).carrier),
    Function.Surjective eX ∧ Function.Injective F ∧ K.Strong eX ∧ K.Strong F ∧
    (∀ x, F (M.incl.onVertex PUnit.unit (eX x)) = P.E.map emb x) ∧
    Function.Bijective code ∧ ℵ₀ ≤ M.μ ∧
    (∀ x, chartXM P.E Pr.n x ↔ ∃ j, P.E.skeleton (emb j) = g x) ∧
    (∀ {k} (f : (LS83.pairLangR P.E).Functions k) (x : Fin k → N),
      (∀ i, g (x i) ∈ Set.range (P.E.map emb)) →
        g (xFun P.E Pr.n f x) ∈ Set.range (P.E.map emb)) ∧
    (∀ (T : Set (P.E.obj Jp).carrier) [Nonempty (Lab83.chart emb T)],
      (∀ {k} (f : (LS83.pairLangR P.E).Functions k) (x : Fin k → N), (∀ i, g (x i) ∈ T) →
        g (xFun P.E Pr.n f x) ∈ T) →
      T ∩ Set.range (P.E.map emb) = Set.range (P.E.map (Lab83.chartEmb emb T))) ∧
    (∀ (i : R.index) (y : ((P.scheme.asSystem M.hμ M.Y).obj PUnit.unit).carrier),
      g (Structure.funMap (retM3 P.E Pr.n)
        ![g.symm (P.E.map emb (code i)), g.symm (F y)]) =
        F (M.incl.onVertex PUnit.unit ((R.retr i).onVertex PUnit.unit y))) ∧
    (∀ {k} (f : (LS83.pairLangM2 P.E Pr.n).Functions k) (x : Fin k → N),
      (∀ i, g (x i) ∈ Set.range F) → g (yFun P.E Pr.n f x) ∈ Set.range F) ∧
    (∀ x y, chartLtXM P.E Pr.n x y ↔
      ∃ j j', j < j' ∧ P.E.skeleton (emb j) = g x ∧ P.E.skeleton (emb j') = g y) ∧
    (∀ {m} (a : (Lab83.labLang P.E).Functions m) (y : Fin m → N),
      (∀ i, g (y i) ∈ Set.range (P.E.map emb)) →
        g (xFun P.E Pr.n (Sum.inl (Sum.inr a)) y) = Lab83.labFun a (g ∘ y)) ∧
    YLink83 P Pr g M F ∧ LLink83 P Pr g ∧
    (∀ i : Fin Pr.n, g (yFun P.E Pr.n (Sum.inr (Sum.inr ⟨⟨i⟩, rfl⟩) :
      (LS83.pairLangM2 P.E Pr.n).Functions 0) Fin.elim0) = F (markY M i))

/-- `RetSampleLike` together with a predicate `Q` on the index embedding `J ↪o J⁺` of its
witnesses (the stage-0 demand is `Q = StripSat83 κ`). -/
def RetSampleLikeQ (P : SingleModelData K) (Pr : StationaryPrescription K oneVertexShape P.scheme)
    (Q : ∀ {J Jp : Type u} [LinearOrder J] [LinearOrder Jp], (J ↪o Jp) → Prop)
    (N : Type u) [(LS83.pairLangM3 P.E Pr.n).Structure N] : Prop :=
  ∃ (M : MarkedPair K oneVertexShape P.scheme Pr) (J Jp : Type u) (_ : LinearOrder J)
    (_ : Nonempty J) (_ : LinearOrder Jp) (_ : Nonempty Jp) (emb : J ↪o Jp)
    (g : N ≃ (P.E.obj Jp).carrier)
    (eX : Language.Embedding K.τ (P.E.obj J).carrier
      ((P.scheme.asSystem M.hμ M.X).obj PUnit.unit).carrier)
    (F : Language.Embedding K.τ ((P.scheme.asSystem M.hμ M.Y).obj PUnit.unit).carrier
      (P.E.obj Jp).carrier)
    (R : ApproximateRetraction K oneVertexShape P.scheme M.hμ M.X M.Y M.incl)
    (code : R.index → (P.E.obj J).carrier),
    Function.Surjective eX ∧ Function.Injective F ∧ K.Strong eX ∧ K.Strong F ∧
    (∀ x, F (M.incl.onVertex PUnit.unit (eX x)) = P.E.map emb x) ∧
    Function.Bijective code ∧ ℵ₀ ≤ M.μ ∧
    (∀ x, chartXM P.E Pr.n x ↔ ∃ j, P.E.skeleton (emb j) = g x) ∧
    (∀ {k} (f : (LS83.pairLangR P.E).Functions k) (x : Fin k → N),
      (∀ i, g (x i) ∈ Set.range (P.E.map emb)) →
        g (xFun P.E Pr.n f x) ∈ Set.range (P.E.map emb)) ∧
    (∀ (T : Set (P.E.obj Jp).carrier) [Nonempty (Lab83.chart emb T)],
      (∀ {k} (f : (LS83.pairLangR P.E).Functions k) (x : Fin k → N), (∀ i, g (x i) ∈ T) →
        g (xFun P.E Pr.n f x) ∈ T) →
      T ∩ Set.range (P.E.map emb) = Set.range (P.E.map (Lab83.chartEmb emb T))) ∧
    (∀ (i : R.index) (y : ((P.scheme.asSystem M.hμ M.Y).obj PUnit.unit).carrier),
      g (Structure.funMap (retM3 P.E Pr.n)
        ![g.symm (P.E.map emb (code i)), g.symm (F y)]) =
        F (M.incl.onVertex PUnit.unit ((R.retr i).onVertex PUnit.unit y))) ∧
    (∀ {k} (f : (LS83.pairLangM2 P.E Pr.n).Functions k) (x : Fin k → N),
      (∀ i, g (x i) ∈ Set.range F) → g (yFun P.E Pr.n f x) ∈ Set.range F) ∧
    (∀ x y, chartLtXM P.E Pr.n x y ↔
      ∃ j j', j < j' ∧ P.E.skeleton (emb j) = g x ∧ P.E.skeleton (emb j') = g y) ∧
    (∀ {m} (a : (Lab83.labLang P.E).Functions m) (y : Fin m → N),
      (∀ i, g (y i) ∈ Set.range (P.E.map emb)) →
        g (xFun P.E Pr.n (Sum.inl (Sum.inr a)) y) = Lab83.labFun a (g ∘ y)) ∧
    YLink83 P Pr g M F ∧ LLink83 P Pr g ∧
    (∀ i : Fin Pr.n, g (yFun P.E Pr.n (Sum.inr (Sum.inr ⟨⟨i⟩, rfl⟩) :
      (LS83.pairLangM2 P.E Pr.n).Functions 0) Fin.elim0) = F (markY M i)) ∧
    M.μ ∈ infra_78_closedTail P ∩ infra_615_closed P ∧ Q emb

/-- A `Q`-demanding ret-sample-like structure is ret-sample-like. -/
theorem RetSampleLikeQ.toRet {P : SingleModelData K}
    {Pr : StationaryPrescription K oneVertexShape P.scheme}
    {Q : ∀ {J Jp : Type u} [LinearOrder J] [LinearOrder Jp], (J ↪o Jp) → Prop}
    {N : Type u} [(LS83.pairLangM3 P.E Pr.n).Structure N] (h : RetSampleLikeQ P Pr Q N) :
    RetSampleLike P Pr N := by
  obtain ⟨M, J, Jp, i1, i2, i3, i4, emb, g, eX, F, R, code, a1, a2, a3, a4, a5, a6, a7, a8, a9,
    a10, a11, a12, a13, a14, ay, al, am, -, -⟩ := h
  exact ⟨M, J, Jp, i1, i2, i3, i4, emb, g, eX, F, R, code, a1, a2, a3, a4, a5, a6, a7, a8, a9,
    a10, a11, a12, a13, a14, ay, al, am⟩

/-- **The saturation demand cardinal of a ret sample** (Lemma 8.3: "Choose the sample with order
saturation above `λ`"): the supremum of the `κ ≤ #N` for which `N` is ret-sample-like with its
base order `J` and strip `W` both `κ`-order-saturated (`StripSat83`). -/
noncomputable def retSatS3 (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) (N : Type u)
    [(LS83.pairLangM3 P.E Pr.n).Structure N] : Cardinal.{u} :=
  sSup {κ : Cardinal.{u} | κ ≤ #N ∧ RetSampleLikeQ P Pr (StripSat83 κ) N}

theorem retSatS3_le (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) (N : Type u)
    [(LS83.pairLangM3 P.E Pr.n).Structure N] : retSatS3 P Pr N ≤ #N :=
  csSup_le' fun _ h => h.1

theorem le_retSatS3 {P : SingleModelData K}
    {Pr : StationaryPrescription K oneVertexShape P.scheme} {N : Type u}
    [(LS83.pairLangM3 P.E Pr.n).Structure N] {κ : Cardinal.{u}} (h1 : κ ≤ #N)
    (h2 : RetSampleLikeQ P Pr (StripSat83 κ) N) : κ ≤ retSatS3 P Pr N :=
  le_csSup ⟨#N, fun _ h => h.1⟩ ⟨h1, h2⟩


/-- The admitted class with `X`-, `Y`-side sample data and the ret evaluation law. -/
abbrev pairMAdmittedS3 (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) (N : Type u)
    [(LS83.pairLangM3 P.E Pr.n).Structure N] : Prop :=
  pairMAdmittedS2 P.E Pr.n N ∧ RetSampleLike P Pr N

/-- **The ret-admitted class is a subclass** of the `pairMS2` admitted class. -/
theorem pairMAdmittedS3.toS2 {P : SingleModelData K}
    {Pr : StationaryPrescription K oneVertexShape P.scheme} {N : Type u}
    [(LS83.pairLangM3 P.E Pr.n).Structure N] (h : pairMAdmittedS3 P Pr N) :
    pairMAdmittedS2 P.E Pr.n N := h.1

/-- **Coherent colors over ret-admitted samples.** As `infra_83_pairMS2_coherent_colors`, with the
admitted class strengthened by `RetSampleLike`: every admitted sample carries a Cor 6.16 family
whose evaluation law is realized by its `ret` symbol. -/
theorem infra_83_pairMS3_coherent_colors (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) :
    ∃ c : (m : ℕ) → 0 < m → Hull83.TpColorB (LS83.pairLangM3 P.E Pr.n) 3 m,
      (∀ (n : ℕ) (κ : Cardinal.{u}),
        Hull83.Joint (Hull83.TpSampleB (fun N _ => pairMAdmittedS3 P Pr N) 3) n c κ) ∧
      (∀ {m m' : ℕ} (hm' : 0 < m') (hm : 0 < m) (f : Fin m' ↪o Fin m),
        c m' hm' = Hull83.tpResB 3 f (c m hm)) ∧
      (∀ (m : ℕ) (hm : 0 < m) (a : Fin m) (i : Fin 3),
        (thetaM P.E Pr.n i).relabel (fun _ => (a, i)) ∈ c m hm) ∧
      ∀ (m : ℕ) (hm : 0 < m) (a b : Fin m), a < b → ∀ i : Fin 3,
        (rhoM P.E Pr.n i).relabel ![(a, i), (b, i)] ∈ c m hm := by
  refine Hull83.tpB_coherent_colors_formula2 (thetaM P.E Pr.n) (rhoM P.E Pr.n) fun κ => ?_
  obtain ⟨μ, hθ, hμ, -, J, i1, i2, -, hJ, -, M, hM, eX, hbij, hsX, ι, Jplus, i3, i4, emb, strip, hstrip, -,
    F, hsF, hF, s₀, hcl, hred, hX, hchX, hY, hchY, -, -, hlabX, hret⟩ :=
    infra_83_pairR_samples P Pr (κ := ℵ₀) le_rfl κ
  obtain ⟨R', code', hcode', hev', -, W', hWconv, hWcov, hWdisj, -, ⟨w, hwW⟩, -⟩ := id hret
  let str : (LS83.pairLangM3 P.E Pr.n).Structure (P.E.obj Jplus).carrier :=
    @Language.sumStructure _ _ _ (@Language.sumStructure _ _ _
      (@Language.sumStructure _ _ _ s₀ (@Language.sumStructure _ _ _ (@Language.sumStructure _ _ _
        (Lab83.labTStr (fun y => F (ι y))) (Lab83.repTStr (fun y => F (ι y))))
        (Mark83.markStr fun i => F (markY M i)))) Lab83.labStr)
      (Lab83.chartStr emb (fun y => F (ι y)))
  letI := str
  let e₀ : (P.E.obj J).carrier ↪[K.τ] (P.E.obj Jplus).carrier := F.comp ι.toEmbedding
  have he₀ : ∀ y, e₀ y = F (ι y) := fun _ => rfl
  have hrF : Set.range F ⊆ Set.range e₀ := by
    rintro _ ⟨y, rfl⟩
    exact ⟨ι.symm y, by rw [he₀]; exact congrArg F (ι.apply_symm_apply y)⟩
  have hre : Set.range e₀ = Set.range (fun y => F (ι y)) := rfl
  refine ⟨J, i1, (P.E.obj Jplus).carrier, str,
    ⟨⟨⟨hcl, J, Jplus, i1, i2, i3, i4, emb, Equiv.refl _, fun f x hx => hX f x hx,
      fun T _ hT => hchX T hT, fun x => Iff.rfl,
      fun f x => congrArg (fun s' => @Structure.funMap _ _ s' _ f x) hred,
      fun r x => Iff.of_eq (congrArg (fun s' => @Structure.RelMap _ _ s' _ r x) hred),
      fun x y => Iff.rfl, fun a y hy => (hlabX a y).trans (Lab83.labR_of_mem a y hy)⟩,
     J, Jplus, i1, i2, i3, i4, e₀, Equiv.refl _, ?_, ?_, fun x => Iff.rfl, ?_,
      fun f x => congrArg (fun s' => @Structure.funMap _ _ s' _ f x) hred,
      fun r x => Iff.of_eq (congrArg (fun s' => @Structure.RelMap _ _ s' _ r x) hred),
      fun x y => Iff.rfl, (fun a y z hy => by
        have hyz : y = fun i => F (ι (z i)) := funext fun i => hy i
        subst hyz
        exact Lab83.labT_apply (fun y => F (ι y)) (F.injective.comp ι.injective) a z), ⟨Jplus, i3, i4, Equiv.refl _, fun x => Iff.rfl, fun x y => Iff.rfl, fun i x => rfl, fun a y => rfl,
      fun f x => congrArg (fun s' => @Structure.funMap _ _ s' _ f x) hred,
      fun r x => Iff.of_eq (congrArg (fun s' => @Structure.RelMap _ _ s' _ r x) hred)⟩, ⟨fun x hx => by
        obtain ⟨j, hj⟩ := (show ∃ j, P.E.skeleton (emb j) = x from hx)
        exact (show ∃ j, P.E.skeleton j = x from ⟨emb j, hj⟩),
      fun x y hxy => by
        obtain ⟨j, j', hjj, h1, h2⟩ :=
          (show ∃ j j', j < j' ∧ P.E.skeleton (emb j) = x ∧ P.E.skeleton (emb j') = y from hxy)
        exact (show ∃ j j', j < j' ∧ P.E.skeleton j = x ∧ P.E.skeleton j' = y from
          ⟨emb j, emb j', emb.strictMono hjj, h1, h2⟩),
      fun a y hy => (hlabX a y).trans (Lab83.labR_of_mem a y (fun i => by
        obtain ⟨j, hj⟩ := (show ∃ j, P.E.skeleton (emb j) = y i from hy i)
        exact ⟨P.E.skeleton j, by rw [P.E.skeleton_natural]; exact hj⟩)),
      fun x y z hxy hyz hx hz hy => by
        obtain ⟨a, b, hab, ha, hb⟩ :=
          (show ∃ j j', j < j' ∧ P.E.skeleton j = x ∧ P.E.skeleton j' = y from hxy)
        obtain ⟨b', c, hbc, hb', hc⟩ :=
          (show ∃ j j', j < j' ∧ P.E.skeleton j = y ∧ P.E.skeleton j' = z from hyz)
        have hbb : b' = b := P.E.skeleton.injective (hb'.trans hb.symm)
        subst hbb
        have haW : a ∈ W' := (hWcov a).resolve_left fun ⟨j, hj⟩ => hx ⟨j, by rw [hj]; exact ha⟩
        have hcW : c ∈ W' := (hWcov c).resolve_left fun ⟨j, hj⟩ => hz ⟨j, by rw [hj]; exact hc⟩
        have hbW : b' ∈ W' := hWconv a haW c hcW b' hab.le hbc.le
        obtain ⟨j, hj⟩ := (show ∃ j, P.E.skeleton (emb j) = y from hy)
        exact Set.disjoint_left.1 hWdisj ⟨j, P.E.skeleton.injective (hj.trans hb.symm)⟩ hbW⟩⟩, ?_⟩,
    hJ ▸ hθ, jzwBundle (fun j => P.E.skeleton (emb j)) (fun j => F (ι (P.E.skeleton j)))
      (fun j => P.E.skeleton (w j)), fun i => ?_, fun a i => ?_, fun a b hab i => ?_⟩
  · intro k f x hx
    have hx' : ∀ i, x i ∈ Set.range F := fun i => by
      obtain ⟨y, hy⟩ := hx i
      exact ⟨ι y, hy⟩
    rcases f with f | (f | f)
    · exact hrF (hY (Sum.inl f) x hx')
    · exact hrF (hY (Sum.inr f) x hx')
    · exact hrF (Mark83.mark_mem (fun i => F (markY M i)) (S := Set.range F)
        (fun i => Set.mem_range_self _) f x)
  · intro T hTne hT
    exact @hchY T hTne fun f x hx => by
      rcases f with f | f
      · exact hT (Sum.inl f) x hx
      · exact hT (Sum.inr (Sum.inl f)) x hx
  · intro x hx
    obtain ⟨j, rfl⟩ : ∃ j, P.E.skeleton (emb j) = x := hx
    exact hrF ⟨_, (hF (P.E.skeleton j)).trans (P.E.skeleton_natural emb j)⟩
  · obtain ⟨R, code, hcode, hev, -⟩ := hret
    exact ⟨M, J, Jplus, i1, i2, i3, i4, emb, Equiv.refl _, eX, F, R, code, hbij.2, F.injective, hsX, hsF,
      hF, hcode, by rw [hM]; exact hμ.le, fun x => Iff.rfl, fun f x hx => hX f x hx,
      fun T _ hT => hchX T hT, fun i y => hev i y, fun {k} f x hx => by
        rcases f with f | (f | f)
        · exact hY (Sum.inl f) x hx
        · exact hY (Sum.inr f) x hx
        · exact Mark83.mark_mem (fun i => F (markY M i)) (S := Set.range F)
            (fun i => Set.mem_range_self _) f x,
      fun x y => Iff.rfl, fun a y hy => (hlabX a y).trans (Lab83.labR_of_mem a y hy),
      ⟨J, i1, i2, ι, fun x => Iff.rfl, fun x y => Iff.rfl, fun {m} a y z hy => by
        have hyz : y = fun i => F (ι (z i)) := funext fun i => hy i
        subst hyz
        exact Lab83.labT_apply (fun y => F (ι y)) (F.injective.comp ι.injective) a z⟩,
      ⟨fun x => Iff.rfl, fun x y => Iff.rfl, fun i x => rfl, fun a y => rfl,
      fun f x => congrArg (fun s' => @Structure.funMap _ _ s' _ f x) hred,
      fun r x => Iff.of_eq (congrArg (fun s' => @Structure.RelMap _ _ s' _ r x) hred)⟩,
      fun i => rfl⟩
  · fin_cases i
    · exact P.E.skeleton.injective.comp emb.injective
    · exact F.injective.comp (ι.injective.comp P.E.skeleton.injective)
    · exact P.E.skeleton.injective.comp w.injective
  · fin_cases i
    · exact (thetaM_zero _ _ _).2
        (show ∃ j, P.E.skeleton (emb j) = P.E.skeleton (emb a) from ⟨a, rfl⟩)
    · exact (thetaM_one _ _ _).2
        (show ∃ z, F (ι (P.E.skeleton z)) = F (ι (P.E.skeleton a)) from ⟨a, rfl⟩)
    · exact (thetaM_two _ _ _).2 ⟨(show ∃ j, P.E.skeleton j = P.E.skeleton (w a) from ⟨_, rfl⟩),
        fun hx => by
          obtain ⟨j, hj⟩ := (show ∃ j, P.E.skeleton (emb j) = P.E.skeleton (w a) from hx)
          exact Set.disjoint_left.1 hWdisj ⟨j, P.E.skeleton.injective hj⟩ (hwW _)⟩
  · fin_cases i
    · exact (rhoM_zero _ _ _ _).2 (show ∃ j j', j < j' ∧ P.E.skeleton (emb j) =
        P.E.skeleton (emb a) ∧ P.E.skeleton (emb j') = P.E.skeleton (emb b) from
        ⟨a, b, hab, rfl, rfl⟩)
    · exact (rhoM_one _ _ _ _).2 (show ∃ z z', z < z' ∧ F (ι (P.E.skeleton z)) =
        F (ι (P.E.skeleton a)) ∧ F (ι (P.E.skeleton z')) = F (ι (P.E.skeleton b)) from
        ⟨a, b, hab, rfl, rfl⟩)
    · exact (rhoM_two _ _ _ _).2 (show ∃ j j', j < j' ∧ P.E.skeleton j = P.E.skeleton (w a) ∧
        P.E.skeleton j' = P.E.skeleton (w b) from ⟨w a, w b, w.strictMono hab, rfl, rfl⟩)

/-- **Good ret codes in a ret-sample-like structure.** In a structure satisfying
`RetSampleLike`, for every finite `A ⊆ J` exactly `μ` codes `c_i` have `ret(c_i, -)` fixing
`F(A)` pointwise and sending the `Y`-copy `F(Y)` into the `X`-copy `F(J)` (all read through
`g : N ≃ E(J⁺)`). -/
theorem infra_83_retSampleLike_good (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) {N : Type u}
    [(LS83.pairLangM3 P.E Pr.n).Structure N] (h : RetSampleLike P Pr N) :
    ∃ (M : MarkedPair K oneVertexShape P.scheme Pr) (J Jp : Type u) (_ : LinearOrder J)
      (_ : Nonempty J) (_ : LinearOrder Jp) (_ : Nonempty Jp) (emb : J ↪o Jp)
      (g : N ≃ (P.E.obj Jp).carrier)
      (eX : (P.E.obj J).carrier → ((P.scheme.asSystem M.hμ M.X).obj PUnit.unit).carrier)
      (F : ((P.scheme.asSystem M.hμ M.Y).obj PUnit.unit).carrier → (P.E.obj Jp).carrier)
      (R : ApproximateRetraction K oneVertexShape P.scheme M.hμ M.X M.Y M.incl)
      (code : R.index → (P.E.obj J).carrier),
      Function.Surjective eX ∧ Function.Injective F ∧
      (∀ x, F (M.incl.onVertex PUnit.unit (eX x)) = P.E.map emb x) ∧
      Function.Bijective code ∧
      ∀ A : Finset (P.E.obj J).carrier,
        #{i : R.index |
          (∀ x ∈ A, g (Structure.funMap (retM3 P.E Pr.n)
              ![g.symm (P.E.map emb (code i)), g.symm (P.E.map emb x)]) = P.E.map emb x) ∧
          (fun b => g (Structure.funMap (retM3 P.E Pr.n)
              ![g.symm (P.E.map emb (code i)), g.symm b])) '' Set.range F ⊆
            Set.range (P.E.map emb)} = M.μ := by
  obtain ⟨M, J, Jp, i1, i2, i3, i4, emb, g, eX, F, R, code, hsurj, hF, -, -, hFX, hcode, hμ, -, -, -, hev, -⟩ := h
  refine ⟨M, J, Jp, i1, i2, i3, i4, emb, g, eX, F, R, code, hsurj, hF, hFX, hcode, fun A => ?_⟩
  exact infra_83_ret_good_card_mu P eX hsurj emb F hFX R code
    (fun a b => g (Structure.funMap (retM3 P.E Pr.n) ![g.symm a, g.symm b])) hev hμ A

/-- **Joint ret-admitted samples carry good ret codes.** A joint sample for the ret-admitted
class (size `≥ κ`, homogeneous through arity `n` for `c`) lives in a structure where every
finite part of `X` is fixed by `μ` codes whose `ret`-translates send `Y` into `X`. -/
theorem infra_83_joint_S3_good (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) {n : ℕ}
    {c : (m : ℕ) → 0 < m → Hull83.TpColorB (LS83.pairLangM3 P.E Pr.n) 3 m} {κ : Cardinal.{u}}
    (hc : Hull83.Joint (Hull83.TpSampleB (fun N _ => pairMAdmittedS3 P Pr N) 3) n c κ) :
    ∃ S : Hull83.ColorSample (Hull83.TpColorB (LS83.pairLangM3 P.E Pr.n) 3),
      κ ≤ #S.α ∧ Hull83.Homog S n c ∧
      ∃ (N : Type u) (_ : (LS83.pairLangM3 P.E Pr.n).Structure N),
        pairMAdmittedS2 P.E Pr.n N ∧
        (∃ base : S.α → Fin 3 → N, (∀ i, Function.Injective fun a => base a i) ∧
          ∀ (m : ℕ) (s : Finset S.α) (h : s.card = m),
            S.col m s = Hull83.tpCode (Hull83.bundleOf base s h)) ∧
        ∃ (M : MarkedPair K oneVertexShape P.scheme Pr) (J Jp : Type u) (_ : LinearOrder J)
          (_ : Nonempty J) (_ : LinearOrder Jp) (_ : Nonempty Jp) (emb : J ↪o Jp)
          (g : N ≃ (P.E.obj Jp).carrier)
          (eX : (P.E.obj J).carrier → ((P.scheme.asSystem M.hμ M.X).obj PUnit.unit).carrier)
          (F : ((P.scheme.asSystem M.hμ M.Y).obj PUnit.unit).carrier → (P.E.obj Jp).carrier)
          (R : ApproximateRetraction K oneVertexShape P.scheme M.hμ M.X M.Y M.incl)
          (code : R.index → (P.E.obj J).carrier),
          Function.Surjective eX ∧ Function.Injective F ∧
          (∀ x, F (M.incl.onVertex PUnit.unit (eX x)) = P.E.map emb x) ∧
          Function.Bijective code ∧
          ∀ A : Finset (P.E.obj J).carrier,
            #{i : R.index |
              (∀ x ∈ A, g (Structure.funMap (retM3 P.E Pr.n)
                  ![g.symm (P.E.map emb (code i)), g.symm (P.E.map emb x)]) = P.E.map emb x) ∧
              (fun b => g (Structure.funMap (retM3 P.E Pr.n)
                  ![g.symm (P.E.map emb (code i)), g.symm b])) '' Set.range F ⊆
                Set.range (P.E.map emb)} = M.μ := by
  obtain ⟨S, ⟨N, inst, hN, base, hinj, hcol⟩, hκ, hS⟩ := hc
  exact ⟨S, hκ, hS, N, inst, hN.1, ⟨base, hinj, hcol⟩, infra_83_retSampleLike_good P Pr hN.2⟩

/-- Removing finitely many indices from an infinite bijective preimage keeps its size. -/
theorem infra_83_card_codes_cofinite {ι β : Type u} (code : ι → β)
    (hcode : Function.Bijective code) (T : Set β) (bad : Set ι) (hbad : bad.Finite)
    (hT : ℵ₀ ≤ #T) : #T ≤ #{i | code i ∈ T ∧ i ∉ bad} := by
  have hs : #(code ⁻¹' T) = #T :=
    Cardinal.mk_preimage_of_injective_of_subset_range code T hcode.1
      (fun b _ => hcode.2 b)
  have heq : {i | code i ∈ T ∧ i ∉ bad} = code ⁻¹' T \ bad := rfl
  rw [heq, ← hs]
  by_contra hlt
  rw [not_le] at hlt
  have h1 := Cardinal.le_mk_sdiff_add_mk (code ⁻¹' T) bad
  have hT' : ℵ₀ ≤ #(code ⁻¹' T) := by rw [hs]; exact hT
  have hb : #bad < #(code ⁻¹' T) :=
    (Cardinal.lt_aleph0_iff_set_finite.mpr hbad).trans_le hT'
  exact absurd h1 (not_le.mpr (Cardinal.add_lt_of_lt hT' hlt hb))

/-- **Good ret codes inside any infinite part of `X`.** In the setting of the Cor 6.16 eval law
with bijective codes, for every infinite `T ⊆ J`-copy and finite `A ⊆ J`, at least `#T` codes
lie in `T`, fix `F(A)` pointwise and send `F(Y)` into `F(J)` — the code-cover half of the
paper's count `#I ≤ #{good i}`. -/
theorem infra_83_ret_good_in (P : SingleModelData K)
    {Pr : StationaryPrescription K oneVertexShape P.scheme}
    {J Jplus : Type u} [LinearOrder J] [Nonempty J] [LinearOrder Jplus] [Nonempty Jplus]
    {M : MarkedPair K oneVertexShape P.scheme Pr}
    (eX : (P.E.obj J).carrier → ((P.scheme.asSystem M.hμ M.X).obj PUnit.unit).carrier)
    (hsurj : Function.Surjective eX) (emb : J ↪o Jplus)
    (F : ((P.scheme.asSystem M.hμ M.Y).obj PUnit.unit).carrier → (P.E.obj Jplus).carrier)
    (hF : ∀ x, F (M.incl.onVertex PUnit.unit (eX x)) = P.E.map emb x)
    (R : ApproximateRetraction K oneVertexShape P.scheme M.hμ M.X M.Y M.incl)
    (code : R.index → (P.E.obj J).carrier) (hcode : Function.Bijective code)
    (G : (P.E.obj Jplus).carrier → (P.E.obj Jplus).carrier → (P.E.obj Jplus).carrier)
    (heval : ∀ i y, G (P.E.map emb (code i)) (F y) =
      F (M.incl.onVertex PUnit.unit ((R.retr i).onVertex PUnit.unit y)))
    (T : Set (P.E.obj J).carrier) (hT : ℵ₀ ≤ #T) (A : Finset (P.E.obj J).carrier) :
    #T ≤ #{i : R.index | code i ∈ T ∧
      (∀ x ∈ A, G (P.E.map emb (code i)) (P.E.map emb x) = P.E.map emb x) ∧
      G (P.E.map emb (code i)) '' Set.range F ⊆ Set.range (P.E.map emb)} := by
  refine (infra_83_card_codes_cofinite code hcode T _
    (infra_83_ret_term_fix_finite P eX emb F hF R code G heval A) hT).trans
    (Cardinal.mk_le_mk_of_subset fun i hi => ⟨hi.1, fun x hx => ?_,
      infra_83_ret_image_into_X P eX hsurj emb F hF R code G heval i⟩)
  by_contra hne
  exact hi.2 ⟨x, hx, hne⟩

/-- The stage-0 joint demand on the colors `c`: for every size, a sample of that size, admitted
by `pairMAdmittedS3`, whose size is at most its saturation demand `retSatS3`, **with a well-ordered
index set** (Lemma 8.3: a long ordinal-indexed sequence, so that the horizontal index set contains
an order copy of every well-order `H` of smaller size), on which `c` is homogeneous at every
arity. -/
def S3JointDemand (P : SingleModelData K) (Pr : StationaryPrescription K oneVertexShape P.scheme)
    (c : (m : ℕ) → 0 < m → Hull83.TpColorB (LS83.pairLangM3 P.E Pr.n) 3 m) : Prop :=
  ∀ (n : ℕ) (κ : Cardinal.{u}),
    ∃ S : Hull83.ColorSample (Hull83.TpColorB (LS83.pairLangM3 P.E Pr.n) 3),
      Hull83.TpSampleD (fun N _ => pairMAdmittedS3 P Pr N) (fun N _ => retSatS3 P Pr N) 3 S ∧
        κ ≤ #S.α ∧ WellFoundedLT S.α ∧ Hull83.Homog S n c

/-- **Coherent colors over ret-admitted samples, with the stage-0 saturation demand.**
As `infra_83_pairMS3_coherent_colors`, with the samples additionally meeting the demand `retSatS3`
at least their size, i.e. their base order `J` and strip `W` are order-saturated above any
prescribed bound (Lemma 8.3: "Choose the sample with order saturation above `λ`"). -/
theorem infra_83_pairMS3_coherent_colors_demand (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) :
    ∃ c : (m : ℕ) → 0 < m → Hull83.TpColorB (LS83.pairLangM3 P.E Pr.n) 3 m,
      (∀ (n : ℕ) (κ : Cardinal.{u}), ∃ S : Hull83.ColorSample (Hull83.TpColorB (LS83.pairLangM3 P.E Pr.n) 3),
        Hull83.TpSampleD (fun N _ => pairMAdmittedS3 P Pr N) (fun N _ => retSatS3 P Pr N) 3 S ∧
          κ ≤ #S.α ∧ WellFoundedLT S.α ∧ Hull83.Homog S n c) ∧
      (∀ (n : ℕ) (κ : Cardinal.{u}),
        Hull83.Joint (Hull83.TpSampleB (fun N _ => pairMAdmittedS3 P Pr N) 3) n c κ) ∧
      (∀ {m m' : ℕ} (hm' : 0 < m') (hm : 0 < m) (f : Fin m' ↪o Fin m),
        c m' hm' = Hull83.tpResB 3 f (c m hm)) ∧
      (∀ (m : ℕ) (hm : 0 < m) (a : Fin m) (i : Fin 3),
        (thetaM P.E Pr.n i).relabel (fun _ => (a, i)) ∈ c m hm) ∧
      ∀ (m : ℕ) (hm : 0 < m) (a b : Fin m), a < b → ∀ i : Fin 3,
        (rhoM P.E Pr.n i).relabel ![(a, i), (b, i)] ∈ c m hm := by
  refine Hull83.tpB_coherent_colors_formula2_demand (fun N _ => retSatS3 P Pr N)
    (thetaM P.E Pr.n) (rhoM P.E Pr.n) fun κ => ?_
  obtain ⟨μ, hθ, hμ, hμcl, J, i1, i2, -, hJ, hWO, M, hM, eX, hbij, hsX, ι, Jplus, i3, i4, emb, strip, hstrip, -,
    F, hsF, hF, s₀, hcl, hred, hX, hchX, hY, hchY, -, -, hlabX, hret⟩ :=
    infra_83_pairR_samples P Pr (κ := max κ ℵ₀) (le_max_right _ _) (max κ ℵ₀)
  obtain ⟨R', code', hcode', hev', -, W', hWconv, hWcov, hWdisj, -, ⟨w, hwW⟩, -⟩ := id hret
  let str : (LS83.pairLangM3 P.E Pr.n).Structure (P.E.obj Jplus).carrier :=
    @Language.sumStructure _ _ _ (@Language.sumStructure _ _ _
      (@Language.sumStructure _ _ _ s₀ (@Language.sumStructure _ _ _ (@Language.sumStructure _ _ _
        (Lab83.labTStr (fun y => F (ι y))) (Lab83.repTStr (fun y => F (ι y))))
        (Mark83.markStr fun i => F (markY M i)))) Lab83.labStr)
      (Lab83.chartStr emb (fun y => F (ι y)))
  letI := str
  let e₀ : (P.E.obj J).carrier ↪[K.τ] (P.E.obj Jplus).carrier := F.comp ι.toEmbedding
  have he₀ : ∀ y, e₀ y = F (ι y) := fun _ => rfl
  have hrF : Set.range F ⊆ Set.range e₀ := by
    rintro _ ⟨y, rfl⟩
    exact ⟨ι.symm y, by rw [he₀]; exact congrArg F (ι.apply_symm_apply y)⟩
  have hre : Set.range e₀ = Set.range (fun y => F (ι y)) := rfl
  obtain ⟨R, code, hcode, hev, hss⟩ := hret
  have hQ : RetSampleLikeQ P Pr (StripSat83 (max κ ℵ₀)) (P.E.obj Jplus).carrier :=
    ⟨M, J, Jplus, i1, i2, i3, i4, emb, Equiv.refl _, eX, F, R, code, hbij.2, F.injective, hsX,
      hsF, hF, hcode, by rw [hM]; exact (le_max_right κ ℵ₀).trans hμ.le, fun x => Iff.rfl, fun f x hx => hX f x hx,
      fun T _ hT => hchX T hT, fun i y => hev i y, fun {k} f x hx => by
        rcases f with f | (f | f)
        · exact hY (Sum.inl f) x hx
        · exact hY (Sum.inr f) x hx
        · exact Mark83.mark_mem (fun i => F (markY M i)) (S := Set.range F)
            (fun i => Set.mem_range_self _) f x,
      fun x y => Iff.rfl, fun a y hy => (hlabX a y).trans (Lab83.labR_of_mem a y hy),
      ⟨J, i1, i2, ι, fun x => Iff.rfl, fun x y => Iff.rfl, fun {m} a y z hy => by
        have hyz : y = fun i => F (ι (z i)) := funext fun i => hy i
        subst hyz
        exact Lab83.labT_apply (fun y => F (ι y)) (F.injective.comp ι.injective) a z⟩,
      ⟨fun x => Iff.rfl, fun x y => Iff.rfl, fun i x => rfl, fun a y => rfl,
      fun f x => congrArg (fun s' => @Structure.funMap _ _ s' _ f x) hred,
      fun r x => Iff.of_eq (congrArg (fun s' => @Structure.RelMap _ _ s' _ r x) hred)⟩,
      fun i => rfl, hM ▸ hμcl, hss⟩
  have hμe : μ ∈ P.eligible := hM ▸ M.hμ
  have hcardN : max κ ℵ₀ ≤ #(P.E.obj Jplus).carrier := by
    have h1 : #(P.E.obj J).carrier = μ := SingleModelData.card_obj_eq hμe J hJ
    exact hθ.trans (h1 ▸ Cardinal.mk_le_of_injective e₀.injective)
  obtain ⟨H0, hH0, hH0wo⟩ := hWO
  haveI hwf0 : WellFoundedLT ↥H0 := by exact hH0wo
  refine ⟨↥H0, inferInstance, hwf0, (P.E.obj Jplus).carrier, str,
    ⟨⟨⟨hcl, J, Jplus, i1, i2, i3, i4, emb, Equiv.refl _, fun f x hx => hX f x hx,
      fun T _ hT => hchX T hT, fun x => Iff.rfl,
      fun f x => congrArg (fun s' => @Structure.funMap _ _ s' _ f x) hred,
      fun r x => Iff.of_eq (congrArg (fun s' => @Structure.RelMap _ _ s' _ r x) hred),
      fun x y => Iff.rfl, fun a y hy => (hlabX a y).trans (Lab83.labR_of_mem a y hy)⟩,
     J, Jplus, i1, i2, i3, i4, e₀, Equiv.refl _, ?_, ?_, fun x => Iff.rfl, ?_,
      fun f x => congrArg (fun s' => @Structure.funMap _ _ s' _ f x) hred,
      fun r x => Iff.of_eq (congrArg (fun s' => @Structure.RelMap _ _ s' _ r x) hred),
      fun x y => Iff.rfl, (fun a y z hy => by
        have hyz : y = fun i => F (ι (z i)) := funext fun i => hy i
        subst hyz
        exact Lab83.labT_apply (fun y => F (ι y)) (F.injective.comp ι.injective) a z), ⟨Jplus, i3, i4, Equiv.refl _, fun x => Iff.rfl, fun x y => Iff.rfl, fun i x => rfl, fun a y => rfl,
      fun f x => congrArg (fun s' => @Structure.funMap _ _ s' _ f x) hred,
      fun r x => Iff.of_eq (congrArg (fun s' => @Structure.RelMap _ _ s' _ r x) hred)⟩, ⟨fun x hx => by
        obtain ⟨j, hj⟩ := (show ∃ j, P.E.skeleton (emb j) = x from hx)
        exact (show ∃ j, P.E.skeleton j = x from ⟨emb j, hj⟩),
      fun x y hxy => by
        obtain ⟨j, j', hjj, h1, h2⟩ :=
          (show ∃ j j', j < j' ∧ P.E.skeleton (emb j) = x ∧ P.E.skeleton (emb j') = y from hxy)
        exact (show ∃ j j', j < j' ∧ P.E.skeleton j = x ∧ P.E.skeleton j' = y from
          ⟨emb j, emb j', emb.strictMono hjj, h1, h2⟩),
      fun a y hy => (hlabX a y).trans (Lab83.labR_of_mem a y (fun i => by
        obtain ⟨j, hj⟩ := (show ∃ j, P.E.skeleton (emb j) = y i from hy i)
        exact ⟨P.E.skeleton j, by rw [P.E.skeleton_natural]; exact hj⟩)),
      fun x y z hxy hyz hx hz hy => by
        obtain ⟨a, b, hab, ha, hb⟩ :=
          (show ∃ j j', j < j' ∧ P.E.skeleton j = x ∧ P.E.skeleton j' = y from hxy)
        obtain ⟨b', c, hbc, hb', hc⟩ :=
          (show ∃ j j', j < j' ∧ P.E.skeleton j = y ∧ P.E.skeleton j' = z from hyz)
        have hbb : b' = b := P.E.skeleton.injective (hb'.trans hb.symm)
        subst hbb
        have haW : a ∈ W' := (hWcov a).resolve_left fun ⟨j, hj⟩ => hx ⟨j, by rw [hj]; exact ha⟩
        have hcW : c ∈ W' := (hWcov c).resolve_left fun ⟨j, hj⟩ => hz ⟨j, by rw [hj]; exact hc⟩
        have hbW : b' ∈ W' := hWconv a haW c hcW b' hab.le hbc.le
        obtain ⟨j, hj⟩ := (show ∃ j, P.E.skeleton (emb j) = y from hy)
        exact Set.disjoint_left.1 hWdisj ⟨j, P.E.skeleton.injective (hj.trans hb.symm)⟩ hbW⟩⟩, hQ.toRet⟩,
    (by rw [show #↥H0 = μ from hH0]; exact (le_max_left κ ℵ₀).trans hθ),
    (le_max_left κ ℵ₀).trans (le_retSatS3 hcardN hQ),
    fun a => jzwBundle (fun j => P.E.skeleton (emb j)) (fun j => F (ι (P.E.skeleton j)))
      (fun j => P.E.skeleton (w j)) a.1, fun i => ?_, fun a i => ?_, fun a b hab i => ?_⟩
  · intro k f x hx
    have hx' : ∀ i, x i ∈ Set.range F := fun i => by
      obtain ⟨y, hy⟩ := hx i
      exact ⟨ι y, hy⟩
    rcases f with f | (f | f)
    · exact hrF (hY (Sum.inl f) x hx')
    · exact hrF (hY (Sum.inr f) x hx')
    · exact hrF (Mark83.mark_mem (fun i => F (markY M i)) (S := Set.range F)
        (fun i => Set.mem_range_self _) f x)
  · intro T hTne hT
    exact @hchY T hTne fun f x hx => by
      rcases f with f | f
      · exact hT (Sum.inl f) x hx
      · exact hT (Sum.inr (Sum.inl f)) x hx
  · intro x hx
    obtain ⟨j, rfl⟩ : ∃ j, P.E.skeleton (emb j) = x := hx
    exact hrF ⟨_, (hF (P.E.skeleton j)).trans (P.E.skeleton_natural emb j)⟩
  · fin_cases i
    · exact (P.E.skeleton.injective.comp emb.injective).comp Subtype.val_injective
    · exact (F.injective.comp (ι.injective.comp P.E.skeleton.injective)).comp Subtype.val_injective
    · exact (P.E.skeleton.injective.comp w.injective).comp
        Subtype.val_injective
  · fin_cases i
    · exact (thetaM_zero _ _ _).2
        (show ∃ j, P.E.skeleton (emb j) = P.E.skeleton (emb a.1) from ⟨a.1, rfl⟩)
    · exact (thetaM_one _ _ _).2
        (show ∃ z, F (ι (P.E.skeleton z)) = F (ι (P.E.skeleton a.1)) from ⟨a.1, rfl⟩)
    · exact (thetaM_two _ _ _).2 ⟨(show ∃ j, P.E.skeleton j = P.E.skeleton (w a.1) from ⟨_, rfl⟩),
        fun hx => by
          obtain ⟨j, hj⟩ := (show ∃ j, P.E.skeleton (emb j) = P.E.skeleton (w a.1) from hx)
          exact Set.disjoint_left.1 hWdisj ⟨j, P.E.skeleton.injective hj⟩ (hwW _)⟩
  · fin_cases i
    · exact (rhoM_zero _ _ _ _).2 (show ∃ j j', j < j' ∧ P.E.skeleton (emb j) =
        P.E.skeleton (emb a.1) ∧ P.E.skeleton (emb j') = P.E.skeleton (emb b.1) from
        ⟨a.1, b.1, hab, rfl, rfl⟩)
    · exact (rhoM_one _ _ _ _).2 (show ∃ z z', z < z' ∧ F (ι (P.E.skeleton z)) =
        F (ι (P.E.skeleton a.1)) ∧ F (ι (P.E.skeleton z')) = F (ι (P.E.skeleton b.1)) from
        ⟨a.1, b.1, hab, rfl, rfl⟩)
    · exact (rhoM_two _ _ _ _).2 (show ∃ j j', j < j' ∧ P.E.skeleton j = P.E.skeleton (w a.1) ∧
        P.E.skeleton j' = P.E.skeleton (w b.1) from ⟨w a.1, w b.1, w.strictMono hab, rfl, rfl⟩)

/-- The demand predicate is monotone. -/
theorem RetSampleLikeQ.mono {P : SingleModelData K}
    {Pr : StationaryPrescription K oneVertexShape P.scheme}
    {Q Q' : ∀ {J Jp : Type u} [LinearOrder J] [LinearOrder Jp], (J ↪o Jp) → Prop}
    (hQ : ∀ {J Jp : Type u} [LinearOrder J] [LinearOrder Jp] (emb : J ↪o Jp), Q emb → Q' emb)
    {N : Type u} [(LS83.pairLangM3 P.E Pr.n).Structure N] (h : RetSampleLikeQ P Pr Q N) :
    RetSampleLikeQ P Pr Q' N := by
  obtain ⟨M, J, Jp, i1, i2, i3, i4, emb, g, eX, F, R, code, a1, a2, a3, a4, a5, a6, a7, a8, a9,
    a10, a11, a12, a13, a14, ay, al, am, acl, a15⟩ := h
  exact ⟨M, J, Jp, i1, i2, i3, i4, emb, g, eX, F, R, code, a1, a2, a3, a4, a5, a6, a7, a8, a9,
    a10, a11, a12, a13, a14, ay, al, am, acl, hQ emb a15⟩

/-- **Extracting the stage-0 saturation from the demand** (Lemma 8.3: "Choose the sample with
order saturation above `λ`"). Under `S3JointDemand`, for every arity `n` and every `λ` there is a
sample of size above `λ`, homogeneous for the colors at arity `n`, whose ambient structure is
ret-sample-like with its base order `J` and strip `W` both `λ`-order-saturated. -/
theorem infra_83_S3_demand_saturated {P : SingleModelData K}
    {Pr : StationaryPrescription K oneVertexShape P.scheme}
    {c : (m : ℕ) → 0 < m → Hull83.TpColorB (LS83.pairLangM3 P.E Pr.n) 3 m}
    (h : S3JointDemand P Pr c) (n : ℕ) (lam : Cardinal.{u}) :
    ∃ S : Hull83.ColorSample (Hull83.TpColorB (LS83.pairLangM3 P.E Pr.n) 3),
      Hull83.Homog S n c ∧ lam < #S.α ∧ WellFoundedLT S.α ∧
      ∃ (N : Type u) (inst : (LS83.pairLangM3 P.E Pr.n).Structure N), pairMAdmittedS3 P Pr N ∧
        ∃ base : S.α → Fin 3 → N, (∀ i, Function.Injective fun a => base a i) ∧
          (∀ (m : ℕ) (s : Finset S.α) (hs : s.card = m),
            S.col m s = Hull83.tpCode (Hull83.bundleOf base s hs)) ∧
          RetSampleLikeQ P Pr (StripSat83 lam) N := by
  obtain ⟨S, ⟨N, inst, ⟨hP, hsat⟩, base, hinj, hcol⟩, hκ, hwf, hhom⟩ := h n (Order.succ lam)
  have hlt : lam < #S.α := (Order.lt_succ_of_not_isMax (not_isMax lam)).trans_le hκ
  have hlt' : lam < retSatS3 P Pr N := hlt.trans_le hsat
  unfold retSatS3 at hlt'
  rcases Set.eq_empty_or_nonempty
    {κ : Cardinal.{u} | κ ≤ #N ∧ RetSampleLikeQ P Pr (StripSat83 κ) N} with he | hne
  · rw [he, csSup_empty] at hlt'
    exact absurd hlt' not_lt_bot
  · obtain ⟨κ', ⟨_, hR⟩, hlk⟩ := exists_lt_of_lt_csSup hne hlt'
    exact ⟨S, hhom, hlt, hwf, N, inst, hP, base, hinj, hcol,
      hR.mono fun emb he => he.mono hlk.le⟩


/-- Joint samples are monotone in the admitted class. -/
theorem joint_tpSampleB_mono {L : FirstOrder.Language.{u, u}} {r : ℕ}
    {P Q : ∀ (M : Type u) [L.Structure M], Prop} (hPQ : ∀ (M : Type u) [L.Structure M], P M → Q M)
    {n : ℕ} {c : (m : ℕ) → 0 < m → Hull83.TpColorB L r m} {κ : Cardinal.{u}}
    (h : Hull83.Joint (Hull83.TpSampleB P r) n c κ) : Hull83.Joint (Hull83.TpSampleB Q r) n c κ := by
  obtain ⟨S, ⟨M, inst, hP, rest⟩, hκ, hS⟩ := h
  exact ⟨S, ⟨M, inst, hPQ M hP, rest⟩, hκ, hS⟩

/-- **Coherent colors over `X`- and `Y`-sample-like structures, recording chart coordinates.**
The same colors are also jointly realized by ret-admitted samples (`pairMAdmittedS3`). -/
theorem infra_83_pairMS2_coherent_colors (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) :
    ∃ c : (m : ℕ) → 0 < m → Hull83.TpColorB (LS83.pairLangM3 P.E Pr.n) 3 m,
      (∀ (n : ℕ) (κ : Cardinal.{u}),
        Hull83.Joint (Hull83.TpSampleB (fun N _ => pairMAdmittedS2 P.E Pr.n N) 3) n c κ) ∧
      (∀ {m m' : ℕ} (hm' : 0 < m') (hm : 0 < m) (f : Fin m' ↪o Fin m),
        c m' hm' = Hull83.tpResB 3 f (c m hm)) ∧
      (∀ (m : ℕ) (hm : 0 < m) (a : Fin m) (i : Fin 3),
        (thetaM P.E Pr.n i).relabel (fun _ => (a, i)) ∈ c m hm) ∧
      (∀ (m : ℕ) (hm : 0 < m) (a b : Fin m), a < b → ∀ i : Fin 3,
        (rhoM P.E Pr.n i).relabel ![(a, i), (b, i)] ∈ c m hm) ∧
      (∀ (n : ℕ) (κ : Cardinal.{u}),
        Hull83.Joint (Hull83.TpSampleB (fun N _ => pairMAdmittedS3 P Pr N) 3) n c κ) ∧
      S3JointDemand P Pr c := by
  obtain ⟨c, hD, hc, hcoh, hθ, hρ⟩ := infra_83_pairMS3_coherent_colors_demand P Pr
  exact ⟨c, fun n κ => joint_tpSampleB_mono (fun _ _ h => h.1) (hc n κ), hcoh, hθ, hρ, hc, hD⟩

/-- **`X_k ≅ F(J_k)` and `Y_k ≅ F(Z_k)`** for the template pieces over `X`- and
`Y`-sample-like structures: bijective `τ`-embeddings onto `F` of the charts. -/
theorem infra_83_pairMS2_pieces_iso (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) :
    ∃ (c : (m : ℕ) → 0 < m → Hull83.TpColorB (LS83.pairLangM3 P.E Pr.n) 3 m)
      (hc : ∀ (n : ℕ) (κ : Cardinal.{u}),
        Hull83.Joint (Hull83.TpSampleB (fun N _ => pairMAdmittedS2 P.E Pr.n N) 3) n c κ),
      (∀ {m m' : ℕ} (hm' : 0 < m') (hm : 0 < m) (f : Fin m' ↪o Fin m),
        c m' hm' = Hull83.tpResB 3 f (c m hm)) ∧
      ∀ k : ℕ,
        (∃ (J : Type u) (_ : LinearOrder J) (_ : Nonempty J) (H : Set J) (_ : Nonempty H)
          (ε : (Hull83.subHullModel ((psiM P.E Pr.n).comp (chiM P.E Pr.n))
            ((LS83.pairInlR P.E).comp (LS83.lsInl K))
            ((Hull83.witB hc k).v ∘ Prod.map id (fun _ : Fin 1 => (0 : Fin 3)))).carrier ↪[K.τ]
            (P.E.obj H).carrier), Function.Bijective ε) ∧
        (∃ (Z : Type u) (_ : LinearOrder Z) (_ : Nonempty Z) (H : Set Z) (_ : Nonempty H)
          (ε : (Hull83.subHullModel (psiM P.E Pr.n)
            ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K)))
            ((Hull83.witB hc k).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc))).carrier ↪[K.τ]
            (P.E.obj H).carrier), Function.Bijective ε) := by
  obtain ⟨c, hc, hcoh, hθ, hρ, -⟩ := infra_83_pairMS2_coherent_colors P Pr
  refine ⟨c, hc, hcoh, fun k => ⟨?_, ?_⟩⟩
  · obtain ⟨J, Jp, i1, i2, i3, i4, emb, g, hX, hch, hcx, hτf, hτr, -⟩ := (Hull83.witB hc k).mem.1.2
    have hpt : ∀ p : Fin (k + 1) × Fin 1, ∃ j, P.E.skeleton (emb j) =
        g ((Hull83.witB hc k).v (p.1, 0)) := fun p =>
      (hcx _).1 ((thetaM_zero _ _ _).1 (Hull83.witB_realize hc hθ k p.1 0))
    choose j hj using hpt
    obtain ⟨T, hne, hset⟩ : ∃ (T : Set (P.E.obj Jp).carrier) (_ : Nonempty (Lab83.chart emb T)),
        g '' Set.range (@Hull83.hullVal _ _ (((psiM P.E Pr.n).comp (chiM P.E Pr.n)).reduct _) _
          ((Hull83.witB hc k).v ∘ Prod.map id (fun _ : Fin 1 => (0 : Fin 3)))) =
          Set.range (P.E.map (Lab83.chartEmb emb T)) := by
      obtain ⟨hne, hset⟩ := xHull_eq_chart P.E Pr.n emb g hX hch _ j hj
      exact ⟨_, hne, hset⟩
    let f := (sampleEmb P.E Pr.n g hτf hτr).comp
      (Hull83.subHullEmb ((psiM P.E Pr.n).comp (chiM P.E Pr.n))
        ((LS83.pairInlR P.E).comp (LS83.lsInl K))
        ((Hull83.witB hc k).v ∘ Prod.map id (fun _ : Fin 1 => (0 : Fin 3))))
    have hrange : Set.range f = Set.range (P.E.map (Lab83.chartEmb emb T)) := by
      rw [← hset]
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨_, ⟨x, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨x, rfl⟩
    obtain ⟨ε, hbij, -⟩ := emb_equiv_of_range f _ hrange
    exact ⟨J, i1, i2, _, hne, ε, hbij⟩
  · obtain ⟨Z, Jp, i1, i2, i3, i4, e₀, g, hY, hch, hcy, hXY, hτf, hτr, -⟩ := (Hull83.witB hc k).mem.2
    have hv : ∀ p : Fin (k + 1) × Fin 2,
        g (((Hull83.witB hc k).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc)) p) ∈
          Set.range e₀ := by
      rintro ⟨a, b⟩
      fin_cases b
      · exact hXY _ ((thetaM_zero _ _ _).1 (Hull83.witB_realize hc hθ k a 0))
      · obtain ⟨z, hz⟩ := (hcy _).1 ((thetaM_one _ _ _).1 (Hull83.witB_realize hc hθ k a 1))
        exact ⟨_, hz⟩
    obtain ⟨z₀, hz₀⟩ := (hcy _).1 ((thetaM_one _ _ _).1 (Hull83.witB_realize hc hθ k 0 1))
    obtain ⟨T, hne, hset⟩ := yHull_eq_chart P.E Pr.n e₀ g hY hch
      ((Hull83.witB hc k).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc)) hv (0, 1) z₀ hz₀
    let f := (sampleEmb P.E Pr.n g hτf hτr).comp
      (Hull83.subHullEmb (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K)))
        ((Hull83.witB hc k).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc)))
    have hrange : Set.range f = Set.range (e₀.comp (P.E.map (OrderEmbedding.subtype
        (fun z => z ∈ Lab83.chartT e₀ T)))) := by
      have h2 : Set.range (e₀.comp (P.E.map (OrderEmbedding.subtype
          (fun z => z ∈ Lab83.chartT e₀ T)))) =
          Set.range (e₀ ∘ P.E.map (OrderEmbedding.subtype (fun z => z ∈ Lab83.chartT e₀ T))) :=
        rfl
      rw [h2, ← hset]
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨_, ⟨x, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨x, rfl⟩
    obtain ⟨ε, hbij, -⟩ := emb_equiv_of_range f _ hrange
    exact ⟨Z, i1, i2, _, hne, ε, hbij⟩

/-- The pair template over `X`- and `Y`-sample-like structures: as
`infra_83_pairMS_template`, with both `X_k ≅ F(J_k)` and `Y_k ≅ F(Z_k)`. -/
theorem infra_83_pairMS2_template (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) :
    ∃ (FX FY FL : EM83.FinPieces K) (ηXY : EM83.PiecesHom FX FY) (ηYL : EM83.PiecesHom FY FL)
      (E : OrderPresentation K),
      (∀ (I : Type u) [LinearOrder I] [Nonempty I], E.obj I = (FL.limit I).obj) ∧
      (∀ (I : Type u) [LinearOrder I] [Nonempty I],
        K.Strong (ηXY.limMap I) ∧ K.Strong (ηYL.limMap I) ∧
          (ηYL.comp ηXY).limMap I = (ηYL.limMap I).comp (ηXY.limMap I)) ∧
      (∀ {I J : Type u} [LinearOrder I] [LinearOrder J] [Nonempty I] [Nonempty J] (f : I ↪o J),
        K.Strong (EM83.gEmMap (F := FX) f) ∧ K.Strong (EM83.gEmMap (F := FY) f) ∧
        K.Strong (EM83.gEmMap (F := FL) f) ∧
        (ηXY.limMap J).comp (EM83.gEmMap (F := FX) f) =
            (EM83.gEmMap (F := FY) f).comp (ηXY.limMap I) ∧
          (ηYL.limMap J).comp (EM83.gEmMap (F := FY) f) =
            (EM83.gEmMap (F := FL) f).comp (ηYL.limMap I)) ∧
      ∀ k : ℕ,
        (∃ (J : Type u) (_ : LinearOrder J) (_ : Nonempty J) (H : Set J) (_ : Nonempty H)
          (ε : (FX.obj k).carrier ↪[K.τ] (P.E.obj H).carrier), Function.Bijective ε) ∧
        (∃ (Z : Type u) (_ : LinearOrder Z) (_ : Nonempty Z) (H : Set Z) (_ : Nonempty H)
          (ε : (FY.obj k).carrier ↪[K.τ] (P.E.obj H).carrier), Function.Bijective ε) := by
  obtain ⟨c, hc, hcoh, hiso⟩ := infra_83_pairMS2_pieces_iso P Pr
  let σ : Fin 2 → Fin 3 := fun i => i.castSucc
  let τ : Fin 1 → Fin 2 := fun _ => 0
  let φ₀ := (LS83.pairInlR P.E).comp (LS83.lsInl K)
  have hX : Hull83.SubHullStrong ((psiM P.E Pr.n).comp (chiM P.E Pr.n)) φ₀
      (fun N _ => pairMAdmittedS2 P.E Pr.n N) :=
    fun M _ hM => pairM_subHullStrongX P.E Pr.n M hM.1.1
  have hY : Hull83.SubHullStrong (psiM P.E Pr.n) ((chiM P.E Pr.n).comp φ₀)
      (fun N _ => pairMAdmittedS2 P.E Pr.n N) :=
    fun M _ hM => pairM_subHullStrongY P.E Pr.n M hM.1.1
  have hL : Hull83.HullStrong ((psiM P.E Pr.n).comp ((chiM P.E Pr.n).comp φ₀))
      (fun N _ => pairMAdmittedS2 P.E Pr.n N) :=
    fun M _ hM => pairM_hullStrong P.E Pr.n M hM.1.1
  let ηXY := Hull83.subLangMixHom (chiM P.E Pr.n) (psiM P.E Pr.n) φ₀ hc hcoh σ τ hX hY
  let ηYL := Hull83.subLangChain (psiM P.E Pr.n) ((chiM P.E Pr.n).comp φ₀) hc hcoh σ hY hL
  refine ⟨_, _, _, ηXY, ηYL,
    Hull83.tpPresentationB hc hcoh (by norm_num) ((psiM P.E Pr.n).comp ((chiM P.E Pr.n).comp φ₀))
      hL (LS83.pairLangM3_functions_le P.E Pr.n),
    fun I _ _ => rfl,
    fun I _ _ => ⟨ηXY.limMap_strong I, ηYL.limMap_strong I, EM83.PiecesHom.limMap_comp _ _ I⟩,
    fun f => ⟨EM83.gEmMap_strong f, EM83.gEmMap_strong f, EM83.gEmMap_strong f,
      ηXY.limMap_natural f, ηYL.limMap_natural f⟩, fun k => ?_⟩
  exact hiso k

/-- **Local form of the limit pieces**: in the pair template over `X`- and `Y`-sample-like
structures, every element of the limit value `F_X(I)` (resp. `F_Y(I)`) is the image under a
canonical map of an element of a finite-support piece, and every finite piece is
`τ`-isomorphic to `F(J_k)` (resp. `F(Z_k)`). (The global identification `F_X(I) ≅ F(J_I)`,
coherent along the piece maps, is the open tip `infra_83_X_hull_eq_FJ`.) -/
theorem infra_83_pairMS2_limit_local (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) :
    ∃ (FX FY : EM83.FinPieces K),
      (∀ k : ℕ,
        (∃ (J : Type u) (_ : LinearOrder J) (_ : Nonempty J) (H : Set J) (_ : Nonempty H)
          (ε : (FX.obj k).carrier ↪[K.τ] (P.E.obj H).carrier), Function.Bijective ε) ∧
        (∃ (Z : Type u) (_ : LinearOrder Z) (_ : Nonempty Z) (H : Set Z) (_ : Nonempty H)
          (ε : (FY.obj k).carrier ↪[K.τ] (P.E.obj H).carrier), Function.Bijective ε)) ∧
      ∀ (I : Type u) [LinearOrder I] [Nonempty I],
        (∀ x : (FX.limit I).obj.carrier, ∃ (s : (FX.system I).ι) (y : (FX.obj s.1.card.pred).carrier),
          (FX.limit I).canon s y = x) ∧
        (∀ x : (FY.limit I).obj.carrier, ∃ (s : (FY.system I).ι) (y : (FY.obj s.1.card.pred).carrier),
          (FY.limit I).canon s y = x) := by
  obtain ⟨FX, FY, -, -, -, -, -, -, -, hiso⟩ := infra_83_pairMS2_template P Pr
  exact ⟨FX, FY, hiso, fun I _ _ => ⟨fun x => (FX.limit I).joint x,
    fun x => (FY.limit I).joint x⟩⟩

/-- **`Y_k ≅ F(Z_k)` sends coordinates to skeleton points**: the `τ`-isomorphism of the
`Y`-piece onto `F(Z_k)` maps the hull element of the `a`-th `Z`-coordinate to the skeleton
point of an injectively chosen `z a ∈ Z_k`. -/
theorem infra_83_pairMS2_Y_pieces_coord (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) :
    ∃ (c : (m : ℕ) → 0 < m → Hull83.TpColorB (LS83.pairLangM3 P.E Pr.n) 3 m)
      (hc : ∀ (n : ℕ) (κ : Cardinal.{u}),
        Hull83.Joint (Hull83.TpSampleB (fun N _ => pairMAdmittedS2 P.E Pr.n N) 3) n c κ),
      (∀ {m m' : ℕ} (hm' : 0 < m') (hm : 0 < m) (f : Fin m' ↪o Fin m),
        c m' hm' = Hull83.tpResB 3 f (c m hm)) ∧
      ∀ k : ℕ,
        ∃ (Z : Type u) (_ : LinearOrder Z) (_ : Nonempty Z) (H : Set Z) (_ : Nonempty H)
          (ε : (Hull83.subHullModel (psiM P.E Pr.n)
            ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K)))
            ((Hull83.witB hc k).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc))).carrier ↪[K.τ]
            (P.E.obj H).carrier) (zH : Fin (k + 1) → H),
          Function.Bijective ε ∧ Function.Injective zH ∧
          ∀ x a, Hull83.subHullEmb (psiM P.E Pr.n)
              ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K)))
              ((Hull83.witB hc k).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc)) x =
              (Hull83.witB hc k).v (a, 1) →
            ε x = P.E.skeleton (zH a) := by
  obtain ⟨c, hc, hcoh, hθ, hρ, -⟩ := infra_83_pairMS2_coherent_colors P Pr
  refine ⟨c, hc, hcoh, fun k => ?_⟩
  obtain ⟨Z, Jp, i1, i2, i3, i4, e₀, g, hY, hch, hcy, hXY, hτf, hτr, -⟩ := (Hull83.witB hc k).mem.2
  have hv : ∀ p : Fin (k + 1) × Fin 2,
      g (((Hull83.witB hc k).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc)) p) ∈
        Set.range e₀ := by
    rintro ⟨a, b⟩
    fin_cases b
    · exact hXY _ ((thetaM_zero _ _ _).1 (Hull83.witB_realize hc hθ k a 0))
    · obtain ⟨z, hz⟩ := (hcy _).1 ((thetaM_one _ _ _).1 (Hull83.witB_realize hc hθ k a 1))
      exact ⟨_, hz⟩
  have hpt : ∀ a : Fin (k + 1), ∃ z, e₀ (P.E.skeleton z) = g ((Hull83.witB hc k).v (a, 1)) :=
    fun a => (hcy _).1 ((thetaM_one _ _ _).1 (Hull83.witB_realize hc hθ k a 1))
  choose z hz using hpt
  obtain ⟨T, hne, hset⟩ := yHull_eq_chart P.E Pr.n e₀ g hY hch
    ((Hull83.witB hc k).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc)) hv (0, 1) (z 0) (hz 0)
  let f := (sampleEmb P.E Pr.n g hτf hτr).comp
    (Hull83.subHullEmb (psiM P.E Pr.n)
      ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K)))
      ((Hull83.witB hc k).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc)))
  let h := e₀.comp (P.E.map (OrderEmbedding.subtype (fun z => z ∈ Lab83.chartT e₀ T)))
  have hrange : Set.range f = Set.range h := by
    have h2 : Set.range h =
        Set.range (e₀ ∘ P.E.map (OrderEmbedding.subtype (fun z => z ∈ Lab83.chartT e₀ T))) :=
      rfl
    rw [h2, ← hset]
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, ⟨x, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, rfl⟩
  obtain ⟨ε, hbij, hε⟩ := emb_equiv_of_range f h hrange
  have hmem : ∀ a : Fin (k + 1), z a ∈ Lab83.chartT e₀ T := fun a => by
    have h1 : e₀ (P.E.skeleton (z a)) ∈ Set.range h := by
      rw [← hrange, hz a]
      exact ⟨Quotient.mk _ (Term.var (a, 1)), rfl⟩
    obtain ⟨y, hy⟩ := h1
    have hy' : P.E.map (OrderEmbedding.subtype (fun z => z ∈ Lab83.chartT e₀ T)) y =
        P.E.skeleton (z a) := e₀.injective hy
    obtain ⟨w, hw⟩ := Lab83.skeleton_mem_range (E := P.E)
      (OrderEmbedding.subtype (fun z => z ∈ Lab83.chartT e₀ T)) ⟨y, hy'⟩
    exact hw ▸ w.2
  refine ⟨Z, i1, i2, _, hne, ε, fun a => ⟨z a, hmem a⟩, hbij, ?_, ?_⟩
  · intro a b hab
    have h2 : z a = z b := congrArg Subtype.val hab
    have h3 := (hz a).symm.trans ((congrArg (fun w => e₀ (P.E.skeleton w)) h2).trans (hz b))
    exact (Hull83.witB hc k).inj 1 (g.injective h3)
  · intro x a hx
    apply (P.E.map (OrderEmbedding.subtype (fun z => z ∈ Lab83.chartT e₀ T))).injective
    apply e₀.injective
    have h4 : h (ε x) = f x := hε x
    refine h4.trans ?_
    rw [P.E.skeleton_natural]
    exact (congrArg g hx).trans (hz a).symm

/-- The coordinate chart of one `Y`-piece, for given colors recording `thetaM`. -/
theorem pairMS2_Y_coord_of (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme)
    {c : (m : ℕ) → 0 < m → Hull83.TpColorB (LS83.pairLangM3 P.E Pr.n) 3 m}
    (hc : ∀ (n : ℕ) (κ : Cardinal.{u}),
        Hull83.Joint (Hull83.TpSampleB (fun N _ => pairMAdmittedS2 P.E Pr.n N) 3) n c κ)
    (hθ : ∀ (m : ℕ) (hm : 0 < m) (a : Fin m) (i : Fin 3),
        (thetaM P.E Pr.n i).relabel (fun _ => (a, i)) ∈ c m hm)
    (hρ : ∀ (m : ℕ) (hm : 0 < m) (a b : Fin m), a < b → ∀ i : Fin 3,
        (rhoM P.E Pr.n i).relabel ![(a, i), (b, i)] ∈ c m hm) (k : ℕ) :
        ∃ (Z : Type u) (_ : LinearOrder Z) (_ : Nonempty Z) (H : Set Z) (_ : Nonempty H)
          (ε : (Hull83.subHullModel (psiM P.E Pr.n)
            ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K)))
            ((Hull83.witB hc k).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc))).carrier ↪[K.τ]
            (P.E.obj H).carrier) (zH : Fin (k + 1) → H),
          Function.Bijective ε ∧ Function.Injective zH ∧ StrictMono zH ∧
          (∀ x a, Hull83.subHullEmb (psiM P.E Pr.n)
              ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K)))
              ((Hull83.witB hc k).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc)) x =
              (Hull83.witB hc k).v (a, 1) →
            ε x = P.E.skeleton (zH a)) ∧
          (∀ x, (∃ p, ε x = P.E.skeleton p) ↔ chartYM (N := (Hull83.witB hc k).M) P.E Pr.n (Hull83.subHullEmb (psiM P.E Pr.n)
              ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K)))
              ((Hull83.witB hc k).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc)) x : (Hull83.witB hc k).M)) ∧
          (∀ x x' p p', ε x = P.E.skeleton p → ε x' = P.E.skeleton p' →
            (p < p' ↔ chartLtYM (N := (Hull83.witB hc k).M) P.E Pr.n (Hull83.subHullEmb (psiM P.E Pr.n)
              ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K)))
              ((Hull83.witB hc k).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc)) x : (Hull83.witB hc k).M) (Hull83.subHullEmb (psiM P.E Pr.n)
              ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K)))
              ((Hull83.witB hc k).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc)) x' : (Hull83.witB hc k).M))) ∧
          ∀ {m} (a : (Lab83.labLang P.E).Functions m) (xs : Fin m → (Hull83.subHullModel (psiM P.E Pr.n)
            ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K)))
            ((Hull83.witB hc k).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc))).carrier) (x : (Hull83.subHullModel (psiM P.E Pr.n)
            ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K)))
            ((Hull83.witB hc k).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc))).carrier),
            (Hull83.subHullEmb (psiM P.E Pr.n)
              ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K)))
              ((Hull83.witB hc k).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc)) x : (Hull83.witB hc k).M) = yFun (N := (Hull83.witB hc k).M) P.E Pr.n (Sum.inr (Sum.inl (Sum.inl a)))
              (fun i => (Hull83.subHullEmb (psiM P.E Pr.n)
              ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K)))
              ((Hull83.witB hc k).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc)) (xs i) : (Hull83.witB hc k).M)) →
            ε x = Lab83.labFun a (fun i => ε (xs i)) := by
  obtain ⟨Z, Jp, i1, i2, i3, i4, e₀, g, hY, hch, hcy, hXY, hτf, hτr, hlt, hlab, -⟩ := (Hull83.witB hc k).mem.2
  have hv : ∀ p : Fin (k + 1) × Fin 2,
      g (((Hull83.witB hc k).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc)) p) ∈
        Set.range e₀ := by
    rintro ⟨a, b⟩
    fin_cases b
    · exact hXY _ ((thetaM_zero _ _ _).1 (Hull83.witB_realize hc hθ k a 0))
    · obtain ⟨z, hz⟩ := (hcy _).1 ((thetaM_one _ _ _).1 (Hull83.witB_realize hc hθ k a 1))
      exact ⟨_, hz⟩
  have hpt : ∀ a : Fin (k + 1), ∃ z, e₀ (P.E.skeleton z) = g ((Hull83.witB hc k).v (a, 1)) :=
    fun a => (hcy _).1 ((thetaM_one _ _ _).1 (Hull83.witB_realize hc hθ k a 1))
  choose z hz using hpt
  obtain ⟨T, hne, hset⟩ := yHull_eq_chart P.E Pr.n e₀ g hY hch
    ((Hull83.witB hc k).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc)) hv (0, 1) (z 0) (hz 0)
  let f := (sampleEmb P.E Pr.n g hτf hτr).comp
    (Hull83.subHullEmb (psiM P.E Pr.n)
      ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K)))
      ((Hull83.witB hc k).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc)))
  let h := e₀.comp (P.E.map (OrderEmbedding.subtype (fun z => z ∈ Lab83.chartT e₀ T)))
  have hrange : Set.range f = Set.range h := by
    have h2 : Set.range h =
        Set.range (e₀ ∘ P.E.map (OrderEmbedding.subtype (fun z => z ∈ Lab83.chartT e₀ T))) :=
      rfl
    rw [h2, ← hset]
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, ⟨x, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, rfl⟩
  obtain ⟨ε, hbij, hε⟩ := emb_equiv_of_range f h hrange
  have hmem : ∀ a : Fin (k + 1), z a ∈ Lab83.chartT e₀ T := fun a => by
    have h1 : e₀ (P.E.skeleton (z a)) ∈ Set.range h := by
      rw [← hrange, hz a]
      exact ⟨Quotient.mk _ (Term.var (a, 1)), rfl⟩
    obtain ⟨y, hy⟩ := h1
    have hy' : P.E.map (OrderEmbedding.subtype (fun z => z ∈ Lab83.chartT e₀ T)) y =
        P.E.skeleton (z a) := e₀.injective hy
    obtain ⟨w, hw⟩ := Lab83.skeleton_mem_range (E := P.E)
      (OrderEmbedding.subtype (fun z => z ∈ Lab83.chartT e₀ T)) ⟨y, hy'⟩
    exact hw ▸ w.2
  refine ⟨Z, i1, i2, _, hne, ε, fun a => ⟨z a, hmem a⟩, hbij, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    have h2 : z a = z b := congrArg Subtype.val hab
    have h3 := (hz a).symm.trans ((congrArg (fun w => e₀ (P.E.skeleton w)) h2).trans (hz b))
    exact (Hull83.witB hc k).inj 1 (g.injective h3)
  · intro a b hab
    obtain ⟨z1, z2, h12, h1, h2⟩ := (hlt _ _).1
      ((rhoM_one _ _ _ _).1 (Hull83.witB_realize2 hc hρ k hab 1))
    have e1 : z1 = z a := P.E.skeleton.injective (e₀.injective (h1.trans (hz a).symm))
    have e2 : z2 = z b := P.E.skeleton.injective (e₀.injective (h2.trans (hz b).symm))
    show z a < z b
    rw [← e1, ← e2]
    exact h12
  · intro x a hx
    apply (P.E.map (OrderEmbedding.subtype (fun z => z ∈ Lab83.chartT e₀ T))).injective
    apply e₀.injective
    have h4 : h (ε x) = f x := hε x
    refine h4.trans ?_
    rw [P.E.skeleton_natural]
    exact (congrArg g hx).trans (hz a).symm
  · intro x
    constructor
    · rintro ⟨p, hp⟩
      have h1 : e₀ (P.E.map (OrderEmbedding.subtype (fun z => z ∈ Lab83.chartT e₀ T)) (ε x)) = g (Hull83.subHullEmb (psiM P.E Pr.n)
              ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K)))
              ((Hull83.witB hc k).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc)) x : (Hull83.witB hc k).M) := hε x
      rw [hp, P.E.skeleton_natural] at h1
      exact (hcy _).2 ⟨p.1, h1⟩
    · intro hx
      obtain ⟨z0, hz0⟩ := (hcy _).1 hx
      have h1 : e₀ (P.E.skeleton z0) ∈ Set.range h := by
        rw [← hrange, hz0]
        exact ⟨x, rfl⟩
      obtain ⟨y, hy⟩ := h1
      have hy' : P.E.map (OrderEmbedding.subtype (fun z => z ∈ Lab83.chartT e₀ T)) y = P.E.skeleton z0 := e₀.injective hy
      obtain ⟨w, hw⟩ := Lab83.skeleton_mem_range (E := P.E) (OrderEmbedding.subtype (fun z => z ∈ Lab83.chartT e₀ T)) ⟨y, hy'⟩
      refine ⟨w, (P.E.map (OrderEmbedding.subtype (fun z => z ∈ Lab83.chartT e₀ T))).injective (e₀.injective ?_)⟩
      refine (show h (ε x) = f x from hε x).trans ?_
      rw [P.E.skeleton_natural, hw]
      exact hz0.symm
  · intro x x' p p' hp hp'
    have h1 : e₀ (P.E.map (OrderEmbedding.subtype (fun z => z ∈ Lab83.chartT e₀ T)) (ε x)) = g (Hull83.subHullEmb (psiM P.E Pr.n)
              ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K)))
              ((Hull83.witB hc k).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc)) x : (Hull83.witB hc k).M) := hε x
    rw [hp, P.E.skeleton_natural] at h1
    have h2 : e₀ (P.E.map (OrderEmbedding.subtype (fun z => z ∈ Lab83.chartT e₀ T)) (ε x')) = g (Hull83.subHullEmb (psiM P.E Pr.n)
              ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K)))
              ((Hull83.witB hc k).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc)) x' : (Hull83.witB hc k).M) := hε x'
    rw [hp', P.E.skeleton_natural] at h2
    constructor
    · intro hpp
      exact (hlt _ _).2 ⟨p.1, p'.1, hpp, h1, h2⟩
    · intro hl
      obtain ⟨z1, z2, h12, e1, e2⟩ := (hlt _ _).1 hl
      have f1 : z1 = p.1 := P.E.skeleton.injective (e₀.injective (e1.trans h1.symm))
      have f2 : z2 = p'.1 := P.E.skeleton.injective (e₀.injective (e2.trans h2.symm))
      show p.1 < p'.1
      rw [← f1, ← f2]
      exact h12
  · intro m a xs x hx
    have hmemz : ∀ i, g (Hull83.subHullEmb (psiM P.E Pr.n)
              ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K)))
              ((Hull83.witB hc k).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc)) (xs i) : (Hull83.witB hc k).M) = e₀ (P.E.map (OrderEmbedding.subtype (fun z => z ∈ Lab83.chartT e₀ T)) (ε (xs i))) :=
      fun i => (hε (xs i)).symm
    apply (P.E.map (OrderEmbedding.subtype (fun z => z ∈ Lab83.chartT e₀ T))).injective
    apply e₀.injective
    rw [← Lab83.labFun_map]
    refine (show h (ε x) = f x from hε x).trans ?_
    exact (congrArg g hx).trans (hlab a _ _ hmemz)

structure PieceChart (E : OrderPresentation K) (A : Model K.τ) (k : ℕ) where
  J : Type u
  [lo : LinearOrder J]
  [ne : Nonempty J]
  H : Set J
  [hne : Nonempty H]
  ε : A.carrier ↪[K.τ] (E.obj H).carrier
  bij : Function.Bijective ε
  j : Fin (k + 1) → H
  inj : Function.Injective j
  mono : StrictMono j

attribute [instance] PieceChart.lo PieceChart.ne PieceChart.hne

/-- **Coherent coordinate charts of the `Y`-pieces** (`Z`-coordinates). -/
theorem infra_83_pairMS2_Y_charts_coherent (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) :
    ∃ (c : (m : ℕ) → 0 < m → Hull83.TpColorB (LS83.pairLangM3 P.E Pr.n) 3 m)
      (hc : ∀ (n : ℕ) (κ : Cardinal.{u}),
        Hull83.Joint (Hull83.TpSampleB (fun N _ => pairMAdmittedS2 P.E Pr.n N) 3) n c κ)
      (hcoh : ∀ {m m' : ℕ} (hm' : 0 < m') (hm : 0 < m) (f : Fin m' ↪o Fin m),
        c m' hm' = Hull83.tpResB 3 f (c m hm))
      (hYs : Hull83.SubHullStrong (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K)))
        (fun N _ => pairMAdmittedS2 P.E Pr.n N))
      (ch : ∀ k, PieceChart P.E ((Hull83.subLangPieces (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))) hc hcoh
        (fun i : Fin 2 => i.castSucc) hYs).obj k) k),
      ∀ {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) x (a : Fin (k + 1)),
        Hull83.subHullEmb (psiM P.E Pr.n)
          ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K)))
          ((Hull83.witB hc k).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc)) x =
          (Hull83.witB hc k).v (a, 1) →
        (ch k).ε x = P.E.skeleton ((ch k).j a) ∧
        (ch l).ε ((Hull83.subLangPieces (psiM P.E Pr.n)
          ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))) hc hcoh
          (fun i : Fin 2 => i.castSucc) hYs).map e x) = P.E.skeleton ((ch l).j (e a)) := by
  obtain ⟨c, hc, hcoh, hθ, hρ, -⟩ := infra_83_pairMS2_coherent_colors P Pr
  have hYs : Hull83.SubHullStrong (psiM P.E Pr.n)
      ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K)))
      (fun N _ => pairMAdmittedS2 P.E Pr.n N) :=
    fun M _ hM => pairM_subHullStrongY P.E Pr.n M hM.1.1
  have hk := fun k => pairMS2_Y_coord_of P Pr hc hθ hρ k
  choose Z lo ne H hne ε zH hb hi hmo hcoord using hk
  refine ⟨c, hc, hcoh, hYs, fun k =>
    { J := Z k, lo := lo k, ne := ne k, H := H k, hne := hne k, ε := ε k, bij := hb k,
      j := zH k, inj := hi k, mono := hmo k }, fun {k l} e x a hx => ⟨(hcoord k).1 x a hx, ?_⟩⟩
  exact (hcoord l).1 _ (e a)
    (Hull83.subLangPieces_coord _ _ hc hcoh _ hYs e x a 1 hx)

/-- **Transported piece maps of the `Y`-charts form a functor**: with
`θ_e := ε_l ∘ F_Y(e) ∘ ε_k⁻¹ : F(H_k) → F(H_l)`, each `θ_e` is injective and sends the skeleton
point of `j_k a` to that of `j_l (e a)`, `θ_id = id`, and `θ_{e ≫ f} = θ_f ∘ θ_e`; each
`θ_e` is a strong `τ`-embedding. -/
theorem infra_83_pairMS2_Y_chart_maps (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) :
    ∃ (c : (m : ℕ) → 0 < m → Hull83.TpColorB (LS83.pairLangM3 P.E Pr.n) 3 m)
      (hc : ∀ (n : ℕ) (κ : Cardinal.{u}),
        Hull83.Joint (Hull83.TpSampleB (fun N _ => pairMAdmittedS2 P.E Pr.n N) 3) n c κ)
      (hcoh : ∀ {m m' : ℕ} (hm' : 0 < m') (hm : 0 < m) (f : Fin m' ↪o Fin m),
        c m' hm' = Hull83.tpResB 3 f (c m hm))
      (hXs : Hull83.SubHullStrong (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K)))
        (fun N _ => pairMAdmittedS2 P.E Pr.n N))
      (ch : ∀ k, PieceChart P.E ((Hull83.subLangPieces (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))) hc hcoh
        (fun i : Fin 2 => i.castSucc) hXs).obj k) k)
      (θ : ∀ {k l : ℕ}, (Fin (k + 1) ↪o Fin (l + 1)) →
        (P.E.obj (ch k).H).carrier ↪[K.τ] (P.E.obj (ch l).H).carrier),
      (∀ {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)), Function.Injective (θ e)) ∧
      (∀ {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)), K.Strong (θ e)) ∧
      (∀ {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) x,
        θ e ((ch k).ε x) = (ch l).ε ((Hull83.subLangPieces (psiM P.E Pr.n)
          ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))) hc hcoh
          (fun i : Fin 2 => i.castSucc) hXs).map e x)) ∧
      (∀ {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (a : Fin (k + 1)),
        θ e (P.E.skeleton ((ch k).j a)) = P.E.skeleton ((ch l).j (e a))) ∧
      (∀ (k : ℕ) (y : (P.E.obj (ch k).H).carrier), θ (idEmb (α := Fin (k + 1))) y = y) ∧
      ∀ {k l m : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (f : Fin (l + 1) ↪o Fin (m + 1))
        (y : (P.E.obj (ch k).H).carrier), θ (e.trans f) y = θ f (θ e y) := by
  obtain ⟨c, hc, hcoh, hXs, ch, hch⟩ := infra_83_pairMS2_Y_charts_coherent P Pr
  let FX := Hull83.subLangPieces (psiM P.E Pr.n)
    ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))) hc hcoh
    (fun i : Fin 2 => i.castSucc) hXs
  let eq : ∀ k, (FX.obj k).carrier ≃[K.τ] (P.E.obj (ch k).H).carrier := fun k =>
    embeddingEquivOfSurjective (ch k).ε (ch k).bij.2
  let inv : ∀ k, (P.E.obj (ch k).H).carrier ↪[K.τ] (FX.obj k).carrier := fun k =>
    (eq k).symm.toEmbedding
  have hinvR : ∀ k y, (ch k).ε (inv k y) = y := fun k y => (eq k).apply_symm_apply y
  have hεs : ∀ k, K.Strong (ch k).ε := fun k => strong_of_equiv K (eq k) (FX.mem k)
  have hinvs : ∀ k, K.Strong (inv k) := fun k => strong_of_equiv K (eq k).symm
    (K.strong_mem_dom _ (P.E.map_strong (OrderIso.refl (ch k).H).toOrderEmbedding))
  have hinvL : ∀ k x, inv k ((ch k).ε x) = x := fun k x => (ch k).bij.1 (hinvR k _)
  refine ⟨c, hc, hcoh, hXs, ch, fun {k l} e => (ch l).ε.comp ((FX.map e).comp (inv k)),
    fun {k l} e y y' h => ?_,
    fun {k l} e => K.strong_trans _ _ (K.strong_trans _ _ (hinvs k) (FX.strong e)) (hεs l),
    fun {k l} e x => by
      show (ch l).ε (FX.map e (inv k ((ch k).ε x))) = _
      rw [hinvL],
    fun {k l} e a => ?_, fun k y => ?_, fun {k l m} e f y => ?_⟩
  · have := FX.map e |>.injective ((ch l).bij.1 h)
    exact (hinvR k y).symm.trans ((congrArg (ch k).ε this).trans (hinvR k y'))
  · obtain ⟨x, hx⟩ := (ch k).bij.2 (P.E.skeleton ((ch k).j a))
    have hcx : Hull83.subHullEmb (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K)))
        ((Hull83.witB hc k).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc))
        (@Quotient.mk _ (@Hull83.hullSetoid _ _ ((psiM P.E Pr.n).reduct _) _
          ((Hull83.witB hc k).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc))) (Term.var (a, 1))) =
        (Hull83.witB hc k).v (a, 1) := rfl
    have h1 := (hch e _ a hcx).1
    show (ch l).ε (FX.map e (inv k _)) = _
    rw [← h1]; erw [hinvL]
    exact (hch e _ a hcx).2
  · show (ch k).ε (FX.map _ (inv k y)) = y
    rw [FX.map_refl]
    exact hinvR k y
  · show (ch m).ε (FX.map (e.trans f) (inv k y)) =
      (ch m).ε (FX.map f (inv l ((ch l).ε (FX.map e (inv k y)))))
    rw [hinvL, FX.map_trans]
    rfl

/-- **The `Y`-pieces are naturally isomorphic to chart pieces `k ↦ F(H_k)`**: a piece functor
`F_Y^c` with values `F(H_k)` and a strong natural `PiecesHom F_Y → F_Y^c` that is bijective in
every arity (componentwise the charts `ε_k`); hence the induced maps of EM values
`F_Y(I) → F_Y^c(I)` are strong and bijective. -/
theorem infra_83_pairMS2_Y_chart_pieces (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) :
    ∃ (c : (m : ℕ) → 0 < m → Hull83.TpColorB (LS83.pairLangM3 P.E Pr.n) 3 m)
      (hc : ∀ (n : ℕ) (κ : Cardinal.{u}),
        Hull83.Joint (Hull83.TpSampleB (fun N _ => pairMAdmittedS2 P.E Pr.n N) 3) n c κ)
      (hcoh : ∀ {m m' : ℕ} (hm' : 0 < m') (hm : 0 < m) (f : Fin m' ↪o Fin m),
        c m' hm' = Hull83.tpResB 3 f (c m hm))
      (hXs : Hull83.SubHullStrong (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K)))
        (fun N _ => pairMAdmittedS2 P.E Pr.n N))
      (ch : ∀ k, PieceChart P.E ((Hull83.subLangPieces (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))) hc hcoh
        (fun i : Fin 2 => i.castSucc) hXs).obj k) k)
      (FXc : EM83.FinPieces K)
      (η : EM83.PiecesHom (Hull83.subLangPieces (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))) hc hcoh
        (fun i : Fin 2 => i.castSucc) hXs) FXc),
      (∀ k, FXc.obj k = P.E.obj (ch k).H) ∧ (∀ k, Function.Bijective (η.app k)) ∧
      ∀ (I : Type u) [LinearOrder I] [Nonempty I],
        Function.Bijective (η.limMap I) ∧ K.Strong (η.limMap I) := by
  obtain ⟨c, hc, hcoh, hXs, ch, θ, -, hs, hnat, -, hid, hcomp⟩ :=
    infra_83_pairMS2_Y_chart_maps P Pr
  let FXc : EM83.FinPieces K :=
    { obj := fun k => P.E.obj (ch k).H
      mem := fun k => K.strong_mem_dom _ (P.E.map_strong (OrderIso.refl (ch k).H).toOrderEmbedding)
      map := fun e => θ e
      map_refl := fun k => by ext y; exact hid k y
      map_trans := fun e f => by ext y; exact hcomp e f y
      strong := fun e => hs e }
  refine ⟨c, hc, hcoh, hXs, ch, FXc,
    { app := fun k => (ch k).ε
      strong := fun k => strong_of_equiv K (embeddingEquivOfSurjective (ch k).ε (ch k).bij.2)
        ((Hull83.subLangPieces _ _ hc hcoh _ hXs).mem k)
      natural := fun e => by ext x; exact (hnat e x).symm }, fun _ => rfl, fun k => (ch k).bij,
    fun I _ _ => ⟨EM83.PiecesHom.limMap_bijective _ I (fun k => (ch k).bij.2),
      EM83.PiecesHom.limMap_strong _ I⟩⟩

/-- Parametric form of `infra_83_pairMS2_Y_chart_natural`: for any coherent colors `c` (with the `θ`/`ρ` facts) and
any `hXs`. -/
theorem infra_83_pairMS2_Y_chart_natural_c (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme)
    (c : (m : ℕ) → 0 < m → Hull83.TpColorB (LS83.pairLangM3 P.E Pr.n) 3 m)
      (hc : ∀ (n : ℕ) (κ : Cardinal.{u}),
        Hull83.Joint (Hull83.TpSampleB (fun N _ => pairMAdmittedS2 P.E Pr.n N) 3) n c κ)
      (hcoh : ∀ {m m' : ℕ} (hm' : 0 < m') (hm : 0 < m) (f : Fin m' ↪o Fin m),
        c m' hm' = Hull83.tpResB 3 f (c m hm))
      (hθ : ∀ (m : ℕ) (hm : 0 < m) (a : Fin m) (i : Fin 3),
        (thetaM P.E Pr.n i).relabel (fun _ => (a, i)) ∈ c m hm)
      (hρ : ∀ (m : ℕ) (hm : 0 < m) (a b : Fin m), a < b → ∀ i : Fin 3,
        (rhoM P.E Pr.n i).relabel ![(a, i), (b, i)] ∈ c m hm)
      (hXs : Hull83.SubHullStrong (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))) (fun N _ => pairMAdmittedS2 P.E Pr.n N)) :
    ∃ (ch : ∀ k, PieceChart P.E ((Hull83.subLangPieces (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))) hc hcoh (fun i : Fin 2 => i.castSucc) hXs).obj k) k),
      (∀ k (a : Fin (k + 1)), (ch k).ε (Quotient.mk _ (Term.var (a, (1 : Fin 2))) : ((Hull83.subLangPieces (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))) hc hcoh (fun i : Fin 2 => i.castSucc) hXs).obj k).carrier) = P.E.skeleton ((ch k).j a) ∧
        ∀ {l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)),
          (ch l).ε ((Hull83.subLangPieces (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))) hc hcoh (fun i : Fin 2 => i.castSucc) hXs).map e (Quotient.mk _ (Term.var (a, (1 : Fin 2))) : ((Hull83.subLangPieces (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))) hc hcoh (fun i : Fin 2 => i.castSucc) hXs).obj k).carrier)) = P.E.skeleton ((ch l).j (e a))) ∧
      ∀ {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)), ∃ h : (ch k).H ↪o (ch l).H,
        ∀ x, (ch l).ε ((Hull83.subLangPieces (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))) hc hcoh (fun i : Fin 2 => i.castSucc) hXs).map e x) = P.E.map h ((ch k).ε x) := by
  have hXs : Hull83.SubHullStrong (psiM P.E Pr.n)
      ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))) (fun N _ => pairMAdmittedS2 P.E Pr.n N) :=
    fun M _ hM => pairM_subHullStrongY P.E Pr.n M hM.1.1
  have hk := fun k => pairMS2_Y_coord_of P Pr hc hθ hρ k
  choose J lo ne H hne ε jH hb hi hmo hcoord hsk hord hlb using hk
  have hX1 : ∀ {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) x,
      chartYM (N := (Hull83.witB hc k).M) P.E Pr.n (Hull83.subHullEmb (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K)))
        ((Hull83.witB hc k).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc)) x :
        (Hull83.witB hc k).M) ↔
      chartYM (N := (Hull83.witB hc l).M) P.E Pr.n (Hull83.subHullEmb (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K)))
        ((Hull83.witB hc l).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc)) ((Hull83.subLangPieces (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))) hc hcoh (fun i : Fin 2 => i.castSucc) hXs).map e x) :
        (Hull83.witB hc l).M) := by
    intro k l e x
    have h := Hull83.subLangPieces_rel _ _ hc hcoh _ hXs e
      (Sum.inr (Sum.inl ⟨⟨1⟩, rfl⟩) : (LS83.pairLangM3 P.E Pr.n).Relations 1) ![x]
    unfold chartYM
    refine (iff_of_eq (congrArg _ (funext fun i => ?_))).trans (h.trans
      (iff_of_eq (congrArg _ (funext fun i => ?_))))
    · fin_cases i; rfl
    · fin_cases i; rfl
  have hX2 : ∀ {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) x x',
      chartLtYM (N := (Hull83.witB hc k).M) P.E Pr.n (Hull83.subHullEmb (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K)))
        ((Hull83.witB hc k).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc)) x :
        (Hull83.witB hc k).M) (Hull83.subHullEmb (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K)))
        ((Hull83.witB hc k).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc)) x' :
        (Hull83.witB hc k).M) ↔
      chartLtYM (N := (Hull83.witB hc l).M) P.E Pr.n (Hull83.subHullEmb (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K)))
        ((Hull83.witB hc l).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc)) ((Hull83.subLangPieces (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))) hc hcoh (fun i : Fin 2 => i.castSucc) hXs).map e x) :
        (Hull83.witB hc l).M)
        (Hull83.subHullEmb (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K)))
        ((Hull83.witB hc l).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc)) ((Hull83.subLangPieces (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))) hc hcoh (fun i : Fin 2 => i.castSucc) hXs).map e x') :
        (Hull83.witB hc l).M) := by
    intro k l e x x'
    have h := Hull83.subLangPieces_rel _ _ hc hcoh _ hXs e
      (Sum.inr (Sum.inr ⟨⟨1⟩, rfl⟩) : (LS83.pairLangM3 P.E Pr.n).Relations 2) ![x, x']
    unfold chartLtYM
    refine (iff_of_eq (congrArg _ (funext fun i => ?_))).trans (h.trans
      (iff_of_eq (congrArg _ (funext fun i => ?_))))
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl
  refine ⟨fun k =>
    { J := J k, lo := lo k, ne := ne k, H := H k, hne := hne k, ε := ε k, bij := hb k,
      j := jH k, inj := hi k, mono := hmo k },
    fun k a => ⟨hcoord k _ a rfl, fun {l} e =>
      hcoord l _ (e a) (Hull83.subLangPieces_coord _ _ hc hcoh _ hXs e _ a 1 rfl)⟩,
    fun {k l} e => ?_⟩
  have hx : ∀ p : H k, ∃ x, ε k x = P.E.skeleton p := fun p => (hb k).2 _
  choose xp hxp using hx
  have hq : ∀ p : H k, ∃ q : H l, ε l ((Hull83.subLangPieces (psiM P.E Pr.n)
          ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))) hc hcoh (fun i : Fin 2 => i.castSucc) hXs).map e (xp p)) =
      P.E.skeleton q := fun p => (hsk l _).2 ((hX1 e _).1 ((hsk k _).1 ⟨p, hxp p⟩))
  choose q hq using hq
  have hmono : StrictMono q := fun p p' hpp =>
    ((hord k _ _ p p' (hxp p) (hxp p')).trans ((hX2 e _ _).trans
      (hord l _ _ _ _ (hq p) (hq p')).symm)).1 hpp
  refine ⟨OrderEmbedding.ofStrictMono q hmono, fun x => ?_⟩
  obtain ⟨m, a, p, hp, hy⟩ := Lab83.exists_label_value (E := P.E) (ε k x)
  let ψ' := psiM P.E Pr.n
  let x' := @Structure.funMap _ _ (@Hull83.hullStructure _ _ (ψ'.reduct (Hull83.witB hc k).M) _
    ((Hull83.witB hc k).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc))) m
    (Sum.inr (Sum.inl (Sum.inl a))) (fun i => xp (p i))
  have hsh := by
    letI := ψ'.reduct (Hull83.witB hc k).M
    exact (Hull83.hullEmb (L := LS83.pairLangM2 P.E Pr.n)
      ((Hull83.witB hc k).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc))).map_fun
      (Sum.inr (Sum.inl (Sum.inl a))) (fun i => xp (p i))
  have hx' : x' = x := (hb k).1 ((hlb k a (fun i => xp (p i)) x' hsh).trans (by
    simp only [hxp]; exact hy))
  subst hx'
  have hmap := by
    letI := ψ'.reduct (Hull83.witB hc k).M
    letI := ψ'.reduct (Hull83.witB hc l).M
    exact (Hull83.hullMapEmb (L := LS83.pairLangM2 P.E Pr.n)
      (v' := (Hull83.witB hc k).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc))
      (v := (Hull83.witB hc l).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc)) (Prod.map e id)
      (Hull83.tpCode_reduct' ψ' (Hull83.subBundle_tp hc hcoh (fun i : Fin 2 => i.castSucc) e))).map_fun
      (Sum.inr (Sum.inl (Sum.inl a))) (fun i => xp (p i))
  have hsh2 := by
    letI := ψ'.reduct (Hull83.witB hc l).M
    exact (Hull83.hullEmb (L := LS83.pairLangM2 P.E Pr.n)
      ((Hull83.witB hc l).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc))).map_fun
      (Sum.inr (Sum.inl (Sum.inl a))) (fun i => (Hull83.subLangPieces (psiM P.E Pr.n)
          ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))) hc hcoh (fun i : Fin 2 => i.castSucc) hXs).map e (xp (p i)))
  refine (congrArg (ε l) hmap).trans ((hlb l a _ _ hsh2).trans ?_)
  show _ = P.E.map _ (ε k x')
  rw [← hy, ← Lab83.labFun_map]
  congr 1
  funext i
  rw [hq, P.E.skeleton_natural]
  rfl

/-- **`ε_l ∘ F_Y(e) = F(h_e) ∘ ε_k`**: the coherent `Y`-charts identify every piece map with
`F` of an order embedding `h_e : H_k ↪o H_l` of the charts. -/
theorem infra_83_pairMS2_Y_chart_natural (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) :
    ∃ (c : (m : ℕ) → 0 < m → Hull83.TpColorB (LS83.pairLangM3 P.E Pr.n) 3 m)
      (hc : ∀ (n : ℕ) (κ : Cardinal.{u}),
        Hull83.Joint (Hull83.TpSampleB (fun N _ => pairMAdmittedS2 P.E Pr.n N) 3) n c κ)
      (hcoh : ∀ {m m' : ℕ} (hm' : 0 < m') (hm : 0 < m) (f : Fin m' ↪o Fin m),
        c m' hm' = Hull83.tpResB 3 f (c m hm))
      (hXs : Hull83.SubHullStrong (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))) (fun N _ => pairMAdmittedS2 P.E Pr.n N))
      (ch : ∀ k, PieceChart P.E ((Hull83.subLangPieces (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))) hc hcoh (fun i : Fin 2 => i.castSucc) hXs).obj k) k),
      (∀ k (a : Fin (k + 1)), (ch k).ε (Quotient.mk _ (Term.var (a, (1 : Fin 2))) : ((Hull83.subLangPieces (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))) hc hcoh (fun i : Fin 2 => i.castSucc) hXs).obj k).carrier) = P.E.skeleton ((ch k).j a) ∧
        ∀ {l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)),
          (ch l).ε ((Hull83.subLangPieces (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))) hc hcoh (fun i : Fin 2 => i.castSucc) hXs).map e (Quotient.mk _ (Term.var (a, (1 : Fin 2))) : ((Hull83.subLangPieces (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))) hc hcoh (fun i : Fin 2 => i.castSucc) hXs).obj k).carrier)) = P.E.skeleton ((ch l).j (e a))) ∧
      ∀ {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)), ∃ h : (ch k).H ↪o (ch l).H,
        ∀ x, (ch l).ε ((Hull83.subLangPieces (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))) hc hcoh (fun i : Fin 2 => i.castSucc) hXs).map e x) = P.E.map h ((ch k).ε x) := by
  obtain ⟨c, hc, hcoh, hθ, hρ, -⟩ := infra_83_pairMS2_coherent_colors P Pr
  exact ⟨c, hc, hcoh, fun M _ hM => pairM_subHullStrongY P.E Pr.n M hM.1.1, infra_83_pairMS2_Y_chart_natural_c P Pr c hc hcoh hθ hρ (fun M _ hM => pairM_subHullStrongY P.E Pr.n M hM.1.1)⟩

/-- Parametric form of `infra_83_pairMS2_Y_chart_functor`: for any coherent colors `c` (with the `θ`/`ρ` facts) and
any `hXs`. -/
theorem infra_83_pairMS2_Y_chart_functor_c (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme)
    (c : (m : ℕ) → 0 < m → Hull83.TpColorB (LS83.pairLangM3 P.E Pr.n) 3 m)
      (hc : ∀ (n : ℕ) (κ : Cardinal.{u}),
        Hull83.Joint (Hull83.TpSampleB (fun N _ => pairMAdmittedS2 P.E Pr.n N) 3) n c κ)
      (hcoh : ∀ {m m' : ℕ} (hm' : 0 < m') (hm : 0 < m) (f : Fin m' ↪o Fin m),
        c m' hm' = Hull83.tpResB 3 f (c m hm))
      (hθ : ∀ (m : ℕ) (hm : 0 < m) (a : Fin m) (i : Fin 3),
        (thetaM P.E Pr.n i).relabel (fun _ => (a, i)) ∈ c m hm)
      (hρ : ∀ (m : ℕ) (hm : 0 < m) (a b : Fin m), a < b → ∀ i : Fin 3,
        (rhoM P.E Pr.n i).relabel ![(a, i), (b, i)] ∈ c m hm)
      (hXs : Hull83.SubHullStrong (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))) (fun N _ => pairMAdmittedS2 P.E Pr.n N)) :
    ∃ (ch : ∀ k, PieceChart P.E ((Hull83.subLangPieces (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))) hc hcoh (fun i : Fin 2 => i.castSucc) hXs).obj k) k)
      (h : ∀ {k l : ℕ}, (Fin (k + 1) ↪o Fin (l + 1)) → (ch k).H ↪o (ch l).H),
      (∀ k (a : Fin (k + 1)), (ch k).ε (Quotient.mk _ (Term.var (a, (1 : Fin 2))) : ((Hull83.subLangPieces (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))) hc hcoh (fun i : Fin 2 => i.castSucc) hXs).obj k).carrier) = P.E.skeleton ((ch k).j a)) ∧
      (∀ {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) x,
        (ch l).ε ((Hull83.subLangPieces (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))) hc hcoh (fun i : Fin 2 => i.castSucc) hXs).map e x) = P.E.map (h e) ((ch k).ε x)) ∧
      (∀ {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (a : Fin (k + 1)),
        h e ((ch k).j a) = (ch l).j (e a)) ∧
      (∀ k (p : (ch k).H), h (idEmb (α := Fin (k + 1))) p = p) ∧
      ∀ {k l m : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (f : Fin (l + 1) ↪o Fin (m + 1))
        (p : (ch k).H), h (e.trans f) p = h f (h e p) := by
  obtain ⟨ch, hj, hn⟩ := infra_83_pairMS2_Y_chart_natural_c P Pr c hc hcoh hθ hρ hXs
  have hn' : ∀ (k l : ℕ) (e : Fin (k + 1) ↪o Fin (l + 1)), ∃ h : (ch k).H ↪o (ch l).H,
      ∀ x, (ch l).ε ((Hull83.subLangPieces (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))) hc hcoh (fun i : Fin 2 => i.castSucc) hXs).map e x) = P.E.map h ((ch k).ε x) := fun k l e => hn e
  choose h hh using hn'
  have key : ∀ (k l : ℕ) (e : Fin (k + 1) ↪o Fin (l + 1)) (p : (ch k).H) x,
      (ch k).ε x = P.E.skeleton p →
        (ch l).ε ((Hull83.subLangPieces (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))) hc hcoh (fun i : Fin 2 => i.castSucc) hXs).map e x) = P.E.skeleton (h k l e p) := by
    intro k l e p x hx
    rw [hh, hx, P.E.skeleton_natural]
  refine ⟨ch, fun {k l} e => h k l e, fun k a => (hj k a).1, fun {k l} e x => hh k l e x, ?_, ?_, ?_⟩
  · intro k l e a
    exact (P.E.skeleton.injective ((key k l e _ _ (hj k a).1).symm.trans ((hj k a).2 e)))
  · intro k p
    obtain ⟨x, hx⟩ := (ch k).bij.2 (P.E.skeleton p)
    have h1 := key k k idEmb p x hx
    rw [EM83.FinPieces.map_refl, Language.Embedding.refl_apply] at h1
    exact (P.E.skeleton.injective (hx.symm.trans h1)).symm
  · intro k l m e f p
    obtain ⟨x, hx⟩ := (ch k).bij.2 (P.E.skeleton p)
    have h1 := key k m (e.trans f) p x hx
    rw [EM83.FinPieces.map_trans, Language.Embedding.comp_apply] at h1
    have h2 := key l m f (h k l e p) _ (key k l e p x hx)
    exact P.E.skeleton.injective (h1.symm.trans h2)

/-- **The induced chart order embeddings form a functor**: choosing `h_e : H_k ↪o H_l` with
`ε_l ∘ F_Y(e) = F(h_e) ∘ ε_k`, we get `h_id = id` and `h_(e ≫ f) = h_f ∘ h_e`. -/
theorem infra_83_pairMS2_Y_chart_functor (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) :
    ∃ (c : (m : ℕ) → 0 < m → Hull83.TpColorB (LS83.pairLangM3 P.E Pr.n) 3 m)
      (hc : ∀ (n : ℕ) (κ : Cardinal.{u}),
        Hull83.Joint (Hull83.TpSampleB (fun N _ => pairMAdmittedS2 P.E Pr.n N) 3) n c κ)
      (hcoh : ∀ {m m' : ℕ} (hm' : 0 < m') (hm : 0 < m) (f : Fin m' ↪o Fin m),
        c m' hm' = Hull83.tpResB 3 f (c m hm))
      (hXs : Hull83.SubHullStrong (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))) (fun N _ => pairMAdmittedS2 P.E Pr.n N))
      (ch : ∀ k, PieceChart P.E ((Hull83.subLangPieces (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))) hc hcoh (fun i : Fin 2 => i.castSucc) hXs).obj k) k)
      (h : ∀ {k l : ℕ}, (Fin (k + 1) ↪o Fin (l + 1)) → (ch k).H ↪o (ch l).H),
      (∀ k (a : Fin (k + 1)), (ch k).ε (Quotient.mk _ (Term.var (a, (1 : Fin 2))) : ((Hull83.subLangPieces (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))) hc hcoh (fun i : Fin 2 => i.castSucc) hXs).obj k).carrier) = P.E.skeleton ((ch k).j a)) ∧
      (∀ {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) x,
        (ch l).ε ((Hull83.subLangPieces (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))) hc hcoh (fun i : Fin 2 => i.castSucc) hXs).map e x) = P.E.map (h e) ((ch k).ε x)) ∧
      (∀ {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (a : Fin (k + 1)),
        h e ((ch k).j a) = (ch l).j (e a)) ∧
      (∀ k (p : (ch k).H), h (idEmb (α := Fin (k + 1))) p = p) ∧
      ∀ {k l m : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (f : Fin (l + 1) ↪o Fin (m + 1))
        (p : (ch k).H), h (e.trans f) p = h f (h e p) := by
  obtain ⟨c, hc, hcoh, hθ, hρ, -⟩ := infra_83_pairMS2_coherent_colors P Pr
  exact ⟨c, hc, hcoh, fun M _ hM => pairM_subHullStrongY P.E Pr.n M hM.1.1, infra_83_pairMS2_Y_chart_functor_c P Pr c hc hcoh hθ hρ (fun M _ hM => pairM_subHullStrongY P.E Pr.n M hM.1.1)⟩

/-- **`F` along a functor of orders**: given orders `H k` and order embeddings
`h e : H k ↪o H l`, functorial in `e`, the piece functor `k ↦ F(H k)`, `e ↦ F(h e)`. -/
noncomputable def orderPieces83 (E : OrderPresentation K) (H : ℕ → Type u)
    [∀ k, LinearOrder (H k)] [∀ k, Nonempty (H k)]
    (h : ∀ {k l : ℕ}, (Fin (k + 1) ↪o Fin (l + 1)) → H k ↪o H l)
    (hid : ∀ k (p : H k), h (idEmb (α := Fin (k + 1))) p = p)
    (hcomp : ∀ {k l m : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (f : Fin (l + 1) ↪o Fin (m + 1))
      (p : H k), h (e.trans f) p = h f (h e p)) : EM83.FinPieces K where
  obj k := E.obj (H k)
  mem k := K.strong_mem_dom _ (E.map_strong (OrderIso.refl (H k)).toOrderEmbedding)
  map e := E.map (h e)
  map_refl k := by
    have : h (idEmb (α := Fin (k + 1))) = (OrderIso.refl (H k)).toOrderEmbedding := by
      ext p; exact hid k p
    rw [this, E.map_id]
  map_trans e f := by
    have : h (e.trans f) = (h e).trans (h f) := by
      ext p; exact hcomp e f p
    rw [this, E.map_comp]
  strong e := E.map_strong _

/-- Parametric form of `infra_83_pairMS2_Y_F_pieces`: for any coherent colors `c` (with the `θ`/`ρ` facts) and
any `hXs`. -/
theorem infra_83_pairMS2_Y_F_pieces_c (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme)
    (c : (m : ℕ) → 0 < m → Hull83.TpColorB (LS83.pairLangM3 P.E Pr.n) 3 m)
      (hc : ∀ (n : ℕ) (κ : Cardinal.{u}),
        Hull83.Joint (Hull83.TpSampleB (fun N _ => pairMAdmittedS2 P.E Pr.n N) 3) n c κ)
      (hcoh : ∀ {m m' : ℕ} (hm' : 0 < m') (hm : 0 < m) (f : Fin m' ↪o Fin m),
        c m' hm' = Hull83.tpResB 3 f (c m hm))
      (hθ : ∀ (m : ℕ) (hm : 0 < m) (a : Fin m) (i : Fin 3),
        (thetaM P.E Pr.n i).relabel (fun _ => (a, i)) ∈ c m hm)
      (hρ : ∀ (m : ℕ) (hm : 0 < m) (a b : Fin m), a < b → ∀ i : Fin 3,
        (rhoM P.E Pr.n i).relabel ![(a, i), (b, i)] ∈ c m hm)
      (hXs : Hull83.SubHullStrong (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))) (fun N _ => pairMAdmittedS2 P.E Pr.n N)) :
    ∃ (ch : ∀ k, PieceChart P.E ((Hull83.subLangPieces (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))) hc hcoh (fun i : Fin 2 => i.castSucc) hXs).obj k) k)
      (h : ∀ {k l : ℕ}, (Fin (k + 1) ↪o Fin (l + 1)) → (ch k).H ↪o (ch l).H)
      (hid : ∀ k (p : (ch k).H), h (idEmb (α := Fin (k + 1))) p = p)
      (hcomp : ∀ {k l m : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (f : Fin (l + 1) ↪o Fin (m + 1))
        (p : (ch k).H), h (e.trans f) p = h f (h e p))
      (hjc : ∀ {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (a : Fin (k + 1)),
        h e ((ch k).j a) = (ch l).j (e a))
      (η : EM83.PiecesHom (Hull83.subLangPieces (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))) hc hcoh (fun i : Fin 2 => i.castSucc) hXs) (orderPieces83 P.E (fun k => (ch k).H) h hid hcomp)),
      (∀ k (a : Fin (k + 1)), (ch k).ε (Quotient.mk _ (Term.var (a, (1 : Fin 2))) : ((Hull83.subLangPieces (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))) hc hcoh (fun i : Fin 2 => i.castSucc) hXs).obj k).carrier) = P.E.skeleton ((ch k).j a)) ∧
      (∀ k x, η.app k x = (ch k).ε x) ∧ (∀ k, Function.Bijective (η.app k)) ∧
      ∀ (I : Type u) [LinearOrder I] [Nonempty I],
        Function.Bijective (η.limMap I) ∧ K.Strong (η.limMap I) := by
  obtain ⟨ch, h, hv, hnat, hjc, hid, hcomp⟩ := infra_83_pairMS2_Y_chart_functor_c P Pr c hc hcoh hθ hρ hXs
  refine ⟨ch, h, hid, hcomp, hjc,
    { app := fun k => (ch k).ε
      strong := fun k => strong_of_equiv K (embeddingEquivOfSurjective (ch k).ε (ch k).bij.2)
        ((Hull83.subLangPieces _ _ hc hcoh _ hXs).mem k)
      natural := fun e => by ext x; exact hnat e x }, hv, fun _ _ => rfl, fun k => (ch k).bij,
    fun I _ _ => ⟨EM83.PiecesHom.limMap_bijective _ I (fun k => (ch k).bij.2),
      EM83.PiecesHom.limMap_strong _ I⟩⟩

/-- **`F_Y ≅ F ∘ H`**: the `Y`-pieces are naturally isomorphic (componentwise the charts
`ε_k`) to the piece functor `k ↦ F(H_k)`, `e ↦ F(h_e)` of a functor of orders; hence each
`F_Y(I)` is strongly and bijectively identified with the EM value of `F ∘ H` at `I`. -/
theorem infra_83_pairMS2_Y_F_pieces (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) :
    ∃ (c : (m : ℕ) → 0 < m → Hull83.TpColorB (LS83.pairLangM3 P.E Pr.n) 3 m)
      (hc : ∀ (n : ℕ) (κ : Cardinal.{u}),
        Hull83.Joint (Hull83.TpSampleB (fun N _ => pairMAdmittedS2 P.E Pr.n N) 3) n c κ)
      (hcoh : ∀ {m m' : ℕ} (hm' : 0 < m') (hm : 0 < m) (f : Fin m' ↪o Fin m),
        c m' hm' = Hull83.tpResB 3 f (c m hm))
      (hXs : Hull83.SubHullStrong (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))) (fun N _ => pairMAdmittedS2 P.E Pr.n N))
      (ch : ∀ k, PieceChart P.E ((Hull83.subLangPieces (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))) hc hcoh (fun i : Fin 2 => i.castSucc) hXs).obj k) k)
      (h : ∀ {k l : ℕ}, (Fin (k + 1) ↪o Fin (l + 1)) → (ch k).H ↪o (ch l).H)
      (hid : ∀ k (p : (ch k).H), h (idEmb (α := Fin (k + 1))) p = p)
      (hcomp : ∀ {k l m : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (f : Fin (l + 1) ↪o Fin (m + 1))
        (p : (ch k).H), h (e.trans f) p = h f (h e p))
      (hjc : ∀ {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (a : Fin (k + 1)),
        h e ((ch k).j a) = (ch l).j (e a))
      (η : EM83.PiecesHom (Hull83.subLangPieces (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))) hc hcoh (fun i : Fin 2 => i.castSucc) hXs) (orderPieces83 P.E (fun k => (ch k).H) h hid hcomp)),
      (∀ k (a : Fin (k + 1)), (ch k).ε (Quotient.mk _ (Term.var (a, (1 : Fin 2))) : ((Hull83.subLangPieces (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))) hc hcoh (fun i : Fin 2 => i.castSucc) hXs).obj k).carrier) = P.E.skeleton ((ch k).j a)) ∧
      (∀ k x, η.app k x = (ch k).ε x) ∧ (∀ k, Function.Bijective (η.app k)) ∧
      ∀ (I : Type u) [LinearOrder I] [Nonempty I],
        Function.Bijective (η.limMap I) ∧ K.Strong (η.limMap I) := by
  obtain ⟨c, hc, hcoh, hθ, hρ, -⟩ := infra_83_pairMS2_coherent_colors P Pr
  exact ⟨c, hc, hcoh, fun M _ hM => pairM_subHullStrongY P.E Pr.n M hM.1.1, infra_83_pairMS2_Y_F_pieces_c P Pr c hc hcoh hθ hρ (fun M _ hM => pairM_subHullStrongY P.E Pr.n M hM.1.1)⟩

/-- **Natural order embeddings induce piece morphisms**: a family `g k : H k ↪o H' k` natural
in the piece maps (`g l ∘ h e = h' e ∘ g k`) induces a strong natural `PiecesHom` between
`k ↦ F(H k)` and `k ↦ F(H' k)`, componentwise `F(g k)`. -/
noncomputable def orderPieces83Hom (E : OrderPresentation K) {H H' : ℕ → Type u}
    [∀ k, LinearOrder (H k)] [∀ k, Nonempty (H k)] [∀ k, LinearOrder (H' k)] [∀ k, Nonempty (H' k)]
    {h : ∀ {k l : ℕ}, (Fin (k + 1) ↪o Fin (l + 1)) → H k ↪o H l}
    {hid : ∀ k (p : H k), h (idEmb (α := Fin (k + 1))) p = p}
    {hcomp : ∀ {k l m : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (f : Fin (l + 1) ↪o Fin (m + 1))
      (p : H k), h (e.trans f) p = h f (h e p)}
    {h' : ∀ {k l : ℕ}, (Fin (k + 1) ↪o Fin (l + 1)) → H' k ↪o H' l}
    {hid' : ∀ k (p : H' k), h' (idEmb (α := Fin (k + 1))) p = p}
    {hcomp' : ∀ {k l m : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (f : Fin (l + 1) ↪o Fin (m + 1))
      (p : H' k), h' (e.trans f) p = h' f (h' e p)}
    (g : ∀ k, H k ↪o H' k)
    (hg : ∀ {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (p : H k), g l (h e p) = h' e (g k p)) :
    EM83.PiecesHom (orderPieces83 E H h hid hcomp) (orderPieces83 E H' h' hid' hcomp') where
  app k := E.map (g k)
  strong k := E.map_strong _
  natural e := by
    show (E.map (g _)).comp (E.map (h e)) = (E.map (h' e)).comp (E.map (g _))
    rw [← E.map_comp, ← E.map_comp]
    congr 1
    ext p
    exact hg e p

/-- **`F` is faithful on order embeddings**: `F(h₁) = F(h₂)` pointwise forces `h₁ = h₂`. -/
theorem infra_83_map_faithful (E : OrderPresentation K) {A B : Type u} [LinearOrder A]
    [Nonempty A] [LinearOrder B] [Nonempty B] (h₁ h₂ : A ↪o B)
    (h : ∀ x, E.map h₁ x = E.map h₂ x) : h₁ = h₂ := by
  ext p
  apply E.skeleton.injective
  rw [← E.skeleton_natural, ← E.skeleton_natural, h]

/-- `F` of an order isomorphism is surjective. -/
theorem infra_83_map_iso_surjective (E : OrderPresentation K) {A B : Type u} [LinearOrder A]
    [Nonempty A] [LinearOrder B] [Nonempty B] (o : A ≃o B) :
    Function.Surjective (E.map o.toOrderEmbedding) := fun y => by
  refine ⟨E.map o.symm.toOrderEmbedding y, ?_⟩
  have h1 : o.symm.toOrderEmbedding.trans o.toOrderEmbedding = (OrderIso.refl B).toOrderEmbedding := by
    ext b; simp
  rw [← Language.Embedding.comp_apply, ← E.map_comp, h1, E.map_id]
  rfl

/-- **Natural order isomorphisms identify the EM values**: if each `g k` is an order
isomorphism, the induced map of EM values of `k ↦ F(H k)` and `k ↦ F(H' k)` is strong and
bijective at every `I`. -/
theorem infra_83_orderPieces_iso_limit (E : OrderPresentation K) {H H' : ℕ → Type u}
    [∀ k, LinearOrder (H k)] [∀ k, Nonempty (H k)] [∀ k, LinearOrder (H' k)] [∀ k, Nonempty (H' k)]
    {h : ∀ {k l : ℕ}, (Fin (k + 1) ↪o Fin (l + 1)) → H k ↪o H l}
    {hid : ∀ k (p : H k), h (idEmb (α := Fin (k + 1))) p = p}
    {hcomp : ∀ {k l m : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (f : Fin (l + 1) ↪o Fin (m + 1))
      (p : H k), h (e.trans f) p = h f (h e p)}
    {h' : ∀ {k l : ℕ}, (Fin (k + 1) ↪o Fin (l + 1)) → H' k ↪o H' l}
    {hid' : ∀ k (p : H' k), h' (idEmb (α := Fin (k + 1))) p = p}
    {hcomp' : ∀ {k l m : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (f : Fin (l + 1) ↪o Fin (m + 1))
      (p : H' k), h' (e.trans f) p = h' f (h' e p)}
    (g : ∀ k, H k ≃o H' k)
    (hg : ∀ {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (p : H k), g l (h e p) = h' e (g k p))
    (I : Type u) [LinearOrder I] [Nonempty I] :
    Function.Bijective ((orderPieces83Hom E (hid := hid) (hcomp := hcomp) (hid' := hid')
      (hcomp' := hcomp') (fun k => (g k).toOrderEmbedding) hg).limMap I) ∧
    K.Strong ((orderPieces83Hom E (hid := hid) (hcomp := hcomp) (hid' := hid')
      (hcomp' := hcomp') (fun k => (g k).toOrderEmbedding) hg).limMap I) :=
  ⟨EM83.PiecesHom.limMap_bijective _ I (fun k => infra_83_map_iso_surjective E (g k)),
    EM83.PiecesHom.limMap_strong _ I⟩


/-- **Chart transition maps are unique**: if `F(h₁) ∘ ε = F(h₂) ∘ ε` for a surjective `ε`,
then `h₁ = h₂`; so the order embeddings `h_e` of the charts are determined by the piece maps. -/
theorem infra_83_map_unique_of_surj (E : OrderPresentation K) {A B : Type u} [LinearOrder A]
    [Nonempty A] [LinearOrder B] [Nonempty B] {X : Type*} (ε : X → (E.obj A).carrier)
    (hε : Function.Surjective ε) (h₁ h₂ : A ↪o B)
    (h : ∀ x, E.map h₁ (ε x) = E.map h₂ (ε x)) : h₁ = h₂ :=
  infra_83_map_faithful E h₁ h₂ fun y => by
    obtain ⟨x, rfl⟩ := hε y
    exact h x


/-- **Cocones of orders give maps out of the EM values of `F ∘ H`**: compatible order
embeddings `ι_s : H_(|s|-1) ↪o J` (over the finite supports `s ⊆ I`) induce a strong
`τ`-embedding of the EM value of `k ↦ F(H k)` at `I` into `F(J)`, restricting to `F(ι_s)`. -/
theorem infra_83_orderPieces_cocone (E : OrderPresentation K) {H : ℕ → Type u}
    [∀ k, LinearOrder (H k)] [∀ k, Nonempty (H k)]
    {h : ∀ {k l : ℕ}, (Fin (k + 1) ↪o Fin (l + 1)) → H k ↪o H l}
    {hid : ∀ k (p : H k), h (idEmb (α := Fin (k + 1))) p = p}
    {hcomp : ∀ {k l m : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (f : Fin (l + 1) ↪o Fin (m + 1))
      (p : H k), h (e.trans f) p = h f (h e p)}
    (I : Type u) [LinearOrder I] [Nonempty I] (J : Type u) [LinearOrder J] [Nonempty J]
    (ι : ∀ s : ((orderPieces83 E H h hid hcomp).system I).ι, H s.1.card.pred ↪o J)
    (hι : ∀ {s t : ((orderPieces83 E H h hid hcomp).system I).ι}
      (hst : ((orderPieces83 E H h hid hcomp).system I).rel s t),
      (h (placeSucc hst s.2 t.2)).trans (ι t) = ι s) :
    ∃ m : ((orderPieces83 E H h hid hcomp).limit I).obj.carrier ↪[K.τ] (E.obj J).carrier,
      K.Strong m ∧ ∀ s, m.comp (((orderPieces83 E H h hid hcomp).limit I).canon s) =
        E.map (ι s) :=
  ((orderPieces83 E H h hid hcomp).limit_spec I).2.2 (E.obj J) (fun s => E.map (ι s))
    (K.strong_mem_dom _ (E.map_strong (OrderIso.refl J).toOrderEmbedding))
    (fun s => E.map_strong _)
    (fun {s t} hst => by
      show (E.map (ι t)).comp (E.map (h (placeSucc hst s.2 t.2))) = E.map (ι s)
      rw [← E.map_comp, hι])


/-- **Covering cocones identify the EM value of `F ∘ H` with `F(J)`**: if moreover the images
`F(ι_s)` cover `F(J)`, the induced strong embedding is bijective. -/
theorem infra_83_orderPieces_cocone_bij (E : OrderPresentation K) {H : ℕ → Type u}
    [∀ k, LinearOrder (H k)] [∀ k, Nonempty (H k)]
    {h : ∀ {k l : ℕ}, (Fin (k + 1) ↪o Fin (l + 1)) → H k ↪o H l}
    {hid : ∀ k (p : H k), h (idEmb (α := Fin (k + 1))) p = p}
    {hcomp : ∀ {k l m : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (f : Fin (l + 1) ↪o Fin (m + 1))
      (p : H k), h (e.trans f) p = h f (h e p)}
    (I : Type u) [LinearOrder I] [Nonempty I] (J : Type u) [LinearOrder J] [Nonempty J]
    (ι : ∀ s : ((orderPieces83 E H h hid hcomp).system I).ι, H s.1.card.pred ↪o J)
    (hι : ∀ {s t : ((orderPieces83 E H h hid hcomp).system I).ι}
      (hst : ((orderPieces83 E H h hid hcomp).system I).rel s t),
      (h (placeSucc hst s.2 t.2)).trans (ι t) = ι s)
    (hcov : ∀ y : (E.obj J).carrier, ∃ s z, E.map (ι s) z = y) :
    ∃ m : ((orderPieces83 E H h hid hcomp).limit I).obj.carrier ↪[K.τ] (E.obj J).carrier,
      K.Strong m ∧ Function.Bijective m ∧
        ∀ s, m.comp (((orderPieces83 E H h hid hcomp).limit I).canon s) = E.map (ι s) := by
  obtain ⟨m, hm, hc⟩ := infra_83_orderPieces_cocone E I J ι hι
  refine ⟨m, hm, ⟨m.injective, fun y => ?_⟩, hc⟩
  obtain ⟨s, z, rfl⟩ := hcov y
  exact ⟨((orderPieces83 E H h hid hcomp).limit I).canon s z, by
    rw [← hc s]; rfl⟩


/-- **`F_Y(I) ≅ F(J)` from a covering cocone of the chart orders**: for the `Y`-pieces with
their chart functor `H`, any covering cocone of order embeddings `H_(|s|-1) ↪o J` yields a
strong bijective `τ`-embedding `F_Y(I) → F(J)`. -/
theorem infra_83_pairMS2_Y_limit_of_cocone (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) :
    ∃ (c : (m : ℕ) → 0 < m → Hull83.TpColorB (LS83.pairLangM3 P.E Pr.n) 3 m)
      (hc : ∀ (n : ℕ) (κ : Cardinal.{u}),
        Hull83.Joint (Hull83.TpSampleB (fun N _ => pairMAdmittedS2 P.E Pr.n N) 3) n c κ)
      (hcoh : ∀ {m m' : ℕ} (hm' : 0 < m') (hm : 0 < m) (f : Fin m' ↪o Fin m),
        c m' hm' = Hull83.tpResB 3 f (c m hm))
      (hXs : Hull83.SubHullStrong (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))) (fun N _ => pairMAdmittedS2 P.E Pr.n N))
      (ch : ∀ k, PieceChart P.E ((Hull83.subLangPieces (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))) hc hcoh (fun i : Fin 2 => i.castSucc) hXs).obj k) k)
      (h : ∀ {k l : ℕ}, (Fin (k + 1) ↪o Fin (l + 1)) → (ch k).H ↪o (ch l).H)
      (hid : ∀ k (p : (ch k).H), h (idEmb (α := Fin (k + 1))) p = p)
      (hcomp : ∀ {k l m : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (f : Fin (l + 1) ↪o Fin (m + 1))
        (p : (ch k).H), h (e.trans f) p = h f (h e p))
      (hjc : ∀ {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (a : Fin (k + 1)),
        h e ((ch k).j a) = (ch l).j (e a)),
      ∀ (I : Type u) [LinearOrder I] [Nonempty I] (J : Type u) [LinearOrder J] [Nonempty J]
        (ι : ∀ s : ((orderPieces83 P.E (fun k => (ch k).H) h hid hcomp).system I).ι,
          (ch s.1.card.pred).H ↪o J),
        (∀ {s t : ((orderPieces83 P.E (fun k => (ch k).H) h hid hcomp).system I).ι}
          (hst : ((orderPieces83 P.E (fun k => (ch k).H) h hid hcomp).system I).rel s t),
          (h (placeSucc hst s.2 t.2)).trans (ι t) = ι s) →
        (∀ y : (P.E.obj J).carrier, ∃ s z, P.E.map (ι s) z = y) →
        ∃ m : (((Hull83.subLangPieces (psiM P.E Pr.n)
        ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K))) hc hcoh (fun i : Fin 2 => i.castSucc) hXs).limit I).obj.carrier ↪[K.τ] (P.E.obj J).carrier),
          K.Strong m ∧ Function.Bijective m := by
  obtain ⟨c, hc, hcoh, hXs, ch, h, hid, hcomp, hjc, η, -, -, -, hlim⟩ := infra_83_pairMS2_Y_F_pieces P Pr
  refine ⟨c, hc, hcoh, hXs, ch, h, hid, hcomp, hjc, fun I _ _ J _ _ ι hι hcov => ?_⟩
  obtain ⟨m, hm, hbij, -⟩ := infra_83_orderPieces_cocone_bij P.E I J ι hι hcov
  exact ⟨m.comp (η.limMap I), K.strong_trans _ _ (hlim I).2 hm, hbij.comp (hlim I).1⟩


end AEC
