module

public import AEC.Section11.Claim1111
public import AEC.Section6.Infra_610s_b_a
public import AEC.Section6.general_theorem_6_10_scheme

@[expose] public section
/-! ### From infra_11_11_fl_iso_of_diag -/
section
/-!
- result: Claim 11.11, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:719-724
- step: equal bounded G_L-diagrams at one level give a pointed system isomorphism of the faces, agreeing with a structural isomorphism carrying the one list to the other.
- excerpt: aec.tex 4456 "The comparison just obtained is an equality of G_L-diagrams ... The established working package therefore gives a system isomorphism F_i: Y ≃ V taking a to a_i and fixing the displayed tuple c. It carries every lower vertex onto its counterpart and preserves the pointed closure"
- note: proved (Dec 15). Stub (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_11_fl_approx` (see HOLES-NOTES "infra_11_11_fl_approx split").
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Diagram equality of bounded lists in two objects of one level gives a structural isomorphism
(`W.diagram_iso`), which is permitted, hence an arrow of Definition 11.1 of the faces, bijective at
every vertex (aec.tex 4456). -/
theorem infra_11_11_fl_iso_of_diag {K : AbstractElementaryClass.{u}} [CategoricalInUnboundedlyMany K]
    {S : SystemShape.{u}} {W : WorkingScheme K S} {D : MinimalTypeData K} {n : ℕ}
    {L : Set (Finset (Fin n))} (Gd : GLSchemeData W D n L) {μ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} (Y V : W.Object μ hμ) {α : Type u}
    (xs : α → Occurrence K S (W.asSystem hμ Y)) (ys : α → Occurrence K S (W.asSystem hμ V))
    (hα : #α < μ) (h : W.DiagramEq (X := Y) (Y := V) xs ys) :
    ∃ (sf : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hμ V))
      (E : PointedSystemMap (Gd.P Y) (Gd.P V)),
      (∀ t, Function.Bijective (E.onVertex t)) ∧ SchemeFacesAgreeP E sf (Gd.F Y) (Gd.F V) ∧
      ∀ i, ys i = ⟨(xs i).1, sf.onVertex (xs i).1 (xs i).2⟩ := by
  obtain ⟨sf, hiso, hys⟩ := (W.diagram_iso Y V xs ys hα).mp h
  obtain ⟨E, hag⟩ := (Gd.permitted_iff μ μ hμ hμ Y V sf).mp (W.structural_iso Y V sf hiso)
  refine ⟨sf, E, fun t => ?_, hag, hys⟩
  obtain ⟨v, rfl⟩ := (Gd.F Y).vertex.surjective t
  obtain ⟨hv, hx⟩ := hag v
  have hcast : ∀ {a b : Finset (Fin n)} (h : a = b),
      Function.Bijective (castCarrier (Y := Gd.G V) h) := by
    intro a b h
    subst h
    exact Function.bijective_id
  have hcomp : (castCarrier hv ∘ (E.onVertex ((Gd.F Y).vertex v))) ∘ ((Gd.F Y).carrier v) =
      ((Gd.F V).carrier v) ∘ (sf.onVertex v) := funext fun x => (hx x).symm
  have hR : Function.Bijective (((Gd.F V).carrier v) ∘ (sf.onVertex v)) :=
    ((Gd.F V).carrier v).bijective.comp (W.isStructIso_bijective Y V sf hiso v)
  rw [← hcomp] at hR
  have h1 := (Function.Bijective.of_comp_iff _ ((Gd.F Y).carrier v).bijective).mp hR
  exact (Function.Bijective.of_comp_iff' (hcast hv) _).mp h1

end
end AEC
end

/-! ### From infra_11_11_fl_majority -/
section
/-!
- result: Claim 11.11, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:706-709
- step: the majority estimate for the free lift: outside at most |Z| + ℵ₀ approximation indices, the pushed approximating tuple has, with a bounded query Z in V, the diagram of the free lift with Z.
- excerpt: aec.tex 4454 "In the free lift to V, each coordinate has the same marginal as a. For each coordinate, the majority estimate gives the diagram of (a, c) outside a uniformly bounded set of approximation indices."
- note: proved (Dec 15). Stub (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_11_fl_approx` (see HOLES-NOTES "infra_11_11_fl_approx split").
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Majority estimate (aec.tex 4454): a query `Z` in `V` is moved to a query `Z0` in `X`
(`infra_610s_ta_move`); the tied free lift answers `Z` as `p` answers `Z0`, and all but
`|Z| + ℵ₀` approximating tuples answer `Z0` as `p` does. -/
theorem infra_11_11_fl_majority {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X V : W.Object μ hμ} (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ V))
    (hf : W.permitted (X := X) (Y := V) f) (p : GaloisTypeRep K S W hμ X)
    (q : GaloisTypeRep K S W hμ V) (e : p.idx ≃ q.idx) (htf : General.IsTiedFree f p q e)
    (seq : ApproximationSequence p) (hlen : seq.τ + ℵ₀ < #seq.κIndex) {ι : Type u}
    (Z : ι → Occurrence K S (W.asSystem hμ V)) (hι : #ι ≤ seq.τ) (hιμ : #ι < μ) :
    #{i : seq.κIndex // ¬ W.DiagramEq (X := q.host) (Y := V)
        (infra_612_anchored e q.incl q.val Z)
        (seqJoint (fun j => (⟨(seq.family i j).1, f.onVertex (seq.family i j).1
          (seq.family i j).2⟩ : Occurrence K S (W.asSystem hμ V))) Z)} ≤ #ι + ℵ₀ := by
  classical
  obtain ⟨Z0, hmove⟩ := infra_610s_ta_move hW f hf le_rfl seq Z hιμ
  have hT := htf seq Z Z0 hlen hι hιμ hmove
  refine le_trans (Cardinal.mk_subtype_mono ?_) (seq.few_exceptions Z0 hι)
  intro i hbad hgood
  apply hbad
  exact W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ hT)
    (W.diagram_trans _ _ _ _ _ _ hgood (hmove i))

end
end AEC
end

/-! ### From infra_11_11_fl_value_diag -/
section
/-!
- result: Claim 11.11, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:706-707
- step: the free lift has the diagram of the original type without parameters.
- excerpt: aec.tex 4454 "In the free lift to V, each coordinate has the same marginal as a."; 4637 "The free lift of p^X_s along an arrow X → V"
- note: proved (Dec 15). Stub (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_11_fl_approx` (see HOLES-NOTES "infra_11_11_fl_approx split").
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The tied free lift, queried on the empty parameter list, has the parameter-free diagram of the
type (aec.tex 4454). -/
theorem infra_11_11_fl_value_diag {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X V : W.Object μ hμ} (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ V))
    (hf : W.permitted (X := X) (Y := V) f) (p : GaloisTypeRep K S W hμ X)
    (q : GaloisTypeRep K S W hμ V) (e : p.idx ≃ q.idx) (htf : General.IsTiedFree f p q e)
    (seq : ApproximationSequence p) (hlen : seq.τ + ℵ₀ < #seq.κIndex) (hidx : #p.idx < μ) :
    W.DiagramEq (X := p.host) (Y := q.host) p.val (fun j => q.val (e j)) := by
  classical
  let Z : PEmpty.{u+1} → Occurrence K S (W.asSystem hμ V) := fun j => j.elim
  let Z0 : PEmpty.{u+1} → Occurrence K S (W.asSystem hμ X) := fun j => j.elim
  have h0 : #PEmpty.{u+1} = 0 := Cardinal.mk_eq_zero _
  have hτ0 : #PEmpty.{u+1} ≤ seq.τ := by rw [h0]; exact zero_le
  have hμ0 : #PEmpty.{u+1} < μ := by
    rw [h0]; exact lt_of_lt_of_le Cardinal.aleph0_pos (W.eligible_infinite μ hμ)
  have hlt : #(p.idx ⊕ PEmpty.{u+1}) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, h0, add_zero]; exact hidx
  have hmove : General.infra_73_isMove f seq Z Z0 := by
    intro i
    have h := W.diagram_preserved X V f hf (seqJoint (seq.family i) Z0) hlt hlt
    have heq : (fun t => (⟨(seqJoint (seq.family i) Z0 t).1,
        f.onVertex (seqJoint (seq.family i) Z0 t).1 (seqJoint (seq.family i) Z0 t).2⟩ :
          Occurrence K S (W.asSystem hμ V))) =
        seqJoint (fun j => (⟨(seq.family i j).1, f.onVertex (seq.family i j).1
          (seq.family i j).2⟩ : Occurrence K S (W.asSystem hμ V))) Z := by
      funext t
      cases t with
      | inl j => rfl
      | inr j => exact j.elim
    rw [heq] at h
    exact h
  have hT := htf seq Z Z0 hlen hτ0 hμ0 hmove
  have hA : infra_612_anchored e q.incl q.val Z =
      Sum.elim (fun j => q.val (e j)) (fun j : PEmpty.{u+1} => j.elim) := by
    funext t
    cases t with
    | inl j => rfl
    | inr j => exact j.elim
  have hB : typeJoint (p := p) Z0 = Sum.elim p.val (fun j : PEmpty.{u+1} => j.elim) := by
    funext t
    cases t with
    | inl j => rfl
    | inr j => exact j.elim
  rw [hA, hB] at hT
  exact (W.diagram_restrict p.host q.host p.val (fun j => q.val (e j)) _ _ hT).1

end
end AEC
end

/-! ### From infra_11_11_fresh_pi -/
section
/-!
- result: Claim 11.11 (Free lifts preserve freshness)
- step: A bounded jointly fresh list is consequently product-independent in the sense of
  Theorem 7.13.
- excerpt: aec.tex 4520 "Claim 11.10 then says that every jointly fresh finite tuple has this
  product type. A bounded jointly fresh list is consequently product-independent in the sense of
  Theorem 7.13." Every finite injective sublist of a jointly fresh list is jointly fresh, so the
  finite clause gives it the product of its singleton types (Definition 7.10).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- A jointly fresh list is product-independent (Definition 7.10, tied) over the base. -/
theorem infra_11_11_fresh_pi (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) [CategoricalInUnboundedlyMany K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalTypeData K} (Gd : GLSchemeData W D n L)
    (T : Set Cardinal.{u}) (hT : Tail W.eligible T)
    (hprod : FiniteFreshProduct K S W Gd T hT)
    (μ : Cardinal.{u}) (hμ : μ ∈ T) (X Y : W.Object μ (Tail.mem hT hμ))
    (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (hsf : W.permitted (X := X) (Y := Y) sf)
    (geo : GeometricArrow K (Gd.G X) (Gd.G Y)) {ι : Type u}
    (labs : ι → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
    (b : ∀ i, ((Gd.G Y).vertex (labs i)).carrier)
    (hpt : geo.IsPointed (Gd.P X) (Gd.P Y))
    (hface : SchemeFacesAgree geo sf (Gd.F X) (Gd.F Y))
    (hfr : JointlyFreshIndexed geo labs hlabs b) :
    General.ProductIndependentTied (freshList sf hsf (Gd.F Y) labs hlabs b) := by
  intro m ix hix
  obtain ⟨joint, E, hP, hS⟩ := hprod μ hμ X Y sf hsf geo m
    (fun i => labs (ix i)) (fun i => hlabs (ix i)) (fun i => b (ix i)) hpt hface
    (hfr.comp ix hix)
  exact ⟨joint, E, hP, hS⟩

end
end AEC
end

/-! ### From infra_11_11_pp_chain_def -/
section
/-!
- result: Claim 11.11, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:730-734
- step: the invariant of the chain realizing a finite product by successive free lifts.
- excerpt: aec.tex 4462 "Realize a finite product successively by free lifts along a chain of extensions. The assertion just proved puts each new coordinate in a complementary piece over the preceding system. Extending pieces along the chain makes the whole tuple jointly fresh over X."
- note: definition, not a hole. `infra_11_11_ppChain ... k labs b` says: some extension `Y'` of `X` (pointed, faces agreeing) carries coordinates `c` with the labels of `b`, jointly fresh over `X`, whose tuple over `X` is the tied finite product of the singleton types of `b` (the joint is the tuple of `c` itself, coordinates identified by the identity).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The chain invariant of Claim 11.11's product clause. -/
def infra_11_11_ppChain (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) [CategoricalInUnboundedlyMany K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalTypeData K} (Gd : GLSchemeData W D n L)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (X Y : W.Object μ hμ)
    (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (hsf : W.permitted (X := X) (Y := Y) sf)
    (k : ℕ) (labs : Fin k → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
    (b : ∀ i, ((Gd.G Y).vertex (labs i)).carrier) : Prop :=
  ∃ (Y' : W.Object μ hμ) (sf' : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y'))
    (hsf' : W.permitted (X := X) (Y := Y') sf') (geo' : GeometricArrow K (Gd.G X) (Gd.G Y')),
    geo'.IsPointed (Gd.P X) (Gd.P Y') ∧ SchemeFacesAgree geo' sf' (Gd.F X) (Gd.F Y') ∧
    ∃ c : ∀ i, ((Gd.G Y').vertex (labs i)).carrier,
      JointlyFreshIndexed geo' labs hlabs c ∧
      General.IsFiniteProductTied k (fun i => (freshList sf hsf (Gd.F Y) (fun j : ULift.{u} (Fin k) => labs j.down)
          (fun j => hlabs j.down) (fun j => b j.down)).one (ULift.up i))
        ((freshList sf' hsf' (Gd.F Y') (fun j : ULift.{u} (Fin k) => labs j.down)
          (fun j => hlabs j.down) (fun j => c j.down)).subConcat k ULift.up) (Equiv.refl _)

end
end AEC
end

/-! ### From infra_11_11_pp_levels -/
section
/-!
- result: Claim 11.11, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:585-588
- step: the levels of Claim 11.11 are refined so that same-level tied free lifts (Theorem 6.10) exist.
- excerpt: aec.tex 2773 "We use the refinements of the eligible levels required in Section 6."; 4424 "Refine the levels using Proposition 11.7. All the one-dimensional calculus and dominated-hull results are then available for G_L."
- note: REPAIR OF STUB DECOMPOSITION (Dec 14). `infra_11_11_product_pos` took an arbitrary tail `T`, but realizing a product "successively by free lifts" needs the free lifts of Theorem 6.10 to exist at the level, which `general_theorem_6_10_scheme` gives only on its own refined subclass. `TiedLiftLevels W T` is that existence clause at one level; `infra_11_11_pp_levels` refines any eligible subclass to one where it holds, and `infra_11_11_remaining` chooses its levels inside it. No paper statement changes.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Same-level existence of tied free lifts (Theorem 6.10) at every level of `T`
(at equal levels `General.IsTiedFreeMixed` is `General.IsTiedFree`). -/
def TiedLiftLevels {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} (W : WorkingScheme K S)
    (T : Set Cardinal.{u}) : Prop :=
  ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) {A B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f) (p : GaloisTypeRep K S W hμ A),
    p.ν = μ → #p.idx < μ →
    ∃ (qB : GaloisTypeRep K S W hμ B) (eB : p.idx ≃ qB.idx), qB.ν = μ ∧ General.IsTiedFree f p qB eB


/-- Every eligible subclass refines to one carrying same-level tied free lifts. -/
theorem infra_11_11_pp_levels {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T : Set Cardinal.{u}) (hT : EligibleSubclass W.eligible T) :
    ∃ T', EligibleSubclass T T' ∧ TiedLiftLevels W T' := by
  obtain ⟨T', h, H, -⟩ := general_theorem_6_10_scheme W hW T hT
  refine ⟨T', h, fun μ hμ hμe A B f hf p hp hc => ?_⟩
  obtain ⟨qB, eB, h1, -, h2⟩ := H μ μ hμ hμ hμe hμe le_rfl f hf p hp hc
  exact ⟨qB, eB, h1, h2⟩

end
end AEC
end

/-! ### From infra_11_11_pp_push -/
section
/-!
- result: Claim 11.11, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:730-733
- step: a tied free lift stays a tied free lift when its host is pushed along a permitted arrow (the diagrams of bounded lists are preserved by arrows, Definition 5.2(3)).
- excerpt: aec.tex 4462 "Realize a finite product successively by free lifts along a chain of extensions. The assertion just proved puts each new coordinate in a complementary piece over the preceding system."
- note: proved (Dec 15). Split (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_11_pp_lift`. The free lift given by Theorem 6.10 sits in a host whose named pieces need not extend those of the base; `infra_11_11_pp_present` moves the host along a permitted arrow to a re-pieced copy, and this lemma carries the tied free lift along. Tied freeness (`General.IsTiedFree`) is a family of diagram equalities in the host, so it survives `W.diagram_preserved` and `W.diagram_trans`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Pushing the host of a tied free lift along a permitted arrow keeps it a tied free lift. -/
theorem infra_11_11_pp_push {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A B : W.Object μ hμ}
    {f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B)}
    {p : GaloisTypeRep K S W hμ A} {q : GaloisTypeRep K S W hμ B} {e : p.idx ≃ q.idx}
    (H : W.Object q.ν q.hν) (k : SystemArrow K S (W.asSystem q.hν q.host) (W.asSystem q.hν H))
    (hk : W.permitted (X := q.host) (Y := H) k) (hlev : μ ≤ q.ν) (hidx : #q.idx < μ)
    (h : General.IsTiedFree f p q e) :
    General.IsTiedFree f p
      ⟨q.ν, q.hν, H, SystemArrow.comp q.incl k, W.comp _ _ q.incl_arrow hk, q.idx,
        fun i => ⟨(q.val i).1, k.onVertex (q.val i).1 (q.val i).2⟩⟩ e := by
  intro seq ι Z Z0 h1 h2 h3 hmove
  have hd := h seq Z Z0 h1 h2 h3 hmove
  have hinf : ℵ₀ ≤ μ := W.eligible_infinite μ hμ
  have hpi : #p.idx < μ := by rw [Cardinal.mk_congr e]; exact hidx
  have hlen : #(p.idx ⊕ ι) < q.ν := by
    rw [mk_sum, lift_id, lift_id]
    exact (add_lt_of_lt hinf hpi h3).trans_le hlev
  have hpres := W.diagram_preserved q.host H k hk
    (infra_612_anchored e q.incl q.val Z) hlen hlen
  have heq : (fun t => (⟨(infra_612_anchored e q.incl q.val Z t).1,
      k.onVertex _ (infra_612_anchored e q.incl q.val Z t).2⟩ :
        Occurrence K S (W.asSystem q.hν H))) =
      infra_612_anchored e (SystemArrow.comp q.incl k)
        (fun i => ⟨(q.val i).1, k.onVertex (q.val i).1 (q.val i).2⟩) Z := by
    funext t
    rcases t with i | j <;> rfl
  rw [heq] at hpres
  exact W.diagram_trans _ _ _ _ _ _ hd hpres

end
end AEC
end

/-! ### From infra_11_11_product_zero -/
section
/-!
The empty jointly fresh tuple is the empty product: the identity arrow on the target identifies
the empty tuple with itself.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_11_product_zero (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) [CategoricalInUnboundedlyMany K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalTypeData K} (Gd : GLSchemeData W D n L)
    (T : Set Cardinal.{u}) (hT : Tail W.eligible T)
    (μ : Cardinal.{u}) (hμ : μ ∈ T) (X Y : W.Object μ (Tail.mem hT hμ))
    (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (hsf : W.permitted (X := X) (Y := Y) sf)
    (geo : GeometricArrow K (Gd.G X) (Gd.G Y))
    (k : ℕ) (hk : k = 0) (labs : Fin k → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
    (b : ∀ i, ((Gd.G Y).vertex (labs i)).carrier)
    (hpt : geo.IsPointed (Gd.P X) (Gd.P Y))
    (hface : SchemeFacesAgree geo sf (Gd.F X) (Gd.F Y))
    (hfr : JointlyFreshIndexed geo labs hlabs b) :
    ∃ (joint : GaloisTypeRep K S W (Tail.mem hT hμ) X)
      (E : (Σ i : Fin k, ((freshList sf hsf (Gd.F Y) (fun j : ULift.{u} (Fin k) => labs j.down)
          (fun j => hlabs j.down) (fun j => b j.down)).one (ULift.up i)).idx) ≃ joint.idx),
      General.IsFiniteProductTied k (fun i => (freshList sf hsf (Gd.F Y)
          (fun j : ULift.{u} (Fin k) => labs j.down) (fun j => hlabs j.down)
          (fun j => b j.down)).one (ULift.up i)) joint E ∧
      SameGaloisType ((freshList sf hsf (Gd.F Y) (fun j : ULift.{u} (Fin k) => labs j.down)
          (fun j => hlabs j.down) (fun j => b j.down)).subConcat k ULift.up) joint E
        (Equiv.refl joint.idx) := by
  subst hk
  refine ⟨(freshList sf hsf (Gd.F Y) (fun j : ULift.{u} (Fin 0) => labs j.down)
    (fun j => hlabs j.down) (fun j => b j.down)).subConcat 0 ULift.up, Equiv.refl _, ?_,
    SameGaloisType.refl _⟩
  exact ⟨fun p => p.1.elim0⟩

end
end AEC
end
