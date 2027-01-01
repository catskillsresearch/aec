module

public import AEC.Section9.ResultsSupport
public import AEC.Section9.infra_9_1_remaining
public import AEC.Section9.infra_9_2_above
public import AEC.Section9.infra_9_3_zero
public import AEC.Section9.infra_9_3_succ
public import AEC.Section9.JointSucc
public import AEC.Section9.infra_9_5_base_iso
public import AEC.Section8.Lemma82StepsSupport
public import AEC.Section9.IncrementTransfer
public import AEC.Section9.PairedInduction
public import AEC.Section9.ProjectionBranches
public import AEC.Section9.infra_9_5_joint_one
public import AEC.Section9.MarkLayout
public import AEC.Section9.infra_9_6_zero
public import AEC.Section9.IncrementGlue
public import AEC.Section7.general_proposition_7_5_scheme_embed
public import AEC.Section7.infra_79s_m76_restrict
public import AEC.Section9.infra_9_7_above
public import AEC.Section9.infra_9_8_remaining

/-!
# Parent module (assemble + paper goals)

Hole tips are in separate `infra_*.lean` modules. Shared defs/setup live in
`ResultsSupport.lean`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_9_1_assemble {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K] {S S' : SystemShape.{u}}
    (C : WorkingScheme K S) (D : WorkingScheme K S')
    (hC : IsWorkingPackage C) (hD : IsWorkingPackage D)
    (P : SchemeProjection C D) (hP : P.Comparison)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass C.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧ ∃ hT : Tail C.eligible T,
      (∀ μ (hμ : μ ∈ T) (X : C.Object μ (Tail.mem hT hμ))
        (p q : P.RetainedOver (Tail.mem hT hμ) X) (e : p.idx ≃ q.idx), p.ν = μ → #q.idx < μ →
        (SameGaloisType p.toFull q.toFull e (Equiv.refl _) ↔
          SameGaloisType p.toProj q.toProj e (Equiv.refl _))) ∧
      (∀ μ (hμ : μ ∈ T) (X : C.Object μ (Tail.mem hT hμ))
        (q : TupleOver K S' D (P.levels (Tail.mem hT hμ)) (P.obj X)), #q.idx < μ →
        ∃ (p : P.RetainedOver (Tail.mem hT hμ) X) (e : p.idx ≃ q.idx),
          SameGaloisType p.toProj q e (Equiv.refl _)) ∧
      (∀ μ (hμ : μ ∈ T) ν (hν : ν ∈ T)
        (X : C.Object μ (Tail.mem hT hμ)) (Y : C.Object ν (Tail.mem hT hν))
        (f : SystemArrow K S (C.asSystem _ X) (C.asSystem _ Y))
        (hf : C.permitted (X := X) (Y := Y) f)
        (p : P.RetainedOver (Tail.mem hT hμ) X) (q : P.RetainedOver (Tail.mem hT hν) Y)
        (e : p.idx ≃ q.idx), p.ν = μ → #q.idx < μ →
        (SameGaloisType p.toFull (q.toFull.restrict f hf) e (Equiv.refl _) ↔
          SameGaloisType p.toProj
            (TupleOver.restrict (P.arr X Y f hf) (P.arr_permitted X Y f hf) q.toProj)
            e (Equiv.refl _))) ∧
      (∀ μ (hμ : μ ∈ T) ν (hν : ν ∈ T), μ ≤ ν →
        ∀ (X : C.Object μ (Tail.mem hT hμ)) (Y : C.Object ν (Tail.mem hT hν))
          (f : SystemArrow K S (C.asSystem _ X) (C.asSystem _ Y))
          (hf : C.permitted (X := X) (Y := Y) f)
          (p : P.RetainedOver (Tail.mem hT hμ) X) (q : P.RetainedOver (Tail.mem hT hν) Y)
          (e : p.idx ≃ q.idx), p.ν = μ → q.ν = ν → #p.idx < μ →
          (General.IsTiedFreeMixed f p.toFull q.toFull e ↔
            General.IsTiedFreeMixed (P.arr X Y f hf) p.toProj q.toProj e)) ∧
      (∀ μ (hμ : μ ∈ T) (X : C.Object μ (Tail.mem hT hμ))
        (p q joint : P.RetainedOver (Tail.mem hT hμ) X)
        (e : p.idx ⊕ q.idx ≃ joint.idx), p.ν = μ → q.ν = μ → joint.ν = μ →
        #p.idx < μ → #q.idx < μ →
        (General.IsProductTied p.toFull q.toFull joint.toFull e ↔
          General.IsProductTied p.toProj q.toProj joint.toProj e)) := by
  exact infra_9_1_remaining C D hC hD P hP T5 hT5
/-- **Proposition 9.1** (Type correspondence under projection). Let `P : C → D` forget some
components, both schemes working packages, `P` taking objects and arrows (including mixed) to
objects and arrows, and the diagram comparison holding on bounded retained tuples. At
sufficiently closed levels, restriction induces a bijection `tp_C(v/X) ↦ tp_D(v/PX)` on types of
bounded tuples in retained sorts, commuting with restriction, isomorphisms, and free lifting
along arrows (including mixed), and taking witnessed free products to their projected witnessed
free products. More precisely, for a Convention 5.3 subclass `T5`, the conclusions hold on a
refined tail `T` with `EligibleSubclass T5 T`: (1)-(2) give the type correspondence
(well-definedness, injectivity, and surjectivity); following the paper's same-level convention,
the `C`-side tuple `p` in (1) and (3) is realized at the base level (`p.ν = μ`), while the
compared tuple `q` may have a host at any level; (3) states that it commutes with restriction;
(4) states mixed tied free lifts correspond when the base level is at most the target level and
the tuple arity is below the base level; (5) states tied witnessed binary products correspond.
The former untied `IsFreeLift` / `IsProduct` clauses were degenerate
(`fid_91_tied_free_lifts`); the faithful formulations are `General.IsTiedFreeMixed` and
`General.IsProductTied`. -/
theorem proposition_9_1 {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K] {S S' : SystemShape.{u}}
    (C : WorkingScheme K S) (D : WorkingScheme K S')
    (hC : IsWorkingPackage C) (hD : IsWorkingPackage D)
    (P : SchemeProjection C D) (hP : P.Comparison)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass C.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧ ∃ hT : Tail C.eligible T,
      (∀ μ (hμ : μ ∈ T) (X : C.Object μ (Tail.mem hT hμ))
        (p q : P.RetainedOver (Tail.mem hT hμ) X) (e : p.idx ≃ q.idx), p.ν = μ → #q.idx < μ →
        (SameGaloisType p.toFull q.toFull e (Equiv.refl _) ↔
          SameGaloisType p.toProj q.toProj e (Equiv.refl _))) ∧
      (∀ μ (hμ : μ ∈ T) (X : C.Object μ (Tail.mem hT hμ))
        (q : TupleOver K S' D (P.levels (Tail.mem hT hμ)) (P.obj X)), #q.idx < μ →
        ∃ (p : P.RetainedOver (Tail.mem hT hμ) X) (e : p.idx ≃ q.idx),
          SameGaloisType p.toProj q e (Equiv.refl _)) ∧
      (∀ μ (hμ : μ ∈ T) ν (hν : ν ∈ T)
        (X : C.Object μ (Tail.mem hT hμ)) (Y : C.Object ν (Tail.mem hT hν))
        (f : SystemArrow K S (C.asSystem _ X) (C.asSystem _ Y))
        (hf : C.permitted (X := X) (Y := Y) f)
        (p : P.RetainedOver (Tail.mem hT hμ) X) (q : P.RetainedOver (Tail.mem hT hν) Y)
        (e : p.idx ≃ q.idx), p.ν = μ → #q.idx < μ →
        (SameGaloisType p.toFull (q.toFull.restrict f hf) e (Equiv.refl _) ↔
          SameGaloisType p.toProj
            (TupleOver.restrict (P.arr X Y f hf) (P.arr_permitted X Y f hf) q.toProj)
            e (Equiv.refl _))) ∧
      (∀ μ (hμ : μ ∈ T) ν (hν : ν ∈ T), μ ≤ ν →
        ∀ (X : C.Object μ (Tail.mem hT hμ)) (Y : C.Object ν (Tail.mem hT hν))
          (f : SystemArrow K S (C.asSystem _ X) (C.asSystem _ Y))
          (hf : C.permitted (X := X) (Y := Y) f)
          (p : P.RetainedOver (Tail.mem hT hμ) X) (q : P.RetainedOver (Tail.mem hT hν) Y)
          (e : p.idx ≃ q.idx), p.ν = μ → q.ν = ν → #p.idx < μ →
          (General.IsTiedFreeMixed f p.toFull q.toFull e ↔
            General.IsTiedFreeMixed (P.arr X Y f hf) p.toProj q.toProj e)) ∧
      -- (4) witnessed free products project (`fid_91_free_products`)
      (∀ μ (hμ : μ ∈ T) (X : C.Object μ (Tail.mem hT hμ))
        (p q joint : P.RetainedOver (Tail.mem hT hμ) X)
        (e : p.idx ⊕ q.idx ≃ joint.idx), p.ν = μ → q.ν = μ → joint.ν = μ →
        #p.idx < μ → #q.idx < μ →
        (General.IsProductTied p.toFull q.toFull joint.toFull e ↔
          General.IsProductTied p.toProj q.toProj joint.toProj e)) :=
  infra_9_1_assemble C D hC hD P hP T5 hT5
theorem infra_9_8_assemble (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] (n : ℕ) (C : CubeScheme K n)
    (hC : C.IsMarked) {W : WorkingScheme K oneVertexShape} {r : StationaryPrescription K _ W}
    {p : StationaryPrescription K _ C.W} (hIter : CubeScheme.IteratedIncrement W r n C p) :
    ∃ T, ∃ hT : EligibleSubclass C.W.eligible T,
      ∀ μ (hμ : μ ∈ T) (J Kf : C.W.Object μ (hT.1 hμ))
        (h : BoundaryMap K (C.faces _ J) (C.faces _ Kf)),
        IsBoundaryIso h → h.PreservesMarks C →
        ∃ e : SystemArrow K (cubeShape.{u} n) (C.W.asSystem _ J) (C.W.asSystem _ Kf),
          C.W.IsStructIso (X := J) (Y := Kf) e ∧
          ∀ (s : Set (Fin n)) (hs : IsProper s) (x : ((C.faces _ J).obj s).carrier),
            e.onVertex ⟨s⟩ x = h.onFace hs x := by
  exact infra_9_8_remaining K n C hC hIter
/-- **Theorem 9.8** (Exact boundary lifting). For each finite `n`, at further sufficiently
closed levels every boundary isomorphism `h : ∂J ≃ ∂K` between `C_n`-objects at the same level
extends to an isomorphism `J ≃ K` onto the given target, preserving marks and named data. The
boundary isomorphism is a family of isomorphisms in the projected marked schemes, so its face maps
must preserve the proper-vertex marks (`BoundaryMap.PreservesMarks`).

**Formalization note (faithful form):** `C` is the output of the iterated
construction (`CubeScheme.IteratedIncrement`, Theorem 9.3) over any one-vertex root scheme `W`
(the single-model scheme, possibly with fixed named data), the further levels form an eligible
subclass (Convention 5.3), `J`, `Kf` are objects at one level of it, and the extension is a structural isomorphism of the scheme
(`IsStructIso`, which carries the marks/names) agreeing with `h` on every proper projection.
The explicit mark-preservation premise unpacks Definition 9.4 because `BoundaryMap` itself
records only compatible strong face maps. An earlier Lean encoding for arbitrary face families
failed already on `0` axes (`AEC.Audit.theorem_9_8_arbitrary_false`); it was not the paper's
statement.

Proof (`infra_9_8_above`, text.md:230-252): the back-and-forth invariant (BF) is `DesignatedC`
for the boundary parameters; the empty match is Lemma 9.5; the extension step
(`CubeScheme.exact_step`) uses the fixing data of Lemma 9.7, homogeneity, the completion of
Theorem 9.6 and Proposition 6.3 on the boundary sorts (`designated_testing`); the alternating
countable union is `exact_back_and_forth`. -/
theorem theorem_9_8 (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] (n : ℕ) (C : CubeScheme K n)
    (hC : C.IsMarked) {W : WorkingScheme K oneVertexShape} {r : StationaryPrescription K _ W}
    {p : StationaryPrescription K _ C.W} (hIter : CubeScheme.IteratedIncrement W r n C p) :
    ∃ T, ∃ hT : EligibleSubclass C.W.eligible T,
      ∀ μ (hμ : μ ∈ T) (J Kf : C.W.Object μ (hT.1 hμ))
        (h : BoundaryMap K (C.faces _ J) (C.faces _ Kf)),
        IsBoundaryIso h → h.PreservesMarks C →
        ∃ e : SystemArrow K (cubeShape.{u} n) (C.W.asSystem _ J) (C.W.asSystem _ Kf),
          C.W.IsStructIso (X := J) (Y := Kf) e ∧
          ∀ (s : Set (Fin n)) (hs : IsProper s) (x : ((C.faces _ J).obj s).carrier),
            e.onVertex ⟨s⟩ x = h.onFace hs x :=
  infra_9_8_assemble K n C hC hIter

end
end AEC
