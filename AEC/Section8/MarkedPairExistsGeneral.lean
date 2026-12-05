module

public import AEC.Section8.MarkedPair
public import AEC.Section7.GeneralIsolation
public import AEC.Section6.Results

@[expose] public section

/-!
# Lemma 8.2, marked-pair existence for arbitrary working schemes

English: "Existence is Theorem 7.9 applied to the finite prescription."
The missing input is the finite existence clause of Theorem 7.9 for arbitrary `W`:
on a common tail, realize finite tuple types (including those with a mixed-level
host) in same-level, all-dominated extensions. `General.exists_level_copy` gives
same-level Galois realizations by mixed downward closure, but not domination.
`infra_82_marked_pair_exists`, `infra_79_existence_at`, `general_theorem_7_9`, and
`theorem_7_13` are Path A only. In the 7.9 proof, the Prop 7.8 isolation
construction and mixed-level descent of isolation are not ported to arbitrary `W`.
-/

namespace AEC

universe u

open FirstOrder Cardinal

/-- The finite existence clause of Theorem 7.9 suffices for marked-pair existence.
No primeness or transport across base isomorphisms is needed: the base of the pair is `X`. -/
theorem infra_82_exists_general_of_finite_realization {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hrealize : ∃ T, ∃ hT : Tail W.eligible T,
      ∀ μ (hμ : μ ∈ T) (X : W.Object μ (Tail.mem hT hμ))
        (p : TupleOver K S W (Tail.mem hT hμ) X), Finite p.idx →
        ∃ (Y : W.Object μ (Tail.mem hT hμ))
          (f : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
          (hf : W.permitted (X := X) (Y := Y) f)
          (b : p.idx → Occurrence K S (W.asSystem _ Y)),
          AllDominated f hf p.idx b ∧
          SameGaloisType p (asTuple f hf b) (Equiv.refl _) (Equiv.refl _)) :
    ∃ T, ∃ hT : Tail W.eligible T,
      ∀ μ (hμ : μ ∈ T) (X : W.Object μ (Tail.mem hT hμ)),
        ∃ M : MarkedPair K S W P, M.μ = μ ∧
          ∃ e : SystemArrow K S (W.asSystem _ X) (W.asSystem _ M.X),
            W.permitted (X := X) (Y := M.X) e ∧ ∀ v, Function.Bijective (e.onVertex v) := by
  obtain ⟨T, hT, hfinite⟩ := hrealize
  refine ⟨T, hT, fun μ hμ X => ?_⟩
  let hel := Tail.mem hT hμ
  have hfin : Finite (P.assign hel X).idx := Finite.of_equiv _ (P.arity hel X).symm
  obtain ⟨Y, f, hf, b, hAll, htype⟩ := hfinite μ hμ X (P.assign hel X) hfin
  let e := SystemArrow.refl (W.asSystem hel X)
  have he : W.permitted X X e := W.structural_iso X X e (W.isStructIso_refl X)
  exact ⟨⟨μ, hel, X, Y, f, hf, _, b, Equiv.refl _, htype.symm, hAll⟩,
    rfl, e, he, fun _ => Function.bijective_id⟩

/-- If the prescribed entries are already in the image of the base, take `Y = X`.
This includes the empty prescription and works at every eligible level. -/
theorem infra_82_marked_pair_of_base_values {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
    (hbase : ∀ i, ∃ x, (P.assign hμ X).val i = (P.assign hμ X).incl.mapOcc x) :
    ∃ M : MarkedPair K S W P, M.μ = μ ∧
      ∃ e : SystemArrow K S (W.asSystem _ X) (W.asSystem _ M.X),
        W.permitted (X := X) (Y := M.X) e ∧ ∀ v, Function.Bijective (e.onVertex v) := by
  classical
  choose b hb using hbase
  let p := P.assign hμ X
  let f := SystemArrow.refl (W.asSystem hμ X)
  have hf : W.permitted X X f := W.structural_iso X X f (W.isStructIso_refl X)
  have htype : SameGaloisType (asTuple f hf b) p (Equiv.refl _) (Equiv.refl _) := by
    refine ⟨p.ν, p.hν, p.host, p.incl, SystemArrow.refl _, p.incl_arrow,
      W.structural_iso _ _ _ (W.isStructIso_refl _), ?_, fun i => (hb i).symm⟩
    intro v
    ext x
    rfl
  haveI : Finite p.idx := Finite.of_equiv _ (P.arity hμ X).symm
  have hinf := W.eligible_infinite μ hμ
  have hAll : AllDominated f hf p.idx b := by
    intro cIdx c hc
    have hlen := WorkingScheme.sum_mk_lt_of_lt hinf
      ((Cardinal.lt_aleph0_of_finite p.idx).trans_le hinf) hc
    exact IsRelativelyIsolated.of_fragment
      (General.isolation_of_base_values hf (seqJoint b c) (Equiv.refl _) (seqJoint b c)
        (fun _ => rfl) hlen)
  exact ⟨⟨μ, hμ, X, X, f, hf, p.idx, b, Equiv.refl _, htype, hAll⟩,
    rfl, f, hf, fun _ => Function.bijective_id⟩

end AEC
