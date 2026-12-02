module

public import AEC.Section8.Lemma83SampleLikeY
public import AEC.Section8.Lemma83Isolation

@[expose] public section

/-!
# Lemma 8.3 for the Prop 5.6 scheme: good ret codes from matches into ret-samples

In a ret-admitted sample (`RetSampleLike`) the codes are a bijection onto the base `J` and `eX`
is onto, so the codes cover the image of every match of `X_I`; the count of good evaluation
indices of `infra_83_good_codes_of_match` then needs only the `Y_I`-match and the sort
intersection.
-/

universe u

open Cardinal FirstOrder FirstOrder.Language

namespace AEC

variable {K : AbstractElementaryClass.{u}}

/-- **Few retractions move a small set (proved).** English (Lemma 8.3 proof, (7)): "For each
`Z ⊆ X` with `|Z| ≤ χ`, all but at most `|Z| + ℵ₀` of these retractions fix `Z` pointwise."
From Cor 6.16 `almost_id` (each point is moved by finitely many `r_i`). -/
theorem infra_83_retr_fix_small (P : SingleModelData K)
    {Pr : StationaryPrescription K oneVertexShape P.scheme}
    {M : MarkedPair K oneVertexShape P.scheme Pr}
    (R : ApproximateRetraction K oneVertexShape P.scheme M.hμ M.X M.Y M.incl)
    (Z : Set ((P.scheme.asSystem M.hμ M.X).obj PUnit.unit).carrier) :
    #{i : R.index | ∃ z ∈ Z, (R.retr i).onVertex PUnit.unit
        (M.incl.onVertex PUnit.unit z) ≠ z} ≤ #Z + ℵ₀ := by
  have hsub : {i : R.index | ∃ z ∈ Z, (R.retr i).onVertex PUnit.unit
        (M.incl.onVertex PUnit.unit z) ≠ z} ⊆ ⋃ z ∈ Z, {i : R.index | (R.retr i).onVertex PUnit.unit
        (M.incl.onVertex PUnit.unit z) ≠ z} := by
    rintro i ⟨z, hz, hi⟩
    exact Set.mem_biUnion hz hi
  refine (Cardinal.mk_le_mk_of_subset hsub).trans ((Cardinal.mk_biUnion_le _ Z).trans ?_)
  have hfin : ∀ z : Z, #{i : R.index | (R.retr i).onVertex PUnit.unit
        (M.incl.onVertex PUnit.unit z) ≠ z} ≤ ℵ₀ := by
    intro z
    have : Finite {i : R.index // (R.retr i).onVertex PUnit.unit
        (M.incl.onVertex PUnit.unit z) ≠ z} := R.almost_id ⟨_, z.1⟩
    exact (Cardinal.lt_aleph0_of_finite _).le
  refine (mul_le_mul_right (ciSup_le' hfin) _).trans ?_
  exact (Cardinal.mul_le_max _ _).trans (by
    rw [max_assoc, max_self]
    exact max_le le_self_add le_add_self)


/-- **Majority of retained retractions fix a small set (proved).** English (Lemma 8.3 proof, (7)):
"retain a set of `κ` selected retractions with `χ + ℵ₀ < κ` … For each `Z ⊆ X` with `|Z| ≤ χ`,
all but at most `|Z| + ℵ₀` of these retractions fix `Z` pointwise." Hence exactly `κ` of the
retained retractions fix `Z` pointwise (the majority used with Lemma 6.11). -/
theorem infra_83_retr_majority (P : SingleModelData K)
    {Pr : StationaryPrescription K oneVertexShape P.scheme}
    {M : MarkedPair K oneVertexShape P.scheme Pr}
    (R : ApproximateRetraction K oneVertexShape P.scheme M.hμ M.X M.Y M.incl)
    (Z : Set ((P.scheme.asSystem M.hμ M.X).obj PUnit.unit).carrier)
    (S : Set R.index) {κ : Cardinal.{u}} (hS : #S = κ) (hZ : #Z + ℵ₀ < κ) :
    #{i : R.index | i ∈ S ∧ ∀ z ∈ Z, (R.retr i).onVertex PUnit.unit
        (M.incl.onVertex PUnit.unit z) = z} = κ := by
  set bad := {i : R.index | ∃ z ∈ Z, (R.retr i).onVertex PUnit.unit
        (M.incl.onVertex PUnit.unit z) ≠ z}
  have hbad : #bad < κ := (infra_83_retr_fix_small P R Z).trans_lt hZ
  have hκ : ℵ₀ ≤ κ := le_add_self.trans hZ.le
  have heq : {i : R.index | i ∈ S ∧ ∀ z ∈ Z, (R.retr i).onVertex PUnit.unit
        (M.incl.onVertex PUnit.unit z) = z} = S \ bad := by
    ext i
    simp [bad]
  rw [heq]
  refine le_antisymm ((Cardinal.mk_le_mk_of_subset Set.sdiff_subset).trans hS.le) ?_
  by_contra hlt
  rw [not_le] at hlt
  have h1 := Cardinal.le_mk_sdiff_add_mk S bad
  rw [hS] at h1
  exact absurd h1 (not_le.mpr (Cardinal.add_lt_of_lt hκ hlt hbad))

end AEC
