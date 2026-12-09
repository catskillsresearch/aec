module

public import AEC.Section8.Lemma83GeneralStages
public import AEC.Section8.TiedAlongGeneral

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: AEC/Section8/text.md:42
- step: Bounded horizontal arity: transfer of finitely many positions of H to an actual sample.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3366, 3374-3377): "Representation equalities concern fixed
finite tuples of terms and therefore hold in actual homogeneous samples. ... Take an actual sample
homogeneous at these arities ... Choose the sample with order saturation above λ." For finitely many
positions `s` of `H` and any demand `κ` there is an admissible homogeneous sample of size and order
saturation at least `κ` (`Hc.hc`) such that every increasing `|s|`-tuple of its indices has the
type of the bundle of `s`, and the term hull of that bundle embeds into the sample, preserving the
expanded language and sending the bundle to the sample bundle.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): the sample-transfer step shared by
`infra_83_ba_match_general` and `infra_83_ba_mark_general` (the any-scheme analogue of the
single-model `infra_83_sample_toA`/`infra_83_one_match_of_piece` inputs); it is a consequence of
`EvalCol83G.evaluates` and `Hulls83G.hc`, not a new field. -/
theorem infra_83_sample_transfer_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} {Hc : Hulls83G SL} (A : EvalCol83G SL Hc)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T)
    (s : Finset I) (hs : s.Nonempty) (κ : Cardinal.{u}) :
    ∃ (Sm : Hull83.ColorSample (Hull83.TpColorB SL.L SL.r)) (M : Type u) (_ : SL.L.Structure M)
      (base : Sm.α → Fin SL.r → M),
      SL.Adm M ∧ κ ≤ #Sm.α ∧ #Sm.α ≤ SL.sat M ∧ (∀ i, Function.Injective fun a => base a i) ∧
      ∀ (t : Finset Sm.α) (ht : t.card = s.card),
        letI := A.lstr I hI
        Hull83.tpCode (L := SL.L) (Hull83.bundleOf (A.seq I hI) s rfl) =
          Hull83.tpCode (Hull83.bundleOf base t ht) ∧
        ∃ e : Hull83.Hull (L := SL.L) (Hull83.bundleOf (A.seq I hI) s rfl) ↪[SL.L] M,
          ∀ p, e (Quotient.mk _ (Language.Term.var p)) = Hull83.bundleOf base t ht p := by
  have hm : 0 < s.card := hs.card_pos
  obtain ⟨Sm, ⟨M, inst, ⟨hAdm, hsat⟩, base, hinj, hcol⟩, hκ, hhom⟩ := Hc.hc s.card κ
  refine ⟨Sm, M, inst, base, hAdm, hκ, hsat, hinj, fun t ht => ?_⟩
  let _i : SL.L.Structure (A.EH I hI) := A.lstr I hI
  have htp : Hull83.tpCode (L := SL.L) (Hull83.bundleOf (A.seq I hI) s rfl) =
      Hull83.tpCode (Hull83.bundleOf base t ht) := by
    rw [A.evaluates I hI s.card hm s rfl, ← hhom s.card hm le_rfl t ht, hcol]
  have htp' : Hull83.tpCode (L := SL.L) (Hull83.bundleOf (A.seq I hI) s rfl) =
      Hull83.tpCode (Hull83.bundleOf base t ht ∘ id) := htp
  refine ⟨htp, (Hull83.hullEmb (Hull83.bundleOf base t ht)).comp (Hull83.hullMapEmb id htp'),
    fun p => ?_⟩
  show Hull83.hullVal _ (Hull83.hullMap id htp' (Quotient.mk _ (Language.Term.var p))) = _
  rw [Hull83.hullVal_hullMap, Hull83.realize_out_mk id htp']
  rfl

end
end AEC
