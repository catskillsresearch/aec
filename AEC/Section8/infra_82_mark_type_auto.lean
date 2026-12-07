module

public import AEC.Section8.Lemma82PointedGeneralSupport
public import AEC.Section7.GeneralIsolation
public import AEC.Section6.BoundedProducts

/-!
At an amalgamation level, a base automorphism preserves the Galois type of a marked pair's mark.
The prescription commutes with the automorphism, the mark realizes the prescription, and the two
witnesses compose.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_82_mark_type_auto {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W)
    (P : StationaryPrescription K S W) (hiso : P.CommutesWithIso)
    (N : MarkedPair K S W P) (hap : General.AmalgamationAt W N.hμ)
    (e : SystemArrow K S (W.asSystem N.hμ N.X) (W.asSystem N.hμ N.X))
    (he : W.permitted (X := N.X) (Y := N.X) e)
    (hbij : ∀ v, Function.Bijective (e.onVertex v))
    (hassign : (P.assign N.hμ N.X).ν = N.μ) :
    let mark := asTuple N.incl N.incl_arrow N.b
    SameGaloisType mark (mark.restrict e he) (Equiv.refl mark.idx) (Equiv.refl mark.idx) := by
  intro mark
  let A := P.assign N.hμ N.X
  have hmark : mark.ν = N.μ := rfl
  have hR : SameGaloisType mark A N.realEq (Equiv.refl A.idx) := N.realizes
  have hκ : (P.arity N.hμ N.X).trans (P.arity N.hμ N.X).symm = Equiv.refl A.idx :=
    Equiv.self_trans_symm (P.arity N.hμ N.X)
  have hk : SameGaloisType A (A.restrict e he) (Equiv.refl A.idx) (Equiv.refl A.idx) := by
    have hk0 := hiso N.X N.X e he hbij
    rw [hκ] at hk0
    exact hk0
  have hRe := infra_82_sameGalois_restrict_general e he hR
  have hAR : (A.restrict e he).ν = N.μ := hassign
  have hMr : (mark.restrict e he).ν = N.μ := rfl
  have h14 := General.isolation_trans (W := W) hW hap hmark hassign hAR hR hk
  have hBoth := General.isolation_trans (W := W) hW hap hmark hAR hMr h14 hRe.symm
  rcases hBoth with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, hv⟩
  refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, fun j => ?_⟩
  have h := hv (N.realEq j)
  have hkey : N.realEq.symm (N.realEq j) = j := N.realEq.symm_apply_apply j
  have h' := hkey ▸ h
  change (f1.mapOcc (mark.val j)) = f2.mapOcc ((mark.restrict e he).val j)
  exact h'

end
end AEC
