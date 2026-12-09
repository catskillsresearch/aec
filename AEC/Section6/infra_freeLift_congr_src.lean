module

public import AEC.Section6.FreeExtension
public import AEC.Section7.GeneralIsolation

/-!
- result: Theorem 6.10, internal lemma
- source: aec.tex:2710
- step: move a free lift across a Galois identification of the source tuple.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- REPAIR OF STUB DECOMPOSITION (not a paper statement). Replacing the source by a
Galois-equivalent tuple is transitivity of Galois types (`infra_79s_trans_at`), which
needs `IsWorkingPackage` and `General.AmalgamationAt` at the common host level, and the
sequence moves by `infra_79s_diagramEq_of_sameGalois`, which needs `#p.idx < μ` and
`I.τ < μ`. Both hosts sit at the base level `μ`, and the target host is at most `μ`.
At Lemma 8.4's ready levels the tuples are shorter than `ν` and amalgamation holds on
the retraction subclass. The sequence is named so the bound on `τ` can be assumed. -/
theorem infra_freeLift_congr_src {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W)
    {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {A : W.Object μ hμ} {B : W.Object ν hν}
    {p p' : TupleOver K S W hμ A} {q : TupleOver K S W hν B}
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hν B))
    (hf : W.permitted (X := A) (Y := B) f)
    (e : p.idx ≃ q.idx) (e' : p.idx ≃ p'.idx)
    (hap : General.AmalgamationAt W p.hν)
    (hpν : p.ν = μ) (hp'ν : p'.ν = μ) (hqν : q.ν ≤ μ)
    (hidx : #p.idx < μ)
    (I : ApproximationSequence p) (hτ : I.τ < μ)
    (hmaj : ∀ {ι : Type u} (Z : ι → Occurrence K S (W.asSystem hν B)),
      #ι ≤ I.τ →
      ∃ (Z0 : ι → Occurrence K S (W.asSystem hμ A))
        (xs : p.idx ⊕ ι → Occurrence K S (W.asSystem q.hν q.host)),
        IsMajorityValue I Z0 q.hν q.host xs)
    (hGal : SameGaloisType p (q.restrict f hf) e (Equiv.refl q.idx))
    (hs : SameGaloisType p p' e' (Equiv.refl p'.idx)) :
    IsFreeLift p' q f hf (e'.symm.trans e) := by
  sorry

end
end AEC
