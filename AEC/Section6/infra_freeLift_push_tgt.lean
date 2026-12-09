module

public import AEC.Section6.FreeExtension
public import AEC.Section5.NamedWorkingScheme

/-!
- result: Theorem 6.10, internal lemma
- source: aec.tex:2710
- step: push a free lift along a permitted arrow of the target host.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- REPAIR OF STUB DECOMPOSITION (not a paper statement). The old
`infra_freeLift_congr_tgt` replaced the target by a Galois-equivalent tuple on an
unrelated host. The step that Lemma 8.4 uses is a permitted arrow of the host.
aec.tex 2105: an arrow "sends every list to a D-equal list". `diagram_preserved` needs the
joint list shorter than both levels of that arrow, so the index and the sequence's `τ`
are bounded at `q.ν` and at the level of `H'`. The sequence is named because
`IsFreeLift` hides it. No Lemma 6.9. -/
theorem infra_freeLift_push_tgt {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ ν ρ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible} {hρ : ρ ∈ W.eligible}
    {A : W.Object μ hμ} {B : W.Object ν hν}
    {p : TupleOver K S W hμ A} {q : TupleOver K S W hν B}
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hν B))
    (hf : W.permitted (X := A) (Y := B) f)
    (e : p.idx ≃ q.idx)
    (hGal : SameGaloisType p (q.restrict f hf) e (Equiv.refl q.idx))
    (I : ApproximationSequence p)
    (hmaj : ∀ {ι : Type u} (Z : ι → Occurrence K S (W.asSystem hν B)),
      #ι ≤ I.τ →
      ∃ (Z0 : ι → Occurrence K S (W.asSystem hμ A))
        (xs : p.idx ⊕ ι → Occurrence K S (W.asSystem q.hν q.host)),
        IsMajorityValue I Z0 q.hν q.host xs)
    {H' : W.Object ρ hρ}
    (g : SystemArrow K S (W.asSystem q.hν q.host) (W.asSystem hρ H'))
    (hg : W.permitted (X := q.host) (Y := H') g)
    (hidxν : #p.idx < q.ν) (hidxρ : #p.idx < ρ)
    (hτν : I.τ < q.ν) (hτρ : I.τ < ρ) :
    IsFreeLift p
      (⟨ρ, hρ, H', SystemArrow.comp q.incl g, W.comp q.incl g q.incl_arrow hg, q.idx,
          fun i => g.mapOcc (q.val i)⟩ : TupleOver K S W hν B)
      f hf e := by
  sorry

end
end AEC
