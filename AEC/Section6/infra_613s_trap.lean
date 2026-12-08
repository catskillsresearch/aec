module

public import AEC.Section7.GeneralPackage

/-!
- result: Proposition 6.13 (local character and continuity), arbitrary working scheme
- step: a long approximation sequence over the union of a chain has a long subsequence trapped in one stage
- excerpt: aec.tex 2746 "Let (A_i : i < δ) be an increasing chain of objects at one eligible level µ, whose union A has size µ, and let δ be a nonzero limit ordinal. If p = tp(v/A) and either v is finite or |v| < cf(δ), then p is free from some A_i."
- note: any-scheme port of `infra_613_trap_in_stage` (`AEC/Section6/LocalCharacter.lean`): if the length is below `cf δ` the whole concatenation lies in one stage; otherwise pigeonhole the copies along a cofinal spine (regular length above `cf δ`). Piece of `infra_613s_bounded`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Trap in a stage (any scheme).** -/
theorem infra_613s_trap {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    (C : General.SameLevelChain W hμ)
    (p : TupleOver K S W hμ C.unionObj)
    (seq : ApproximationSequence p)
    (hidxCof : #p.idx < C.δ.cof) (hidxμ : #p.idx < μ) (hτμ : seq.τ < μ)
    (hprod : #seq.κIndex * #p.idx < μ) (hlen : seq.τ + aleph0 < #seq.κIndex)
    (hκμ : #seq.κIndex < μ) (hreg : (#seq.κIndex).IsRegular)
    (hside : #seq.κIndex < C.δ.cof ∨ C.δ.cof < #seq.κIndex) :
    ∃ i : Ordinal.{u}, ∃ hi : i < C.δ,
      ∃ seq' : ApproximationSequence
        (p.restrict (C.toUnion i hi) (C.toUnion_arrow i hi)),
        ∃ emb : seq'.κIndex ↪ seq.κIndex,
          seq'.τ = seq.τ ∧
          seq.τ + aleph0 < #seq'.κIndex ∧
          #seq'.κIndex < μ ∧
          ∀ s j, (C.toUnion i hi).mapOcc (seq'.family s j) = seq.family (emb s) j := by
  sorry

end
end AEC
