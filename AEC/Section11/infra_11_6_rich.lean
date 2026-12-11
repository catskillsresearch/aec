module

public import AEC.Section11.Proposition116Clauses

/-!
- result: Proposition 11.6 (Tiled presentations)
- source: aec.tex 4388-4422
- step: clause (3), simultaneous rich extension.
- excerpt: 4399 '3. A presentation has an extension by an arrow gaining µ independent complementary coordinates at every active label simultaneously.'; 4420 'To obtain simultaneous gains, enlarge all tiles with µ fresh points and, if desired, enlarge the buffers. ... Hence the complementary rank at t is µ. The preceding arrow assertion allows any old pieces to extend, and Lemma 11.4 combines the relative choices into one partition. This proves the simultaneous assertion.'
- note: pre-decomposition of `proposition_11_6` (Dec 8); interpretation of the statement in `Proposition116Clauses.lean`, not a repair.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Proposition 11.6(3). -/
theorem infra_11_6_rich (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∀ T : PointedOrderTemplate D, ∃ μ0 : Cardinal.{u}, ∀ μ, μ0 ≤ μ → ℵ₀ ≤ μ →
      Prop116Rich T n L μ := by
  /- Proof notes for a later attempt (aec.tex 4420):
     * Plan: enlarge every tile of `d` by `μ` fresh points (an embedding `e : d ↪ d'` of tiled
       orders with `d'.IsAt μ`), take the system `Y` presenting `d'` from
       `infra_11_6_presents`, and read the arrow `X → Y` off `tiledEmb` /
       `infra_11_6_arrows` (proved). The old pieces of `X` extend to a witnessing partition of
       `Y` by `Lemma114Extend`; `Repiece.lean` re-pieces `Y` along that partition so that the
       arrow is a piece-carrying `GeometricArrow`.
     * Not available yet: `Prop116Rich` asks for `Y.UniformAt μ` and complementary rank `μ` at
       every active label. Both need `μ` independent fresh points over the enlarged lower base
       (the strict-growth step), i.e. the rank clause 11.6(1) for the enlarged tiles. That clause
       is blocked on `corollary_10_10`, whose chain still goes through `infra_10_9_bad_pair`
       (open: `infra_10_8_prescription`, `infra_9_3_remaining`, `infra_9_8_remaining`).
     * `infra_11_6_presents` itself needs the same rank input (`UniformAt` includes
       `pieceRank = μ`), so `presents` should be closed first; `rich` is then the re-piecing of
       its output plus the complementary-rank count.
  -/
  sorry

end
end AEC
