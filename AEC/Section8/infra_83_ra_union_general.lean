module

public import AEC.Section8.RemoveArity83


/-!
- result: Lemma 8.3 (The marked-pair template)
- source: AEC/Section8/text.md:42
- step: Removing the arity restriction: the union map.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **The union map** (proof of Lemma 8.3, aec.tex 3387, 3392): "We construct an arrow Y_H → V over
X_H, taking b to b'. ... The included vertex witness models give strongness of the union map."
Nested matches `d n` of an exhausting list `c n` with the correct full types over `X` glue to a
permitted arrow `Y → N` over `X` sending `b` to `b'`: strong at each vertex by the witness
cover (`StageCover83`, `LS83.strong_of_directed_cover`), permitted by the exhaustion criterion of
the working package (Definition 5.2(4)); the any-list form of the union step of
`infra_75s_es_lists`.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): fourth piece of
`infra_83_remove_arity_general`. -/
theorem infra_83_ra_union_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) (X Y N : W.Object μ hμ)
    (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y)) (hf : W.permitted (X := X) (Y := Y) f)
    (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ N)) (hg : W.permitted (X := X) (Y := N) g)
    {bIdx : Type u} (b : bIdx → Occurrence K S (W.asSystem hμ Y))
    (b' : bIdx → Occurrence K S (W.asSystem hμ N))
    {α : ℕ → Type u} (c : ∀ n, α n → Occurrence K S (W.asSystem hμ Y)) (e : ∀ n, α n → α (n + 1))
    (hcard : ∀ n, #(α n) < μ) (hce : ∀ n i, c (n + 1) (e n i) = c n i)
    (hcov : ∀ o, ∃ n i, c n i = o) (hSC : StageCover83 c)
    (d : ∀ n, α n → Occurrence K S (W.asSystem hμ N)) (hd : ∀ n i, d (n + 1) (e n i) = d n i)
    (hGal : ∀ n, SameGaloisType (asTuple f hf (seqJoint b (c n)))
      (⟨μ, hμ, N, g, hg, bIdx ⊕ α n, seqJoint b' (d n)⟩ : TupleOver K S W hμ X)
      (Equiv.refl _) (Equiv.refl _)) :
    ∃ h : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hμ N),
      W.permitted (X := Y) (Y := N) h ∧ SystemArrow.comp f h = g ∧
      ∀ i, h.mapOcc (b i) = b' i := by
  sorry

end
end AEC
