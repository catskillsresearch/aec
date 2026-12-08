module

public import AEC.Section7.infra_75s_es_lists
public import AEC.Section7.infra_75s_es_step

/-!
- result: Proposition 7.5 (1), arbitrary working scheme
- step: the recursive copy construction into a level-μ target
- excerpt: aec.tex 2900 "Choose increasing bounded lists c_n, n < ω, exhausting Y; include b, the prescribed initial data, and exhaustions of every vertex by smaller strong submodels. Suppose the image of c_n has already been chosen with the correct full type over X. Let Z_{n+1} ⊆ X isolate tp(b, c_{n+1}/X). The old image and the source list have the same diagram over Z_{n+1}. Saturation in N extends this bounded match to (b, c_{n+1}, Z_{n+1}). Relative isolation makes its full type over X correct. Taking the union gives a map on all of Y fixing X ... The strong-submodel exhaustions and the map criterion in the working package show that this map is an arrow."
- note: piece of `general_proposition_7_5_scheme_embed`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Proposition 7.5 (1) at one level.** At closed levels of the tail, an object `Y`
all-dominated over `X + b` embeds over `X` into every level-`μ` extension `N` of `X` containing a
realization `b'` of the type of `b`, sending `b` to `b'`.

Interpretation (aec.tex 2888, clause 1): "If an extension N of X contains a tuple b' of the same
type over X" -- the hypothesis is stated directly as `tp(b/X) = tp(b'/X)`, with no intermediate
type `p`; the reduction from a type `p` at level `μ` is done (by transitivity at the closed level
`μ`) in `general_proposition_7_5_scheme_embed`. -/
theorem infra_75s_embed_same {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X Y : W.Object μ hμ) {bIdx : Type u}
        (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
        (hf : W.permitted (X := X) (Y := Y) f)
        (b : bIdx → Occurrence K S (W.asSystem hμ Y)), #bIdx < μ →
        AllDominated f hf bIdx b →
        ∀ (N : W.Object μ hμ)
          (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ N))
          (hg : W.permitted (X := X) (Y := N) g)
          (b' : bIdx → Occurrence K S (W.asSystem hμ N)),
          SameGaloisType (asTuple f hf b) (⟨μ, hμ, N, g, hg, bIdx, b'⟩ : TupleOver K S W hμ X)
            (Equiv.refl bIdx) (Equiv.refl bIdx) →
          ∃ h : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hμ N),
            W.permitted (X := Y) (Y := N) h ∧
            SystemArrow.comp f h = g ∧
            ∀ i, h.mapOcc (b i) = b' i := by
  classical
  obtain ⟨T1, h1, HL⟩ := infra_75s_es_lists W hW T5 hT5
  obtain ⟨T2, h2, HS⟩ := infra_75s_es_step W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  rintro μ ⟨m1, m2⟩ hμ X Y bIdx f hf b hb hAll N g hg b' hGal
  obtain ⟨α, c, e, hcard, hmono, hcov, hclose⟩ := HL μ m1 hμ X Y f hf
  have hStep := @HS μ m2 hμ X Y f hf bIdx b hb hAll N g hg b'
  let Stage : ℕ → Type u := fun n => {d : α n → Occurrence K S (W.asSystem hμ N) //
      SameGaloisType (asTuple f hf (seqJoint b (c n)))
        (⟨μ, hμ, N, g, hg, bIdx ⊕ α n, seqJoint b' d⟩ : TupleOver K S W hμ X)
        (Equiv.refl _) (Equiv.refl _)}
  -- Stage 0: "the correct full type over X" of the empty list is tp(b/X) = tp(b'/X).
  have h0 : SameGaloisType
      (asTuple f hf (seqJoint b (PEmpty.elim : PEmpty.{u+1} → Occurrence K S (W.asSystem hμ Y))))
      (⟨μ, hμ, N, g, hg, bIdx ⊕ PEmpty.{u+1},
        seqJoint b' (PEmpty.elim : PEmpty.{u+1} → Occurrence K S (W.asSystem hμ N))⟩ :
          TupleOver K S W hμ X) (Equiv.refl _) (Equiv.refl _) := by
    rcases hGal with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, hv⟩
    refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, ?_⟩
    rintro (i | i)
    · exact hv i
    · exact i.elim
  have d0ex := @hStep PEmpty.{u+1} (α 0)
    (PEmpty.elim : PEmpty.{u+1} → Occurrence K S (W.asSystem hμ Y)) (c 0)
    (PEmpty.elim : PEmpty.{u+1} → α 0) (fun i => i.elim) (hcard 0) PEmpty.elim h0
  let D0 : Stage 0 := ⟨Classical.choose d0ex, (Classical.choose_spec d0ex).2⟩
  have stepEx := fun n (s : Stage n) =>
    @hStep (α n) (α (n + 1)) (c n) (c (n + 1)) (e n) (hmono n) (hcard (n + 1)) s.1 s.2
  let step : ∀ n, Stage n → Stage (n + 1) := fun n s =>
    ⟨Classical.choose (stepEx n s), (Classical.choose_spec (stepEx n s)).2⟩
  let D : ∀ n, Stage n := fun n => Nat.rec (motive := Stage) D0 step n
  have hcompat : ∀ n i, (D (n + 1)).1 (e n i) = (D n).1 i := fun n i =>
    (Classical.choose_spec (stepEx n (D n))).1 i
  obtain ⟨h, hh, hcomp, -, hbm⟩ :=
    hclose N g hg b b' (fun n => (D n).1) hcompat (fun n => (D n).2)
  exact ⟨h, hh, hcomp, hbm⟩

end
end AEC
