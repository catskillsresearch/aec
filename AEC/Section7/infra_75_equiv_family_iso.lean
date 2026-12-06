module

public import AEC.Section7.infra_75_equiv_family_commutes
public import AEC.Section2.DirectedLimit

/-!
# Hole tip `infra_75_equiv_family_iso`

A family of language isomorphisms, one per vertex, coming from a covered chain of partial
matches, is a structural isomorphism of the two systems over the base and fixes the
bounded data, once the family commutes with the specified arrows.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_75_equiv_family_iso {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (_hW : IsWorkingPackage W) (_hord : IsOrdinaryScheme W)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X Y Y₂ : W.Object μ hμ}
    (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (_hincl : W.permitted (X := X) (Y := Y) incl)
    (incl₂ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y₂))
    {bIdx : Type u}
    (b : bIdx → Occurrence K S (W.asSystem hμ Y))
    (b₂ : bIdx → Occurrence K S (W.asSystem hμ Y₂))
    (C : CoveredChain W incl incl₂ b b₂)
    (e : (v : S.Vertex) → ((W.asSystem hμ Y).obj v).carrier ≃[K.τ]
      ((W.asSystem hμ Y₂).obj v).carrier)
    (he : ∀ v n (p : ((W.asSystem hμ Y).obj v).carrier × ((W.asSystem hμ Y₂).obj v).carrier),
      p ∈ C.R v n → e v p.1 = p.2) :
    ∃ φ : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hμ Y₂),
      W.IsStructIso (X := Y) (Y := Y₂) φ ∧
      SystemArrow.comp incl φ = incl₂ ∧
      ∀ i, φ.mapOcc (b i) = b₂ i := by
  have hcomm : ∀ {i j} (h : S.specified i j),
      ((e j).toEmbedding).comp ((W.asSystem hμ Y).edge h) =
        ((W.asSystem hμ Y₂).edge h).comp ((e i).toEmbedding) :=
    infra_75_equiv_family_commutes incl incl₂ b b₂ C e he
  let φ : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hμ Y₂) :=
    { onVertex := fun v => (e v).toEmbedding
      onVertex_strong := fun v => strong_of_equiv K (e v) ((W.asSystem hμ Y).inK v)
      comm := hcomm }
  refine ⟨φ, ?_, ?_, ?_⟩
  · exact (_hord (X := Y) (Y := Y₂) φ).mpr fun v => (e v).bijective
  · apply SystemArrow.ext
    intro v
    ext x
    obtain ⟨n, hn⟩ := C.base v x
    exact he v n (incl.onVertex v x, incl₂.onVertex v x) hn
  · intro i
    obtain ⟨hvert, n, hmem⟩ := C.mark i
    have happly := he (b i).1 n
      ((b i).2,
        cast (congrArg (fun v => ((W.asSystem hμ Y₂).obj v).carrier) hvert.symm) (b₂ i).2)
      hmem
    have happly' : (e (b i).1) (b i).2 =
        cast (congrArg (fun v => ((W.asSystem hμ Y₂).obj v).carrier) hvert.symm) (b₂ i).2 :=
      happly
    refine Sigma.ext hvert ?_
    change ((e (b i).1) (b i).2) ≍ (b₂ i).2
    rw [happly']
    exact cast_heq _ _

end
end AEC
