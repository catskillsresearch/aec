module

public import AEC.Section8.OrderColimit83

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: AEC/Section8/text.md:42
- step: the order maps of the chart colimits are functorial.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

/-- English (Lemma 8.3, 3339): "a fixed set-sized finitary term template F^b" (a template is
functorial in order embeddings, Definition 5.2). The order maps `OCol83.colMap` of the chart colimit
over the nonempty finite subsets send the identity to the identity and compose.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): leaf of `infra_83_eval_template_general`
(`onOrder_id`/`onOrder_comp` of `F^b`); model-independent, about the shared `OCol83`. -/
theorem infra_83_colMap_functor {H : ℕ → Type u} [∀ k, LinearOrder (H k)]
    (h : ∀ {k l : ℕ}, (Fin (k + 1) ↪o Fin (l + 1)) → H k ↪o H l)
    (hid : ∀ k (p : H k), h (idEmb (α := Fin (k + 1))) p = p)
    (hcomp : ∀ {k l m : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (f : Fin (l + 1) ↪o Fin (m + 1))
      (p : H k), h (e.trans f) p = h f (h e p)) :
    (∀ (I : Type u) [LinearOrder I],
      OCol83.colMap h hid hcomp (OrderIso.refl I).toOrderEmbedding =
        (OrderIso.refl _).toOrderEmbedding) ∧
    (∀ (I I' I'' : Type u) [LinearOrder I] [LinearOrder I'] [LinearOrder I'']
      (f : I ↪o I') (g : I' ↪o I''),
      OCol83.colMap h hid hcomp (f.trans g) =
        (OCol83.colMap h hid hcomp f).trans (OCol83.colMap h hid hcomp g)) := by
  sorry

end
end AEC
