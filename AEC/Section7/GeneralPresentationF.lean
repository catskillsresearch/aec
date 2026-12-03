module

public import AEC.Section7.General615
public import AEC.Section5.Results

@[expose] public section

/-!
# The instance `G = F` of Proposition 6.15's presentation data (Corollary 6.16)

For `G = F` the orders at which `G(J)` is an object are the padded orders (Lemma 5.4, aec.tex 2152:
"Consequently F (I) is an object whenever I has eligible cardinality µ and contains a well-ordered subset of
cardinality µ. We call such an order padded. Order embeddings between padded orders induce arrows, also
between different eligible levels. If the diagram conditions of the package hold, diagrams on bounded term
lists in padded orders are natural as well."). The strips are built from padded orders, as aec.tex 3345
does ("We may take J, Z, and a further order W, to be padded dense orders. Padding means that the order has a
well-ordered subset of its own cardinality. In addition, W has many disjoint convex substrips, each of the
level size."), so every `S ∪ V` used at aec.tex 4828 is padded.
-/

universe u

open Cardinal FirstOrder

namespace AEC.General

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- Padding transfers along an order embedding into an order of the same cardinality (Lemma 5.4:
"Their images are well-ordered; if necessary, enlarge each image by a padding subset in the target"). This
is the `adm_mono` field of the presentation data for `G = F`. -/
theorem isPadded_of_embedding {I J : Type u} [LinearOrder I] [LinearOrder J] (hI : IsPadded I)
    (f : I ↪o J) (h : #J = #I) : IsPadded J := by
  obtain ⟨s, hs, hwf⟩ := hI.padded
  refine ⟨⟨f '' s, ?_, ?_⟩⟩
  · rw [Cardinal.mk_image_eq f.injective, hs, h]
  · let g : ↥(f '' s) → ↥s := fun x => ⟨Classical.choose x.2, (Classical.choose_spec x.2).1⟩
    have hg : ∀ x : ↥(f '' s), f (g x) = x := fun x => (Classical.choose_spec x.2).2
    have hrel : RelEmbedding ((· < ·) : ↥(f '' s) → ↥(f '' s) → Prop) ((· < ·) : ↥s → ↥s → Prop) :=
      { toFun := g
        inj' := fun x y hxy => Subtype.ext (by rw [← hg x, ← hg y, hxy])
        map_rel_iff' := fun {x y} => by
          change (g x : I) < (g y : I) ↔ (x : J) < (y : J)
          rw [← f.lt_iff_lt, hg x, hg y] }
    exact hrel.wellFounded hwf

/-- A substrip built padded makes every `S ∪ V` with bounded `S` padded: `S ∪ V ⊇ V` has the cardinality
`µ` of `V`. This is the hypothesis `hVadm` of `general_proposition_6_15` for `G = F`. -/
theorem isPadded_union_bounded {Γ : Type u} [LinearOrder Γ] {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ)
    (V : Set Γ) (hV : IsPadded ↥V) (hVc : #V = μ) (S0 : Set Γ) (hS0 : #S0 < μ) :
    IsPadded ↥(S0 ∪ V) := by
  refine isPadded_of_embedding hV
    (OrderEmbedding.ofStrictMono (fun x => ⟨x.1, Set.subset_union_right x.2⟩) (fun _ _ h => h)) ?_
  rw [hVc]
  refine le_antisymm ((mk_union_le _ _).trans ?_) (hVc ▸ mk_le_mk_of_subset Set.subset_union_right)
  rw [hVc]; exact (add_eq_right hμ hS0.le).le

/-- **The presentation data for `G = F` (`general_presentationData_F`).** For a working package `W`, across
the eligible levels (`NaturalPresentation`), the template `F = W.template` with its finite-support labels is presentation data in
the sense of Proposition 6.15 with `Adm` = padding: `F(J)` is an object for padded `J` of size `µ`, order
embeddings of padded orders give arrows (also between eligible levels), and diagrams of term lists in padded orders are natural (Lemma 5.4,
aec.tex 2152). `adm_mono` is `isPadded_of_embedding`. -/
theorem general_presentationData_F (W : WorkingScheme K S) (hW : IsWorkingPackage W) :
    ∃ fs : W.template.FiniteSupport, Nonempty (NaturalPresentation W fs (fun J _ => IsPadded J)) := by
  sorry

end AEC.General
