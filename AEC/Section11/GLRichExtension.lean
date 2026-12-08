module

public import AEC.Section11.GLComplementaryRank

/-!
Rich extensions of geometric systems.

- excerpt: aec.tex 4399 Proposition 11.6(3) "A presentation has an extension by an arrow gaining µ independent complementary coordinates at every active label simultaneously."; 4496 "At every leaf make a further rich extension by Proposition 11.6, so that the root has complementary rank µ over the original X_∅."
- note: "rich extension" is not given a separate definition in aec.tex; it is the extension of Proposition 11.6(3): complementary rank `μ` at every active label. A rich extension is in particular root-rich (`IsRichExtension.rootRich`).
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {n : ℕ} {L : Set (Finset (Fin n))}

/-- `f : X → Y` is a rich extension at `μ`: it gains `μ` complementary coordinates at every active
label (Proposition 11.6(3)). -/
def GeometricArrow.IsRichExtension {X Y : GeometricSystem K n L} (f : GeometricArrow K X Y)
    (μ : Cardinal.{u}) : Prop :=
  ∀ s (hs : s ∈ L), f.complementaryRank s hs = μ

theorem GeometricArrow.IsRichExtension.rootRich {X Y : GeometricSystem K n L}
    {f : GeometricArrow K X Y} {μ : Cardinal.{u}} (h : f.IsRichExtension μ) : f.RootRich μ :=
  h ∅ X.admissible.empty_mem

end
end AEC
