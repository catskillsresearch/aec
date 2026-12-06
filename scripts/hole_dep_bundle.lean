/-
For each open board tip declaration, list AEC modules in the transitive
definitional dependency cone (constants used, excluding mathlib / Init / Lake).

Usage (repo root, after `lake build`):
  lake env lean scripts/hole_dep_bundle.lean
-/
import AEC
import Lean.Elab.Command
open Lean Elab Command

def isAec (n : Name) : Bool :=
  n.getRoot == `AEC

partial def collectAecDeps (root : Name) : CommandElabM (NameSet × NameSet) := do
  let env ← getEnv
  let mut visited : NameSet := {}
  let mut mods : NameSet := {}
  let mut stack := #[root]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if visited.contains n then continue
    visited := visited.insert n
    match env.find? n with
    | none => pure ()
    | some ci =>
      if let some mod := env.getModuleFor? n then
        if isAec mod then
          mods := mods.insert mod
      for c in ci.getUsedConstantsAsSet do
        if isAec c && !visited.contains c then
          stack := stack.push c
  return (visited, mods)

def emitHole (id : String) (constName : Name) : CommandElabM Unit := do
  let env ← getEnv
  if env.find? constName |>.isNone then
    IO.println s!"HOLE {id}\nMISSING {constName}"
    return
  let (_consts, mods) ← collectAecDeps constName
  let modList := mods.toList.map toString |>.toArray.qsort (· < ·)
  IO.println s!"HOLE {id}"
  IO.println s!"CONST {constName}"
  IO.println s!"NMODS {modList.size}"
  for m in modList do
    IO.println s!"MOD {m}"

/-- Map tip id → fully qualified Lean constant (AEC.\<id\> for infra_* tips). -/
def tipConst (id : String) : Name :=
  Name.mkStr `AEC id

#eval show CommandElabM Unit from do
  -- Open tips from board (keep in sync with holes-graph.json status=open).
  let tips : Array String := #[
    "infra_10_10_remaining", "infra_10_1_remaining", "infra_10_2_remaining",
    "infra_10_4_remaining", "infra_10_5_remaining", "infra_10_6_remaining",
    "infra_10_7_remaining", "infra_10_8_remaining", "infra_10_9_remaining",
    "infra_11_10_remaining", "infra_11_11_remaining", "infra_11_12_remaining",
    "infra_11_13_remaining", "infra_11_6_remaining", "infra_11_7_remaining",
    "infra_11_9_remaining",
    "infra_12_2_remaining", "infra_12_3_remaining", "infra_12_5_remaining",
    "infra_12_6_remaining",
    "infra_14_2_remaining", "infra_14_3_remaining", "infra_14_4_remaining",
    "infra_14_5_remaining",
    "infra_1_2_remaining", "infra_1_3_remaining",
    "infra_82_exists_general", "infra_82_iso_extend_general",
    "infra_82_mixed_preserve_general", "infra_82_mixed_reflect_general",
    "infra_82_orbit_same_level_general", "infra_82_prop75_baf_arbitrary",
    "infra_82_remaining",
    "infra_83_evaluate_on_H_general", "infra_83_remaining",
    "infra_84_remaining", "infra_85_remaining", "infra_86_remaining",
    "infra_9_1_remaining", "infra_9_2_remaining", "infra_9_3_remaining",
    "infra_9_6_remaining", "infra_9_7_remaining", "infra_9_8_remaining"
  ]
  for id in tips do
    emitHole id (tipConst id)
