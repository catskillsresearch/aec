module

public import Lean
public import Solution
public import AECAudit

@[expose] public section

open Lean

def isNoiseName (n : Name) : Bool :=
  let s := n.toString
  ((s.splitOn "._proof_").length > 1) || ((s.splitOn ".match_").length > 1) ||
  ((s.splitOn ".rec").length > 1) || ((s.splitOn ".casesOn").length > 1) ||
  ((s.splitOn ".noConfusion").length > 1) || ((s.splitOn ".below").length > 1) ||
  ((s.splitOn ".brecOn").length > 1) || ((s.splitOn ".binductionOn").length > 1) ||
  ((s.splitOn ".sizeOf_spec").length > 1) || ((s.splitOn "._cstage").length > 1) ||
  ((s.splitOn "._closed_").length > 1) || ((s.splitOn "._sunfold").length > 1) ||
  ((s.splitOn "._eq_").length > 1) || s.endsWith ".mk" || s.endsWith ".inj" ||
  s.endsWith ".injEq" || s.endsWith ".ctorIdx" || s.endsWith ".toCtorIdx"

def modToFile (m : Name) : String :=
  (m.toString.replace "." "/") ++ ".lean"

def kindOf (env : Environment) (n : Name) (info : ConstantInfo) : String :=
  if isStructure env n then "structure"
  else match info with
    | .thmInfo _ => "theorem"
    | .defnInfo _ => "def"
    | .inductInfo _ => "inductive"
    | .opaqueInfo _ => "opaque"
    | .axiomInfo _ => "axiom"
    | .ctorInfo _ => "ctor"
    | .recInfo _ => "rec"
    | .quotInfo _ => "quot"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Solution }, { module := `AECAudit }] {}
  -- 1. Compute exact kernel closure of shelah_eventual_categoricity_uniform and eventually_categorical_of_unbounded
  let mut closure : NameSet := {}
  let mut stack : Array Name := #[`AEC.shelah_eventual_categoricity_uniform, `AEC.eventually_categorical_of_unbounded]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if closure.contains n then continue
    closure := closure.insert n
    if let some info := env.find? n then
      for dep in info.getUsedConstantsAsSet do
        if !closure.contains dep then
          stack := stack.push dep

  -- 2. Collect all project declarations in AEC* and AECAudit*
  let mut entries : Array (String × Json) := #[]
  let mut nClosure := 0
  let mut nAudit := 0
  for (n, info) in env.constants.map₁.toList do
    if isNoiseName n then continue
    if let some mi := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[mi.toNat]!
      let ms := m.toString
      let isAEC := ms == "AEC" || ms.startsWith "AEC."
      let isAudit := ms == "AECAudit" || ms.startsWith "AECAudit."
      if !isAEC && !isAudit then continue
      let k := kindOf env n info
      if k == "ctor" || k == "rec" || k == "quot" then continue
      let inCl := closure.contains n
      if inCl then nClosure := nClosure + 1
      if isAudit then nAudit := nAudit + 1
      let line : Nat := match Lean.declRangeExt.find? env n with
        | some dr => dr.range.pos.line
        | none => 0
      -- Direct project dependencies (excluding self and noise)
      let mut deps : Array String := #[]
      for d in info.getUsedConstantsAsSet do
        if d == n || isNoiseName d then continue
        if let some dmi := env.getModuleIdxFor? d then
          let dm := env.header.moduleNames[dmi.toNat]!.toString
          if dm == "AEC" || dm.startsWith "AEC." || dm == "AECAudit" || dm.startsWith "AECAudit." then
            if !env.isProjectionFn d then
              deps := deps.push d.toString
      deps := deps.qsort (· < ·)
      let obj := Json.mkObj [
        ("module", Json.str ms),
        ("file", Json.str (modToFile m)),
        ("line", Json.num line),
        ("kind", Json.str k),
        ("in_closure", Json.bool inCl),
        ("in_audit", Json.bool isAudit),
        ("deps", Json.arr (deps.map Json.str))
      ]
      entries := entries.push (n.toString, obj)

  IO.FS.createDirAll ".build/aec"
  let j := Json.mkObj entries.toList
  IO.FS.writeFile ".build/aec/writeup_meta.json" j.compress
  IO.println s!"Wrote .build/aec/writeup_meta.json: total={entries.size}, in_closure={nClosure}, in_audit={nAudit}"

end
