/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module
import Lean.Util.Path
import Lean.Environment
import Lean.Util.FoldConsts
import Lean.Data.Json

open Lean System

/-- Include the theorem bodies in module-mode files, which live in the private section. -/
private def readFull (file : FilePath) : IO ModuleData := do
  unless ← (OLeanLevel.private.adjustFileName file).pathExists do
    let (base, _) ← readModuleData file
    if base.isModule then throw (IO.userError s!"missing private data for {file}")
    return base
  let parts ← readModuleDataParts #[file,
    OLeanLevel.server.adjustFileName file, OLeanLevel.private.adjustFileName file]
  let some (data, _) := parts.back? | throw (IO.userError s!"missing data for {file}")
  return data

private def serialize (ci : ConstantInfo) : String :=
  let deps := ci.getUsedConstantsAsSet.toArray.map Name.toString
  let ty : Nat := match ci with
    | .axiomInfo _ => 1
    | _ => if ci.isUnsafe || ci.isPartial then 2 else 0
  (Json.arr #[toJson ci.name.toString, toJson ty, toJson deps]).compress

public def main (args : List String) : IO Unit := do
  let [queue, visited, limit] := args | throw (IO.userError "missing args")
  initSearchPath (← findSysroot)
  let mut todo := (← IO.FS.lines queue).map String.toName
  let mut seen : NameSet := {}
  for s in ← IO.FS.lines visited do seen := seen.insert s.toName
  let mut mem := 0
  let mut i := 0
  let out ← IO.getStdout
  while i < todo.size && mem < limit.toNat! do
    let mod := todo[i]!
    i := i + 1
    if seen.contains mod then continue
    seen := seen.insert mod
    let file ← findOLean mod
    let data ← readFull file
    for src in #[file, OLeanLevel.server.adjustFileName file, OLeanLevel.private.adjustFileName file] do
      if ← src.pathExists then mem := mem + (← src.metadata).byteSize.toNat
    let mut children := #[]
    for imp in data.imports do
      children := children.push imp.module.toString
      unless seen.contains imp.module do todo := todo.push imp.module
    out.putStrLn <| (Json.arr #[toJson mod.toString, toJson children]).compress
    for ci in data.constants do out.putStrLn (serialize ci)
  out.flush
