import Lean
import Lean.Replay

/- L5 verifier. This program is outside the mathematical library.
Read every compiled part and give the local constants jointly to the kernel.
Reconstruct the dependency closure from expressions, without the axiom cache. -/
open Lean

def inspectClosure (ke : Kernel.Environment) (label : String) (seeds : List Name)
    (localDecls : Std.HashMap Name ConstantInfo) : IO Unit := do
  let mut stack := seeds
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  let mut localCount := 0
  while !stack.isEmpty do
    let n := stack.head!
    stack := stack.tail!
    if seen.contains n then continue
    seen := seen.insert n
    if localDecls.contains n then localCount := localCount + 1
    let some ci := (ke.find? n).orElse (fun _ => localDecls[n]?) |
      throw <| IO.userError s!"Unknown constant: {n}"
    if label != "ALL" && localDecls.contains n && (ci.isUnsafe || ci.isPartial) then
      throw <| IO.userError s!"Non-logical helper in the dependency graph of {label}: {n}"
    if let .axiomInfo _ := ci then
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throw <| IO.userError s!"Unexpected postulate {n} from {label}"
      axioms := axioms.insert n
    for dep in ci.getUsedConstantsAsSet do
      if !seen.contains dep then stack := dep :: stack
  IO.println s!"CLOSURE {label} total={seen.size} local={localCount} axioms={axioms.toList.map toString |>.mergeSort}"

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let file :: rest := args | throw <| IO.userError "Expected a module list followed by optional target names"
  let mods := (← IO.FS.lines file).filter (· != "")
  if mods.isEmpty then throw <| IO.userError "No modules"
  let base ← importModules #[{ module := `Mathlib }] {} (trustLevel := 0) (level := .private)
  for m in base.header.moduleNames do
    if (`NeonLean).isPrefixOf m || mods.contains m.toString then
      throw <| IO.userError s!"Local import already in base {m}"
  IO.println s!"BASE Mathlib, {base.header.moduleNames.size} modules, no local modules"
  let mut data : Std.HashMap Name ConstantInfo := {}
  let mut theoremCount := 0
  for str in mods do
    let m := str.toName
    let obj ← findOLean m
    let mut files := #[obj]
    let server := OLeanLevel.server.adjustFileName obj
    let priv := OLeanLevel.private.adjustFileName obj
    if ← server.pathExists then files := files.push server
    if ← priv.pathExists then files := files.push priv
    let parts ← readModuleDataParts files
    let some (md, _) := parts.back? | throw <| IO.userError s!"No data for {m}"
    if md.isModule && files.size != 3 then throw <| IO.userError s!"Missing private parts for {m}"
    unless md.constNames.size == md.constants.size do throw <| IO.userError s!"Index length in {m}"
    IO.println s!"MODULE {m} parts={files.size} declarations={md.constants.size} path={obj}"
    for name in md.constNames, ci in md.constants do
      unless name == ci.name do throw <| IO.userError s!"Name mismatch {name}"
      if ci.isUnsafe || ci.isPartial then
        unless ci.isDefinition && name == `NeonLean.pairedRoots._unsafe_rec do
          throw <| IO.userError s!"Unexpected non-logical constant: {name}"
        IO.println s!"CODEGEN excluded by Lean.Replay: {name} unsafe={ci.isUnsafe} partial={ci.isPartial}"
      if let .axiomInfo _ := ci then throw <| IO.userError s!"Local postulate {name}"
      if (base.toKernelEnv.find? name).isSome then
        throw <| IO.userError s!"Shadowing base declaration {name} in {m}"
      if let some first := data[name]? then
        match first, ci with
        | .thmInfo a, .thmInfo b =>
          unless a == b do throw <| IO.userError s!"Different theorem data {name} in {m}"
          IO.println s!"REPEAT identical theorem {name} in {m}"
          continue
        | _, _ => throw <| IO.userError s!"Repeated non-theorem {name} in {m}"
      if let .thmInfo _ := ci then theoremCount := theoremCount + 1
      data := data.insert name ci
  if data.isEmpty then throw <| IO.userError "Empty local declaration set"
  let logical := data.filter (fun _ ci => !ci.isUnsafe && !ci.isPartial)
  let checked ← base.toKernelEnv.replay logical
  for (n, ci) in logical.toList do
    let some c := checked.find? n | throw <| IO.userError s!"No kernel result for {n}"
    unless c.type == ci.type do throw <| IO.userError s!"Kernel type changed for {n}"
  IO.println s!"REPLAY accepted modules={mods.size} declarations={logical.size} theorems={theoremCount}"
  inspectClosure checked "LOGICAL" (logical.toList.map Prod.fst) data
  inspectClosure checked "ALL" (data.toList.map Prod.fst) data
  for target in rest do
    unless data.contains target.toName do throw <| IO.userError s!"Missing target {target}"
    inspectClosure checked target [target.toName] data
  IO.println "OK joint kernel replay and raw expression audit"
