import DelaunayGraph
import Lean

/- Optional source navigator. This command runs after the proof is built.
   It reads the list of project modules and writes the local dependency graph. -/
open Lean
set_option maxHeartbeats 0

run_cmd do
  let env ← getEnv
  let mods := (← IO.FS.readFile "Modules.txt").splitOn "\n" |>.map (·.trimAscii.toString)
  let incl : Std.HashSet String := Std.HashSet.ofList mods
  let project (n : Name) : Option String := do
    let i ← env.getModuleIdxFor? n
    let mod := env.header.moduleNames[i]!.toString
    if incl.contains mod then some mod else none
  let file ← IO.FS.Handle.mk "flow.tsv" .write
  let mut todo : Array Name := #[``DT.Paper.main]
  let mut done : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if done.contains n then continue
    done := done.insert n
    let some mod := project n | continue
    let some e := env.find? n | throwError "missing project constant {n}"
    let pos ← findDeclarationRanges? n
    let start := pos.map (·.selectionRange.pos.line) |>.getD 0
    let stop := pos.map (·.range.endPos.line) |>.getD 0
    let kind := match e with
      | .thmInfo _ => "theorem"
      | .defnInfo _ => "definition"
      | .axiomInfo _ => "axiom"
      | .inductInfo _ => "inductive"
      | .ctorInfo _ => "constructor"
      | .recInfo _ => "recursor"
      | .opaqueInfo _ => "opaque"
      | .quotInfo _ => "quotient"
    let mut ds := #[]
    for d in e.getUsedConstantsAsSet do
      if (project d).isSome && n != d then
        ds := ds.push d.toString
        todo := todo.push d
    let names := String.intercalate "\t" (ds.qsort (· < ·)).toList
    file.putStrLn s!"{n}\t{kind}\t{mod}\t{start}\t{stop}\t{names}"
  file.flush
  logInfo m!"Reached {done.size} project constants from DT.Paper.main."

