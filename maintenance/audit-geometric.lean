import VOA.Maintained
import VOA.Moonshine.MoonshineCNGeometry
import Lean
open Lean
set_option maxHeartbeats 0
private def auditMoonshine : Lean.CoreM Unit := do
  let env ← getEnv
  let ownModules := env.header.moduleNames.filter (fun n => (Name.str Name.anonymous "VOA").isPrefixOf n)
  let tauModules := env.header.moduleNames.filter (fun n => (Name.str Name.anonymous "TauCeti").isPrefixOf n)
  unless ownModules.size == 4988 do
    throwError "Expected exact 4988-module VOA closure, found {ownModules.size}"
  let allowed := #["propext", "Classical.choice", "Quot.sound"]
  let mut rows : Array Json := #[]
  let mut theoremCount : Nat := 0
  let mut badCount : Nat := 0
  for (name, info) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let origin := env.header.moduleNames[idx.toNat]!
      if (Name.str Name.anonymous "VOA").isPrefixOf origin || (Name.str Name.anonymous "TauCeti").isPrefixOf origin then
        let kind := match info with
          | .thmInfo _ => "theorem"
          | .defnInfo _ => "definition"
          | .opaqueInfo _ => "opaque"
          | .axiomInfo _ => "axiom"
          | _ => "structural"
        if kind == "theorem" then theoremCount := theoremCount + 1
        let axioms ← Lean.collectAxioms name
        let bad := axioms.filter (fun ax => !allowed.contains ax.toString)
        if !bad.isEmpty then
          badCount := badCount + 1
          if badCount ≤ 30 then logInfo m!"UNEXPECTED_AXIOMS {name}: {bad}"
        rows := rows.push <| Json.mkObj [
          ("name", toJson name.toString), ("module", toJson origin.toString),
          ("kind", toJson kind), ("axioms", toJson (axioms.map Name.toString))]
        if rows.size % 10000 == 0 then
          liftM (show IO Unit from do
            let out ← IO.getStdout
            out.putStrLn s!"GEOMETRY_AUDIT declarations={rows.size} theorems={theoremCount} unexpected={badCount}"
            out.flush)
  let summary := Json.mkObj [
    ("closure_modules", toJson ownModules.size), ("tauceti_modules", toJson tauModules.size),
    ("audited_declarations", toJson rows.size), ("audited_theorems", toJson theoremCount),
    ("declarations_with_unexpected_axioms", toJson badCount),
    ("allowed_axioms", toJson allowed), ("status", toJson (if badCount == 0 then "PASS" else "FAIL"))]
  liftM <| IO.FS.createDirAll ".lake/geometric-verification"
  liftM <| IO.FS.writeFile ".lake/geometric-verification/declarations.json" (Json.arr rows).compress
  liftM <| IO.FS.writeFile ".lake/geometric-verification/summary.json" summary.pretty
  logInfo m!"GEOMETRY_AUDIT_RESULT {summary.compress}"
  unless badCount == 0 do
    throwError "{badCount} declarations depend on unexpected axioms"
run_meta auditMoonshine
#print axioms VOA.Moonshine.ConwayNorton.conwayNorton

#print axioms VOA.Moonshine.ConwayNorton.conwayNorton_geometric
#print VOA.Moonshine.ConwayNorton.conwayNorton_geometric

