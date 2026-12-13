import BDC
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env ← getEnv
  let mut names := #[]
  for (n, ci) in env.constants.toList do
    if `BDC |>.isPrefixOf n then
      if ci matches .axiomInfo _ then throwError "project axiom {n}"
      if !n.isInternal && !n.hasMacroScopes then
        match ci with
        | .thmInfo _ => names := names.push (n, "theorem")
        | .defnInfo _ => names := names.push (n, "definition")
        | _ => pure ()
  for (n, kind) in names.qsort (fun a b => a.1.toString < b.1.toString) do
    let axs ← collectAxioms n
    for ax in axs do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "disallowed axiom {ax} in {n}"
    IO.println (kind ++ "\t" ++ n.toString ++ "\t" ++ String.intercalate "," (axs.toList.map Name.toString))
  if names.isEmpty then throwError "empty project root inventory"
