import BDC
open Lean in
run_cmd do
  let env ← getEnv
  for (n, ci) in env.constants.toList do
    if n.toString.startsWith "BDC." || n.toString.startsWith "_private.BDC." then
      let val? : Option Expr := match ci with
        | .thmInfo info => some info.value
        | .defnInfo info => some info.value
        | .opaqueInfo info => some info.value
        | _ => none
      if let some v := val? then
        for other in v.getUsedConstants do
          if other.toString.startsWith "BDC." || other.toString.startsWith "_private.BDC." then
            IO.println (n.toString ++ "\t" ++ other.toString)
