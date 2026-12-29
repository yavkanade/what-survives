import Lean
open Lean
private partial def signature (e : Expr) : String := Id.run do
  match e with
  | .bvar n => return "#" ++ toString n
  | .sort u => return "S" ++ reprStr u
  | .const n us => return "C" ++ reprStr n ++ reprStr us
  | .lit v => return "L" ++ reprStr v
  | .app f a => return "(" ++ signature f ++ " " ++ signature a ++ ")"
  | .lam _ t b i => return "(L" ++ reprStr i ++ " " ++ signature t ++ " " ++ signature b ++ ")"
  | .forallE _ t b i => return "(F" ++ reprStr i ++ " " ++ signature t ++ " " ++ signature b ++ ")"
  | .letE _ t v b _ => return "(D" ++ signature t ++ " " ++ signature v ++ " " ++ signature b ++ ")"
  | .mdata _ a => return signature a
  | .proj n i a => return "(P" ++ reprStr n ++ " " ++ toString i ++ " " ++ signature a ++ ")"
  | _ => panic! "declaration is not closed"
run_cmd do
  let input ← IO.FS.readFile "NAMES"
  for s in input.splitOn "\n" do
    if s.isEmpty then continue
    let n := s.toName
    let some (.thmInfo c) := (← getEnv).find? n | throwError "missing theorem {s}"
    let ax ← collectAxioms n
    let t := c.type.instantiateLevelParams c.levelParams (c.levelParams.zipIdx.map fun (_, i) => Level.param (.num .anonymous i))
    IO.println ("CERT " ++ (toJson (s, ax.toList.map Name.toString, c.levelParams.length, signature t)).compress)
