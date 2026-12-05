/- The generated files request checked checkpoint proofs. The trace is
   reconstructed from the rule table when Lean checks each file. -/

private def generate (directory : System.FilePath) (name input expected : String)
    (fuel : Nat) : IO Unit := do
  let family := "Mettapedia.Languages.MeTTa.LeaTTa.Corpus.SelfInterp.Checkpoints"
  let scope := family ++ "." ++ name
  let output :=
    "import " ++ family ++ ".IndexedEvaluation\nimport " ++ family ++ ".KernelEvalReplay\n\n" ++
    "namespace " ++ scope ++ "\nopen MeTTaIL\n\n" ++
    "set_option maxRecDepth 50000\nset_option maxHeartbeats 20000000\n\n" ++
    "theorem evaluated : eval pMI " ++ toString fuel ++ " (" ++ input ++ ") =\n" ++
    "    " ++ expected ++ " := by\n  kernel_replay_eval 100 using evalSelfInterp_eq\n\n" ++
    "theorem normal : IsNormal pMI (" ++ expected ++ ") := by rfl\n\nend " ++ scope ++ "\n"
  IO.FS.createDirAll directory
  IO.FS.writeFile (directory / (name ++ ".lean")) output

def main (args : List String) : IO Unit := do
  let [directory] := args
    | throw (IO.userError "Usage: lake env lean --run scripts/generate_self_interp_checkpoints.lean OUTPUT_DIRECTORY")
  generate directory "Reverse" "miRun rulesRev (miRev miList012) (fuel 40)"
    "Cons (S (S Z)) (Cons (S Z) (Cons Z Nil))" 1500
  generate directory "ReverseInvolution" "miEval rulesRev (miRev (miRev miList012)) (fuel 40)"
    "MIDone miList012" 2600
