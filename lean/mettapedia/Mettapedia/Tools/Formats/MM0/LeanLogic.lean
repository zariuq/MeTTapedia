module

public import Mettapedia.Languages.MM0.LeanLogic.Compiler

/-! # Rendering explicit native MM0 witnesses as MM1

All substitution arguments and all hypothesis references are printed.
This renderer only handles the rule applications used by the Lean
presentation. The verification input is the separately maintained MM0 file.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Tools.Formats.MM0.LeanLogic

open Mettapedia.Languages.MM0.Kernel
open Mettapedia.Languages.MM0.LeanLogic

def render (idents : List String) (t : Preterm) (args : List String := []) : Except String String := do
  match t with
  | .var i =>
    unless args.isEmpty do throw "MM0 variable in function position"
    let some x := idents[i]? | throw s!"unbound variable {i}"
    return x
  | .term i =>
    let some name := Symbol.names[i]? | throw s!"unknown symbol {i}"
    return if args.isEmpty then name else "(" ++ String.intercalate " " (name :: args) ++ ")"
  | .app f a => render idents f ((← render idents a []) :: args)
termination_by structural t

def math (idents : List String) (t : Preterm) : Except String String := do
  return "$ " ++ (← render idents t) ++ " $"

def applicationText (indent name : String) (args children : List String) : String := Id.run do
  let mut result := "(! " ++ name
  let mut col := indent.length + result.length
  for x in args do
    if col + x.length + 1 > 100 then
      result := result ++ "\n" ++ indent ++ "  " ++ x
      col := indent.length + 2 + x.length
    else
      result := result ++ " " ++ x
      col := col + 1 + x.length
  for child in children do
    result := result ++ "\n" ++ indent ++ "  " ++ child
  return result ++ ")"

mutual
def proofText (idents : List String) (indent : String) : ProofWitness → Except String String
  | .hyp i => pure s!"h{i}"
  | .theoremApp i args children => do
    let some name := Rule.names[i]? | throw s!"unknown rule {i}"
    let xs ← args.mapM (math idents)
    let ps ← childrenText idents (indent ++ "  ") children
    return applicationText indent name xs ps
  | .conversion .. => throw "MM0 definition conversion outside the Lean rule signature"
termination_by structural p => p

def childrenText (idents : List String) (indent : String) : List ProofWitness → Except String (List String)
  | [] => pure []
  | x :: xs => do return (← proofText idents indent x) :: (← childrenText idents indent xs)
termination_by structural ps => ps
end

def sortNames := #["claim","num","name","word","level","levels","mask","world","scope","expr"]

def theoremText (label : String) (params : List (String × Nat)) (bound : Nat)
    (facts : List Preterm) (conclusion : Preterm) (proof : ProofWitness) : Except String String := do
  let xs := (List.range bound).map fun i => s!"x{i}"
  let idents := params.map Prod.fst ++ xs
  let regular ← params.mapM fun (x,s) => do
    let some sort := sortNames[s]? | throw s!"unknown MM0 sort {s}"
    return s!" ({x}: {sort})"
  let binders := if xs.isEmpty then "" else " {" ++ String.intercalate " " xs ++ ": expr}"
  let hs ← facts.zipIdx.mapM fun (f,i) => do return s!"\n  (h{i}: {← math idents f})"
  return "pub theorem " ++ label ++ String.join regular ++ binders ++ String.join hs ++
    ":\n  " ++ (← math idents conclusion) ++ " =\n  '" ++ (← proofText idents "   " proof) ++ ";\n"

end Mettapedia.Tools.Formats.MM0.LeanLogic
