import Mettapedia.Languages.MeTTa.SpaceTheory.HEFreshEquationHistory
import Mettapedia.Languages.MeTTa.SpaceTheory.HEAlignedEquationPublication
import Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationFrameAlignment

/-! Independent finite permutations, actual repeated HE lookups, and combined
frame/receipt controls. No body evaluation is needed for these comparisons. -/
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE
open Spec.Eval Spec.Eval.Completed Spec.Eval.Steps
open Mettapedia.Languages.MeTTa.SpaceTheory
open HEEquationWordAlignment
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.NameAlignment (perm)

private def expect (msg : String) (ok : Bool) : IO Unit := unless ok do throw (IO.userError msg)
private def entry (i : Nat) (x y : String) : Item Nat :=
  let l := Atom.expression [.symbol "f",.var "x"]
  let r := Atom.var "body"
  (10+i,(5,[2,0]),⟨i,l,r,.expression [.symbol "f",.var x],.var y,
    ⟨[(x,.var y)],[(x,y)]⟩⟩)

private def exercise : IO Nat := do
  let alpha := ["x","y","z"]
  let frames := [Controls.argumentAliasFrame]
  let mut count := 0
  -- The alphabet contains all non-public names in these cases. Every
  -- bijection between finite subsets of it extends to one of the six
  -- enumerated permutations. Check identities and structural fields, not
  -- simply the equality of the flattened name words.
  for x in alpha do for y in alpha do for z in alpha do
    let xs := [entry 0 x y,entry 1 y z]
    for ys in [[entry 0 y z,entry 1 z x], [entry 0 y z,entry 1 x z],
               [entry 0 x y,entry 0 x y], xs.reverse] do
      for history in [[],[("x","y")],[("x","x"),("z","x")]] do
        let public_ := ({"z"} : Finset String)
        let targetFrames := [Controls.argumentAliasFrame.rename (Equiv.swap "x" "y")]
        let ok := alpha.permutations.any fun pi =>
          let ren := fun n => ((alpha.zip pi).lookup n).getD n
          let atom := Spec.Type.RuntimeRefinement.renameTypeVars ren
          let record := Spec.Bindings.ScopeObservation.renameBindings ren
          let wire := xs.map fun (src,dst,w) =>
            data (src,dst,{w with pattern := atom w.pattern,body := atom w.body,bindings := record w.bindings})
          ren "z" == "z" && history.all (fun e => ren e.1 == e.2) &&
            decide (wire = ys.map data) &&
            (ren "x" == "y" && ren "y" == "x")
        let got := (HEEquationFrameAlignment.check public_ history xs ys frames targetFrames).isSome
        expect s!"enumeration case {count}: {x}/{y}/{z}" (got == ok)
        count := count+1
  return count

def main : IO Unit := do
  let e := fun (l r : Atom) => Atom.expression [.symbol "=",l,r]
  let call := fun (a : Atom) => Atom.expression [.symbol "choose",a]
  let first := e (call (.var "schema")) (.expression [.symbol "pair",.var "schema",.var "tail"])
  let s := Space.ofList [first,.symbol "irrelevant",first]
  let invoke := fun (a : Atom) => HEAddressedEquationBranch.Call.mk [] [] (Entry.Value.ofAtom (call a))
        (.symbol "Term") Frame.empty []
  let c := invoke (.symbol "a")
  let lookup := fun (ctx : HEAddressedEquationBranch.Call) (kept : List String) seed n =>
    CheckedEquationFrontier.query s (HEAlignedEquationPublication.retain ctx kept)
      (ctx.expected::ctx.live) ctx.original.erase ctx.activation.bindings seed n
  let some left := lookup c [] 0 64 | throw (IO.userError "first lookup declined")
  let some right := lookup c [] 91 64 | throw (IO.userError "second supply declined")
  let dst : Nat × List Nat := (4,[1])
  let l := enter id dst left; let r := enter id dst right
  expect "two original duplicate positions" (left.map EquationWork.position == [0,2])
  expect "different actual spellings" (!(decide (l.map data = r.map data)))
  let some (some ms) := HEAlignedEquationPublication.compare s c [] [] 0 64 id dst r
    | throw (IO.userError "independent completed lookup rejected")
  expect "replayed actual map" (decide ((l.map (act (perm ms))).map data=r.map data))
  expect "zero fuel cannot certify mismatch" ((HEAlignedEquationPublication.compare s c [] [] 0 0 id dst r).isNone)
  let some (Atom.expression [_,_,.var a]) := (left.head?.map EquationWork.body) | throw (IO.userError "left tail missing")
  let some (Atom.expression [_,_,.var b]) := (right.head?.map EquationWork.body) | throw (IO.userError "right tail missing")
  expect "tail observable in first call" (a != b && perm ms a == b)
  let ca := invoke (.var a); let cb := invoke (.var b)
  let some l2 := lookup ca [a] 91 64 | throw (IO.userError "open later call declined on left")
  let some r2 := lookup cb [b] 0 64 | throw (IO.userError "open later call declined on right")
  expect "open later call not empty" (!l2.isEmpty && l2.length == 2)
  expect "retain prior tail across calls" ((align ∅ [(a,b)] (enter id dst l2) (enter id dst r2)).isSome)
  expect "wrong prior tail" ((align ∅ [(a,"unrelated")] (enter id dst l2) (enter id dst r2)).isNone)
  let xs := [entry 0 "x" "y"]; let ys := [entry 0 "u" "v"]
  let p := (Equiv.swap "x" "u").trans (Equiv.swap "y" "v")
  let q := (Equiv.swap "x" "v").trans (Equiv.swap "y" "u")
  let fr := Controls.argumentAliasFrame
  expect "valid word and contextual environment" ((HEEquationFrameAlignment.check ∅ [] xs ys [fr] [fr.rename p]).isSome)
  expect "word and frame require different maps" ((HEEquationFrameAlignment.check ∅ [] xs ys [fr] [fr.rename q]).isNone)
  expect "same meaning is not same raw binding record" ((HEEquationFrameAlignment.check ∅ [] xs xs
    [fr] [Controls.representedAliasFrame]).isNone)
  let n ← exercise
  IO.println s!"{n} comparisons with exhaustive name permutations; two fresh supplies, a subsequent open call and joint frame controls passed"
