import Mathlib.Data.List.Lex
import Mettapedia.GSLT.Compilation.Correctness.CollectionReindexing
import Mettapedia.GSLT.Compilation.Correctness.SetAddresses
import Mettapedia.GSLT.Compilation.Hosting.Soup.BagAddresses

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Hosting.Soup

/-! Enumerate local addresses with the compiled bag and set decoders.
The subject has one distinct member at each index, in canonical order.
The rule returns the remainder with a fresh nullary result. -/

namespace CheckCollectionAddresses

def point (x : ℕ) (keep : Bool) : String :=
  if keep then s!"(keep {x})" else toString x

def row (kind : String) (n : ℕ) (xs res ds : List ℕ) (cut : String) : IO Unit := do
  let addr := "(at " ++ cut ++ "(choose " ++ String.intercalate " " (ds.map toString) ++ "))"
  IO.println (kind ++ "\t" ++ toString n ++ "\t" ++ toString xs ++ "\t" ++
    toString res ++ "\t" ++ addr)

def setRows (n : ℕ) (xs : List ℕ) : IO Unit := do
  let all := List.range n
  let s := all.toFinset
  let mut found := 0
  for p in all.sublists do
    for keep in p.sublists do
      for rest in p.sublists do
        let f : SetAddresses.Frame := ⟨p.toFinset,keep.toFinset,rest.toFinset⟩
        if f ∈ SetAddresses.frames s xs.toFinset then
          let a := SetAddresses.encode s xs f
          unless SetAddresses.decode s xs.length a = some (xs,f) do
            throw (.userError "set decoder rejected an encoded address")
          let cut := match a.cut with
          | .root => ""
          | .singleton => "(in (\"Members\" (\"A\"))) (keep 0) "
          | .member i h => point i h ++ " "
          | .group g => "(cut " ++ String.intercalate " " (g.map (fun v => point v.1 v.2)) ++ ") "
          row "set" n xs ((SetAddresses.residue s f).sort (· ≤ ·)) a.digits cut
          found := found + 1
  unless found = (SetAddresses.addresses s xs).card do
    throw (.userError "set count mismatch")

def bagRows (n : ℕ) (xs : List ℕ) : IO Unit := do
  let all := List.range n
  let s := all.toFinset
  let mut found := 0
  for p in all.sublists do
    let a := BagAddresses.encode s xs p.toFinset
    if a ∈ BagAddresses.addresses s xs then
      unless BagAddresses.decode s xs.length a = some xs do
        throw (.userError "bag decoder rejected an encoded address")
      let cut := match a.cut with
      | none => ""
      | some positions => "(cut " ++ String.intercalate " " (positions.map toString) ++ ") "
      row "bag" n xs ((s \ xs.toFinset).sort (· ≤ ·)) a.digits cut
      found := found + 1
  unless found = (BagAddresses.addresses s xs).card do
    throw (.userError "bag count mismatch")

end CheckCollectionAddresses

open Mettapedia.GSLT.Compilation.Correctness.CollectionSelections
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType)

namespace CheckCollectionAddresses.Nested

#guard
  let swap : Placement := ⟨fun i => 1 - i, ∅⟩
  swap.translate .hashBag false [.member] {0,1} [0] = some [1] ∧
  swap.translate .hashSet false [.member] {0,1} [1] = some [3] ∧
  swap.translate .hashBag false [.member] {0,1} [0,0] = none

#guard
  let merge : Placement := ⟨fun _ => 0, ∅⟩
  merge.translate .hashSet false [.member] {0,1} [0] = some [1] ∧
  merge.translate .hashSet false [.member] {0,1} [2] = some [1]

#guard
  let append : Placement := ⟨id,{1}⟩
  append.translate .vec false [.group] {0} [1] = some [1] ∧
  append.translate .hashBag false [.member] {0} [] = some [0]

#guard
  let a := field .hashBag {0,1} .nested
  a.finish [0] = some ⟨{0},{1}⟩ ∧
  a.finish [2,1,1] = some ⟨{0,1},∅⟩ ∧
  a.finish [2,0,0] = some ⟨∅,{0,1}⟩ ∧
  a.finish [2,1,0] = none ∧ a.finish [0,1] = none

#guard
  let a := align .hashBag true [.nested,.member] {0,1}
  a.finish [1] = some [⟨{1},{0}⟩,⟨{0},∅⟩] ∧ a.finish [1,0] = none

#guard
  let a := align .hashSet true [.member,.member] {0}
  a.finish [1,0] = some [⟨{0},{0}⟩,⟨{0},∅⟩] ∧
  a.finish [0,0] = none ∧ a.finish [1,1] = none

#guard
  let a := align .vec true [.group,.group] {0,1}
  a.finish [1,1] = some [⟨{0},{1}⟩,⟨{1},∅⟩] ∧
  a.finish [2] = some [⟨{0,1},∅⟩,⟨∅,∅⟩] ∧
  a.finish [2,0] = none ∧ a.finish [3] = none


def name : CollType → String
  | .vec => "vec"
  | .hashBag => "bag"
  | .hashSet => "set"

def unitE := "(\"E\")"
def unitF := "(\"F\")"
def a := "(\"A\")"
def b := "(\"B\")"
def lit := "(\"L\")"

def put (head unit : String) : List String → String
  | [] => unit
  | [x] => x
  | xs => "(\"" ++ head ++ "\" " ++ String.intercalate " " xs ++ ")"

def fields (xs : List String) (s : Pool) : List String :=
  (positions s).filterMap fun i => xs[i]?

/-- A two-field outer match. The inner carrier sees the chosen
group as its unit, a single member, or its own members. There is
no nested context step. The entire match takes place under a binder. -/
def run (k g : CollType) (unitName : String) (dup : Bool) : IO Unit := do
  let unit := if unitName = "E" then unitE else unitF
  let inner := if g = .vec then ["^0",lit] else [lit,"^0"]
  let d := put "D" unit inner
  let mut examples := [("empty",[]),("atom",[a]),("single",[d])]
  for same in [false,true] do
    let others := if same then (if k = .hashSet then [a] else [a,a]) else [a,b]
    examples := examples ++ [(if same then "copies" else "nested",
      if k = .vec then d :: others else others ++ [d])]
  for (tag,outer) in examples do
    let inside := fun (xs : List Split) =>
      let v := put "C" unitE (fields outer ((xs[0]?).map Split.picked |>.getD ∅))
      if v = d then inner else if v = unit then [] else [v]
    let choices := (layer k true [.nested,.group] (Finset.range outer.length)).descend
      (fun xs => layer g true [.group,.group] (Finset.range (inside xs).length))
    let capture := fun (xs : List Split × List Split) (i : ℕ) =>
      put "D" unit (fields (inside xs.1) ((xs.2[i]?).map Split.picked |>.getD ∅))
    let menu := choices.whereValid (fun result => dup = true → capture result 0 = capture result 1)
    let subject := "(\"Wrap\" (lam " ++ put "C" unitE outer ++ "))"
    let label := String.intercalate "\t" [name k, name g, unitName, toString dup, tag, subject]
    let words := menu.paths.sort (· ≤ ·)
    unless words.length = menu.choices.card do throw (.userError "paths collided")
    for ds in words do
      let some result := menu.finish ds | throw (.userError "unreadable address")
      let ([_,rest],[left,right]) := result | throw (.userError "unexpected number of fields")
      let first := put "D" unit (fields (inside result.1) left.picked)
      let second := put "D" unit (fields (inside result.1) right.picked)
      if dup && first != second then throw (.userError "inconsistent repeated capture")
      let last := put "C" unitE (fields outer rest.picked)
      let target := "(\"Answer\" (lam " ++ first ++ ") (lam " ++ second ++ ") (lam " ++ last ++ "))"
      unless menu.path result = ds do throw (.userError "misread nested choices")
      let word := String.intercalate " " (ds.map toString)
      let path := if ds.isEmpty then "(at)" else "(at (choose " ++ word ++ "))"
      IO.println (label ++ "\t" ++ path ++ "\t" ++ target)
    IO.println (label ++ "\tcount\t" ++ toString menu.choices.card)

def rows : IO Unit := do
  for k in [CollType.hashBag,.hashSet,.vec] do
    for g in [CollType.hashBag,.hashSet,.vec] do
      for unit in ["E","F"] do
        for dup in [false,true] do
          run k g unit dup

def kind : String → Option CollType
  | "bag" => some .hashBag
  | "set" => some .hashSet
  | "vec" => some .vec
  | _ => none

def showDigits (xs : Word) : String := if xs.isEmpty then "-" else String.intercalate "," (xs.map toString)

/-- Rank the renamed members in the target order. Stable sorting
retains the relative order of equal bag occurrences. -/
def transfer (k : CollType) (keys : List String) (fs : List Field) (ds : Word) : Option Word := do
  let ids := List.range keys.length
  let sorted := if k = .vec then ids else ids.mergeSort (fun a b => decide (keys[a]! ≤ keys[b]!))
  let p := Finset.range keys.length
  let m := Reindex.bagPlacement sorted
  let steps ← (align k true fs p).finish ds
  let expected ← m.translate k true fs p ds
  let actual := if k = .vec then ds else Reindex.write m (k == .hashSet) true sorted fs steps
  guard (actual = expected)
  return actual

/-- The outer carrier contains D(A,B,x) and two other occurrences.
After A is renamed to Zed the inner and outer orders can both change.
A group with zero or several members can also match a single slot of
the inner carrier. -/
def move (k j : CollType) (shared same : Bool) (ds : Word) : Option Word := do
  let others := if same then (if k = .hashSet then ["Zed"] else ["Zed","Zed"]) else ["Zed","B"]
  let outer := if k = .vec then "D" :: others else others ++ ["D"]
  let p := Finset.range outer.length
  let alignment := align k true [.nested,.group] p
  let (steps,remaining) ← alignment.select ds
  let first ← steps[0]?
  let indices := positions first.picked
  let inside := if indices.map (fun x => outer[x]!) = ["D"] then ["Zed","B","^0"]
                else if shared && indices = [] then [] else ["one member"]
  let left ← transfer k outer [.nested,.group] (alignment.path steps)
  let right ← transfer j inside [.group,.group] remaining
  return left ++ right

def translateFile (file : String) : IO Unit := do
  for line in (← IO.FS.lines file) do
    let [outer,inner,u,other,raw] := line.splitOn "\t" | throw (.userError line)
    let some k := kind outer | throw (.userError line)
    let some j := kind inner | throw (.userError line)
    let some ds := if raw = "-" then some [] else (raw.splitOn ",").mapM String.toNat?
      | throw (.userError line)
    let some es := move k j (u = "E") (other = "A") ds | throw (.userError line)
    IO.println (raw ++ "\t" ++ showDigits es)

end CheckCollectionAddresses.Nested

def main (args : List String) : IO Unit := do
  if args = ["nested"] then return ← CheckCollectionAddresses.Nested.rows
  if let ["rename",file] := args then return ← CheckCollectionAddresses.Nested.translateFile file
  for n in [1,2,3,4] do
    for xs in [[0],[0,0],[0,1],[1,0],[0,1,0],[2,1,0],[0,2,0,1],[1,2,3,0]] do
      if xs.all (· < n) then
        CheckCollectionAddresses.setRows n xs
        if 2 ≤ xs.length ∧ xs.Nodup then CheckCollectionAddresses.bagRows n xs
