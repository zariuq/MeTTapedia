import Lean.Data.Json
import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.FiniteValues

/-! Exact-size models of clause problems: write clauses, check tables, check exclusions.

    lake env lean --run FiniteModels.lean cnf PROBLEM N OUT.cnf      write DIMACS and OUT.cnf.map
    lake env lean --run FiniteModels.lean model PROBLEM N SOLUTION   decode a solver's model, check it
    lake env lean --run FiniteModels.lean lrat PROBLEM N PROOF       check a textual LRAT proof
    lake env lean --run FiniteModels.lean cnfv PROBLEM N OUT.cnf     the same with atoms for values
    lake env lean --run FiniteModels.lean lratv PROBLEM N PROOF      check an LRAT proof for those clauses
    lake env lean --run FiniteModels.lean table CASE.json            check the table of a law case
    lake env lean --run FiniteModels.lean problem CASE.json          print a law case as clauses

`PROBLEM` is a clause file, or a `one-law-case/1` JSON file, whose law is universally quantified and
whose query says that the two terms differ for some values of the names `0, …, k-1`.

The clauses are `encode` from `FiniteTables`, numbered; `lrat` checks exactly the hypotheses of
`no_model_of_lrat`, `model` and `table` those of `satisfies_of_checkTables`. `cnfv` writes `encodeV`
from `FiniteValues`, whose cells have the same numbers, so `model` reads its answers too; `lratv` checks
exactly the hypotheses of `no_model_of_lratV`. -/

open Lean (Json)
open Mettapedia.Tools.Formats.SaturatedModels.ClauseText
open Mettapedia.Logic.ASP
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Reading

/-! ## Law cases -/

abbrev R := Except String

def fields (what : String) (allowed : List String) (j : Json) : R Unit := do
  let obj ← j.getObj?
  for (k, _) in obj.toList do
    unless allowed.contains k do throw s!"{what}: unknown field {k}"

def natOf (what : String) (j : Json) : R Nat :=
  match j with
  | .num ⟨m, 0⟩ => if 0 ≤ m then .ok m.toNat else .error s!"{what}: negative"
  | _ => .error s!"{what}: not a natural number"

partial def treeOf : Json → R (Nat → Name → Tm)
  | .arr #[.str "v", i] => do
      let i ← natOf "variable" i
      return fun _ base => Tm.app (base ++ (toString i).toList) []
  | .arr #[.str "*", a, b] => do
      let a ← treeOf a; let b ← treeOf b
      return fun k n => Tm.app ['m'] [a k n, b k n]
  | _ => .error "tree: expected [\"v\",i] or [\"*\",left,right]"

partial def lawTree : Json → R Tm
  | .arr #[.str "v", i] => do return .var ('X' :: (toString (← natOf "variable" i)).toList)
  | .arr #[.str "*", a, b] => do return .app ['m'] [← lawTree a, ← lawTree b]
  | _ => .error "tree: expected [\"v\",i] or [\"*\",left,right]"

partial def maxIndex : Json → Nat
  | .arr #[.str "v", .num ⟨m, 0⟩] => m.toNat + 1
  | .arr #[.str "*", a, b] => max (maxIndex a) (maxIndex b)
  | _ => 0

structure Case where
  name : String
  problem : List Entry
  k : Nat
  model : Option (Nat × List (List Nat) × List Nat)

def pairOf (what : String) (j : Json) : R (Json × Json) :=
  match j with
  | .arr #[a, b] => .ok (a, b)
  | _ => .error s!"{what}: expected an ordered pair"

def readCase (text : String) : R Case := do
  let j ← Json.parse text
  fields "case" ["schema", "case_id", "law", "query", "k", "model"] j
  unless (← j.getObjVal? "schema") == .str "one-law-case/1" do throw "unknown schema"
  let name ← (← j.getObjVal? "case_id").getStr?
  let k ← natOf "k" (← j.getObjVal? "k")
  if k == 0 then throw "k: must be positive"
  let (l, r) ← pairOf "law" (← j.getObjVal? "law")
  let (s, t) ← pairOf "query" (← j.getObjVal? "query")
  if max (maxIndex s) (maxIndex t) > k then throw "query: name out of range"
  let law : Entry := ⟨"law".toList, .axiom_, [.eq true (← lawTree l) (← lawTree r)]⟩
  let query : Entry := ⟨"query".toList, .negatedConjecture,
    [.eq false ((← treeOf s) k ['n']) ((← treeOf t) k ['n'])]⟩
  let model ← match j.getObjVal? "model" with
    | .error _ => pure none
    | .ok m => do
        fields "model" ["size", "table", "assignment"] m
        let size ← natOf "size" (← m.getObjVal? "size")
        if size == 0 then throw "size: must be positive"
        let rows ← (← m.getObjVal? "table").getArr?
        let table ← rows.toList.mapM fun row => do (← row.getArr?).toList.mapM (natOf "table entry")
        unless table.length == size && table.all (fun row => row.length == size && row.all (· < size)) do
          throw "table: not a square table of elements"
        let assignment ← (← (← m.getObjVal? "assignment").getArr?).toList.mapM (natOf "assignment")
        unless assignment.length == k && assignment.all (· < size) do throw "assignment: wrong length or value"
        pure (some (size, table, assignment))
  return ⟨name, [law, query], k, model⟩

/-! ## Signatures and numbering -/

mutual
partial def tmFns : Tm → List (Name × Nat)
  | .var _ => []
  | .app f args => (f, args.length) :: tmsFns args
partial def tmsFns : List Tm → List (Name × Nat)
  | [] => []
  | t :: ts => tmFns t ++ tmsFns ts
end

def signatureOf (P : List Entry) : Signature :=
  let lits := P.flatMap Entry.body
  ⟨(lits.flatMap fun | .eq _ a b => tmFns a ++ tmFns b | .rel _ _ args => tmsFns args).eraseDups,
   (lits.filterMap fun | .rel _ p args => some (p, args.length) | _ => none).eraseDups⟩

def atomList (n : Nat) (sig : Signature) : List (Atom n) :=
  (sig.fns.flatMap fun s => (tuples n s.2).flatMap fun vs => (List.finRange n).map fun v => .cell s.1 vs v) ++
    sig.rels.flatMap fun s => (tuples n s.2).map fun vs => .rel s.1 vs

/-- Numbers by position in `atomList`, computed. -/
def numberIn {n : Nat} (sig : Signature) : Atom n → Nat := fun a =>
  let place (vs : List (Fin n)) := vs.foldl (fun acc v => acc * n + v.val) 0
  let rec go (off w : Nat) (f : Name) (k : Nat) : List (Name × Nat) → Option Nat
    | [] => none
    | (g, j) :: rest => if g = f ∧ j = k then some off else go (off + n ^ j * w) w f k rest
  let total := (sig.fns.map fun s => n ^ s.2 * n).sum
  match a with
  | .cell f vs v => ((go 0 n f vs.length sig.fns).map (· + place vs * n + v.val)).getD 0
  | .rel p vs => ((go total 1 p vs.length sig.rels).map (· + place vs)).getD 0

def showAtom {n : Nat} : Atom n → String
  | .cell f vs v => s!"{String.ofList f}({",".intercalate (vs.map fun (x : Fin n) => toString x.val)})={v.val}"
  | .rel p vs => s!"{String.ofList p}({",".intercalate (vs.map fun (x : Fin n) => toString x.val)})"

/-! ## Atoms for values -/

partial def showTm : Tm → String
  | .var x => String.ofList x
  | .app f [] => String.ofList f
  | .app f args => String.ofList f ++ "(" ++ ",".intercalate (args.map showTm) ++ ")"

def showLiteral : Literal → String
  | .eq q a b => showTm a ++ (if q then " = " else " != ") ++ showTm b
  | .rel q p args => (if q then "" else "~") ++ showTm (.app p args)

def showVAtom {n : Nat} : VAtom n → String
  | .cell f vs v => showAtom (Atom.cell f vs v)
  | .rel p vs => showAtom (Atom.rel p vs)
  | .val κ t v => s!"val[{",".intercalate (κ.map fun x => String.ofList x.1 ++ ":" ++ toString x.2.val)}] {showTm t} = {v.val}"
  | .lit κ l => s!"lit[{",".intercalate (κ.map fun x => String.ofList x.1 ++ ":" ++ toString x.2.val)}] {showLiteral l}"

/-- Cells and relations first, in the order of `atomList`, so that they keep the numbers of
`numberIn`; then the other atoms in their order of appearance. -/
def numberV {n : Nat} (sig : Signature) (F : CNF.Formula (VAtom n)) :
    Array (VAtom n) × Std.HashMap String Nat := Id.run do
  let mut atoms : Array (VAtom n) := (atomList n sig).toArray.map VAtom.ofAtom
  let mut index : Std.HashMap String Nat := {}
  let mut i := 0
  for a in atoms do
    index := index.insert (showVAtom a) i
    i := i + 1
  for c in F do
    for l in c do
      let s := showVAtom l.var
      unless index.contains s do
        index := index.insert s atoms.size
        atoms := atoms.push l.var
  return (atoms, index)

/-! ## Commands -/

def load (path : String) : IO (Option (List Entry)) := do
  let text ← IO.FS.readFile path
  if path.endsWith ".json" then
    match readCase text with
    | .ok c => return some c.problem
    | .error e => IO.eprintln s!"refused: {e}"; return none
  else
    match parse text.toList with
    | some P => return some P
    | none => IO.eprintln "refused: not in the accepted clause syntax"; return none

def showTables {n : Nat} (sig : Signature) (T : Tables n) : String :=
  let cell (f : Name) (vs : List (Fin n)) := toString (T.fn f vs).val
  let fns := sig.fns.map fun s => match s.2 with
    | 0 => s!"\"{String.ofList s.1}\":{cell s.1 []}"
    | 1 => s!"\"{String.ofList s.1}\":[{",".intercalate ((List.finRange n).map fun a => cell s.1 [a])}]"
    | 2 => s!"\"{String.ofList s.1}\":[{",".intercalate ((List.finRange n).map fun a =>
        "[" ++ ",".intercalate ((List.finRange n).map fun b => cell s.1 [a, b]) ++ "]")}]"
    | _ => s!"\"{String.ofList s.1}\":null"
  let rels := sig.rels.map fun s =>
    s!"\"{String.ofList s.1}\":[{",".intercalate ((tuples n s.2).map fun vs => toString (T.rel s.1 vs))}]"
  "{" ++ ",".intercalate (s!"\"size\":{n}" :: fns ++ rels) ++ "}"

def withSize (s : String) (k : (m : Nat) → IO UInt32) : IO UInt32 :=
  match s.toNat? with
  | some (m + 1) => k m
  | _ => do IO.eprintln "refused: the size must be a positive number"; return 2

def main (args : List String) : IO UInt32 := do
  match args with
  | ["cnf", path, size, out] => withSize size fun m => do
      let some P ← load path | return 2
      let n := m + 1
      let sig := signatureOf P
      let num := numberIn (n := n) sig
      let atoms := atomList n sig
      let F := encode (0 : Fin n) sig P
      let h ← IO.FS.Handle.mk out .write
      h.putStrLn s!"p cnf {atoms.length} {F.length}"
      for c in F do
        h.putStrLn (" ".intercalate (c.map fun l => (if l.sign then "" else "-") ++ toString (num l.var + 1)) ++ " 0")
      h.flush
      let g ← IO.FS.Handle.mk (out ++ ".map") .write
      let mut i := 1
      for a in atoms do g.putStrLn s!"{i} {showAtom a}"; i := i + 1
      g.flush
      IO.println s!"{atoms.length} variables, {F.length} clauses"; return 0
  | ["model", path, size, solution] => withSize size fun m => do
      let some P ← load path | return 2
      let n := m + 1
      let sig := signatureOf P
      let words := ((← IO.FS.readFile solution).splitToList Char.isWhitespace).filterMap String.toInt?
      let pos : Std.HashSet Nat := words.foldl (fun s i => if 0 < i then s.insert (i.toNat - 1) else s) {}
      let num := numberIn (n := n) sig
      let T := decode (0 : Fin n) fun a => pos.contains (num a)
      let good := checkTables T 0 P
      IO.println (showTables sig T)
      IO.println s!"model of size {n}: {if good then "checked" else "REFUSED"}"
      return if good then 0 else 1
  | ["lrat", path, size, proof] => withSize size fun m => do
      let some P ← load path | return 2
      let n := m + 1
      let sig := signatureOf P
      let num := numberIn (n := n) sig
      let table := (atomList n sig).toArray
      let back := fun k => table.getD k (.rel [] [])
      let F := encode (0 : Fin n) sig P
      let ok := sig.ok P
      let lossless := recovers num back F
      let accepted := Mettapedia.GSLT.Logic.PropositionalLRAT.checkText
        (CNF.Formula.toLRAT (CNF.Formula.rename num F)) (← IO.FS.readBinFile proof)
      IO.println s!"signature: {ok}, numbering: {lossless}, proof: {accepted}"
      IO.println s!"no model of size {n}: {if ok && lossless && accepted then "checked" else "REFUSED"}"
      return if ok && lossless && accepted then 0 else 1
  | ["cnfv", path, size, out] => withSize size fun m => do
      let some P ← load path | return 2
      let n := m + 1
      let sig := signatureOf P
      let F := encodeV (0 : Fin n) sig P
      let (atoms, index) := numberV sig F
      let h ← IO.FS.Handle.mk out .write
      h.putStrLn s!"p cnf {atoms.size} {F.length}"
      for c in F do
        h.putStrLn (" ".intercalate (c.map fun l =>
          (if l.sign then "" else "-") ++ toString (index.getD (showVAtom l.var) 0 + 1)) ++ " 0")
      h.flush
      let g ← IO.FS.Handle.mk (out ++ ".map") .write
      let mut i := 1
      for a in atoms do g.putStrLn s!"{i} {showVAtom a}"; i := i + 1
      g.flush
      IO.println s!"{atoms.size} variables, {F.length} clauses, {(atomList n sig).length} of them cells and relations"
      return 0
  | ["lratv", path, size, proof] => withSize size fun m => do
      let some P ← load path | return 2
      let n := m + 1
      let sig := signatureOf P
      let F := encodeV (0 : Fin n) sig P
      let (atoms, index) := numberV sig F
      let num := fun a => index.getD (showVAtom a) 0
      let back := fun k => atoms.getD k (.rel [] [])
      let ok := sig.ok P
      let lossless := recoversV num back F
      let accepted := Mettapedia.GSLT.Logic.PropositionalLRAT.checkText
        (CNF.Formula.toLRAT (CNF.Formula.rename num F)) (← IO.FS.readBinFile proof)
      IO.println s!"signature: {ok}, numbering: {lossless}, proof: {accepted}"
      IO.println s!"no model of size {n}: {if ok && lossless && accepted then "checked" else "REFUSED"}"
      return if ok && lossless && accepted then 0 else 1
  | ["table", path] =>
      match readCase (← IO.FS.readFile path) with
      | .error e => IO.eprintln s!"refused: {e}"; return 2
      | .ok c =>
        match c.model with
        | none => IO.eprintln "refused: the case has no model"; return 2
        | some (size, table, values) =>
          withSize (toString size) fun m => do
            let n := m + 1
            let toFin (k : Nat) : Fin n := Fin.ofNat n k
            let T : Tables n := ⟨fun f vs => match vs with
              | [a, b] => toFin ((table.getD a.val []).getD b.val 0)
              | _ => toFin (values.getD ((String.ofList (f.drop 1)).toNat?.getD 0) 0), fun _ _ => false⟩
            let good := checkTables T 0 c.problem
            IO.println s!"{c.name}: table of size {n} {if good then "checked" else "REFUSED"}"
            return if good then 0 else 1
  | ["problem", path] =>
      let some P ← load path | return 2
      IO.print (String.ofList (print P)); return 0
  | _ => IO.eprintln "usage: cnf | model | lrat | cnfv | lratv | table | problem (see the file header)"; return 2
