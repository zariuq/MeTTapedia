module

public import Mettapedia.Tools.Formats.SaturatedModels.ClauseText

/-!
# Active clauses and precedences in a prover trace

With `--show_active on --proof_extra full --show_ordering on` the prover prints each clause when it
becomes active, with its selected literals first and their number as `nSel`, and lists its symbol
precedences. `readActives` reads all lines of the first kind; if one of them does not have the
expected form, reading fails. `readBlock` returns the words of a delimited block.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Tools.Formats.SaturatedModels.ClauseText

def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

def readNat (ds : List Char) : ℕ := ds.foldl (fun n c => 10 * n + (c.toNat - 48)) 0

/-- `[SA] active: ` -/
abbrev activePrefix : List Char :=
  ['[', 'S', 'A', ']', ' ', 'a', 'c', 't', 'i', 'v', 'e', ':', ' ']

/-- Remove `![..]: ` if present. -/
def dropQuantifier (s : List Char) : Option (List Char) :=
  match strip ['!', '['] s with
  | none => some s
  | some r => strip [']', ':', ' '] (r.dropWhile (· != ']'))

/-- The number in `..nSel:N}` at the end of the line. -/
def readSelected : List Char → Option ℕ
  | [] => none
  | c :: cs =>
      match strip ['n', 'S', 'e', 'l', ':'] (c :: cs) with
      | some r =>
          if (r.takeWhile isDigit).isEmpty then none
          else if r.dropWhile isDigit = ['}'] then some (readNat (r.takeWhile isDigit)) else none
      | none => readSelected cs

/-- The clause of an active line and its number of selected literals. -/
def readActive (l : List Char) : Option (List Literal × ℕ) :=
  match strip activePrefix l with
  | none => none
  | some r =>
      match (strip ['.', ' '] (r.dropWhile isDigit)).bind dropQuantifier with
      | none => none
      | some b =>
          match lex (b.takeWhile (· != '[')), readSelected (b.dropWhile (· != '[')) with
          | some ts, some n =>
              match parseBody (ts.length + 1) ts with
              | some (C, []) => some (C, n)
              | _ => none
          | _, _ => none

def readActives (s : List Char) : Option (List (List Literal × ℕ)) :=
  ((splitLines s).filter fun l => (strip activePrefix l).isSome).mapM readActive

/-- First words of the remark lines strictly between two marker lines. -/
def readBlock (first last : List Char) (s : List Char) : Option (List Name) :=
  match cut first (splitLines s) with
  | none => none
  | some (_, r) =>
      match cut last r with
      | none => none
      | some (b, _) => b.mapM fun l => (strip ['%', ' '] l).map fun r => r.takeWhile (· != ' ')

end Mettapedia.Tools.Formats.SaturatedModels.ClauseText
