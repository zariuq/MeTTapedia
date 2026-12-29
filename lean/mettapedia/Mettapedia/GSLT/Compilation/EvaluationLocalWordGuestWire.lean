module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordGuest
public import Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfTree

/-! # The physical demand program for guest beta and scope operations

The same clauses used by the semantic proof supply the field plans for the
native demand rows. Wire sorting distinguishes zero, an empty argument list,
an absent binder label and the unit returned by a successful comparison.
Each intermediate row carries each bound register once, in encounter order.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.Guest.Wire
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.Presentation.Schematic
open Mettapedia.GSLT.Compilation.Uniform DemandTransformation ScopeClauses
open RootRewritesOnTheStep (labelCode)

def form (tag : String) (xs : List Atom) : Atom := .expression (.symbol tag :: xs)
def reg (i : Nat) := Atom.var (toString i)
def str (s : String) : Atom := .grounded (.string s)

inductive FieldType where
  | num | obj | objs | label | binder | labels | collKind | unit
  | pair (left right : FieldType)
  | triple (first second third : FieldType)
  deriving DecidableEq, BEq, Repr

def render (env : Nat → Atom) (names : Beta.Names) : (x : Expr) → FieldType → Option Atom
  | .name i, _ => some (env i)
  | .sym 0, .num => some (.symbol "z")
  | .app (.sym 1) x, .num => return form "s" [← render env names x .num]
  | .sym 0, .objs => some (.symbol "nil")
  | .app x xs, .objs => return form "cell" [← render env names x .obj, ← render env names xs .objs]
  | .sym 0, .binder => some (.symbol "none")
  | .sym 0, .unit => some (.symbol "unit")
  | .sym c, .label =>
      if c = labelCode names.application then some (str names.application)
      else if c = labelCode names.abstraction then some (str names.abstraction) else none
  | .app (.sym 0) i, .obj => return form "bv" [← render env names i .num]
  | .app (.sym 1) x, .obj => return form "fv" [← render env names x .label]
  | .app (.sym 2) (.app c xs), .obj => return form "ap" [← render env names c .label, ← render env names xs .objs]
  | .app (.sym 3) (.app d b), .obj => return form "lam" [← render env names d .binder, ← render env names b .obj]
  | .app (.sym 4) (.app k (.app ds b)), .obj =>
      return form "mlam" [← render env names k .num, ← render env names ds .labels, ← render env names b .obj]
  | .app (.sym 5) (.app b v), .obj => return form "sub" [← render env names b .obj, ← render env names v .obj]
  | .app (.sym 6) (.app k (.app xs r)), .obj =>
      return form "coll" [← render env names k .collKind, ← render env names xs .objs, ← render env names r .binder]
  | .app a b, .pair i j => return form "," [← render env names a i, ← render env names b j]
  | .app (.app a b) c, .triple i j k => return form "," [← render env names a i, ← render env names b j, ← render env names c k]
  | _,_ => none
termination_by structural x _ => x

structure Signature where
  label : String
  input : FieldType
  output : FieldType

def signature : Nat → Option Signature
  | 0 => some ⟨"w-guest",.obj,.obj⟩
  | 28 => some ⟨"atMost",.pair .num .num,.unit⟩
  | 29 => some ⟨"add",.pair .num .num,.num⟩
  | 30 => some ⟨"lift",.triple .num .num .obj,.obj⟩
  | 31 => some ⟨"liftList",.triple .num .num .objs,.objs⟩
  | 32 => some ⟨"instantiate",.triple .num .obj .obj,.obj⟩
  | 33 => some ⟨"instantiateList",.triple .num .obj .objs,.objs⟩
  | _ => none

structure Call where
  relation : String
  input : Atom
  output : Atom
  deriving DecidableEq

structure Schema where
  head : Call
  goals : List Call
  deriving DecidableEq

def Call.demand (c : Call) := form "demand" [.symbol c.relation,c.input]
def Call.answer (c : Call) := form "answer" [.symbol c.relation,c.input,c.output]

def transfer (id : String) (reads : List Atom) (made : Atom) :=
  form "transform" [.symbol id,form "read" reads,form "make" [made]]

def renderCall (env : Nat → Atom) (names : Beta.Names) (r : Nat) (x y : Tm) : Option Call := do
  let rel ← signature r
  return ⟨rel.label,← render env names (inst .name x) rel.input,← render env names (inst .name y) rel.output⟩

def renderGoal (env : Nat → Atom) (names : Beta.Names) : Goal → Option Call
  | .ask r x y => renderCall env names r x y
  | .query _ => none

def describeWith (env : Nat → Atom) (names : Beta.Names) (c : Clause) : Option Schema := do
  let head ← renderCall env names c.relation c.input c.output
  let goals ← c.body.mapM (renderGoal env names)
  return ⟨head,goals⟩

abbrev describe := describeWith reg

def Schema.stem (s : Schema) (i : Nat) := s.head.relation ++ "." ++ toString i
def Schema.mark (s : Schema) (i j : Nat) := s.stem i ++ "/" ++ toString j
def Schema.stage (s : Schema) (c : Clause) (i j : Nat) := form (s.mark i j) (((boundAt c j).eraseDups).map reg)

def Schema.entry (s : Schema) (c : Clause) (i : Nat) :=
  transfer (s.stem i ++ ".in") [s.head.demand] (s.stage c i 0)
def Schema.finish (s : Schema) (c : Clause) (i : Nat) :=
  transfer (s.stem i ++ ".out") [s.stage c i s.goals.length] s.head.answer
def Schema.query (s : Schema) (c : Clause) (i j : Nat) (goal : Call) :=
  transfer (s.mark i (j+1) ++ ".ask") [s.stage c i j] goal.demand
def Schema.advance (s : Schema) (c : Clause) (i j : Nat) (goal : Call) :=
  transfer (s.mark i (j+1)) [s.stage c i j,goal.answer] (s.stage c i (j+1))

def Schema.emit (s : Schema) (c : Clause) (i : Nat) :=
  s.entry c i :: (s.goals.zipIdx.flatMap fun (g,j) => [s.query c i j g,s.advance c i j g]) ++ [s.finish c i]

def renderClause (names : Beta.Names) (c : Clause) (i : Nat) :=
  (describe names c).map (fun s => s.emit c i)

def rules (n : Beta.Names) : Option (List Atom) := do
  let chunks ← (program n).zipIdx.mapM (fun (c,i) => renderClause n c i)
  return chunks.flatten

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.Guest.Wire
