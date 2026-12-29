module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.HigherOrder
public import Mettapedia.Languages.MeTTa.PeTTa.SpaceSemantics

/-!
# Scopes in the text of a transform

A named binder and the shorthand for the variables introduced by the
inputs of a receiver both resolve to object binders. A nested receiver
has a new boundary for its inputs. Only the binders surrounding the
clauses of the description being opened become local declarations.

The intermediate syntax retains the distinction between symbols,
grounded constants and forms including nullary forms. After reading, all
open terms are intrinsically scoped binding terms over declaration
frames. Applications of a local function are contextual occurrences
with their own ordered arguments.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.ProgramText.Scoped

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Interface.Frames (Frame)
open RuleSyntax.Contextual (Terms)

/-- A named free variable of the space or fixed transform, or a binder
opened by reading the description of an acting transform. -/
inductive Key where
  | free (name : String)
  | slot (index : Nat)
  deriving DecidableEq, Repr

inductive Form where
  | sym (name : String)
  | literal (v : GroundedValue)
  | hole (key : Key)
  | bound (index : Nat)
  | lam (body : Form)
  | quote (body : Form)
  | drop (name : Form)
  | list (items : List Form)
  deriving Repr

def receiver (head : String) : Bool := head == "await" || head == "whenever"

mutual
  /-- Input variables of a nested receiver belong to that receiver. -/
  def names : Atom → List String
    | .var x => [x]
    | .expression (.symbol h :: rest) => if receiver h then [] else namesList rest
    | .expression xs => namesList xs
    | _ => []

  def namesList : List Atom → List String
    | [] => []
    | x :: xs => names x ++ namesList xs
end

def inputs : Atom → List String
  | .expression (.symbol "take" :: xs) | .expression (.symbol "read" :: xs) => xs.flatMap names
  | _ => []

/-- Named binders and input shorthands have separate namespaces. -/
inductive Binder where
  | named (dotted : String)
  | input (name : String)
  deriving DecidableEq

def resolve (env : List Binder) (key : Binder) (otherwise : Form) :=
  if key ∈ env then Form.bound (env.idxOf key) else otherwise

def quoteForm : Form → Form
  | .drop name => name
  | body => .quote body

def dropForm : Form → Form
  | .quote body => body
  | name => .drop name

/-- The two operator spellings, including any number of leading
backslashes. Existing backslashes in a data name must be preserved. -/
def needsEscape : List Char → Bool
  | ['@'] | ['*'] => true
  | '\\' :: rest => needsEscape rest
  | _ => false

def printHead (h : String) : String :=
  if needsEscape h.toList then String.ofList ('\\' :: h.toList) else h

/-- Only written unary forms denote operators. Strip exactly one
escape from an ordinary symbol field that resembles an operator. -/
def written (h : String) (x : Form) : Form :=
  match h.toList with
  | ['@'] => quoteForm x
  | ['*'] => dropForm x
  | '\\' :: rest =>
    if needsEscape rest then .list [.sym (String.ofList rest),x] else .list [.sym h,x]
  | _ => .list [.sym h,x]

def surface : Form → List Form → Form
  | .sym h, [x] => written h x
  | head, xs => .list (head :: xs)

theorem read_print_head (h : String) (x : Form) :
    surface (.sym (printHead h)) [x] = .list [.sym h,x] := by
  rw [surface]
  unfold printHead
  split
  · rename_i yes
    simp [written,yes]
  · rename_i no
    unfold written
    split
    · rename_i eq
      rw [eq] at no
      contradiction
    · rename_i eq
      rw [eq] at no
      contradiction
    · rename_i rest eq
      rw [eq] at no
      exact ite_eq_right no
    · rfl

def bare (env : List Binder) (x : String) : Form :=
  if x.startsWith "^" then
    match (x.drop 1).toString.toNat? with
    | some i => .bound i
    | none => .sym x
  else resolve env (.named (x ++ ".")) (.sym x)

def bindInputs (fixed : List String) (env : List Binder) (xs : List Atom) : List String :=
  (xs.flatMap inputs).eraseDups.filter (fun x => !(fixed.contains x || env.contains (.input x)))

def wrap (head : String) (binders : List String) (clauses : List Form) : Form :=
  if binders.isEmpty then .list (.sym head :: clauses) else
    .list [.sym head, binders.foldr (fun _ body => .lam body) (.list (.sym "clauses" :: clauses))]

mutual
  /-- Collect the input binders before elaborating any clause, so their
  scope does not depend on the order of the clauses. -/
  def scope (fixed : List String) (env : List Binder) : Atom → Form
    | .var x => resolve env (.input x) (.hole (.free x))
    | .symbol x => bare env x
    | .grounded v => .literal v
    | .expression (.symbol h :: rest) =>
      if h.endsWith "." && h.length > 1 then
        let inside := scopeList fixed (.named h :: env) rest
        match inside with
        | [body] => .lam body
        | _ => .list (bare env h :: scopeList fixed env rest)
      else if receiver h then
        let binders := bindInputs fixed env rest
        wrap h binders (scopeList fixed (binders.reverse.map Binder.input ++ env) rest)
      else surface (bare env h) (scopeList fixed env rest)
    | .expression xs => .list (scopeList fixed env xs)

  def scopeList (fixed : List String) (env : List Binder) : List Atom → List Form
    | [] => []
    | x :: xs => scope fixed env x :: scopeList fixed env xs
end

mutual
  /-- Remove the outer telescope simultaneously, leaving every binder in
  an argument or nested transform in place. -/
  def release (depth : Nat) : Form → Form
    | .bound i => if i < depth then .bound i else .hole (.slot (i-depth))
    | .lam body => .lam (release (depth+1) body)
    | .quote body => .quote (release depth body)
    | .drop name => .drop (release depth name)
    | .list xs => .list (releaseList depth xs)
    | other => other

  def releaseList (depth : Nat) : List Form → List Form
    | [] => []
    | x :: xs => release depth x :: releaseList depth xs
end

mutual
  /-- Determine the local arities from the full spine of each application. -/
  def demands : Form → List (Key × Nat)
    | .hole key => [(key,0)]
    | .list (.sym "@apply" :: .hole key :: args) => (key,args.length) :: demandList args
    | .list xs => demandList xs
    | .lam body | .quote body | .drop body => demands body
    | _ => []

  def demandList : List Form → List (Key × Nat)
    | [] => []
    | x :: xs => demands x ++ demandList xs
end

abbrev Slots := List (Key × Nat)

def slots (forms : List Form) : Slots :=
  let requests := forms.flatMap demands
  (requests.map Prod.fst).eraseDups.map fun k =>
    (k,requests.foldl (fun w e => if e.1 = k then max w e.2 else w) 0)

inductive Comparison where
  | apart
  | less
  | atMost

def Comparison.text : Comparison → String
  | .apart => "/="
  | .less => "<"
  | .atMost => "<="

inductive Head where
  | symbol (name : String)
  | literal (value : GroundedValue)
  | lambda
  | quote
  | drop
  | tuple (width : Nat)
  | test (relation : Comparison)

def sig : Signature where
  Srt := Unit
  Op _ := Head
  arity
    | .symbol _ | .literal _ => []
    | .lambda => [([()],())]
    | .quote | .drop => [([],())]
    | .test _ => [([],()),([],())]
    | .tuple n => (List.replicate n ()).map (fun s => ([],s))

def frame (decl : Slots) : Frame sig :=
  ⟨Fin decl.length, fun i => (List.replicate (decl.get i).2 (), ())⟩

abbrev Tree (decl : Slots) (Γ : Ctx sig) := Term (signature sig (frame decl).arity) Γ ()

def position : (Γ : Ctx sig) → Nat → Option (Var Γ ())
  | [], _ => none
  | () :: _, 0 => some .zero
  | () :: Γ, n+1 => (position Γ n).map Var.succ

def arguments {decl : Slots} {Γ : Ctx sig} :
    (xs : List (Tree decl Γ)) → Args (signature sig (frame decl).arity)
      ((List.replicate xs.length ()).map fun s => ([],s)) Γ
  | [] => .nil
  | x :: xs => .cons x (arguments xs)

/-- The order of the spine is the order of the formal parameters.
A partial application abstracts over the remaining parameters, weakening
earlier arguments as each new binder is introduced. -/
def applySlot (decl : Slots) (j : Fin decl.length) (Γ : Ctx sig) (xs : List (Tree decl Γ)) :
    Nat → Option (Tree decl Γ)
  | 0 =>
    if width : (decl.get j).2 = xs.length then
      let fields : Args (signature sig (frame decl).arity)
          ((List.replicate (decl.get j).2 ()).map fun s => ([],s)) Γ := by
        rw [width]
        exact arguments xs
      some (.op (.inr (.mk j)) fields)
    else none
  | k + 1 => do
    let shifted := xs.map (fun x => weaken (t := ()) x)
    let inner ← applySlot decl j (() :: Γ) (shifted ++ [.var .zero]) k
    return .op (.inl .lambda) (.cons inner .nil)

def applyLocal (decl : Slots) (Γ : Ctx sig) (key : Key) (xs : List (Tree decl Γ)) :
    Option (Tree decl Γ) :=
  let i := (decl.map Prod.fst).idxOf key
  if h : i < decl.length then
    let j : Fin decl.length := ⟨i,h⟩
    applySlot decl j Γ xs ((decl.get j).2 - xs.length)
  else none

mutual
  def elaborate (decl : Slots) (Γ : Ctx sig) : Form → Option (Tree decl Γ)
    | .sym name => some (.op (.inl (.symbol name)) .nil)
    | .literal v => some (.op (.inl (.literal v)) .nil)
    | .bound i => (position Γ i).map Term.var
    | .hole key => applyLocal decl Γ key []
    | .lam body => do
      let term ← elaborate decl (() :: Γ) body
      return .op (.inl .lambda) (.cons term .nil)
    | .quote p => do
      return .op (.inl .quote) (.cons (← elaborate decl Γ p) .nil)
    | .drop n => do
      return .op (.inl .drop) (.cons (← elaborate decl Γ n) .nil)
    | .list (.sym "@apply" :: .hole key :: args) => do
      applyLocal decl Γ key (← elaborateList decl Γ args)
    | .list xs => do
      let fields ← elaborateList decl Γ xs
      return .op (.inl (.tuple fields.length)) (arguments fields)

  def elaborateList (decl : Slots) (Γ : Ctx sig) : List Form → Option (List (Tree decl Γ))
    | [] => some []
    | x :: xs => do return (← elaborate decl Γ x) :: (← elaborateList decl Γ xs)
end

def value (decl : Slots) (x : Form) : Option (Terms sig (frame decl)) :=
  (elaborate decl [] x).map observe

def index {Γ : Ctx sig} {s : sig.Srt} : Var Γ s → Nat
  | .zero => 0
  | .succ x => 1 + index x

mutual
  /-- Read the native closed binder tree as clauses, never as a string. -/
  def view (test : Comparison → Form → Form → Form) {Γ : Ctx sig} {s : sig.Srt} : Term sig Γ s → Form
    | .var x => .bound (index x)
    | .op (.symbol x) _ => .sym x
    | .op (.literal v) _ => .literal v
    | .op .lambda (.cons body _) => .lam (view test body)
    | .op .quote (.cons p _) => quoteForm (view test p)
    | .op .drop (.cons n _) => dropForm (view test n)
    | .op (.tuple _) args => .list (views test args)
    | .op (.test op) (.cons x (.cons y _)) => test op (view test x) (view test y)

  def views (test : Comparison → Form → Form → Form) {Γ : Ctx sig} {arities} : Args sig arities Γ → List Form
    | .nil => []
    | .cons x rest => view test x :: views test rest
end

def shape {Γ : Ctx sig} {s : sig.Srt} : Term sig Γ s → Form :=
  view (fun op x y => .list [.sym op.text,x,y])

end Mettapedia.GSLT.Compilation.ProgramText.Scoped
