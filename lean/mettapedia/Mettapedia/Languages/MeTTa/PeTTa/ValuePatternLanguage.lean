module

public import Mettapedia.Languages.MeTTa.PeTTa.MatchValueExtension
public import Mettapedia.Logic.LP.TotalUnificationStructural
public import Mathlib.Tactic.FinCases

/-! # The value language of a stored PeTTa clause head
Pattern variables belong to their clause. In an already supplied value,
a variable atom is just a captured atom for this one-way matcher.
A pattern headed by binary cons expects a nonempty proper expression;
ordinary expressions describe their complete ordered children. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.PeTTa.ValuePatternLanguage
open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Mettapedia.Logic.LP

inductive Leaf where
  | nil | name (s : String) | scalar (g : GroundedValue) | quotedVar (x : String)
  deriving DecidableEq

abbrev sig : LPSignature where
  constants := Leaf
  vars := Bool × String
  functionSymbols := Unit
  functionArity _ := 2
  relationSymbols := Empty
  relationArity r := nomatch r
abbrev T := Term sig
abbrev Env := Subst sig
def nil_ : T := .const .nil
def cell (a b : T) : T := .app () (Fin.cases a (Fin.cases b Fin.elim0))

@[simp] theorem apply_cell (s : Env) (a b : T) :
    s.applyTerm (cell a b)=cell (s.applyTerm a) (s.applyTerm b) := by
  apply congrArg (Term.app (σ:=sig) ()); funext i; fin_cases i <;> rfl
@[simp] theorem cell_eq {a b c d : T} : cell a b=cell c d ↔ a=c ∧ b=d := by
  constructor
  · intro h
    have parts : (Fin.cases a (Fin.cases b Fin.elim0) : Fin 2 → T) = Fin.cases c (Fin.cases d Fin.elim0) :=
      eq_of_heq (Term.app.inj h).2
    exact ⟨congrFun parts 0,congrFun parts 1⟩
  · rintro ⟨rfl,rfl⟩; rfl

mutual
def value : Atom → T
  | .var n => .const (.quotedVar n)
  | .symbol s => .const (.name s)
  | .grounded g => .const (.scalar g)
  | .expression vs => values vs
def values : List Atom → T
  | [] => nil_
  | v::vs => cell (value v) (values vs)
end

mutual
def pattern (side : Bool) : Atom → T
  | .var n => .var (side,n)
  | .symbol s => .const (.name s)
  | .grounded g => .const (.scalar g)
  | .expression [.symbol "cons",a,b] => cell (pattern side a) (pattern side b)
  | .expression ps => patterns side ps
def patterns (side : Bool) : List Atom → T
  | [] => nil_
  | p::ps => cell (pattern side p) (patterns side ps)
end

theorem ordinary (side : Bool) (ps : List Atom)
    (notCons : ∀ a b, ps ≠ [.symbol "cons",a,b]) :
    pattern side (.expression ps)=patterns side ps := by
  rw [pattern]; exact notCons

/-- Fill unconstrained holes by the empty expression. Improper tails do
not denote PeTTa expression values and have no readback. -/
def read : T → Option Atom
  | .var _ | .const .nil => some (.expression [])
  | .const (.quotedVar n) => some (.var n)
  | .const (.name s) => some (.symbol s)
  | .const (.scalar g) => some (.grounded g)
  | .app _ ps => do
    let a ← read (ps 0)
    let .expression tail ← read (ps 1) | none
    return .expression (a::tail)

@[simp] theorem read_cell (a b : T) : read (cell a b) = (do
    let x ← read a
    let .expression xs ← read b | none
    return .expression (x::xs)) := rfl
mutual
@[simp] theorem read_value (v : Atom) : read (value v)=some v := by
  cases v with
  | expression vs => exact read_values vs
  | var _ | symbol _ | grounded _ => rfl
@[simp] theorem read_values (vs : List Atom) : read (values vs)=some (.expression vs) := by
  cases vs with
  | nil => rfl
  | cons a t => rw [values,read_cell,read_value,read_values]; rfl
end

def IsList : Atom → Prop | .expression _ => True | _ => False

/-- If any instance reads as a value (or as a list tail), filling free
holes by nil succeeds in the same required sort. -/
theorem read_general (d : Env) (t : T) (v : Atom) (ok : read (d.applyTerm t)=some v) :
    ∃ a, read t=some a ∧ (IsList v → IsList a) := by
  induction t generalizing v with
  | var => exact ⟨.expression [],rfl,fun _ => trivial⟩
  | const l => exact ⟨v,ok,id⟩
  | app f ps ih =>
    change (do
      let x ← read (d.applyTerm (ps 0))
      let .expression xs ← read (d.applyTerm (ps 1)) | none
      return .expression (x::xs)) = some v at ok
    obtain ⟨x,hx,tails⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail,ht,end_⟩ := Option.bind_eq_some_iff.mp tails
    cases tail with
    | var _ | symbol _ | grounded _ => cases end_
    | expression vs =>
      obtain ⟨a,ha,_⟩ := ih 0 _ hx
      obtain ⟨b,hb,isList⟩ := ih 1 _ ht
      have form := isList trivial
      cases b with
      | var _ | symbol _ | grounded _ => contradiction
      | expression rest => exact ⟨.expression (a::rest),by simp [read,ha,hb],fun _ => trivial⟩

end Mettapedia.Languages.MeTTa.PeTTa.ValuePatternLanguage

