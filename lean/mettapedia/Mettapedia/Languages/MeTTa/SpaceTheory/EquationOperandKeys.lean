module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.StoredDialectComparison

/-! # What an open operand can already tell a literal index
Both the equation and the caller may still be instantiated. Only rigid
observations common to all their instances can reject a candidate. The
root of an expression and its first child are separate observations:
knowing its arity does not imply knowing its head. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.SpaceTheory.EquationOperandKeys
open Mettapedia.Logic.LP
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open StoredDialectComparison

inductive Tag where
  | literal (value : Class)
  | expression (size : Nat)
  deriving DecidableEq

def root (obs : Observer) (cells : Cells) : T → Option Tag
  | .var _ => none
  | .const c => (classify obs cells c).map Tag.literal
  | .app n _ => some (.expression n)

def head (obs : Observer) (cells : Cells) : T → Option Tag
  | .app (n+1) args => root obs cells (args ⟨0,Nat.zero_lt_succ n⟩)
  | _ => none

def compatible (x y : Option Tag) : Bool :=
  match x,y with
  | some a,some b => a == b
  | _,_ => true

def candidate (obs : Observer) (cells : Cells) (p q : T) : Bool :=
  compatible (root obs cells p) (root obs cells q) &&
    compatible (head obs cells p) (head obs cells q)

private theorem root_persists {obs : Observer} {cells : Cells} (s : Subst sig)
    {p : T} {k : Tag} (seen : root obs cells p = some k) :
    root obs cells (s.applyTerm p) = some k := by
  cases p with
  | var => cases seen
  | const | app => exact seen

private theorem head_persists {obs : Observer} {cells : Cells} (s : Subst sig)
    {p : T} {k : Tag} (seen : head obs cells p = some k) :
    head obs cells (s.applyTerm p) = some k := by
  cases p with
  | var | const => cases seen
  | app n args =>
    cases n with
    | zero => cases seen
    | succ n => exact root_persists s seen

private theorem related_roots {obs : Observer} {cells : Cells} {p q : T}
    (rel : PartialTermComparison.Rel (classify obs cells) p q) :
    root obs cells p = root obs cells q := by
  cases rel with
  | var | app => rfl
  | const a b => simp [root,a,b]

private theorem related_heads {obs : Observer} {cells : Cells} {p q : T}
    (rel : PartialTermComparison.Rel (classify obs cells) p q) :
    head obs cells p = head obs cells q := by
  cases rel with
  | var | const => rfl
  | @app n _ _ args =>
    cases n with
    | zero => rfl
    | succ n => exact related_roots (args ⟨0,Nat.zero_lt_succ n⟩)

private theorem retain {probe : T → Option Tag} (s t : Subst sig) (p q : T)
    (persists : ∀ (u : Subst sig) {a k}, probe a = some k → probe (u.applyTerm a) = some k)
    (agreed : probe (s.applyTerm p) = probe (t.applyTerm q)) :
    compatible (probe p) (probe q) = true := by
  cases a : probe p <;> cases b : probe q <;> try rfl
  have same := (persists s a).symm.trans (agreed.trans (persists t b))
  simp [compatible,Option.some.inj same]

/-- A match under *any two* substitutions survives both shallow probes.
The converse is false: this is a candidate index, not the unifier. -/
theorem retains_instances (obs : Observer) (cells : Cells) (s t : Subst sig) (p q : T)
    (hit : test obs cells (s.applyTerm p) (t.applyTerm q) = true) :
    candidate obs cells p q = true := by
  have rel := (ComparableFiringFrame.matches_exact (σ := sig) (classify obs cells) _ _).mp hit
  exact Bool.and_eq_true_iff.mpr ⟨retain s t p q (fun u => root_persists u) (related_roots rel),
    retain s t p q (fun u => head_persists u) (related_heads rel)⟩

def lit (n : Int) : T := .const (.small n)
def x : T := .var 0
def zeroFloat : T := .const (.floatBits 0)
def flat (a b : T) := expr [a,b]
def tag : T := .const (.symbol "f")

theorem controls :
    candidate .heExact (fun _ => 0) (lit 0) zeroFloat = true ∧
    candidate .pettaStored (fun _ => 0) (lit 0) zeroFloat = false ∧
    candidate .heExact (fun _ => 0) (flat x (lit 1)) (flat tag (lit 2)) = true ∧
    candidate .heExact (fun _ => 0) (flat x (lit 1)) (expr [tag]) = false ∧
    candidate .heExact (fun _ => 0) (flat tag (lit 1)) (flat tag (lit 2)) = true ∧
    test .heExact (fun _ => 0) (flat tag (lit 1)) (flat tag (lit 2)) = false := by decide +kernel

end Mettapedia.Languages.MeTTa.SpaceTheory.EquationOperandKeys

