module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionRoutes
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ValueTransitions
public import Mettapedia.GSLT.Compilation.EvaluationWireReader
public import Batteries.Tactic.OpenPrivate
import all Mettapedia.GSLT.Compilation.EvaluationWirePaths

/-! # Realizing object positions on the existing wire
Logical numbering excludes constructor heads and representation metadata.
Edits below collections keep untouched sibling handles. The raw successor
need not be sorted; canonicalization is an observation, not a gratuitous
rewrite of the entire heap. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionWire
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Framework.RedexPosition (Position children childAt subtermAt withChildAt plug)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (wire spine itemPort)
open private read_spine put_spine from Mettapedia.GSLT.Compilation.EvaluationWirePaths
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (form)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)

def port : Pattern → Nat → Path
  | .apply _ _,i | .collection _ _ _,i => 1 :: itemPort i
  | .lambda _ _,_ => [1]
  | .multiLambda _ _ _,_ => [2]
  | .subst _ _,i => [i]
  | _,_ => []

def resolve (s : Pattern) : Position → Option Path
  | [] => some []
  | i::ps => do
    let a ← childAt s i
    return port s i ++ (← resolve a ps)

private theorem child_read (s : Pattern) (i : Nat) (v : Pattern) (hit : childAt s i = some v)
    (tail : Path) : part? (wire s) (port s i ++ tail) = part? (wire v) tail := by
  cases s with
  | apply tag xs | collection tag xs extra =>
    change xs[i]? = some v at hit
    change part? (spine xs) (itemPort i ++ tail) = _
    rw [read_spine,hit]; rfl
  | fvar | bvar => cases hit
  | lambda nm body | multiLambda ar ns body =>
    cases i with
    | zero => cases hit; rfl
    | succ i => cases hit
  | subst a b =>
    cases i with
    | zero => cases hit; rfl
    | succ i => cases i with | zero => cases hit; rfl | succ i => cases hit

private theorem child_put (s : Pattern) (i : Nat) (v new_ result : Pattern)
    (hit : childAt s i = some v) (parent : withChildAt s i new_ = some result)
    (tail : Path) (dest : Tree) (put : replace? (wire v) tail dest = some (wire new_)) :
    replace? (wire s) (port s i ++ tail) dest = some (wire result) := by
  cases s with
  | apply tag xs | collection tag xs extra =>
    change xs[i]? = some v at hit
    have lt := (List.getElem?_eq_some_iff.mp hit).choose
    simp [withChildAt,lt] at parent; subst result
    simp [port,wire,form,replace?,put_spine xs i hit tail dest put]
  | fvar | bvar => cases hit
  | lambda nm body | multiLambda ar ns body =>
    cases i with
    | zero =>
      cases hit; cases parent; simp [port,wire,form,replace?,put]
    | succ i => cases hit
  | subst a b =>
    cases i with
    | zero => cases hit; cases parent; simp [port,wire,form,replace?,put]
    | succ i => cases i with
      | zero => cases hit; cases parent; simp [port,wire,form,replace?,put]
      | succ i => cases hit

theorem read_exact {p : Position} {s v : Pattern} (found : subtermAt s p = some v) :
    ∃ path, resolve s p = some path ∧ part? (wire s) path = some (wire v) := by
  induction p generalizing s with
  | nil => cases found; exact ⟨[],rfl,rfl⟩
  | cons i ps ih =>
    obtain ⟨a,get,sub⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨path,route,hit⟩ := ih sub
    exact ⟨_,by simp [resolve,get,route],(child_read _ _ _ get _).trans hit⟩

theorem put_exact {s result : Pattern} (p : Position) (v : Pattern) {path : Path}
    (route : resolve s p = some path) (changed : plug s p v = some result) :
    Edit (wire s) path (wire v) (wire result) := by
  apply (replace_exact ..).mp
  induction p generalizing s result path with
  | nil => cases changed; cases route; rfl
  | cons i ps ih =>
    obtain ⟨a,get,sub⟩ := Option.bind_eq_some_iff.mp changed
    obtain ⟨b,put,parent⟩ := Option.bind_eq_some_iff.mp sub
    cases tail : resolve a ps with
    | none => simp [resolve,get,tail] at route
    | some rest =>
      simp [resolve,get,tail] at route; subst path
      exact child_put s i a b result get parent _ _ (ih tail put)

theorem at_member {O : Type} [DecidableEq O] (w : World O) (o : O) (host : Pattern)
    {ss : List CollectionRoutes.Selector} {p : Position} {a v result : Pattern}
    (permitted_ : CollectionRoutes.Selects host ss p a) (put : plug host p v = some result)
    (start : w.sees o = some (wire host)) :
    ∃ path, resolve host p = some path ∧ part? (wire host) path = some (wire a) ∧
      ∃ next, Changes w o path (wire v) next ∧
        ∀ root, next.sees root = if root = o then some (wire result) else w.sees root := by
  obtain ⟨path,route,focus⟩ := read_exact (CollectionRoutes.selects_reads permitted_)
  obtain ⟨next,h,_,reads⟩ := realize_edit start (put_exact p v route put)
  exact ⟨path,route,focus,next,h,reads⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionWire
