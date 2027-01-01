module

public import Mettapedia.GSLT.Compilation.BottomUp.Growing.Revisions
public import Mettapedia.GSLT.Compilation.BottomUp.ColumnLists

/-!
# A posting index for PeTTa continuations

The key is the head and the first structural observation of the first
argument. A call of arity zero has a key too. A pattern variable
occupies the generic posting. The surviving rows still perform the
ordinary full match, including repeated variables and list tails.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Growing

namespace PeTTa

open Mettapedia.GSLT.LanguageDef.OrderedPatternMatrixCompilation (Pattern Subject structuralMatch
  structuralMatchList)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open SpaceSemantics (Program Equation matchValue)
open Eval (Control clauses)
open Columns.PeTTa (View lower inspect successful_fields)

abbrev Key := String × Option View

def route (name : String) : List (Pattern View) → Option Key
  | [] => some (name,none)
  | .wildcard :: _ => none
  | .node h _ :: _ => some (name,some h)

def argument (name : String) : List (Subject View) → Key
  | [] => (name,none)
  | .node h _ :: _ => (name,some h)

def key (eq : Equation) := route eq.head (eq.arguments.map lower)

def asked (name : String) (values : List Atom) := argument name (values.map inspect)

theorem matched (name : String) {xs : List (Pattern View)} {ys : List (Subject View)}
    (hit : structuralMatchList xs ys = true) :
    route name xs = none ∨ route name xs = some (argument name ys) := by
  cases xs with
  | nil => cases ys <;> simp_all [structuralMatchList,route,argument]
  | cons x xs =>
    cases ys with
    | nil => simp [structuralMatchList] at hit
    | cons y ys =>
      cases x with
      | wildcard => exact Or.inl rfl
      | node h ps =>
        cases y with
        | node k vs =>
          have same : h = k := of_decide_eq_true
            (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hit).1).1
          subst k
          exact Or.inr rfl

structure Body where
  head : String
  patterns : List Atom
  enter : Subst → Control

def prepareBody (eq : Equation) : Body :=
  ⟨eq.head,eq.arguments,fun bindings => .evaluate bindings eq.body⟩

def issue (name : String) (values : List Atom) (p : Body) : List Control :=
  if p.head = name then
    ((matchValue.matchValues [] p.patterns values).map p.enter).toList
  else []

def row (name : String) (values : List Atom) (eq : Equation) : Option Control :=
  if eq.head = name then
    (matchValue.matchValues [] eq.arguments values).map (fun bindings => .evaluate bindings eq.body)
  else none

theorem sound (name : String) (values : List Atom) (eq : Equation) :
    issue name values (prepareBody eq) = (row name values eq).toList := by
  by_cases same : eq.head = name <;> simp [prepareBody,issue,row,same]

theorem cover (name : String) (values : List Atom) (eq : Equation)
    (live : (row name values eq).toList ≠ []) : allowed key (asked name values) eq := by
  unfold row at live
  split at live
  · rename_i h
    cases ok : matchValue.matchValues [] eq.arguments values with
    | none => simp [ok] at live
    | some env =>
      unfold allowed key asked
      rw [h]
      exact matched _ (successful_fields ok)
  · contradiction

/-- At every cut of a valid history, indexed execution yields the exact
list of PeTTa continuations, including bindings and their order. -/
theorem continuations {rs : Book Equation} {steps : List (Edit Equation)}
    (ord : Ordered rs) (path : History rs steps) (p : Program)
    (current : p.equations = (applyAll rs steps).reverse.map Prod.snd)
    (name : String) (values : List Atom) :
    let db := (update key steps (index key prepareBody rs)).run (fun e => prepareBody e.2)
    (candidates db (asked name values)).flatMap (fun e => issue name values e.2) =
      clauses p name values := by
  dsimp only
  rw [selected key prepareBody ord path (asked name values) (issue name values)
         (fun r => (row name values r).toList) (sound name values) (cover name values),
    clauses,current]
  generalize (applyAll rs steps).reverse = active
  induction active with
  | nil => rfl
  | cons e more ih =>
    rw [List.flatMap_cons,List.map_cons,List.filterMap_cons]
    rw [ih]
    simp only [row]
    split
    · cases matchValue.matchValues [] e.2.arguments values <;> rfl
    · rfl

end PeTTa

end Mettapedia.GSLT.Compilation.BottomUp.Growing
