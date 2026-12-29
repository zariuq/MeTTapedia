module

public import Mettapedia.GSLT.Compilation.ProgramText.Meaning

/-!
# Reading a transform in a space

The top of a closed binding tree decides what it can do. Only an
`await`, a `whenever`, or a directed rewrite has a reading. A rewrite
is persistent and its subject is taken at the root. A closed tree with
an unrecognized clause has no reading and remains available as data.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.ProgramText.Scoped

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax (Rule)
open RuleSyntax.Reflection.Acting
open RuleSyntax.Contextual (Terms declarations)
open Interface.Frames (Frame)

abbrev ScopedRule := RuleSyntax.Rule (Terms sig)
abbrev Field (s : Slots) := Terms sig (frame s)

structure Clauses (s : Slots) where
  take : List (Field s) := []
  read : List (Field s) := []
  tell : List (Field s × Field s) := []
  checks : List (Check (Field s)) := []
  make : List (Field s) := []
  collect : List (Field s) := []

def Clauses.rule {s : Slots} (c : Clauses s) : ScopedRule :=
  ⟨frame s, ⟨c.take,c.read,c.tell,c.checks,c.make⟩,c.collect⟩

def equation (s : Slots) : Form → Option (Field s × Field s)
  | .list [.sym "=",x,y] => do return (← value s x, ← value s y)
  | _ => none

def test (s : Slots) (op : Comparison) (x y : Form) : Option (Check (Field s)) := do
  return predicate (a := frame s) op (← elaborate s [] x) (← elaborate s [] y)

def requirement (s : Slots) : Form → Option (Check (Field s))
  | .list [.sym "=",x,y] => do return .equal (← value s x) (← value s y)
  | .list [.sym "/=",x,y] => test s .apart x y
  | .list [.sym "<",x,y] => test s .less x y
  | .list [.sym "<=",x,y] => test s .atMost x y
  | _ => none

/-- All the primitive clauses of the equation-and-query step. -/
def add (s : Slots) (c : Clauses s) : Form → Option (Clauses s)
  | .list (.sym "take" :: xs) => do return {c with take := c.take ++ (← xs.mapM (value s))}
  | .list (.sym "read" :: xs) => do return {c with read := c.read ++ (← xs.mapM (value s))}
  | .list (.sym "make" :: xs) => do return {c with make := c.make ++ (← xs.mapM (value s))}
  | .list (.sym "tell" :: xs) => do return {c with tell := c.tell ++ (← xs.mapM (equation s))}
  | .list (.sym "check" :: xs) => do
    return {c with checks := c.checks ++ (← xs.mapM (requirement s))}
  | .list [.sym "absent",x] => do
    return {c with checks := c.checks ++ [.predicate .none (← value s x)]}
  | .list [.sym "count",.literal (.int (.ofNat n)),x] => do
    return {c with checks := c.checks ++ [.count (← value s x) n]}
  | .list [.sym "query",x] => do
    return {c with collect := c.collect ++ [← value s x]}
  | _ => none

def body (forms : List Form) : Option ScopedRule :=
  let s := slots forms
  (forms.foldlM (add s) ({} : Clauses s)).map Clauses.rule

/-- Opening a transform never opens the binders of a transform it
produces. Those stay in place until the latter fires. -/
def abstraction : Form → Option (List Form)
  | .lam inner => abstraction inner
  | .list (.sym "clauses" :: fields) => some (fields.map (release 0))
  | _ => none

def clauses : List Form → Option (List Form)
  | [.lam body] => abstraction body
  | fields => some fields

def rewrite : Form → Option ScopedRule
  | .lam inner => rewrite inner
  | .list [.sym "~>",source,target] =>
    body [.list [.sym "take",release 0 source], .list [.sym "make",release 0 target]]
  | _ => none

def reading : Form → Option (Mode × ScopedRule)
  | .list (.sym "await" :: parts) => (clauses parts).bind body |>.map (Mode.await,·)
  | .list (.sym "whenever" :: parts) => (clauses parts).bind body |>.map (Mode.whenever,·)
  | x => (rewrite x).map (Mode.whenever,·)

/-- A computed reading of a *closed* atom. The ambient atom can have an
unknown in it, but `Transform.Known` requires all prior solutions to
give it the very same closed description. -/
def decode : HigherOrder.Reader sig () := fun atom => reading (shape atom)

/-- There is one representative of an executable description. An
equivalent spelling may still be selected for its self-clause. -/
def Canonical (tree : Term sig [] ()) : Prop := closed (meaning tree) = some tree

def description (tree : Term sig [] ()) (mode : Mode) (r : ScopedRule) : Transform action :=
  ⟨mode, r, HigherOrder.atom tree, fun σ => congrArg observe (Rigid.instantiate_include σ tree)⟩

theorem same_tree {x y : Term sig [] ()} {a : Frame sig} (cx : Canonical x) (cy : Canonical y)
    (same : action.E (HigherOrder.atom x a) (HigherOrder.atom y a)) : x = y := by
  have eq := (closed_equal x y a).mp same
  exact Option.some.inj (cx.symm.trans ((congrArg closed eq).trans cy))

def language : Language action where
  reads := {t | ∃ tree mode r, Canonical tree ∧ decode tree = some (mode,r) ∧ description tree mode r = t}
  unique := by
    rintro _ ⟨x,m,r,cx,h,rfl⟩ _ ⟨y,n,q,cy,k,rfl⟩ a eq
    obtain rfl := same_tree (a := a) cx cy eq
    rw [h] at k
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj k)
    rfl

/-- The semantics of a flat or sectioned program will use these firings.
Step policy and observation of answers are separate from the step. -/
abbrev Step (program : RuleSyntax.Program (Terms sig)) :=
  RuleSyntax.Reflection.Acting.Step (O := Nat) (declarations sig) program language.reads

theorem decoded (tree : Term sig [] ()) (t : Transform action) (a : Frame sig)
    (normal : Canonical tree) :
    t ∈ language.reads ∧ action.E (t.atom a) (HigherOrder.atom tree a) ↔
      ∃ mode r, reading (shape tree) = some (mode,r) ∧ t = description tree mode r := by
  constructor
  · rintro ⟨⟨other,m,r,co,h,rfl⟩,eq⟩
    obtain rfl := same_tree (a := a) co normal eq
    exact ⟨m,r,h,rfl⟩
  · rintro ⟨m,r,h,rfl⟩
    exact ⟨⟨tree,m,r,normal,h,rfl⟩,(action.equivalence _).refl _⟩

/-- A malformed description cannot become active by matching it against
a cached description. -/
theorem inert {tree : Term sig [] ()} (normal : Canonical tree) (bad : decode tree = none)
    {s : RuleSyntax.State (Terms sig) Nat} (consistent : action.Solvable s.knowledge)
    {o : Nat} (literal : s.label o = HigherOrder.atom tree s.frame)
    (t : Transform action) (licensed : t ∈ language.reads) : ¬ t.Known s o := by
  intro known
  obtain ⟨b, σ, solves⟩ := consistent
  have eq : action.E (t.atom b) (instantiateObservation σ (s.label o)) := known b σ solves
  have stable : instantiateObservation σ (HigherOrder.atom tree s.frame) = HigherOrder.atom tree b :=
    congrArg observe (Rigid.instantiate_include σ tree)
  rw [literal, stable] at eq
  obtain ⟨_,_,accepted,_⟩ := (decoded tree t b normal).mp ⟨licensed,eq⟩
  exact absurd accepted (by change decode tree ≠ _; rw [bad]; simp)

/-- Directed rewriting uses the same inventory as `whenever`. A copy
of the source declaration is read but never made anew. -/
theorem rewrite_is_persistent (tree : Term sig [] ()) (normal : Canonical tree) {l r : Form}
    (surface : shape tree = .list [.sym "~>",l,r]) (t : Transform action)
    (licensed : t ∈ language.reads) (same : action.E (t.atom (frame [])) (HigherOrder.atom tree (frame []))) :
    t.mode = .whenever := by
  obtain ⟨m, _, h, rfl⟩ := (decoded tree t (frame []) normal).mp ⟨licensed,same⟩
  rw [surface] at h
  simp [reading] at h
  exact h.2.symm

end Mettapedia.GSLT.Compilation.ProgramText.Scoped
