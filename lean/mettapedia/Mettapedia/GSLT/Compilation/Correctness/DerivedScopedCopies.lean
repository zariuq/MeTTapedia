module

public import Mettapedia.GSLT.Compilation.Correctness.SelectedRootImages
public import Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.Cases

/-!
# Copying a scoped argument with two committed firings

Outside and Lift have one premise each. The two inner variables remain
distinct under both binders. Each Lift changes the bodies of *both*
abstractions, with a single derivation of its scoped premise.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Scoped

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match
open Mettapedia.GSLT.LanguageDef.ModuleSource

section
open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
open Mettapedia.OSLF.MeTTaIL.LanguageDefDSL

Module ScopedCopies {
  Theory Common() {
    Types { T; U; }
    Terms {
      Outer . ^u.f:[U -> T] |- "outer" f : T;
      Start . u:U, x:T |- "start" u x : T;
      End . u:U, x:T |- "end" u x : T;
    }
    Rewrites { Outside : if p ~> q then "Outer"(^.p) ~> "Outer"(^.q); }
  }
  Theory Source() {
    Common()
    Terms { Copy . ^v.f:[T -> T] |- "copy" f : T; }
    Rewrites {
      Inside : if P ~> Q then "Copy"(^.P) ~> "Copy"(^.Q);
      Move . u:U, x:T |- "Start"(u,x) ~> "End"(u,x);
    }
  }
  Theory Target() {
    Common()
    Terms {
      Both . ^a.f:[T -> T], ^b.g:[T -> T] |- "both" f g : T;
      Mid . u:U, x:T |- "mid" u x : T;
    }
    Rewrites {
      Lift . f:T -> T, g:T -> T | scopedStep([T], T, ?f[#0], ?g[#0])
        |- "Both"(^a.?f[a],^b.?f[b]) ~> "Both"(^a.?g[a],^b.?g[b]);
      First . u:U, x:T |- "Start"(u,x) ~> "Mid"(u,x);
      Last . u:U, x:T |- "Mid"(u,x) ~> "End"(u,x);
    }
  }
  theory Source()
}

end

def read (label : String) := do
  let (thy,v) ← (applyTheory ScopedCopies.library ScopedCopies.module [label] []).toOption
  (ContextualApplications.language (represent thy v)).toOption

theorem entries : (read "Source").isSome ∧ (read "Target").isSome := by decide +kernel

def source := (read "Source").get entries.1
def target := (read "Target").get entries.2

def body (op : String) := Pattern.apply op [.bvar 1,.bvar 0]
def copy (v : Option String) (s : String) := Pattern.apply "Copy" [.lambda v (body s)]
def both (x y s : String) := Pattern.apply "Both"
  [.lambda (some x) (body s),.lambda (some y) (body s)]
def outer (v : Option String) (t : Pattern) := Pattern.apply "Outer" [.lambda v t]

def leaf (i : Nat) := Witness.rule i [("x",.bvar 0),("u",.bvar 1)] []
def context (i : Nat) (x y : String) (s t : Pattern) (w : Witness) :=
  Witness.rule i [(x,s)] [.premiseStep w t [(y,t)] [(y,t),(x,s)]]
def step (i : Nat) (s t : String) :=
  context 1 "f" "g" (body s) (body t) (leaf i)
def outside := context 0 "p" "q"

def beginTerm := outer (some "u") (copy (some "x") "Start")
def endTerm := outer none (copy none "End")
def original := outside (copy (some "x") "Start") (copy none "End")
  (context 1 "P" "Q" (body "Start") (body "End") (leaf 2))

def start := outer (some "u") (both "a" "b" "Start")
def middle := outer none (both "a" "b" "Mid")
def finish := outer none (both "a" "b" "End")
def first := outside (both "a" "b" "Start") (both "a" "b" "Mid") (step 2 "Start" "Mid")
def last := outside (both "a" "b" "Mid") (both "a" "b" "End") (step 3 "Mid" "End")

/-- At the copied slot the abstraction is used twice. Each receiving
binder has the display name of its field in the declaration. -/
def image : Pattern → Pattern
  | .apply "Outer" [.lambda u (.apply "Copy" [.lambda _ p])] =>
    outer u (.apply "Both" [.lambda (some "a") p,.lambda (some "b") p])
  | t => t

theorem computed :
    image beginTerm = start ∧ image endTerm = finish ∧
    checkStep .empty source beginTerm original = some endTerm ∧
    checkStep .empty target start first = some middle ∧
    checkStep .empty target middle last = some finish := by
  decide +kernel

def levels := do
  let out ← target.rewrites[0]?
  let inner ← target.rewrites[1]?
  let p ← out.premises[0]?
  let q ← inner.premises[0]?
  let d := Inputs.schematic.level (Inputs.schematic.start out) p
  let e := Inputs.schematic.level (Inputs.schematic.start inner) q
  let (s,_) ← stepEndpoints q
  return (d,d+e,Inputs.schematic.request? (Inputs.schematic.start inner)
    [("f",body "Start")] e s [("g",body "Mid"),("f",body "Start")])

theorem openings :
    levels = some (1,2,some (body "Start")) ∧
    checkStep .empty target (body "Start") (leaf 2) = some (body "Mid") ∧
    checkStep .empty target (body "Mid") (leaf 3) = some (body "End") ∧
    checkStep .empty target (both "a" "b" "Start") (step 2 "Start" "Mid") =
      some (both "a" "b" "Mid") ∧
    checkStep .empty target (both "a" "b" "Mid") (step 3 "Mid" "End") =
      some (both "a" "b" "End") := by
  decide +kernel

def renamed := outer (some "v") (both "x" "y" "Start")
def other := outside (both "x" "y" "Start") (both "a" "b" "Mid") (step 2 "Start" "Mid")

theorem alpha :
    renamed.AlphaEquiv start ∧ renamed ≠ start ∧
    checkStep .empty target renamed other = some middle ∧
    checkStep .empty target (both "x" "y" "Start") (step 2 "Start" "Mid") =
      some (both "a" "b" "Mid") := by
  exact ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩

def swapped := Witness.rule 2 [("x",.bvar 1),("u",.bvar 0)] []
def wrong := outside (both "a" "b" "Start") (both "a" "b" "Mid")
  (context 1 "f" "g" (body "Start") (body "Mid") swapped)

theorem refused :
    checkStep .empty target start wrong = none ∧
    checkStep .empty target start last = none ∧
    checkStep .empty target start first ≠ some finish := by
  decide +kernel

def emit (B : Stage) : Option (Block B start finish) := do
  let p ← issue B start first middle
  let q ← issue B middle last finish
  return join p q

/-- The order and actual witnesses of both committed moves are retained.
The source is one selected event. -/
theorem carried (A B : Stage) (a : A.provider = .empty) (b : B.provider = .empty)
    (s : A.definition = source) (t : B.definition = target) :
    ∃ (ok : Structural.Event.program A (root beginTerm original endTerm))
      (p : Block B start finish),
      emit B = some p ∧
      (p.val.sites _).map (fun e : Firing B => e.val.focus.proof) = [first,last] ∧
      Action.walk (Action.selected (A := A) (B := B) (x := beginTerm) (y := endTerm)
        (f := image) original p)
        (single (A := A) (x := beginTerm) (y := endTerm) ⟨_,ok⟩ rfl).val = some p.val ∧
      Nonempty (PositivePaths.Record B start finish) := by
  obtain ⟨_,_,src,fst,snd⟩ := computed
  rw [← a,← s] at src
  rw [← b,← t] at fst snd
  let ok : Structural.Event.program A (root beginTerm original endTerm) :=
    root_program ((checkStep_eq_some_iff _ _ _).mp src)
  let p : Block B start middle :=
    single ⟨_,root_program ((checkStep_eq_some_iff _ _ _).mp fst)⟩ rfl
  let q : Block B middle finish :=
    single ⟨_,root_program ((checkStep_eq_some_iff _ _ _).mp snd)⟩ rfl
  exact ⟨ok,join p q,by simp [emit,issue,fst,snd,p,q],rfl,
    Action.applied (f := image) (x := beginTerm) (y := endTerm) original (join p q) ok,
    record (join p q)⟩

#print axioms computed
#print axioms openings
#print axioms alpha
#print axioms refused
#print axioms carried

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Scoped
