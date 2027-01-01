module

public import Mettapedia.GSLT.Parsing.ScopedGrammarMegalodon

/-!
# Controls for dynamic grammar declarations

An alias can collide with an earlier spelling and with another alias
of the very same declaration. Two nested sections can have identical
names. Unwinding the inner scope removes one reservation and exposes
the displaced operator, while the outer charge excludes the inner one.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace Mettapedia.GSLT.Parsing.ScopedGrammar.Controls

open Megalodon
open KeyedParserDispatch (Key Phase)
open Mettapedia.GSLT.Readers.MM0.Math (Prec)

abbrev Env := Machine String String
abbrev Decl := Declaration String String
abbrev Step := Event String String

def key (side : Phase) (token : String) : Key String := ⟨"Term",side,some token⟩

def op (name : String) (kind : Fixity) (prec : Nat) (tag : String) (aliases : List String := []) :
    Decl := ⟨"Term",name,aliases,⟨.operator kind prec,[tag]⟩⟩

def binder (name : String) : Decl := ⟨"Term",name,[],⟨.binder,[","]⟩⟩

def before := op "+" .left 300 "original" ["sum"]
def newer := op "sum" .plain 450 "new" ["+","+"]
def lead := op "+" .pre 200 "unary"
def extra := op "!" .postfix 450 "factorial"
def inner := op "+" .right 600 "inner"

def first : List Step := [.add newer,.add lead,.add extra]
def middle : List Step := [.enter "A",.add inner,.leave "A"]
def body : List Step := first ++ middle
def outer : List Step := [.add before,.enter "A"] ++ first
def nested : List Step := outer ++ [.enter "A",.add inner]
def exitOne : List Step := nested ++ [.leave "A"]
def exitBoth : List Step := exitOne ++ [.leave "A"]

def result {A : Type} (events : List Step) (f : Env → A) : Fault String ⊕ A :=
  match run megalodon (start "Term") events with
  | .error e => .inl e
  | .ok s => .inr (f s)

def answer (s : Env) (phase : Phase) (token : String) (q : Nat) :=
  Latest.latest (request q) (s.current.buckets (key phase token))

structure Summary where
  trailing : Latest.Result String
  leading : Latest.Result String
  synonym : Latest.Result String
  original : Nat
  changed : Nat
  nested : Nat
  deriving DecidableEq, Repr

def summary (s : Env) : Summary :=
  ⟨answer s .trailing "+" 1023,answer s .leading "+" 1023,answer s .trailing "sum" 1023,
    s.current.counts (("Term",300),.nonright),s.current.counts (("Term",450),.nonright),
    s.current.counts (("Term",600),.right)⟩

def cost (s : Env) : Option Nat :=
  match s.close "A" with
  | .error _ => none
  | .ok pair => some pair.2

theorem balanced : Balanced body 8 := by
  have outerSteps : Balanced first 8 :=
    .seq (.declaration newer) (.seq (.declaration lead) (.declaration extra))
  exact .seq outerSteps (.block "A" (.declaration inner))

/-- The complete stacks under this frame and every count are restored,
including entries to which the section never referred. -/
theorem restored (s : Env) (current : Env)
    (accepted : run megalodon (s.enter "A") body = .ok current) :
    current.close "A" = .ok (s,8) := balanced.close accepted

theorem named_sections :
    result nested summary =
      .inr ⟨.ready inner.bucket,.ready lead.bucket,.ready newer.bucket,1,2,1⟩ ∧
    result exitOne summary =
      .inr ⟨.ready newer.bucket,.ready lead.bucket,.ready newer.bucket,1,2,0⟩ ∧
    result exitBoth summary =
      .inr ⟨.ready before.bucket,.missing,.ready before.bucket,1,0,0⟩ ∧
    result nested cost = .inr (some 2) ∧ result exitOne cost = .inr (some 8) := by
  decide +kernel

theorem shadow_stack :
    result outer (fun s => s.current.buckets (key .trailing "+")) =
      .inr [newer.bucket,newer.bucket,before.bucket] ∧
    result outer (fun s => answer s .trailing "+" 351) = .inr (.blocked newer.bucket) ∧
    result exitBoth (fun s => answer s .trailing "+" 351) = .inr (.ready before.bucket) := by
  decide +kernel

theorem duplicate_count :
    result (outer ++ [.enter "B",.add extra]) (fun s => s.current.counts (("Term",450),.nonright)) =
      .inr 3 ∧
    result (outer ++ [.enter "B",.add extra,.leave "B"])
      (fun s => s.current.counts (("Term",450),.nonright)) = .inr 2 ∧
    result (outer ++ [.add (op "new" .right 450 "right")]) summary =
      .inl (.occupied 450 .nonright) := by
  decide +kernel

theorem bad_end :
    result (nested ++ [.leave "B"]) summary = .inl (.wrongEnd "A" "B") ∧
    result [.leave "A"] summary = .inl (.noSection "A") ∧
    result (nested ++ [.newFile]) summary = result nested summary ∧
    result (nested ++ [.newFile,.leave "A"]) summary = .inl (.noSection "A") := by
  decide +kernel

theorem separate_classes :
    result [.add (op "p" .pre 120 "P"),.add (op "r" .right 120 "R")] summary =
      .inl (.occupied 120 .leading) ∧
    result [.add (op "x" .right 120 "R"),.add (op "y" .left 120 "L")] summary =
      .inl (.occupied 120 .right) ∧
    result [.add (op "x" .right 120 "R"),.add (op "y" .pre 120 "P")] summary =
      .inl (.occupied 120 .trailing) ∧
    result [.add (op "x" .left 120 "L"),.add (op "y" .postfix 120 "F")]
      (fun s => s.current.counts (("Term",120),.nonright)) = .inr 2 := by
  decide +kernel

theorem name_collisions :
    result [.add (op "fresh" .pre 180 "P" ["a","fun","forall"])] summary =
      .inl (.binderName "fun") ∧
    result [.add lead,.add (binder "+")] summary = .inl (.prefixName "+") ∧
    result [.add (binder "z"),.add (op "z" .left 50 "L")]
      (fun s => (answer s .leading "z" 1023,answer s .trailing "z" 1023)) =
      .inr (.ready (binder "z").bucket,.ready (op "z" .left 50 "L").bucket) := by
  decide +kernel

theorem initial_priorities :
    result [] (fun s => answer s .trailing "^" 1023) = .inr (.ready ⟨.operator .plain 790,["^"]⟩) ∧
    result [.add (op "q" .right 790 "R")] (fun s => s.current.counts (("Term",790),.right)) =
      .inr 2 ∧
    result [.add (op "q" .left 790 "L")] summary = .inl (.occupied 790 .right) ∧
    result [.add (op "fun" .pre 800 "P")] summary = .inl (.occupied 800 .trailing) := by
  decide +kernel

theorem special_names :
    projection "_12" = true ∧ projection "_" = false ∧ projection "_1z" = false ∧
    result [.add (op "_12" .right 9 "R")] (fun s =>
      lookupToken s.current.observe (key .trailing "_12")) =
      .inr (some ⟨.operator .postfix 1,["_12"]⟩) := by
  decide +kernel

theorem limits :
    result [.add (op "x" .pre 0 "P")] summary = .inl (.outOfRange 0) ∧
    result [.add (op "x" .postfix 1000 "F")] summary = .inl (.outOfRange 1000) ∧
    result [.add (op "x" .pre 500 "P")] summary = .inl (.reserved 500) ∧
    result [.add (op "x" .right 500 "R")] summary = .inl (.reserved 500) ∧
    result [.add (op "x" .left 500 "L")] (fun s => s.current.counts (("Term",500),.nonright)) =
      .inr 1 := by
  decide +kernel

theorem endpoints :
    emit megalodon .left 1 = some ⟨some (.num 1),some (.num 0)⟩ ∧
    emit megalodon .right 999 = some ⟨some (.num 999),some (.num 999)⟩ ∧
    Direction.descending.tighter (.num 0) = none ∧
    Direction.ascending.tighter .max = none ∧ Direction.descending.tighter .max = none ∧
    Direction.ascending.permits (.num 1024) .max = true ∧
    Direction.descending.permits (.num 1024) .max = false ∧
    Levels.sub (.num 2) (.num 3) = none ∧ Levels.sub .max (.num 1) = none ∧
    Levels.sub (.num (10^80+31)) (.num (10^80)) = some (.num 31) := by
  decide +kernel

end Mettapedia.GSLT.Parsing.ScopedGrammar.Controls
