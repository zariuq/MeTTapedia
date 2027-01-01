module

public import Mettapedia.GSLT.Compilation.AnswerSearch.StreamingRealization

/-!
# Quoted input ports and lexical readback

Two calls reach the same equation with different ground data. One of the
arguments would give no answers if it were executed. Another equation has
a raw formal and receives the quote form itself. An open request tests
that freshening its variable happens at the public entry, and that real
head matching returns the resulting binding.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.StreamingRealization

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Machines
open Unifying (Answer)
open SpaceSemantics (Program)
open Streaming Streaming.CallerExtension
open PeTTaFirst (report packets producer)
open Mettapedia.Machines.StoreAndDemand.FirstAnswer (Progress)

namespace Ports

inductive Query where
  | color | dormant | syntaxData | lexical | win
  | openName (x : String)
  deriving DecidableEq

def red : Atom := .symbol "red"
def blue : Atom := .symbol "blue"
def tag : Atom := .symbol "seal"
def inactive : Atom := .expression [.symbol "empty"]
def flag : Atom := .symbol "found"

def head : Query → String
  | .color | .dormant | .lexical => "Project"
  | .syntaxData => "Inspect"
  | .win => "Pick"
  | .openName _ => "BindInput"

def ports : Query → List Atom
  | .color | .syntaxData => [red, tag]
  | .dormant => [inactive, tag]
  | .lexical => [.var "arg", tag]
  | .win => []
  | .openName x => [.var x]

def caller : Query → Subst
  | .lexical => [("arg", blue)]
  | _ => []

def expected : Query → Atom
  | .color | .win => red
  | .syntaxData => quoted red
  | .dormant => inactive
  | .lexical => blue
  | .openName _ => flag

def outputPacket (q : Query) : Allowed := fun a =>
  match q with
  | .openName x => a = ⟨flag, [(x, tag)]⟩
  | _ => ∃ use, a = ⟨expected q, (Unifying.freshName use "v", expected q) :: caller q⟩

def layout : Layout Query where
  head := head
  env := caller
  result := outputPacket
  inputs := ports

def source : Definition Query Atom
  | .win => .one .color .give
  | q => .give (expected q)

def project : SpaceSemantics.Equation :=
  ⟨"Project", [.var "v", tag], .var "v"⟩

def inspect : SpaceSemantics.Equation :=
  ⟨"Inspect", [.var "v", tag], .var "v"⟩

def putBinding : SpaceSemantics.Equation :=
  ⟨"BindInput", [tag], flag⟩

def pick : SpaceSemantics.Equation :=
  ⟨"Pick", [], letTerm red (firstTerm (callTerm layout .color)) red⟩

def registry : Program where
  equations := []
  declarations := [.expression [.symbol ":", .symbol "Inspect",
    .expression [.symbol "->", .symbol "Atom", .symbol "Symbol", .symbol "Atom"]]]

def world : World where
  state := Effects.empty
  privateCode := [project, inspect, putBinding, pick]

def binding (use : Nat) (q : Query) : Subst :=
  match q with
  | .openName x => [(x, tag)]
  | .win => []
  | _ => (Unifying.freshName use "v", expected q) :: caller q

def activated (use : Nat) : Query → Atom
  | .openName _ => flag
  | .win => pick.body
  | _ => .var (Unifying.freshName use "v")

private theorem picked : Body layout (compile source .win) [] pick.body (layout.result .win) := by
  have branch : Body layout (.once (.call .color)) [] (firstTerm (callTerm layout .color))
      (layout.result .color) := .once (.call (q := Query.color) (fun _ h => h))
  have ok (a : Answer) (h : layout.result .color a) :
      matchPacket red a = .ok a.bindings := by
    obtain ⟨use, rfl⟩ := h
    rfl
  refine .bind branch ?_ ?_ ?_
  · intro a h
    rw [ok a h]
    nofun
  · intro a h bad
    rw [ok a h] at bad
    cases bad
  · intro a h b hit
    rw [ok a h] at hit
    cases hit
    obtain ⟨use, rfl⟩ := h
    exact .literal ⟨use, rfl⟩

theorem concrete (q : Query) (use : Nat) :
    Body layout (compile source q) (binding use q) (activated use q) (layout.result q) := by
  cases q with
  | color | dormant | syntaxData | lexical =>
    apply Body.bound
    · simp [binding, Unifying.resolve,
        Mettapedia.Languages.ProcessCalculi.MORK.applySubst, Subst.lookup]
    · exact ⟨use, rfl⟩
  | win => exact picked
  | openName => exact .literal rfl

theorem implemented : Implements layout registry world (compile source) where
  standard q := by
    cases q <;> constructor <;> first | rfl | simp [layout, head]
  dispatch q use := by
    refine ⟨[.evaluate (binding use q) (activated use q)], 1, ?_, .single (concrete q use)⟩
    cases q <;> rfl

abbrev Seen := Reported (source.step .written)

theorem result (q : Query) : Seen q (.done [expected q]) := by
  have color : Seen .color (.done [red]) := by
    rw [Seen, Definition.unfold_at source .written .color]
    exact Or.inr rfl
  rw [Seen, Definition.unfold_at source .written q]
  cases q with
  | win =>
    exact ⟨.done [red], ⟨.done [red], .inr color, rfl⟩,
      ⟨[red], [], .inr rfl, rfl, rfl⟩⟩
  | _ => exact Or.inr rfl

theorem reached (q : Query) {w : World} (good : Preserved world w) :
    ∃ n z, Streaming.run registry n (request layout w 0 q) = .complete z ∧
      values z.answers = [expected q] ∧ Valid world (outputPacket q) z := by
  obtain ⟨n, z, done, same⟩ := (compiled_done implemented q good 0 _).mpr (result q)
  have valid := request_preserves implemented q good 0 n
  rw [((PeTTaFirst.observe_complete ..).mp done).2] at valid
  exact ⟨n, z, done, same, valid⟩

/-- Ground syntax that would give zero answers when run is delivered
intact by the quote. Changing demand to raw would change that answer. -/
theorem quote_is_data :
    ∃ n z, Streaming.run registry n (enter world (callTerm layout .dormant)) = .complete z ∧
      values z.answers = [inactive] := by
  obtain ⟨n, z, done, same, _⟩ := reached .dormant ((Preserved.refl world).update 1)
  exact ⟨n, z, done, same⟩

theorem raw_is_syntax :
    supplied layout registry .color = [red, tag] ∧
    supplied layout registry .syntaxData = [quoted red, tag] ∧
    (∃ n z, Streaming.run registry n (enter world (callTerm layout .syntaxData)) = .complete z ∧
      values z.answers = [quoted red]) ∧ red ≠ quoted red := by
  obtain ⟨n, z, done, same, _⟩ := reached .syntaxData ((Preserved.refl world).update 1)
  exact ⟨rfl, rfl, ⟨n, z, done, same⟩, by nofun⟩

/-- A value supplied through the caller's lexical binding is unified
with the activated equation pattern. Both substitutions survive. -/
theorem supplied_from_environment :
    ∃ n z use, Streaming.run registry n (request layout world 0 .lexical) = .complete z ∧
      z.answers = [⟨blue, [(Unifying.freshName use "v", blue), ("arg", blue)]⟩] := by
  obtain ⟨n, z, done, same, valid⟩ := reached .lexical (.refl _)
  obtain ⟨a, packets, _⟩ := List.map_eq_singleton_iff.mp same
  obtain ⟨use, rfl⟩ := valid.answers a (by simp [packets])
  exact ⟨n, z, use, done, packets⟩

/-- The public caller's variable is allocated in its own lexical scope.
Matching a ground equation head binds that precise input variable. -/
theorem open_port (x : String) :
    ∃ n z, Streaming.run registry n (enter world (callTerm layout (.openName x))) = .complete z ∧
      z.answers = [⟨flag, [(Unifying.freshName world.uses x, tag)]⟩] := by
  obtain ⟨n, z, done, same, valid⟩ :=
    reached (.openName (Unifying.freshName world.uses x)) ((Preserved.refl world).update 1)
  obtain ⟨a, packets, _⟩ := List.map_eq_singleton_iff.mp same
  have got : a = ⟨flag, [(Unifying.freshName world.uses x, tag)]⟩ :=
    valid.answers a (by simp [packets])
  exact ⟨n, z, done, by rw [packets, got]⟩

theorem once_with_ports :
    ∃ n z use, Streaming.run registry n (enter world (callTerm layout .win)) = .complete z ∧
      z.answers = [⟨red, [(Unifying.freshName use "v", red)]⟩] := by
  obtain ⟨n, z, done, same, valid⟩ := reached .win ((Preserved.refl world).update 1)
  obtain ⟨a, packets, _⟩ := List.map_eq_singleton_iff.mp same
  obtain ⟨use, rfl⟩ := valid.answers a (by simp [packets])
  exact ⟨n, z, use, done, packets⟩

/-- The declaration and its arity alone do not license a call. One
changed ground operand makes the sole head pattern fail to match. -/
def wrong : Layout Query := {layout with inputs := fun _ => [red, blue]}

theorem bad_input : ¬ Implements wrong registry world (compile source) := by
  intro shape
  obtain ⟨_, _, selected, rows⟩ := shape.dispatch .color 0
  have none : Unifying.application (Unifying.codeRegistry registry world.privateCode)
      (Unifying.codeEquations world.state world.privateCode) (wrong.head .color)
      (supplied wrong registry .color) (wrong.env .color) 0 = some (.sequence [] [], 1) := rfl
  rw [none] at selected
  cases selected
  cases rows.no_rows

end Ports

end Mettapedia.GSLT.Compilation.AnswerSearch.StreamingRealization
