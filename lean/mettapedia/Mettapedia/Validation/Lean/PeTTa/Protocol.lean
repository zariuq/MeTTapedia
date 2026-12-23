module

public import Mettapedia.Validation.Lean.PeTTa.Records
public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Bindings

/-!
# Each verified document has a complete kernel conversation

Starting at the decoded entry point, recover the original record order, the
actual witnesses used, and the states before and after each kernel call.
No premise here assumes that the kernel's mathematical answers are correct.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.PeTTa

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Program)
open Serial (form Returns Applies Definition)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)

open Serial (Gives Invokes Computes Finishes FunctionAt)
open SpaceSemantics (Cases matchValue matchBinding)
open Serial (casesOn singletonPattern)

namespace FileSyntax

def version : Atom := .grounded (.string "3.1.0")
def test := form "collapse" [form "check:version" [form "check:decoded" [.var "line"]]]
def proceed := form "check:lines" [.var "more", number 0, .var "source"]
def header (otherwise : Atom) := casesOn test [
  (singletonPattern version, proceed), (otherwise, form "Refused" [number 0, .var "line"])]
def first (otherwise : Atom) := casesOn (.var "lines") [
  (form "cons" [.var "line", .var "more"], header otherwise), (.expression [], EndSyntax.empty)]
def body (ignored otherwise : Atom) :=
  form "let" [ignored, start, first otherwise]

end FileSyntax

structure DocumentCode (p : Program) : Prop where
  records : RecordCode p
  start : FunctionAt p "kernel:start" 0
  version : FunctionAt p "check:version" 1
  entry : ∃ ignored otherwise, Definition p "check:verdict" [.var "lines", .var "source"]
    (FileSyntax.body ignored otherwise)

/-- A session names the actual start, format, records, witnesses and final
kernel response. Witnesses may remain unused. No input record may remain. -/
inductive Session (p : Program) (s : State) :
    List Atom → List Atom → State → Atom → Prop
  | checked {header startup ans : Atom} {rs used rest : List Atom}
      {began initial final t : State} {count : Nat} :
      Invokes p s "kernel:start" [] began [startup] →
      Invokes p began "check:version" [header] initial [FileSyntax.version] →
      Reads p initial rs used count final →
      Finished p final count t ans →
      Session p s (header :: rs) (used ++ rest) t ans

variable {p : Program} {s t : State} {input witnesses : List Atom} {answer : Atom}
  {count : Nat} {extra : Option Atom}

theorem DocumentCode.recover (code : DocumentCode p) (success : ReportsSuccess answer)
    (completed : Completed p s (verdict input witnesses) t [answer]) :
    Session p s input witnesses t answer := by
  obtain ⟨depth, found⟩ := completed
  have evaluated : Gives p s [] (verdict input witnesses) t answer := ⟨depth, .collect, found⟩
  obtain ⟨ignored, otherwise, source⟩ := code.entry
  obtain ⟨s₁, lines, s₂, data, original, proposed, call⟩ := source.dispatch.binary_inv rfl evaluated
  obtain ⟨same, eq⟩ := original.quote
  subst s₁ lines
  obtain ⟨same, eq⟩ := proposed.quote
  subst s₂ data
  have entered := source.binary_vars (by decide) call
  obtain ⟨began, initial, b, started, matched, read⟩ := Gives.bind entered
  have startup : Invokes p s "kernel:start" [] began [initial] :=
    ⟨_, _, code.start.enter rfl started⟩
  have remembered := Serial.binding_preserves matched
  have file := remembered "lines" (.expression input) rfl
  have given := remembered "source" (supplied witnesses) rfl
  obtain ⟨mid, value, env, action, arg, chosen, run⟩ := Gives.casesOn read
  obtain ⟨same, actual⟩ := arg.lookup file
  subst mid value
  rcases Serial.select_cons chosen with ⟨cons, rfl⟩ | ⟨_, stop⟩
  · obtain ⟨header, rs, listEq, line, more⟩ := Serial.matched_cons_vars cons
    cases listEq
    have remaining := SpaceSemantics.matchValue_lookup_extends cons _ _ given
    obtain ⟨before, answers, after, continuation, version, selected, response⟩ :=
      Gives.collectCases run
    rcases Serial.select_cons selected with ⟨one, rfl⟩ | ⟨_, failed⟩
    · obtain ⟨x, rfl, result⟩ := Serial.singleton_match one
      obtain ⟨xEq, envEq⟩ := Serial.match_literal (.grounded _) result
      subst x after
      obtain ⟨decoder, recd, decoding, checked⟩ := code.version.unary_inv rfl version
      have actual := Gives.argument decoding code.records.decode.dispatch rfl line
      obtain ⟨same, originalRecord⟩ := identity_call code.records.decode actual
      subst decoder recd
      obtain ⟨state, records, current, zero, last, ws, restArg, countArg, sourceArg, loop⟩ :=
        code.records.function.ternary_inv rfl response
      obtain ⟨stateEq, recordsEq⟩ := restArg.lookup more
      subst state records
      obtain ⟨same, beginsAt⟩ := countArg.grounded
      subst current zero
      obtain ⟨same, wsEq⟩ := sourceArg.lookup remaining
      subst last ws
      obtain ⟨used, rest, declared, final, cut, readAll, done⟩ :=
        code.records.complete (n := 0) success loop
      rw [Nat.zero_add] at done
      rw [cut]
      exact .checked startup checked readAll done
    · obtain ⟨_, rfl⟩ := Serial.select_single failed
      exact (success.other (by decide) rfl code.records.finish.refusedData response).elim
  · obtain ⟨_, rfl⟩ := Serial.select_single stop
    exact (success.other (by decide) rfl code.records.finish.refusedData run).elim

theorem Session.nonempty (session : Session p s input witnesses t (verified count extra)) :
    0 < count ∧ count < input.length := by
  cases session with
  | checked _ _ read done =>
    obtain ⟨rfl, pos⟩ := done.count
    exact ⟨pos, Nat.lt_succ_of_le read.bound⟩

theorem Session.messages (session : Session p s input witnesses t (verified count extra)) :
    ∃ header rs used rest began initial final answer,
      input = header :: rs ∧ witnesses = used ++ rest ∧ (∀ w ∈ used, (route w).isSome) ∧
      Invokes p s "kernel:start" [] began [answer] ∧
      Invokes p began "check:version" [header] initial [FileSyntax.version] ∧
      Reads p initial rs used count final ∧ Finished p final count t (verified count extra) := by
  cases session with
  | checked startup format read done =>
    obtain ⟨rfl, _⟩ := done.count
    exact ⟨_, _, _, _, _, _, _, _, rfl, rfl, read.witnesses, startup, format, read, done⟩

theorem DocumentCode.batch (code : DocumentCode p) (source : SerialProgram p)
    (run : DeclarativeSpec.Runs p (Eval.start s (verdict input witnesses))
      (.complete t [verified count extra] [] [])) :
    Session p s input witnesses t (verified count extra) :=
  code.recover (verified_success count extra)
    ((completed_iff_batch source.ready (source.verdict input witnesses)).mpr run)

theorem DocumentCode.scalar (code : DocumentCode p) (source : SerialProgram p)
    {n : Nat}
    (run : EagerDFS.run p n (EagerDFS.start s (verdict input witnesses)) =
      .complete (EagerDFS.closed (Serial.world t) [verified count extra])) :
    Session p s input witnesses t (verified count extra) :=
  code.recover (verified_success count extra)
    ((completed_iff_scalar source.ready (source.verdict input witnesses)).mpr ⟨n, run⟩)

end Mettapedia.Validation.Lean.PeTTa
