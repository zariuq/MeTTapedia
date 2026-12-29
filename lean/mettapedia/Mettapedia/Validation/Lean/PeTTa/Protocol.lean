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


/-- The selected policy is an input to admission. Neither the file
nor a proof message can change it. -/
def policyName (s : String) : Atom := .grounded (.string s)

def Recognized (a : Atom) :=
  a = policyName "open" ∨ a = policyName "standard" ∨ a = policyName "sealed"

def request (policy : Atom) (records witnesses : List Atom) :=
  form "check:with-policy" [Serial.quoteAtom policy,Serial.quoteAtom (.expression records),
    Serial.quoteAtom (supplied witnesses)]

namespace FileSyntax

def mode := policyName "open"
def dispatch := form "check:with-policy" [mode,.var "lines",.var "source"]
def choices (other : Atom) := casesOn (.var "policy")
  [(mode,Effects.boolean true),(policyName "standard",Effects.boolean true),
   (policyName "sealed",Effects.boolean true),(other,Effects.boolean false)]
def unknown := form "Failed" [.symbol "UnknownPolicy"]

def test := form "collapse" [form "check:header" [form "check:decoded" [.var "line"]]]
def proceed := form "if" [form "==" [.var "more", .expression []],
  form "check:empty-export" [], form "check:lines" [.var "policy",.var "more", number 0, .var "source"]]
def header (otherwise : Atom) := casesOn test [
  (singletonPattern (Effects.boolean true), proceed), (otherwise, form "Refused" [number 0, .var "line"])]
def first (otherwise : Atom) := casesOn (.var "lines") [
  (form "cons" [.var "line", .var "more"], header otherwise), (.expression [], EndSyntax.empty)]
def body (ignored other otherwise : Atom) :=
  form "let" [ignored,start,form "if" [choices other,first otherwise,unknown]]

end FileSyntax

structure DocumentCode (p : Program) : Prop where
  records : RecordCode p
  start : FunctionAt p "kernel:start" 0
  header : FunctionAt p "check:header" 1
  emptyExport : ∃ last, Definition p "check:empty-export" [] (EndSyntax.headerOnly last)
  defaultEntry : Definition p "check:verdict" [.var "lines", .var "source"] FileSyntax.dispatch
  failedData : Serial.callable p "Failed" = false
  entry : ∃ ignored other otherwise, Definition p "check:with-policy" [.var "policy",.var "lines",.var "source"]
    (FileSyntax.body ignored other otherwise)

/-- A session names the actual start, format, records, witnesses and final
kernel response. Witnesses may remain unused. No input record may remain. -/
inductive Session (p : Program) (policy : Atom) (s : State) :
    List Atom → List Atom → State → Atom → Prop
  | checked {header startup ans : Atom} {rs used rest : List Atom}
      {began initial final t : State} {count : Nat} :
      Recognized policy → Invokes p s "kernel:start" [] began [startup] →
      Invokes p began "check:header" [header] initial [Effects.boolean true] →
      Reads p policy initial rs used count final →
      DocumentEnd p final rs count t ans →
      Session p policy s (header :: rs) (used ++ rest) t ans

variable {p : Program} {s t : State} {input witnesses : List Atom} {answer policy : Atom}
  {count : Nat} {extra : Option Atom}


private theorem recognition {b : Subst} {other reply : Atom}
    (given : b.lookup "policy" = some policy)
    (test : Gives p s b (FileSyntax.choices other) t reply) :
    t = s ∧ ((reply == Effects.boolean true) = true → Recognized policy) := by
  obtain ⟨mid,value,env,action,arg,selected,act⟩ := Gives.casesOn test
  obtain ⟨rfl,rfl⟩ := arg.lookup given
  rcases Serial.select_cons selected with ⟨first,rfl⟩ | ⟨_,tail⟩
  · exact ⟨act.grounded.1,fun _ => .inl (Serial.match_literal (.grounded _) first).1⟩
  rcases Serial.select_cons tail with ⟨second,rfl⟩ | ⟨_,tail⟩
  · exact ⟨act.grounded.1,fun _ => .inr (.inl (Serial.match_literal (.grounded _) second).1)⟩
  rcases Serial.select_cons tail with ⟨third,rfl⟩ | ⟨_,last⟩
  · exact ⟨act.grounded.1,fun _ => .inr (.inr (Serial.match_literal (.grounded _) third).1)⟩
  obtain ⟨_,rfl⟩ := Serial.select_single last
  have wrong := act.grounded.2
  subst reply
  exact ⟨act.grounded.1,fun h => nomatch h⟩

theorem DocumentCode.selected (code : DocumentCode p) (success : ReportsSuccess answer)
    (call : Invokes p s "check:with-policy" [policy,.expression input,supplied witnesses] t [answer]) :
    Session p policy s input witnesses t answer := by
  obtain ⟨ignored,other,otherwise,source⟩ := code.entry
  have entered := source.ternary_vars (by decide) (by decide) (by decide) call
  obtain ⟨began, initial, b, started, matched, selectMode⟩ := Gives.bind entered
  have startup : Invokes p s "kernel:start" [] began [initial] :=
    ⟨_, _, code.start.enter rfl started⟩
  have remembered := Serial.binding_preserves matched
  have permitted := remembered "policy" policy rfl
  obtain ⟨_,reply,test,chosen⟩ := Gives.branch selectMode
  obtain ⟨rfl,allowed⟩ := recognition permitted test
  have access : (reply == Effects.boolean true) = true := by
    by_contra no
    rw [ite_eq_right no] at chosen
    exact success.other (by decide) rfl code.failedData chosen
  rw [ite_eq_left access] at chosen
  have read := chosen
  have mode := allowed access
  have file := remembered "lines" (.expression input) rfl
  have given := remembered "source" (supplied witnesses) rfl
  obtain ⟨mid, value, env, action, arg, selectedFile, run⟩ := Gives.casesOn read
  obtain ⟨same, actual⟩ := arg.lookup file
  subst mid value
  rcases Serial.select_cons selectedFile with ⟨cons, rfl⟩ | ⟨_, stop⟩
  · obtain ⟨header, rs, listEq, line, more⟩ := Serial.matched_cons_vars cons
    cases listEq
    have remaining := SpaceSemantics.matchValue_lookup_extends cons _ _ given
    have forwarded := SpaceSemantics.matchValue_lookup_extends cons _ _ permitted
    obtain ⟨before, answers, after, continuation, version, selected, response⟩ :=
      Gives.collectCases run
    rcases Serial.select_cons selected with ⟨one, rfl⟩ | ⟨_, failed⟩
    · obtain ⟨x, rfl, result⟩ := Serial.singleton_match one
      obtain ⟨xEq, envEq⟩ := Serial.match_literal (.grounded _) result
      subst x after
      obtain ⟨decoder, recd, decoding, checked⟩ := code.header.unary_inv rfl version
      have actual := Gives.argument decoding code.records.decode.dispatch rfl line
      obtain ⟨same, originalRecord⟩ := identity_call code.records.decode actual
      subst decoder recd
      obtain ⟨mid, value, test, chosen⟩ := Gives.branch response
      obtain ⟨u, v, w, left, right, rfl⟩ := Gives.equal test
      obtain ⟨e₁, e₂⟩ := left.lookup more
      obtain ⟨e₃, e₄⟩ := right.empty_data
      subst v w mid u
      split at chosen
      · rename_i h
        have empty : rs = [] := by simpa [Effects.boolean] using h
        subst rs
        obtain ⟨last, endSource⟩ := code.emptyExport
        have endCall : Invokes p before "check:empty-export" [] t [answer] :=
          ⟨_, _, endSource.dispatch.enter rfl chosen⟩
        exact .checked (used := []) mode startup checked (.endFile _) (code.records.finish.header endSource success endCall)
      obtain ⟨state, current, last, records, zero, ws, restArg, countArg, sourceArg, loop⟩ :=
        code.records.arguments chosen forwarded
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
      exact .checked mode startup checked readAll (.declared done)
    · obtain ⟨_, rfl⟩ := Serial.select_single failed
      exact (success.other (by decide) rfl code.records.finish.refusedData response).elim
  · obtain ⟨_, rfl⟩ := Serial.select_single stop
    exact (success.other (by decide) rfl code.records.finish.refusedData run).elim


theorem DocumentCode.recoverWith (code : DocumentCode p) (success : ReportsSuccess answer)
    (completed : Completed p s (request policy input witnesses) t [answer]) :
    Session p policy s input witnesses t answer := by
  obtain ⟨depth, found⟩ := completed
  have evaluated : Gives p s [] (request policy input witnesses) t answer := ⟨depth, .collect, found⟩
  obtain ⟨_,_,_,source⟩ := code.entry
  obtain ⟨_,_,_,_,_,_,requested,original,proposed,call⟩ := source.dispatch.ternary_inv rfl evaluated
  obtain ⟨rfl,rfl⟩ := requested.quote
  obtain ⟨rfl,rfl⟩ := original.quote
  obtain ⟨rfl,rfl⟩ := proposed.quote
  exact code.selected success call

theorem DocumentCode.recover (code : DocumentCode p) (success : ReportsSuccess answer)
    (completed : Completed p s (verdict input witnesses) t [answer]) :
    Session p FileSyntax.mode s input witnesses t answer := by
  obtain ⟨depth, found⟩ := completed
  have evaluated : Gives p s [] (verdict input witnesses) t answer := ⟨depth, .collect, found⟩
  obtain ⟨_,_,_,_,original,proposed,call⟩ := code.defaultEntry.dispatch.binary_inv rfl evaluated
  obtain ⟨rfl,rfl⟩ := original.quote
  obtain ⟨rfl,rfl⟩ := proposed.quote
  have body := code.defaultEntry.binary_vars (by decide) call
  obtain ⟨_,_,_,source⟩ := code.entry
  obtain ⟨_,_,_,_,_,_,asked,file,data,invoke⟩ := source.dispatch.ternary_inv rfl body
  obtain ⟨rfl,rfl⟩ := asked.grounded
  obtain ⟨rfl,rfl⟩ := file.lookup (v := .expression input) rfl
  obtain ⟨rfl,rfl⟩ := data.lookup (v := supplied witnesses) rfl
  exact code.selected success invoke

theorem Session.authority (session : Session p policy s input witnesses t answer) :
    Recognized policy := by
  cases session with | checked known _ _ _ _ => exact known

theorem no_unknown_policy (code : DocumentCode p) (success : ReportsSuccess answer)
    (unknown : ¬ Recognized policy) :
    ¬ Completed p s (request policy input witnesses) t [answer] :=
  fun result => unknown (code.recoverWith success result).authority

/-- The header is always present. A positive count requires at least
that many subsequent records. -/
theorem Session.nonempty (session : Session p policy s input witnesses t (verified count extra)) :
    count < input.length := by
  cases session with
  | checked _ _ _ read done =>
    obtain ⟨rfl, _⟩ := done.count
    exact Nat.lt_succ_of_le read.bound

/-- Zero cannot hide a skipped input row, an assumption or a consumed witness. -/
theorem Session.zero (session : Session p policy s input witnesses t (verified 0 extra)) :
    ∃ header, input = [header] ∧ extra = none ∧
      ∃ began initial answer, Invokes p s "kernel:start" [] began [answer] ∧
        Invokes p began "check:header" [header] initial [Effects.boolean true] ∧
        Invokes p initial "kernel:hear" [.symbol "End"] t [assuming (.expression [])] := by
  cases session with
  | checked _ startup checked read done =>
    obtain ⟨eq, guard⟩ := done.count
    obtain ⟨rfl, rfl⟩ := guard eq.symm
    cases read
    generalize verdictEq : verified 0 none = result at done
    cases done with
    | header heard => exact ⟨_, rfl, rfl, _, _, _, startup, checked, heard⟩
    | declared finish =>
      subst result
      obtain ⟨same, pos⟩ := finish.count
      omega

theorem Session.messages (session : Session p policy s input witnesses t (verified count extra)) :
    ∃ header rs used rest began initial final answer,
      input = header :: rs ∧ witnesses = used ++ rest ∧ (∀ w ∈ used, (route w).isSome) ∧
      Invokes p s "kernel:start" [] began [answer] ∧
      Invokes p began "check:header" [header] initial [Effects.boolean true] ∧
      Reads p policy initial rs used count final ∧ DocumentEnd p final rs count t (verified count extra) := by
  cases session with
  | checked _ startup format read done =>
    obtain ⟨rfl, _⟩ := done.count
    exact ⟨_, _, _, _, _, _, _, _, rfl, rfl, read.witnesses, startup, format, read, done⟩

theorem DocumentCode.batch (code : DocumentCode p) (source : SerialProgram p)
    (run : DeclarativeSpec.Runs p (Eval.start s (verdict input witnesses))
      (.complete t [verified count extra] [] [])) :
    Session p FileSyntax.mode s input witnesses t (verified count extra) :=
  code.recover (verified_success count extra)
    ((completed_iff_batch source.ready (source.verdict input witnesses)).mpr run)

theorem DocumentCode.scalar (code : DocumentCode p) (source : SerialProgram p)
    {n : Nat}
    (run : EagerDFS.run p n (EagerDFS.start s (verdict input witnesses)) =
      .complete (EagerDFS.closed (Serial.world t) [verified count extra])) :
    Session p FileSyntax.mode s input witnesses t (verified count extra) :=
  code.recover (verified_success count extra)
    ((completed_iff_scalar source.ready (source.verdict input witnesses)).mpr ⟨n, run⟩)

end Mettapedia.Validation.Lean.PeTTa
