import Mettapedia.Languages.MeTTa.SpaceTheory.HERawTypedPreparation

/-!
# From a typed raw return to equation dispatch

The final operand supplies a reduced call and its retained classes. The
`evalc` boundary reads that call locally, then queries the entered space
with a fresh output variable. Each physical equation is freshened once.
The query merges first, resolves the output, and rejects a looping merged
record there. A covered empty query returns the reduced call unchanged
at the return boundary; it is not another evaluation at the range.
-/

set_option autoImplicit false

noncomputable section

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawEquationEntry

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval (invocationTypeScope)
open Spec.Eval.Entry (Value)
open Spec.Eval.Completed (invocationReturnType)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeReadSupply (Supply fresh freshList)
open Mettapedia.Machines.ReadOnlyQuery
open HERawTypedPreparation (Job ReturnTo Returned Presents requests)

structure Call where
  reduced : Value
  range : Atom
  live : List Atom
  scope : List String
  frame : RawBindingScopeExit.Frame

def Call.assemble (job : Job) (head : Value) (args : List Value) (frame : RawBindingScopeExit.Frame) : Call :=
  ⟨.expression .active (head :: args), invocationReturnType job.signature, job.site.live, job.site.scope, frame⟩

def finalCall (target : ReturnTo) (after : Returned) : Option Call :=
  if target.stops after.value then none else
  match target with
  | .head job => if (requests job).isEmpty then some (.assemble job after.value [] after.frame) else none
  | .operand job head earlier _ [] => some (.assemble job head (earlier.reverse ++ [after.value]) after.frame)
  | .operand _ _ _ _ (_ :: _) => none

theorem last_operand_is_assembled {job : Job} {head : Value} {earlier : List Value}
    {current : HERawTypedPreparation.Request} {after : Returned}
    (clean : (ReturnTo.operand job head earlier current []).stops after.value = false) :
    finalCall (.operand job head earlier current []) after =
      some (.assemble job head (earlier.reverse ++ [after.value]) after.frame) := by
  simp only [finalCall, clean, Bool.false_eq_true, if_false]

theorem a_dependent_stop_never_invokes (target : ReturnTo) (after : Returned)
    (blocked : target.DependentStop after.value) : finalCall target after = none := by
  simp only [finalCall, (target.stops_exact after.value).mpr blocked, if_true]

def Call.input (call : Call) : Value := RawBindingReadout.materialize (RawBindingScopeExit.graph call.frame) call.reduced

theorem Call.input_is_local_read (call : Call) :
    RawBindingReadout.Materializes (RawBindingScopeExit.graph call.frame) call.reduced call.input :=
  (RawBindingReadout.materializes_iff ..).mpr rfl

structure Match where
  position : Nat
  result : Atom
  record : Bindings

def resolveOutput (record : Bindings) (output : String) : Option Atom :=
  match RawBindingReadout.resolve (RawBindingReadout.ofRecord record) ⟨[],output⟩ with
  | .value value => some value.erase
  | .missing | .cycle => none

def finish (output : String) (position : Nat) (record : Bindings) : Option Match := do
  let value ← resolveOutput record output
  if record.hasLoop then none else some ⟨position,value,record⟩

inductive Finished (output : String) (position : Nat) (record : Bindings) : Match → Prop where
  | obtained {value} : resolveOutput record output = some value →
      record.hasLoop = false → Finished output position record ⟨position,value,record⟩

theorem finish_exact (output : String) (position : Nat) (record : Bindings) (work : Match) :
    finish output position record = some work ↔ Finished output position record work := by
  constructor
  · intro selected
    cases read : resolveOutput record output with
    | none => simp [finish,read] at selected
    | some value =>
      cases loops : record.hasLoop with
      | true => simp [finish,read,loops] at selected
      | false =>
        have same : (⟨position,value,record⟩ : Match) = work := by simpa [finish,read,loops] using selected
        subst work
        exact .obtained read loops
  · intro licensed
    cases licensed with
    | obtained read loops => simp [finish,read,loops]

def equation (atom : Atom) : Bool :=
  match atom with
  | .expression [.symbol "=", _, _] => true
  | _ => false

def queryRows (query : Atom) (output : String) (incoming : Bindings) (rows : List (Atom × Nat)) :
    MatchDepth.Query (List Match) :=
  flatTraverse rows fun (row, position) =>
    .read (.atoms query row) fun matched =>
      flatTraverse matched fun one => .read (.merge one incoming) fun merged =>
        .pure (merged.filterMap (finish output position))

structure QueryInput where
  query : Atom
  output : String
  rows : List (Atom × Nat)
  names : Supply

def inputData (call : Call) (subject : Atom) (incoming : Bindings) (space : Space) (names : Supply) : QueryInput :=
  let fence : Supply := ⟨invocationTypeScope call.scope (call.reduced.erase :: call.live) subject call.range incoming ++ names.used,
    names.next⟩
  let output := fresh fence (.var "query-result")
  let retained := space.atoms.zipIdx.filter fun row => equation row.1
  let rows := freshList output.2 (retained.map Prod.fst)
  let query := .expression [.symbol "=",subject,output.1]
  let outputName := match output.1 with | .var name => name | _ => "query-result"
  ⟨query,outputName,rows.1.zip (retained.map Prod.snd),rows.2⟩

def prepareResolved (call : Call) (subject : Atom) (incoming : Bindings) (space : Space) (names : Supply) :
    MatchDepth.Query (List Match) × Supply :=
  let data := inputData call subject incoming space names
  (queryRows data.query data.output incoming data.rows,data.names)

/-- The caller selects the ordinary first-order equation profile. A whole
row is matched so the fresh result variable shares the equation's scope. -/
def prepare (call : Call) (incoming : Bindings) (space : Space) (names : Supply) :
    MatchDepth.Query (List Match) × Supply :=
  prepareResolved call call.input.erase incoming space names

def capture (call : Call) (incoming : Bindings) (space : Space) (names : Supply) (bounds : Nat) :
    Option (List Match × Supply) :=
  let prepared := prepare call incoming space names
  if MatchDepth.queryCovered bounds prepared.1 then
    some ((run (evalMatch bounds) prepared.1).answer,prepared.2)
  else none

theorem preparedCapture {call : Call} {incoming : Bindings} {context : Space} {names : Supply}
    {bounds : Nat} {plan : MatchDepth.Query (List Match)} {hits : List Match}
    (prepared : (prepare call incoming context names).1 = plan)
    (covered : MatchDepth.queryCovered bounds plan = true) (ran : (run (evalMatch bounds) plan).answer = hits) :
    capture call incoming context names bounds = some (hits,(prepare call incoming context names).2) := by
  simp only [capture, prepared, covered, if_true, ran]

theorem capture_covered {call : Call} {incoming : Bindings} {space : Space} {names reached : Supply}
    {bounds : Nat} {hits : List Match} (read : capture call incoming space names bounds = some (hits,reached)) :
    MatchDepth.queryCovered bounds (prepare call incoming space names).1 = true := by
  by_cases complete : MatchDepth.queryCovered bounds (prepare call incoming space names).1 = true
  · exact complete
  · simp [capture, complete] at read

theorem capture_stable {call : Call} {incoming : Bindings} {space : Space} {names reached : Supply}
    {bounds : Nat} {hits : List Match} (read : capture call incoming space names bounds = some (hits,reached))
    (extra : Nat) :
    capture call incoming space names (bounds + extra) = some (hits,reached) := by
  have complete := capture_covered read
  have stable := MatchDepth.queryCovered_stable bounds extra _ complete
  have coveredLater : MatchDepth.queryCovered (bounds + extra) (prepare call incoming space names).1 = true := by
    unfold MatchDepth.queryCovered at complete ⊢
    rw [stable]
    exact List.all_eq_true.mpr fun consulted present =>
      matchCovered_mono bounds extra consulted.1 (List.all_eq_true.mp complete consulted present)
  simpa only [capture, coveredLater, complete, if_true, stable] using read

abbrev Result := Value × RawBindingScopeExit.Frame

inductive Dispatch where
  | unchanged (result : Result)
  | bodies (range : Atom) (work : List Match)

def afterQuery (call : Call) (hits : List Match) : Dispatch :=
  match hits with
  | [] => .unchanged (call.reduced,call.frame)
  | first :: rest => .bodies call.range (first :: rest)

inductive Enter (call : Call) (context : Space) (names : Supply) (bounds : Nat) : Dispatch → Supply → Prop where
  | opened {incoming hits reached} : Presents incoming call.frame →
      capture call incoming context names bounds = some (hits,reached) →
      Enter call context names bounds (afterQuery call hits) reached

theorem unchanged_requires_completed_absence {call : Call} {context : Space} {names reached : Supply} {bounds : Nat}
    {returned : Result} (ran : Enter call context names bounds (.unchanged returned) reached) :
    returned = (call.reduced,call.frame) ∧
      ∃ incoming, Presents incoming call.frame ∧ capture call incoming context names bounds = some ([],reached) := by
  generalize found : Dispatch.unchanged returned = route at ran
  cases ran with
  | @opened incoming hits reached compatible completed =>
    cases hits with
    | cons _ _ => cases found
    | nil => cases found; exact ⟨rfl,incoming,compatible,completed⟩

#print axioms last_operand_is_assembled
#print axioms a_dependent_stop_never_invokes
#print axioms Call.input_is_local_read
#print axioms finish_exact
#print axioms preparedCapture
#print axioms capture_stable
#print axioms unchanged_requires_completed_absence

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawEquationEntry
