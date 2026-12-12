module

public import Mettapedia.GSLT.Compilation.PrivateCalls.Schedule.Replay
public import Mettapedia.Validation.GSLT.ScopedEvaluation.C.ReplyLoops
public import Mettapedia.Validation.GSLT.ScopedEvaluation.C.Dispatch
public import Mettapedia.GSLT.Compilation.Hosting.Premises.Tabling.OrderedReplies
import all Mettapedia.Validation.GSLT.ScopedEvaluation.C.Dispatch

/-! # Paid mode selection and indexed reply scans

The certified C driver selects the declared judgment from the mode in a
paid native invocation. A certified reply loop visits an ordered copy of
the available answers, reproducing the instruction interpreter's retry
operation including its first denied charge.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.RuleC.DriverControl

open PrivateCalls.Schedule (Key)
open PrivateCalls.RuleC.DriverSyntax (Definition Route Driver readWrapper bodyCode)
open PrivateCalls.Execution.ClauseSchedule (TableMode)

def select {stem source paper : String} (driver : Driver stem source paper) (key : Key) : Option Route :=
  driver.routes.find? fun route => route.id == key.mode && route.inputs == key.arguments.length

theorem select_exact {stem source paper : String} (driver : Driver stem source paper) {key : Key} {route : Route} :
    select driver key = some route ↔
      route ∈ driver.routes ∧ route.id = key.mode ∧ route.inputs = key.arguments.length := by
  let wanted := fun item : Route => item.id == key.mode && item.inputs == key.arguments.length
  constructor
  · intro found
    have actual : driver.routes.find? wanted = some route := found
    have predicate := List.find?_some actual
    exact ⟨List.mem_of_find?_eq_some actual, by simpa [wanted] using predicate⟩
  · rintro ⟨present, mode, arity⟩
    change driver.routes.find? wanted = some route
    cases found : driver.routes.find? wanted with
    | none =>
        have misses := List.find?_eq_none.mp found route present
        simp [wanted,mode,arity] at misses
    | some other =>
        have belongs := List.mem_of_find?_eq_some found
        have predicate : other.id = key.mode ∧ other.inputs = key.arguments.length := by
          simpa [wanted] using List.find?_some found
        have same := List.inj_on_of_nodup_map driver.unique belongs present (predicate.1.trans mode.symm)
        simp [same]

private theorem matchingWrapper {stem : String} {definitions : List Definition} {modes : List TableMode}
    {routes : List Route} (checked : List.Forall₂ (fun mode route => ∃ definition ∈ definitions,
      readWrapper stem mode definition = .ok route) modes routes) {route : Route} (present : route ∈ routes) :
    ∃ mode ∈ modes, ∃ definition ∈ definitions, readWrapper stem mode definition = .ok route := by
  induction checked with
  | nil => simp at present
  | @cons mode other modes routes here _ ih =>
      rcases List.mem_cons.mp present with same | tail
      · subst other
        exact ⟨mode,List.mem_cons_self,here⟩
      · obtain ⟨mode,member,writer⟩ := ih tail
        exact ⟨mode,List.mem_cons_of_mem _ member,writer⟩

/-- A paid entry in a declared mode routes to one body and an actual
wrapper of the same authored declaration. The entry's ordered input width
is checked against the declaration, including its lexical-depth port. -/
theorem paid_selects_declared {stem source paper : String} (driver : Driver stem source paper)
    {invocation : Option (Nat × Key)} {slot : Nat} {key : Key} (entered : invocation = some (slot,key))
    (declared : ∃ route ∈ driver.routes, route.id = key.mode ∧ route.inputs = key.arguments.length) :
    ∃ route, (invocation.bind fun (_,invoke) => select driver invoke) = some route ∧
      route.id = key.mode ∧ route.inputs = key.arguments.length ∧
      (∃ mode ∈ driver.modes, ∃ wrapper ∈ driver.definitions,
        readWrapper stem mode wrapper = .ok route) ∧
      (∃ definition ∈ driver.definitions, ∃ body, bodyCode stem route definition = .ok body) := by
  obtain ⟨route, present, id, arity⟩ := declared
  exact ⟨route, by rw [entered, Option.bind_some]; exact (select_exact driver).mpr ⟨present,id,arity⟩,
    id,arity,matchingWrapper driver.wrappers present,driver.bodies route present⟩

end Mettapedia.GSLT.Compilation.PrivateCalls.RuleC.DriverControl
