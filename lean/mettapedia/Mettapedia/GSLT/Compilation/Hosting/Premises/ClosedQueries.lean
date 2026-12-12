module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.CallTableReplay

/-!
# Restricting inference to a region closed under premises

A declared strategy can inspect all derivations of a root judgment before
passing to its next instruction. The relevant program is the part reachable
through the premises of that judgment. Restricting to such a region preserves
each derivation and its trace, including calls under fresh names.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturn

universe u
variable {Request Value Test RuleId : Type u}

/-- Every request that a body can issue belongs to the region. -/
def Body.CallsIn (region : Set Request) : Body Request Value Test → Prop
  | .refuse | .yield _ => True
  | .check _ rest => rest.CallsIn region
  | .invoke request resume => request ∈ region ∧ ∀ value, (resume value).CallsIn region
  | .fresh branch rest => (∀ name, (branch name).CallsIn region) ∧ rest.CallsIn region

def Program.ClosedUnderCalls (program : Program Request Value Test RuleId)
    (region : Set Request) : Prop :=
  ∀ ⦃request rule body⦄, request ∈ region → program.entry request rule body → body.CallsIn region

def Program.restrict (program : Program Request Value Test RuleId) (region : Set Request) :
    Program Request Value Test RuleId where
  entry request rule body := request ∈ region ∧ program.entry request rule body
  holds := program.holds
  opensNames := program.opensNames

def Control.CallsIn (region : Set Request) : Control Request Value Test → Prop
  | .call request => request ∈ region
  | .run body => body.CallsIn region
  | .returned _ => True

variable {program : Program Request Value Test RuleId} {region : Set Request}
  {focus : Control Request Value Test} {value : Value} {trace : List (Event Request Value Test RuleId)}

theorem Evaluation.restrict (derivation : Evaluation program focus value trace)
    (closed : program.ClosedUnderCalls region) (inside : focus.CallsIn region) :
    Evaluation (program.restrict region) focus value trace := by
  induction derivation with
  | enter entry _ ih => exact .enter ⟨inside, entry⟩ (ih (closed inside entry))
  | check holds _ ih => exact .check holds (ih inside)
  | invoke _ _ child rest => exact .invoke (child inside.1) (rest (inside.2 _))
  | fresh opens chosen _ _ branch rest =>
    exact .fresh opens chosen (fun name outside => branch name outside (inside.1 name)) (rest inside.2)
  | yield output => exact .yield output
  | returned output => exact .returned output

theorem Evaluation.of_restrict (derivation : Evaluation (program.restrict region) focus value trace) :
    Evaluation program focus value trace := by
  induction derivation with
  | enter entry _ ih => exact .enter entry.2 ih
  | check holds _ ih => exact .check holds ih
  | invoke _ _ child rest => exact .invoke child rest
  | fresh opens chosen _ _ branch rest => exact .fresh opens chosen branch rest
  | yield output => exact .yield output
  | returned output => exact .returned output

theorem Program.query_restrict_iff (closed : program.ClosedUnderCalls region)
    {request : Request} (inside : request ∈ region) :
    Evaluation (program.restrict region) (.call request) value trace ↔
      Evaluation program (.call request) value trace :=
  ⟨Evaluation.of_restrict, fun derivation => derivation.restrict closed inside⟩

theorem Program.leastModel_restrict_iff (closed : program.ClosedUnderCalls region)
    {request : Request} (inside : request ∈ region) :
    (program.restrict region).leastModel request value ↔ program.leastModel request value := by
  simp only [Program.leastModel_iff_derivable, Program.derivable, program.query_restrict_iff closed inside]

/-- A completed empty query in the restricted program establishes absence
in the original program. -/
theorem Program.no_answer_restrict_iff (closed : program.ClosedUnderCalls region)
    {request : Request} (inside : request ∈ region) :
    (¬ ∃ value, (program.restrict region).leastModel request value) ↔
      ¬ ∃ value, program.leastModel request value := by
  simp only [program.leastModel_restrict_iff closed inside]

open CallTableReplay

theorem Program.completed_query_answers_iff {Q A T R : Type} [DecidableEq Q] [DecidableEq A]
    {P : Program Q A T R} {W : Set Q} (closed : P.ClosedUnderCalls W)
    (plan : SharedCalls.Effective (P.restrict W))
    {table : Snapshot Q A} (sound : Supported (P.restrict W) table)
    (complete : checkClosed plan table = true) {request : Q}
    (demanded : request ∈ table.requests) (inside : request ∈ W) (value : A) :
    value ∈ table.read request ↔ P.derivable request value :=
  (tabled_iff_leastModel plan sound complete demanded value).trans
    ((P.leastModel_restrict_iff closed inside).trans (P.leastModel_iff_derivable request value))

theorem Program.completed_query_empty_iff {Q A T R : Type} [DecidableEq Q] [DecidableEq A]
    {P : Program Q A T R} {W : Set Q} (closed : P.ClosedUnderCalls W)
    (plan : SharedCalls.Effective (P.restrict W))
    {table : Snapshot Q A} (sound : Supported (P.restrict W) table)
    (complete : checkClosed plan table = true) {request : Q}
    (demanded : request ∈ table.requests) (inside : request ∈ W) :
    table.read request = [] ↔ ¬ ∃ value, P.derivable request value := by
  have answer := P.completed_query_answers_iff closed plan sound complete demanded inside
  constructor
  · intro empty
    rintro ⟨v, derived⟩
    obtain found := (answer v).mpr derived
    simp [empty] at found
  · intro absent
    exact List.eq_nil_iff_forall_not_mem.mpr fun v found => absent ⟨v, (answer v).mp found⟩

/-- A completed query can test absence against an output pattern. -/
theorem Program.completed_query_no_match_iff {Q A T R : Type} [DecidableEq Q] [DecidableEq A]
    {P : Program Q A T R} {W : Set Q} (closed : P.ClosedUnderCalls W)
    (plan : SharedCalls.Effective (P.restrict W))
    {table : Snapshot Q A} (sound : Supported (P.restrict W) table)
    (complete : checkClosed plan table = true) {request : Q}
    (demanded : request ∈ table.requests) (inside : request ∈ W) (matchesOutput : A → Prop) :
    (¬ ∃ value ∈ table.read request, matchesOutput value) ↔
      ¬ ∃ value, P.derivable request value ∧ matchesOutput value := by
  simp only [P.completed_query_answers_iff closed plan sound complete demanded inside]

private def exampleProgram : Program Bool Unit Empty Unit where
  entry q _ body := if q then body = .yield () else body = .invoke true .yield
  holds := Empty.elim

example : (exampleProgram.restrict {true}).derivable true () := by
  exact ⟨_, .enter (r := ()) (b := .yield ()) (by simp [Program.restrict, exampleProgram]) (.yield ())⟩

example : ¬ exampleProgram.ClosedUnderCalls {false} := by
  intro closed
  have requiresTrue : (Body.invoke true (.yield : Unit → Body Bool Unit Empty)).CallsIn {false} :=
    closed (request := false) (rule := ()) (by simp) (by simp [exampleProgram])
  simp [Body.CallsIn] at requiresTrue

#print axioms Program.completed_query_empty_iff
#print axioms Program.completed_query_no_match_iff

end Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturn
