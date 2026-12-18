module

public import Mettapedia.GSLT.Compilation.Correctness.TypedFirings
public import Mettapedia.GSLT.Compilation.Correctness.OpenTypingSearch

/-!
# Formation of a result from earlier evidence

The formation at a visit fixes every local telescope. When a result
returns a local at its declared scope, the proof for that local is
already available. Other templates may have their own formation rule.
Where a proof cannot be constructed, the remaining obligation is explicit.

Erasure must agree with the ordinary result template, including failed
substitution. The test for an outstanding obligation can be incomplete
at any fixed bound. It is never invoked for an established conclusion.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

namespace OpenTypingSearch.Test

variable {P Q : Prop}

/-- Later work can use the proof established by an earlier test. -/
def followedBy (first : Test P) (next : P → Test Q) : Test (P ∧ Q) where
  run n := if h : first.run n then (next (first.sound n h)).run n else false
  sound n := by
    split
    · rename_i h
      exact fun yes => ⟨first.sound n h,(next _).sound n yes⟩
    · intro bad; contradiction
  complete h := by
    obtain ⟨i,left⟩ := first.complete h.1
    obtain ⟨j,right⟩ := (next h.1).complete h.2
    refine ⟨max i j,fun n le => ?_⟩
    rw [dite_eq_left (left n (by omega))]
    exact right n (by omega)

end OpenTypingSearch.Test

namespace ResultFormation

open Mettapedia.OSLF.MeTTaIL Syntax Match
open TypedFirings (available Typing)
open TypedOccurrences (Formation Context)
open ScopedPatterns (Template Result Port Capture emit build useBindings)
open OpenTypingSearch (Test)

inductive Status (P : Prop) where
  | formed (proof : P)
  | pending

variable {α β : Type} {P : α → Prop} {Q : β → Prop}

structure Output (P : α → Prop) where
  value : α
  status : Status (P value)

namespace Output

def map (f : α → β) (law : ∀ a, P a → Q (f a)) (x : Output P) : Output Q :=
  ⟨f x.value,match x.status with
    | .formed h => .formed (law _ h)
    | .pending => .pending⟩

def check (x : Output P) (test : (a : α) → Test (P a)) : Test (P x.value) :=
  match x.status with
  | .formed h => .known h
  | .pending => test x.value

theorem immediate (test : (a : α) → Test (P a)) (a : α) (h : P a) (n : Nat) :
    (check ⟨a,.formed h⟩ test).run n = true := rfl

end Output

abbrev Emitter (α : Type) := Bindings → Option α

/-- A result instruction can construct a proof in the caller's context.
The erasure law also rules out introducing additional results. -/
structure Plan (typed : Typing) (locals : Context)
    (goal : List TypeExpr → α → Prop) (code : Emitter α) where
  issue : ∀ Γ bs, available typed Γ locals bs → Option (Output (goal Γ))
  erases : ∀ Γ bs seen, (issue Γ bs seen).map Output.value = code bs

namespace Plan

variable {typed : Typing} {locals : Context}
  {goal : List TypeExpr → α → Prop} {code : Emitter α}

def residual (typed : Typing) (locals : Context)
    (goal : List TypeExpr → α → Prop) (code : Emitter α) : Plan typed locals goal code where
  issue _ bs _ := (code bs).map (fun a => ⟨a,.pending⟩)
  erases _ bs _ := by cases code bs <;> simp

def map (plan : Plan typed locals goal code) (f : α → β)
    {target : List TypeExpr → β → Prop} (law : ∀ Γ a, goal Γ a → target Γ (f a)) :
    Plan typed locals target (fun bs => (code bs).map f) where
  issue Γ bs seen := (plan.issue Γ bs seen).map (Output.map f (law Γ))
  erases Γ bs seen := by
    rw [← plan.erases Γ bs seen]
    cases plan.issue Γ bs seen <;> rfl

def pure (x : α) (rule : ∀ Γ, goal Γ x) : Plan typed locals goal (fun _ => some x) where
  issue Γ _ _ := some ⟨x,.formed (rule Γ)⟩
  erases _ _ _ := rfl

def changeCode (plan : Plan typed locals goal code)
    {other : Emitter α} (same : ∀ bs, code bs = other bs) :
    Plan typed locals goal other where
  issue := plan.issue
  erases Γ bs seen := (plan.erases Γ bs seen).trans (same bs)

def combine {δ : Type} {right : List TypeExpr → β → Prop}
    {rest : Emitter β} {together : List TypeExpr → δ → Prop}
    (p : Plan typed locals goal code) (q : Plan typed locals right rest)
    (pair : α → β → δ)
    (law : ∀ Γ bs a b, code bs = some a → goal Γ a → right Γ b → together Γ (pair a b)) :
    Plan typed locals together (fun bs => (code bs).bind fun x => (rest bs).map (pair x)) where
  issue Γ bs seen :=
    match h : p.issue Γ bs seen, q.issue Γ bs seen with
    | some x,some y => some ⟨pair x.value y.value,
        match x.status,y.status with
        | .formed left,.formed right =>
          .formed (law Γ bs x.value y.value
            ((p.erases Γ bs seen).symm.trans (congrArg (Option.map Output.value) h)) left right)
        | _,_ => .pending⟩
    | none,_ => none
    | some _,none => none
  erases Γ bs seen := by
    conv => rhs; rw [← p.erases Γ bs seen,← q.erases Γ bs seen]
    split <;> simp_all only [Option.map_none, Option.map_some,Option.bind_none,Option.bind_some]

def check (plan : Plan typed locals goal code) (Γ : List TypeExpr) (bs : Bindings)
    (seen : available typed Γ locals bs) (test : (a : α) → Test (goal Γ a))
    [DecidableEq α] (a : α) : Test (code bs = some a ∧ goal Γ a) := by
  have erased := plan.erases Γ bs seen
  cases h : plan.issue Γ bs seen with
  | none =>
    rw [h] at erased
    exact .impossible (by rw [← erased]; simp)
  | some x =>
    rw [h,Option.map_some] at erased
    by_cases same : x.value = a
    · subst a
      exact (x.check test).via (and_iff_right erased.symm).symm
    · exact .impossible (by rw [← erased]; simp [same])

end Plan

variable (typed : Typing) (locals : Context) (Δ : List TypeExpr) (u : TypeExpr)

abbrev atSort (Γ : List TypeExpr) (x : Pattern) := typed (Δ ++ Γ) x u

/-- A local is read with the very telescope used by its declaration.
An unassigned variable has the ordinary free-variable interpretation. -/
def localValue (name : String) (declared : (name,Δ,u) ∈ locals) :
    Plan typed locals (atSort typed Δ u)
      (fun bs => some ((bs.lookup name).getD (.fvar name))) where
  issue Γ bs given :=
    match h : bs.lookup name with
    | none => some ⟨.fvar name,.pending⟩
    | some x => some ⟨x,.formed (given name Δ u declared x h)⟩
  erases _ bs _ := by split <;> rename_i h <;> simp [h]

theorem local_assigned {bs : Bindings} {name : String} {x : Pattern}
    (declared : (name,Δ,u) ∈ locals) (Γ : List TypeExpr) (seen : available typed Γ locals bs)
    (found : bs.lookup name = some x) :
    (localValue typed locals Δ u name declared).issue Γ bs seen =
      some ⟨x,.formed (seen name Δ u declared x found)⟩ := by
  simp only [localValue]
  split <;> rename_i h <;> rw [found] at h <;> cases h
  rfl

theorem unchanged (name : String) (act : Capture)
    (kept : ∀ p, act.read p = some p) :
    emit (.move (.unknown ⟨name,act⟩)) =
      (fun bs => some ((bs.lookup name).getD (.fvar name))) := by
  funext bs
  simp only [emit,build,useBindings,Bindings.lookup]
  cases bs.find? (·.1 == name) with
  | none => rfl
  | some p => exact kept p.2

abbrev Instruction (f : Formation) (code : Result) :=
  Plan typed f.locals (atSort typed [] f.output) (emit code)

open ScopedPatterns (Application Writer useApplications support)
open RuleBinding

/-- A hole resolves inside a telescope. The result instruction
supplied for it must agree with the writer at every assignment. -/
structure Resolver (typed : Typing) (locals : Context) (α : Type) where
  writer : Bindings → Writer α
  derive : ∀ Δ u x, Option (Plan typed locals (atSort typed Δ u)
    (fun bs => (writer bs).value x))

def moved (name : String) (act : Capture) (kept : ∀ p, act.read p = some p) :
    Option (Plan typed locals (atSort typed Δ u)
      (fun bs => (useBindings bs).value ⟨name,act⟩)) :=
  if declared : (name,Δ,u) ∈ locals then
    some ((localValue typed locals Δ u name declared).changeCode
      (fun bs => (congrFun (unchanged name act kept) bs).symm))
  else none

def captures : Resolver typed locals Port where
  writer := useBindings
  derive Δ u
    | ⟨x,.direct⟩ => moved typed locals Δ u x .direct (fun _ => rfl)
    | ⟨x,.raise 0⟩ => moved typed locals Δ u x (.raise 0)
        (by intro p; simp [Capture.read,Substitution.liftBVars_zero])
    | ⟨x,.lower 0⟩ => moved typed locals Δ u x (.lower 0)
        (ReferenceStep.lowerBVars?_zero 0)
    | _ => none

/-- Applying the recovered body to its own formal arguments returns
the very value that was read. The surrounding assignment may have
raised the ambient support since that first reading. -/
theorem reuse (op : Application) (ambient : Nat) (bs : Bindings)
    (scope : op.source = op.target) (spine : op.parameters = op.arguments)
    {t : Pattern} (ok : op.resolve ambient bs = some t) : bs.lookup op.name = some t := by
  simp only [Application.resolve,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨v,⟨b,read,closed⟩,args,params,opened⟩ := ok
  unfold Application.close at closed
  simp only [scope,spine,params] at closed
  split at closed
  · rename_i fits
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.bind_some,Option.pure_def,Option.some.injEq] at closed
    obtain ⟨domains,_,body,recovered,rfl⟩ := closed
    have same := (recoverValue?_context _ _ _ _ _ _ recovered).1
    rw [← same] at recovered
    have retained := recoverValue?_weaken recovered fits
    have restored := recoverValue?_forward _ _ _ _ _ _ retained
    have eq := Option.some.inj (restored.symm.trans opened)
    simp only [Bindings.lookup,read,Option.map_some,eq]
  · contradiction

def applications (table : List (String × Nat)) : Resolver typed locals Application where
  writer bs := useApplications (support table bs) bs
  derive Δ u op :=
    if h : op.source = op.target ∧ op.parameters = op.arguments ∧ (op.name,Δ,u) ∈ locals then
      some {
        issue := fun _ bs seen =>
          match got : op.resolve (support table bs) bs with
          | none => none
          | some x => some ⟨x,.formed (seen op.name Δ u h.2.2 x (reuse op _ bs h.1 h.2.1 got))⟩
        erases := by
          intro Γ bs seen
          split <;> rename_i eq <;> simp [useApplications,ScopedPatterns.useValues,eq] }
    else none

/-- Displacement, sort and declared spines are fixed by the rule.
A genuine change of scope may require another substitution theorem. -/
def prepare (f : Formation) : (code : Result) → Instruction typed f code
  | .move (.unknown op) =>
    ((captures typed f.locals).derive [] f.output op).getD (.residual ..)
  | .apply table (.unknown op) =>
    ((applications typed f.locals table).derive [] f.output op).getD (.residual ..)
  | _ => .residual ..

#print axioms Plan.check
#print axioms local_assigned
#print axioms unchanged
#print axioms reuse
#print axioms prepare

end ResultFormation

end Mettapedia.GSLT.Compilation.Correctness
