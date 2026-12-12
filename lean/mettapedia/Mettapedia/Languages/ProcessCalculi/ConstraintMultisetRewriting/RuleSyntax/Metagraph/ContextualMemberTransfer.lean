module

public import Mettapedia.OSLF.MeTTaIL.RuleBinding

/-!
# Transport of a selected collection member

Only a variable in the explicit capture spine can cross to the
destination. The spine is inverted once to recover a body; the use
spine may reorder, repeat or supply compounds as actual arguments.
There is no implicit shared ambient segment between the two sites.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ContextualMemberTransfer

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.RuleBinding
open Mettapedia.OSLF.MeTTaIL.ContextSubstitution

structure Transport where
  dependencies : List TypeExpr
  capture : List Pattern
  actual : List Pattern
  deriving DecidableEq

def carry (tr : Transport) (src dst : Nat) (value : Pattern) : Option Pattern := do
  let body ← recoverValue? tr.dependencies 0 src tr.capture value
  instantiateValue? body 0 dst tr.actual

def Transport.instanceAt (tr : Transport) (depth : Nat) (arguments : List Pattern) (body : Pattern) : Pattern :=
  substitute (occurrenceAssignment tr.dependencies.length depth arguments) body

private theorem instance_scoped (tr : Transport) (dst : Nat) {body : Pattern}
    (bodyFits : body.isWellScopedAt tr.dependencies.length = true)
    (arity : tr.actual.length = tr.dependencies.length)
    (arguments : tr.actual.all (fun value => value.isWellScopedAt dst) = true) :
    (tr.instanceAt dst tr.actual body).isWellScopedAt dst = true := by
  apply substitute_wellScoped _ bodyFits
  intro i hi
  have bound : i < tr.actual.length := by simpa only [arity] using hi
  have arg := List.all_eq_true.mp arguments _ (List.getElem_mem bound)
  simpa only [occurrenceAssignment,ite_eq_left hi,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem bound,
    Option.getD_some] using arg

private theorem instantiated (tr : Transport) (dst : Nat) (body value : Pattern) :
    instantiateValue? ⟨tr.dependencies,0,body⟩ 0 dst tr.actual = some value ↔
      body.isWellScopedAt tr.dependencies.length = true ∧
      tr.actual.length = tr.dependencies.length ∧
      tr.actual.all (fun v => v.isWellScopedAt dst) = true ∧
      tr.instanceAt dst tr.actual body = value := by
  by_cases fits : body.isWellScopedAt tr.dependencies.length = true
  · by_cases len : tr.actual.length = tr.dependencies.length
    · by_cases args : tr.actual.all (fun v => v.isWellScopedAt dst) = true
      · have result := instance_scoped tr dst fits len args
        unfold Transport.instanceAt at result
        simp [instantiateValue?,fits,len,args,Transport.instanceAt,result]
      · simp [instantiateValue?,args]
    · simp [instantiateValue?,len]
  · simp [instantiateValue?,fits]

/-- Independent contextual specification: the same body is read with
the source arguments and printed with the destination arguments. No
variable is identified just because the two depths agree. -/
theorem carry_exact (tr : Transport) (src dst : Nat) (v w : Pattern) :
    carry tr src dst v = some w ↔
    ∃ (indices : List Nat) (body : Pattern),
      variableSpine? src tr.capture = some indices ∧ indices.length = tr.dependencies.length ∧
      body.isWellScopedAt tr.dependencies.length = true ∧
      tr.instanceAt src tr.capture body = v ∧
      tr.actual.length = tr.dependencies.length ∧ tr.actual.all (fun p => p.isWellScopedAt dst) = true ∧
      tr.instanceAt dst tr.actual body = w := by
  constructor
  · intro done
    obtain ⟨body,recovered,output⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨shape,bodyFits,⟨indices,spine,arity⟩,atSource⟩ := recoverValue?_instance recovered
    rw [shape] at output
    obtain ⟨_,len,arguments,atTarget⟩ := (instantiated tr dst body.body w).mp output
    exact ⟨indices,body.body,spine,arity,by simpa only [Nat.add_zero] using bodyFits,atSource,len,arguments,atTarget⟩
  · rintro ⟨indices,body,spine,arity,bodyFits,rfl,len,args,value⟩
    exact Option.bind_eq_some_iff.mpr ⟨⟨tr.dependencies,0,body⟩,
      recoverValue?_substitute spine arity (by simpa only [Nat.add_zero] using bodyFits),
      (instantiated ..).mpr ⟨bodyFits,len,args,value⟩⟩

theorem delivered_scoped (tr : Transport) (src dst : Nat) (v w : Pattern)
    (moved : carry tr src dst v = some w) : w.isWellScopedAt dst = true := by
  obtain ⟨body,_,output⟩ := Option.bind_eq_some_iff.mp moved
  simpa only [Nat.add_zero] using instantiateValue?_scoped body 0 dst tr.actual w output

def Transport.swapSpines (tr : Transport) : Transport :=
  ⟨tr.dependencies,tr.actual,tr.capture⟩

@[simp] theorem Transport.swapSpines_swapSpines (tr : Transport) :
    tr.swapSpines.swapSpines = tr := by cases tr; rfl

private theorem spine_scoped {depth : Nat} {ps : List Pattern} {is : List Nat}
    (spine : variableSpine? depth ps = some is) :
    ps.all (fun p => p.isWellScopedAt depth) = true := by
  obtain ⟨rfl,below,_⟩ := variableSpine?_arguments spine
  apply List.all_eq_true.mpr
  intro p hp
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  simpa [Pattern.isWellScopedAt] using below i hi

/-- Inverting an injective transport returns the same selected value,
including binders inside it. This does not reverse any store edit or grant
permission at the returned address. -/
theorem carry_swapSpines {tr : Transport} {src dst : Nat} {v w : Pattern} {is : List Nat}
    (moved : carry tr src dst v = some w)
    (spine : variableSpine? dst tr.actual = some is) :
    carry tr.swapSpines dst src w = some v := by
  obtain ⟨input,body,read,arity,wellScoped,atSource,useArity,_,atTarget⟩ :=
    (carry_exact tr src dst v w).mp moved
  have inputArity : tr.capture.length = tr.dependencies.length := by
    rw [(variableSpine?_arguments read).1,List.length_map,arity]
  have outputArity : is.length = tr.dependencies.length := by
    simpa only [(variableSpine?_arguments spine).1,List.length_map] using useArity
  exact (carry_exact tr.swapSpines dst src w v).mpr
    ⟨is,body,spine,outputArity,wellScoped,atTarget,inputArity,spine_scoped read,atSource⟩

theorem carry_swapSpines_iff {tr : Transport} {src dst : Nat} {v w : Pattern}
    {is js : List Nat} (sourceSpine : variableSpine? src tr.capture = some is)
    (targetSpine : variableSpine? dst tr.actual = some js) :
    carry tr src dst v = some w ↔ carry tr.swapSpines dst src w = some v := by
  constructor
  · intro h
    exact carry_swapSpines h targetSpine
  · intro h
    simpa only [Transport.swapSpines_swapSpines] using
      (carry_swapSpines (tr := tr.swapSpines) h sourceSpine)

private def intoReceiver : Transport := ⟨[.base "Name"],[.bvar 0],[.bvar 1]⟩

example :
    let before := Pattern.lambda none (.apply "pair" [.bvar 0,.bvar 1])
    let inside := Pattern.lambda none (.apply "pair" [.bvar 0,.bvar 2])
    carry intoReceiver 1 2 before = some inside ∧
      carry intoReceiver.swapSpines 2 1 inside = some before := by decide_cbv

private def duplicateUse : Transport :=
  ⟨[.base "Name",.base "Name"],[.bvar 0,.bvar 1],[.bvar 0,.bvar 0]⟩

example :
    carry duplicateUse 2 1 (.bvar 0) = some (.bvar 0) ∧
    carry duplicateUse 2 1 (.bvar 1) = some (.bvar 0) ∧
    variableSpine? 1 duplicateUse.actual = none := by decide_cbv

#print axioms carry_swapSpines
#print axioms carry_swapSpines_iff

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ContextualMemberTransfer
