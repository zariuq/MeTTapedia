module

public import Mettapedia.GSLT.Compilation.Correctness.DependentCalls

/-!
# Scoped requests of a dependent inference

A local telescope of a rule binds all its premises and conclusion.
A fresh parameter extends the ambient context by one object type. A
local hypothesis extends only the branch beneath it. The rule instance
retains a list of child requests, so two uses of a fact remain two
citations even when their full arguments agree.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

open Mettapedia.GSLT.LanguageDef
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open DependentFormation (Answers)
open DependentFormation.Standard (decoder choices Evidence)
open FormationSensitiveRuleSignature (judgment)
open ModuleSource.JudgmentTelescopes (Header Rule)
open DependentSignatures (Profile)

variable {n m : Nat}

open ModuleSource
open ModuleSource.JudgmentTelescopes (simple)
open ContextualOperationDeclarations (Argument)

variable {ds : Signature}

structure Environment where
  size : Nat
  context : Context size
  names : Names size
  sorts : Names size

def extendContext (scope : Environment) (a : Argument) :
    Option Environment := do
  let value ← DependentSignatures.read DependentFormation.Standard.defaults.projections
    scope.sorts a.binder.type
  return ⟨_,.snoc scope.context value,DependentSignatures.bind scope.names a.name,
    DependentSignatures.bind scope.sorts a.name⟩

def parameters (e : Entry) (args : List Argument) : Option Environment := do
  guard (args.map (·.name)).Nodup
  args.foldlM extendContext ⟨0,.nil,globals e,types e⟩

/-- Local type terms are read in the original telescope. They cannot
refer to one another and do not add a free variable to the context. -/
def localTypes {n : Nat} (scope : Names n) (table : JudgmentTelescopes.LocalSorts) : Names n :=
  fun x => match table.lookup x with
    | none => scope x
    | some t => DependentSignatures.read DependentFormation.Standard.defaults.projections scope t

theorem localTypes_empty {n : Nat} (scope : Names n) : localTypes scope [] = scope := by
  funext x
  rfl

inductive Condition (ds : Signature) : Nat → Type where
  | claim {n : Nat} (q : Call ds n) : Condition ds n
  | fresh {n : Nat} (hint : String) (domain : Term n) (count : Nat)
      (body : Fin count → Condition ds (n+1)) : Condition ds n
  | assuming {n : Nat} (q : Call ds n) (count : Nat)
      (body : Fin count → Condition ds n) : Condition ds n

mutual
def condition (e : Entry) (ds : Signature) {n : Nat} (scope sorts : Names n) :
    Judgments.Premise → Option (Condition ds n)
  | .call fact => return .claim (← readCall e ds scope fact)
  | .fresh x a body => do
    let s ← (simple a).toOption
    let domain ← DependentSignatures.read DependentFormation.Standard.defaults.projections sorts s
    let ps ← conditions e ds (DependentSignatures.bind scope x) (DependentSignatures.bind sorts x) body
    return .fresh x domain ps.length ps.get
  | .assuming fact body => do
    let localFact ← readCall e ds scope fact
    let ps ← conditions e ds scope sorts body
    return .assuming localFact ps.length ps.get
  | .proving .. => none
termination_by structural p => p

def conditions (e : Entry) (ds : Signature) {n : Nat} (scope sorts : Names n) :
    List Judgments.Premise → Option (List (Condition ds n))
  | [] => some []
  | p :: ps => return (← condition e ds scope sorts p) :: (← conditions e ds scope sorts ps)
termination_by structural ps => ps
end

structure Inference (ds : Signature) where
  label : String
  size : Nat
  telescope : Context size
  premises : List (Condition ds size)
  conclusion : Call ds size

def inference (e : Entry) (ds : Signature) (r : Rule) :
    Option (Inference ds) := do
  let e ← e.atPosition r.afterObjects
  let ctx ← parameters e r.arguments
  return ⟨r.name,ctx.size,ctx.context,← conditions e ds ctx.names (localTypes ctx.sorts r.localSorts) r.premises,
    ← readCall e ds ctx.names r.conclusion⟩

theorem label_of_inference {e : Entry} {r : Rule} {i : Inference ds}
    (read : inference e ds r = some i) : i.label = r.name := by
  simp only [inference,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at read
  obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := read
  rfl

structure Request (ds : Signature) where
  depth : Nat
  context : Context depth
  assumptions : List (Call ds depth)
  goal : Call ds depth

def Request.guards (q : Request ds) : List Check :=
  q.assumptions.flatMap (Call.requirements q.context) ++ q.goal.requirements q.context

structure Family (ds : Signature) where
  checks : List Check := []
  children : List (Request ds) := []

def Family.add (f g : Family ds) : Family ds :=
  ⟨f.checks ++ g.checks,f.children ++ g.children⟩

def Family.all (xs : List (Family ds)) : Family ds :=
  ⟨xs.flatMap Family.checks,xs.flatMap Family.children⟩

def Call.weaken (q : Call ds n) : Call ds (n+1) :=
  ⟨q.index,fun i => rename wk (q.values i)⟩

/-- Substitution acts on the claimed arguments. Under a fresh
parameter it is lifted, and every prior assumption is weakened. -/
def openCondition : {n m : Nat} → (p : Condition ds m) →
    Assignment m n → Context n → List (Call ds n) → Family ds
  | _,_,.claim q,σ,Γ,hs =>
    let child : Request ds := ⟨_,Γ,hs,q.atSub σ⟩
    ⟨child.guards,[child]⟩
  | _,_,.fresh _ a k body,σ,Γ,hs =>
    let next := Ctx.snoc Γ (subst σ a)
    let rest := Family.all (List.ofFn fun i : Fin k =>
      openCondition (body i) (liftSub σ) next (hs.map Call.weaken))
    ⟨.scope next :: rest.checks, rest.children⟩
  | _,_,.assuming q k body,σ,Γ,hs =>
    let localFact := q.atSub σ
    let rest := Family.all (List.ofFn fun i : Fin k =>
      openCondition (body i) σ Γ (localFact :: hs))
    ⟨localFact.requirements Γ ++ rest.checks,rest.children⟩

structure Instance (ds : Signature) where
  result : Request ds
  obligations : Family ds

def instantiate (r : Inference ds) (Γ : Context n) (hs : List (Call ds n))
    (σ : Assignment r.size n) : Instance ds :=
  let q : Request ds := ⟨n,Γ,hs,r.conclusion.atSub σ⟩
  let ps := Family.all (r.premises.map fun p => openCondition p σ Γ hs)
  ⟨q,⟨slots r.telescope Γ σ ++ q.guards ++ ps.checks, ps.children⟩⟩

def Inference.formation (r : Inference ds) :=
  (instantiate r r.telescope [] ids).obligations.checks

theorem result_arguments (r : Inference ds) (Γ : Context n) (hs : List (Call ds n))
    (σ : Assignment r.size n) :
    forward (instantiate r Γ hs σ).result.goal.values =
      (forward r.conclusion.values).map (subst σ) :=
  r.conclusion.forward_atSub σ

theorem repeated (q : Call ds m) (σ : Assignment m n) (Γ : Context n)
    (hs : List (Call ds n)) :
    (Family.all ([Condition.claim q,.claim q].map fun p => openCondition p σ Γ hs)).children =
      [⟨n,Γ,hs,q.atSub σ⟩,⟨n,Γ,hs,q.atSub σ⟩] := by
  simp [Family.all,openCondition]

theorem fresh_request (q : Call ds (m+1)) (σ : Assignment m n) (Γ : Context n)
    (hs : List (Call ds n)) (x : String) (a : Term m) :
    (openCondition (.fresh x a 1 (fun _ => .claim q)) σ Γ hs).children =
      [⟨_,Γ.snoc (subst σ a),hs.map Call.weaken,q.atSub (liftSub σ)⟩] := by
  simp [Family.all,openCondition,List.ofFn_succ]

theorem local_request (p q : Call ds m) (σ : Assignment m n) (Γ : Context n)
    (hs : List (Call ds n)) :
    (openCondition (.assuming p 1 (fun _ => .claim q)) σ Γ hs).children =
      [⟨_,Γ,p.atSub σ :: hs,q.atSub σ⟩] := by
  simp [Family.all,openCondition,List.ofFn_succ]

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments
