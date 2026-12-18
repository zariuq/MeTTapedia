module

public import Mettapedia.GSLT.LanguageDef.ParametricSignature
public import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentsDecode

/-!
# Declarations over a shared sort vocabulary

Each declaration has its own telescope of sort parameters. A written
scheme resolves those parameters at their binding sites. A declared
scheme adds the evidence that each global head in the scheme is
defined at the required arity in the assembled vocabulary.

A binder field may be supplied by another declaration. Its position,
the captured context and the use of the body determine which arguments
are still needed at a substitution.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource
open Parametric
open LbnfDecode (Decode)
open Mettapedia.OSLF.MeTTaIL.Syntax

namespace ParametricDecode

structure Family where
  head : TypeDecl
  names : List String
  deriving DecidableEq

def heads (families : List Family) : Sorts := fun name =>
  (families.find? (fun f => f.head.name == name)).map fun f => f.names.length

abbrev InScope (H : Sorts) (xs : List String) := Ty H (Parameter xs)

structure Judgment (S : Type) where
  form : Relation S
  observation : Judgments.Observation

/-- Scoped type annotations of hypotheses, including observations of a
step, an equation or a finite path. -/
inductive Hypothesis (S : Type) where
  | call (fact : Judgments.Call)
  | fresh (name : String) (ty : S) (body : List (Hypothesis S))
  | assuming (fact : Judgments.Call) (body : List (Hypothesis S))
  | proving (claim : Judgments.Claim) (binders : List S)
      (ends : Option (S × S)) (left right : Pattern)
  | absent (name : String) (term : Pattern)
  | each (collection name : String) (body : Hypothesis S)

inductive Goal where
  | judgment (fact : Judgments.Call)
  | rewriting (left right : Pattern)
  | equation (left right : Pattern)

/-- An annotation points to a syntactic operation use in its rule.
Occurrence numbers count uses of this head in term preorder, independently
of identically spelled variables, relations or sort constructors. -/
structure InstanceAt (S : Type) where
  head : String
  occurrence : Nat
  arguments : List S
  deriving DecidableEq

/-- Both source readers record sparse explicit instantiations using
the same ordering. A rule with only implicit arguments has no entries. -/
structure Applications (S : Type) where
  heads : List String := []
  written : List (InstanceAt S) := []

def Applications.add {S} (state : Applications S) (head : String)
    (args : Option (List S)) : Applications S :=
  ⟨head :: state.heads, match args with
    | none => state.written
    | some ts => ⟨head,state.heads.count head,ts⟩ :: state.written⟩

structure Rule (S : Type) where
  label : String
  context : List (String × S)
  hypotheses : List (Hypothesis S)
  goal : Goal
  instances : List (InstanceAt S) := []
  bindings : Option RuleBindingSpec := none
  remainders : List MetavariableOccurrence := []

/-- A remainder has no term children in the object notation. Its
arguments are read at the original final child address. -/
abbrev Remainders := Option (List MetavariableOccurrence)

def Rule.tails {S} (r : Rule S) : Remainders := r.bindings.map (fun _ => r.remainders)

def Remainders.take (x : String) : Remainders → Decode (List Pattern × Remainders)
  | none => return ([],none)
  | some [] => throw s!"missing declared collection remainder {x}"
  | some (v :: vs) => do
    unless v.name = x do throw s!"the collection remainder {x} is out of order"
    return (v.arguments,some vs)

def Remainders.consumed (xs : Remainders) := (xs.getD []).isEmpty

/-- Declared syntax and rules with all sort names and arities checked. -/
structure Declarations (H : Sorts) where
  constructors : List (Scheme H Constructor) := []
  judgments : List (Scheme H Judgment) := []
  rules : List (Scheme H Rule) := []

/-- Constructor and judgment signatures are the vocabulary for checking
an individual rule. Sibling rules supply proofs only after formation. -/
abbrev Declarations.signatureOnly {H : Sorts} (d : Declarations H) : Declarations H :=
  ⟨d.constructors,d.judgments,[]⟩

def Declarations.relations {H : Sorts} (d : Declarations H) : List (Scheme H Relation) :=
  d.judgments.map fun j => ⟨j.names,j.distinct,j.body.form⟩

structure Context where
  families : List Family
  signature : Declarations (heads families)

end ParametricDecode

namespace ParametricDeclarations
open ParametricDecode (Context Family Declarations Judgment Hypothesis Rule heads)

/-- The lexical scope of a declaration is known before resolving imports. -/
structure Written (F : Type → Type) where
  names : List String
  distinct : names.Nodup
  body : F (SortExpr (Parameter names))

structure Block where
  sorts : List Family
  constructors : List (Written Constructor)
  judgments : List (Written Judgment)
  rules : List (Written Rule)

variable {H : Sorts} {A B V : Type}

/-- Check the complete sort tree, preserving its original head, parameters
and children. -/
def confirm (H : Sorts) (e : SortExpr V) : Decode (Ty H V) :=
  if ok : e.formed H (fun _ => true) then .ok ⟨e,ok⟩
  else .error "undeclared sort head or incorrect sort arity"

theorem confirm_iff (e : SortExpr V) (t : Ty H V) :
    confirm H e = .ok t ↔ e = t.expr := by
  constructor
  · intro h
    unfold confirm at h
    split at h
    · obtain rfl := Except.ok.inj h
      rfl
    · contradiction
  · rintro rfl
    simp [confirm,t.valid]

def field (f : A → Decode B) (p : Field A) : Decode (Field B) := do
  let binders ← p.binders.mapM fun pair => do return (pair.1, ← f pair.2)
  return ⟨p.name, binders, ← f p.body⟩

def constructor (f : A → Decode B) (c : Constructor A) : Decode (Constructor B) := do
  return ⟨c.label,← c.fields.mapM (field f),← f c.result,c.syntaxPattern⟩

def judgment (f : A → Decode B) (j : Judgment A) : Decode (Judgment B) := do
  return ⟨⟨j.form.label, ← j.form.inputs.mapM (field f), ← j.form.outputs.mapM (field f)⟩, j.observation⟩

def hypothesis (f : A → Decode B) : Hypothesis A → Decode (Hypothesis B)
  | .call fact => return .call fact
  | .absent x t => return .absent x t
  | .each c x p => return .each c x (← hypothesis f p)
  | .fresh x a body => return .fresh x (← f a) (← body.mapM (hypothesis f))
  | .assuming fact body => return .assuming fact (← body.mapM (hypothesis f))
  | .proving c bs ends l r => do
    let ends ← ends.mapM fun pair => do return (← f pair.1,← f pair.2)
    return .proving c (← bs.mapM f) ends l r

def rule (f : A → Decode B) (r : Rule A) : Decode (Rule B) := do
  let ctx ← r.context.mapM fun pair => do return (pair.1,← f pair.2)
  let instances ← r.instances.mapM fun x => do
    return ParametricDecode.InstanceAt.mk x.head x.occurrence (← x.arguments.mapM f)
  return ⟨r.label,ctx,← r.hypotheses.mapM (hypothesis f),r.goal,instances,r.bindings,r.remainders⟩

def check {F : Type → Type} (H : Sorts)
    (walk : ∀ {A B}, (A → Decode B) → (F A → Decode (F B)))
    (s : Written F) : Decode (Scheme H F) := do
  return ⟨s.names,s.distinct,← walk (confirm H) s.body⟩

open Mettapedia.OSLF.MeTTaIL Syntax
open CoreReduction (Applications applicationDepths)

abbrev Slots := List (String × List Nat)

mutual
/-- Interpret a quoted constructor, keeping the labels and counts at
the declaration. The first traversal fills only the binding slots.
The second knows the supplied telescope of each body occurrence. -/
def interpret (effects : Bool) (φ : Applications) : Pattern → Pattern
  | .apply op args =>
    let fields := interpretList effects φ args
    if effects && op == Pattern.evalHead then
      match fields with
      | [head,arg] => φ.apply head arg
      | _ => .apply op fields
    else φ.object op fields
  | .lambda name t => .lambda name (interpret effects (φ.under 1 name.toList) t)
  | .multiLambda n ns t => .multiLambda n ns (interpret effects (φ.under n ns) t)
  | .subst t u => .subst (interpret effects (φ.under 1) t) (interpret effects φ u)
  | .collection k xs rest => .collection k (interpretList effects φ xs) rest
  | p => p
termination_by structural p => p

def interpretList (effects : Bool) (φ : Applications) : List Pattern → List Pattern
  | [] => []
  | x :: xs => interpret effects φ x :: interpretList effects φ xs
termination_by structural xs => xs
end

def readCall (φ : Applications) (q : Judgments.Call) : Judgments.Call :=
  {q with args := interpretList true φ q.args}

def readPremise {S : Type} (φ : Applications) : Hypothesis S → Hypothesis S
  | .call c => .call (readCall φ c)
  | .fresh x a ps => .fresh x a (ps.map (readPremise (φ.shadow x)))
  | .assuming h ps => .assuming (readCall φ h) (ps.map (readPremise φ))
  | .proving c bs ends l r =>
    let read := interpret true (φ.under bs.length)
    .proving c bs ends (read l) (read r)
  | .absent x t => .absent x (interpret true φ t)
  | .each c x p => .each c x (readPremise (φ.shadow x) p)

def reading (slots : Slots) (s : Written Rule) : Written Rule :=
  let r := s.body
  let bodies := r.context.filterMap fun (x,t) =>
    match t with | .arrow .. => none | _ => some x
  let sides := match r.goal with
    | .rewriting l _ => [l]
    | .equation l r => [l,r]
    | .judgment _ => []
  let raw := sides.map (interpret false {slots})
  let φ : Applications := {bodies, slots, captured := fun x => (raw.flatMap (applicationDepths x)).min?.getD 0}
  let term := interpret true φ
  let claim := match r.goal with
    | .judgment j => ParametricDecode.Goal.judgment (readCall φ j)
    | .rewriting l r => .rewriting (term l) (term r)
    | .equation l r => .equation (term l) (term r)
  {s with body := {r with hypotheses := r.hypotheses.map (readPremise φ),goal := claim}}

def fieldCounts (b : Block) : Slots :=
  b.constructors.map fun s => (s.body.label,s.body.fields.map (fun p => p.binders.length))

def activate (prior : Slots) (b : Block) : Block :=
  {b with rules := b.rules.map (reading (prior ++ fieldCounts b))}

theorem activation_labels (prior : Slots) (b : Block) :
    (activate prior b).rules.map (fun s => (s.body.label,s.names)) =
      b.rules.map (fun s => (s.body.label,s.names)) := by
  simp [activate,reading,Function.comp_def]

end ParametricDeclarations

end Mettapedia.GSLT.LanguageDef.ModuleSource
