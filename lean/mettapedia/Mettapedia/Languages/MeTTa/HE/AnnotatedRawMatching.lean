module

public import Mettapedia.Languages.MeTTa.HE.RawBindingReadout
public import Mettapedia.Machines.ReadOnlyQueryProjection

/-!
# Annotation transport through the HE raw matcher

An annotated assignment is carried alongside the raw selected record.
Branch tests, class order and loop rejection are those of the raw
matcher. A newly bound variable copies the particular value at the
matching occurrence. It does not infer a mark from an erased atom.
The projection theorem includes every adaptive read, not just the
successful result word, so raw coverage also licenses this replay.
The order here is the one in the existing raw query. Correspondence to
a different reconciliation order would need a separate proof.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.AnnotatedRawMatching

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval.Entry (Value)
open Mettapedia.Machines.ReadOnlyQuery

def eraseAssignment (assignment : String × Value) : String × Atom :=
  (assignment.1,assignment.2.erase)

structure Record where
  assignments : Value.Environment
  equalities : List (String × String)

namespace Record

def empty : Record := ⟨[],[]⟩

def erase (entry : Record) : Bindings := ⟨entry.assignments.map eraseAssignment,entry.equalities⟩

def assign (entry : Record) (name : String) (value : Value) : Record :=
  {entry with assignments := if entry.erase.isBound name then
      entry.assignments.map (fun row => if row.1 == name then (row.1,value) else row)
    else entry.assignments ++ [(name,value)]}

def addEquality (entry : Record) (left right : String) : Record :=
  {entry with equalities := entry.equalities ++ [(left,right)]}

def values (entry : Record) (name : String) : List Value :=
  (entry.erase.eqClassOrdered name).filterMap (entry.assignments.lookup ·)

@[simp] theorem erase_empty : empty.erase = Bindings.empty := rfl

@[simp] theorem erase_equality (entry : Record) (first second : String) :
    (entry.addEquality first second).erase = entry.erase.addEquality first second := rfl

@[simp] theorem erase_assign (entry : Record) (name : String) (value : Value) :
    (entry.assign name value).erase = entry.erase.assign name value.erase := by
  cases entry with
  | mk assignments equalities =>
    unfold assign Bindings.assign
    split
    · simp only [erase,List.map_map]
      congr 1
      apply List.map_congr_left
      intro row _
      by_cases same : row.1 = name <;> simp [eraseAssignment,same]
    · simp [erase,eraseAssignment]

private theorem erase_lookup (assignments : Value.Environment) (name : String) :
    (assignments.map eraseAssignment).lookup name = (assignments.lookup name).map Value.erase := by
  induction assignments with
  | nil => rfl
  | cons row rest ih =>
    cases row with
    | mk key value =>
      simp only [List.map_cons,List.lookup,eraseAssignment]
      cases (name == key) <;> simp [ih]

theorem values_erase (entry : Record) (name : String) :
    (entry.values name).map Value.erase = entry.erase.classValues name := by
  unfold values Bindings.classValues
  rw [List.map_filterMap]
  apply List.filterMap_congr
  intro var _
  exact (erase_lookup entry.assignments var).symm

end Record

inductive Request where
  | atoms (left right : Value)
  | lists (left right : List Value) (seeds : List Record)
  | merge (left right : Record)
  | binding (record : Record) (name : String) (value : Value)
  | equality (record : Record) (left right : String)

def Request.erase : Request → MatchRequest
  | .atoms left right => .atoms left.erase right.erase
  | .lists left right seeds => .lists (left.map Value.erase) (right.map Value.erase) (seeds.map Record.erase)
  | .merge left right => .merge left.erase right.erase
  | .binding record name value => .binding record.erase name value.erase
  | .equality record left right => .equality record.erase left right

abbrev Query := Program Request (List Record)

def ask (request : Request) : Query (List Record) := .read request .pure

/-- Structural matching itself does not select a frame representation or
reject loops. Those choices belong to the caller of this case analysis. -/
def structuralBody {Key State Reply : Type} (fresh : State)
    (equate : String → String → State) (assign : String → Value → State)
    (completed : List State → Reply) (children : List Value → List Value → Program Key Reply Reply)
    (other : Value → Value → Reply) (left right : Value) : Program Key Reply Reply :=
  match left,right with
  | .symbol a,.symbol b => .pure (completed (if a == b then [fresh] else []))
  | .var a,.var b => .pure (completed [equate a b])
  | .var name,value => .pure (completed [assign name value])
  | value,.var name => .pure (completed [assign name value])
  | .expression _ first,.expression _ later =>
    if first.length == later.length then children first later else .pure (completed [])
  | l,r => .pure (other l r)

def atomBody (left right : Value) : Query (List Record) :=
  structuralBody Record.empty Record.empty.addEquality Record.empty.assign id
    (fun first later => ask (.lists first later [Record.empty]))
    (fun l r => match l,r with
      | .grounded a,.grounded b => if (Atom.grounded a) == (.grounded b) then [Record.empty] else []
      | _,_ => []) left right

def body : Request → Query (List Record)
  | .atoms left right => map (List.filter fun record => !record.erase.hasLoop) (atomBody left right)
  | .lists left right seeds =>
    match left,right with
    | [],[] => .pure seeds
    | l :: ls,r :: rs =>
      bind (ask (.atoms l r)) fun sub =>
      bind (flatTraverse seeds fun first => flatTraverse sub fun next => ask (.merge first next)) fun reached =>
      ask (.lists ls rs reached)
    | _,_ => .pure []
  | .merge left right =>
    bind (foldQueries right.assignments [left] fun acc (name,value) =>
      flatTraverse acc fun record => ask (.binding record name value)) fun assigned =>
    foldQueries right.equalities assigned fun acc (a,b) =>
      flatTraverse acc fun record => ask (.equality record a b)
  | .binding record name value =>
    match record.values name with
    | [] => .pure [record.assign name value]
    | first :: rest =>
      if Bindings.valuesConsistent ((first :: rest).map Value.erase) then
        if first.erase == value.erase then .pure [record]
        else bind (ask (.atoms first value)) fun matched =>
          flatTraverse matched fun patch => ask (.merge record patch)
      else
        bind (ask (.lists (List.replicate (rest ++ [value]).length first) (rest ++ [value]) [Record.empty])) fun matched =>
          flatTraverse matched fun patch => ask (.merge record patch)
  | .equality record a b =>
    let joined := record.addEquality a b
    let values := joined.values a
    if Bindings.valuesConsistent (values.map Value.erase) then .pure [joined]
    else
      match values with
      | [] => .pure []
      | first :: [second] =>
        bind (ask (.atoms first second)) fun matched =>
          flatTraverse matched fun patch => ask (.merge joined patch)
      | first :: rest =>
        bind (ask (.lists (List.replicate rest.length first) rest [Record.empty])) fun matched =>
          flatTraverse matched fun patch => ask (.merge joined patch)

def evaluate : Nat → Request → List Record
  | 0,_ => []
  | n + 1,request => (run (evaluate n) (body request)).answer

private abbrev Projection (fine : Request → List Record) (coarse : MatchRequest → List Bindings)
    (first : Query (List Record)) (second : MatchDepth.Query (List Bindings)) : Prop :=
  Projects fine coarse Request.erase (List.map Record.erase) (List.map Record.erase) first second

private theorem atom_body_projects {fine : Request → List Record} {coarse : MatchRequest → List Bindings}
    (agrees : ∀ request, (fine request).map Record.erase = coarse request.erase) (left right : Value) :
    Projection fine coarse (atomBody left right) (MatchDepth.rawAtoms left.erase right.erase) := by
  have done {values : List Record} {plain : List Bindings} (erased : values.map Record.erase = plain) :
      Projection fine coarse (.pure values) (.pure plain) := ⟨erased,rfl⟩
  cases left <;> cases right <;>
    simp [atomBody,structuralBody,MatchDepth.rawAtoms,Value.erase,getMetaType,
      Atom.symbolType,Atom.variableType,Atom.expressionType,Atom.groundedType]
  all_goals first
    | exact ⟨rfl,rfl⟩
    | apply done; simp [Value.erase]
    | split <;> (try simp_all) <;>
        first | exact ⟨rfl,rfl⟩ | exact Projects.read agrees _

private theorem body_projects {fine : Request → List Record} {coarse : MatchRequest → List Bindings}
    (agrees : ∀ request, (fine request).map Record.erase = coarse request.erase) (request : Request) :
    Projection fine coarse (body request) (MatchDepth.body request.erase) := by
  have askProjects (request : Request) :
      Projection fine coarse (ask request) (.read request.erase .pure) := Projects.read agrees request
  have reconcile (base : Record) (request : Request) :
      Projection fine coarse
        (bind (ask request) (fun matched => flatTraverse matched fun patch => ask (.merge base patch)))
        (bind (.read request.erase .pure) (fun matched =>
          flatTraverse matched fun patch => .read (.merge base.erase patch) .pure)) :=
    (askProjects request).bind (fun matched =>
      Projects.traverse matched Record.erase Record.erase (fun patch => askProjects (.merge base patch)))
  cases request with
  | atoms left right =>
    exact (atom_body_projects agrees left right).map (fun entries =>
      (List.filter_map (l := entries) (f := Record.erase) (p := fun b => !b.hasLoop)).symm)
  | lists left right seeds =>
    cases left <;> cases right <;> simp only [body, Request.erase, List.map_nil, List.map_cons, MatchDepth.body]
    all_goals try exact Projects.pure _ _
    rename_i l ls r rs
    exact (askProjects (.atoms l r)).bind (fun sub =>
      (Projects.traverse seeds Record.erase Record.erase (fun first =>
        Projects.traverse sub Record.erase Record.erase (fun next => askProjects (.merge first next)))).bind
        (fun reached => askProjects (.lists ls rs reached)))
  | merge left right =>
    have assignments : Projection fine coarse
        (foldQueries right.assignments [left] fun acc item =>
          flatTraverse acc fun record => ask (.binding record item.1 item.2))
        (foldQueries right.erase.assignments [left.erase] fun acc item =>
          flatTraverse acc fun record => .read (.binding record item.1 item.2) .pure) :=
      Projects.fold right.assignments eraseAssignment (List.map Record.erase) [left]
        (fun acc item => Projects.traverse acc Record.erase Record.erase (fun record =>
          askProjects (.binding record item.1 item.2)))
    refine assignments.bind ?_
    intro assigned
    have equalities : Projection fine coarse
        (foldQueries right.equalities assigned fun acc item =>
          flatTraverse acc fun record => ask (.equality record item.1 item.2))
        (foldQueries (right.equalities.map id) (assigned.map Record.erase) fun acc item =>
          flatTraverse acc fun record => .read (.equality record item.1 item.2) .pure) :=
      Projects.fold right.equalities id (List.map Record.erase) assigned
        (fun acc item => Projects.traverse acc Record.erase Record.erase (fun record =>
          askProjects (.equality record item.1 item.2)))
    simpa only [List.map_id, show right.erase.equalities = right.equalities from rfl] using equalities
  | binding record name value =>
    simp only [body,Request.erase,MatchDepth.body,← Record.values_erase]
    cases found : record.values name with
    | nil =>
      simp only [List.map_nil]
      simpa only [List.map_cons,List.map_nil,Record.erase_assign] using
        (Projects.pure (List.map Record.erase) [record.assign name value] :
          Projection fine coarse _ _)
    | cons first rest =>
      simp only [List.map_cons]
      split
      · split
        · exact Projects.pure _ _
        · exact reconcile record (.atoms first value)
      · simpa only [Request.erase,List.map_replicate,List.length_append,List.length_singleton,
          List.length_map,List.map_append,List.cons_append,List.map_cons,List.map_nil,Record.erase_empty] using
          reconcile record (.lists (List.replicate (rest ++ [value]).length first) (rest ++ [value]) [Record.empty])
  | equality record left right =>
    simp only [body,Request.erase,MatchDepth.body,← Record.erase_equality,← Record.values_erase]
    let joined := record.addEquality left right
    change Projection fine coarse
      (if Bindings.valuesConsistent ((joined.values left).map Value.erase) then .pure [joined] else _)
      (if Bindings.valuesConsistent ((joined.values left).map Value.erase) then .pure [joined.erase] else _)
    split
    · exact Projects.pure _ _
    · cases words : joined.values left with
      | nil => exact Projects.pure _ _
      | cons first rest =>
        cases rest with
        | nil =>
          exact reconcile joined (.lists [] [] [Record.empty])
        | cons second tail =>
          cases tail with
          | nil =>
            exact reconcile joined (.atoms first second)
          | cons third later =>
            simpa only [Request.erase,List.map_replicate,List.length_map,List.length_cons,
              List.map_cons,List.map_nil,Record.erase_empty] using
              reconcile joined (.lists (List.replicate (second :: third :: later).length first)
                (second :: third :: later) [Record.empty])

/-- Every lifted result is the exact raw result at the same position. -/
theorem evaluate_erases (depth : Nat) (request : Request) :
    (evaluate depth request).map Record.erase = evalMatch depth request.erase := by
  induction depth generalizing request with
  | zero => cases request <;> rfl
  | succ n ih =>
    rw [evaluate, MatchDepth.unfold_eval]
    exact (body_projects ih request).result

/-- Include query keys and returned words even when a read removes the
last candidate. Thus erasure does not erase evidence of incomplete work. -/
theorem reads_erase (depth : Nat) (request : Request) :
    (run (evaluate depth) (body request)).reads.map
      (fun entry => (entry.1.erase,entry.2.map Record.erase)) =
    (run (evalMatch depth) (MatchDepth.body request.erase)).reads :=
  (body_projects (evaluate_erases depth) request).trace

def covered : Nat → Request → Bool := depthCovered body evaluate

theorem covered_erases (depth : Nat) (request : Request) :
    covered depth request = matchCovered depth request.erase := by
  induction depth generalizing request with
  | zero => rfl
  | succ n ih =>
    change ((run (evaluate n) (body request)).reads.all
      (fun entry => covered n entry.1)) = ((run (evalMatch n) (MatchDepth.body request.erase)).reads.all
        (fun entry => matchCovered n entry.1))
    rw [← reads_erase,List.all_map]
    simp only [Function.comp_def,ih]

theorem covered_replay_stable (depth extra : Nat) (request : Request)
    (licensed : matchCovered depth request.erase = true) :
    evaluate (depth + extra) request = evaluate depth request :=
  depthCovered_stable body evaluate (fun _ _ => rfl) depth extra request ((covered_erases ..).trans licensed)

#print axioms Record.erase_assign
#print axioms Record.values_erase
#print axioms evaluate_erases
#print axioms reads_erase
#print axioms covered_erases
#print axioms covered_replay_stable

end Mettapedia.Languages.MeTTa.HE.AnnotatedRawMatching
