module

public import Mettapedia.OSLF.MeTTaIL.ReferenceStepExecution

/-! # The external reads of a bounded rule scan

A scan may query an empty relation, form its next request from an earlier
binding, or enter a quantified or recursive premise. Its finite list of
requests suffices to replay the same ordered witnesses in another relation
environment, including repeated identical answers. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLookupTrace
open Mettapedia.OSLF.MeTTaIL
open Syntax (LanguageDef.Source Pattern Premise)
open Match (Bindings applyBindings applyBindingsScoped)
open Engine (RelationEnv premiseStepWithEnv relationQueryStep)
open ReferenceStep (bindParameter Witness stepsAt matchRule premiseAtUsing premisesAtUsing bodySites captureSites stepEndpoints stepDepth isBase
  applyBindingsMoved?)

abbrev Request := String × List Pattern
def Agrees (before after : RelationEnv) (reads : List Request) : Prop :=
  ∀ q ∈ reads, before.tuples q.1 q.2 = after.tuples q.1 q.2

def check (before after : RelationEnv) (reads : List Request) : Bool :=
  reads.all fun q => before.tuples q.1 q.2 == after.tuples q.1 q.2

theorem check_iff (before after : RelationEnv) (reads : List Request) : check before after reads = true ↔ Agrees before after reads := by
  simp [check,Agrees]

def premise (recur : Pattern → List Request) (sites : Pattern) (b : Bindings) : Premise → List Request
  | .freshness _ => []
  | .relationQuery name args => [(name,args.map (applyBindings b))]
  | .forAll coll param body =>
    match b.lookup coll with
    | some (.collection _ es none) =>
      es.flatMap fun e => premise recur (bodySites sites coll param) (bindParameter b param e) body
    | _ => []
  | pr =>
    match stepEndpoints pr with
    | none => []
    | some (s,_) => (applyBindingsMoved? sites b (stepDepth sites pr) s).toList.flatMap recur

def premises (env : RelationEnv) (l : LanguageDef.Source) (children : Pattern → List (Witness × Pattern))
    (recur : Pattern → List Request) (sites : Pattern) : Bindings → List Premise → List Request
  | _,[] => []
  | b,p :: ps => premise recur sites b p ++
      (premiseAtUsing env l children sites b p).flatMap fun entry => premises env l children recur sites entry.2 ps

def requests (env : RelationEnv) (l : LanguageDef.Source) : Nat → Pattern → List Request
  | 0,_ => []
  | n+1,s =>
    (List.range l.rewrites.length).flatMap fun i => match l.rewrites[i]? with
      | none => []
      | some r => (matchRule r s).flatMap fun b =>
          premises env l (stepsAt env l n) (requests env l n) (captureSites r) b r.premises

private theorem same_bodies (xs : List Pattern) (a b : Pattern → List (Witness × Bindings))
    (eq : ∀ x ∈ xs, a x = b x) :
    xs.foldr (fun x rest => (a x).flatMap fun entry => rest.map (entry.1 :: ·)) ([[]] : List (List Witness)) =
    xs.foldr (fun x rest => (b x).flatMap fun entry => rest.map (entry.1 :: ·)) [[]] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldr_cons]
    rw [eq x List.mem_cons_self,ih (fun y mem => eq y (List.mem_cons_of_mem _ mem))]

private theorem premise_replay {old new_ : RelationEnv} (l : LanguageDef.Source) (left right : Pattern → List (Witness × Pattern))
    (recur : Pattern → List Request) (replay : ∀ s, Agrees old new_ (recur s) → left s = right s) (p : Premise) :
    ∀ sites b, Agrees old new_ (premise recur sites b p) →
      premiseAtUsing old l left sites b p = premiseAtUsing new_ l right sites b p := by
  induction p with
  | freshness fc => intros; rfl
  | relationQuery name args =>
    intro sites b ok
    have eq := ok (name,args.map (applyBindings b)) (List.mem_singleton_self _)
    simp only [premiseAtUsing,isBase,ite_true,premiseStepWithEnv,relationQueryStep]
    rw [eq]
  | congruence s t =>
    intro sites b ok
    simp only [premiseAtUsing,isBase,Bool.false_eq_true,ite_false,stepEndpoints]
    cases moved : applyBindingsMoved? sites b (stepDepth sites (.congruence s t)) s with
    | none => rfl
    | some instantiated =>
      simp only [premise, stepEndpoints, moved, Option.toList_some, List.flatMap_singleton] at ok
      simp only [Option.toList_some, List.flatMap_singleton]
      rw [replay _ ok]
  | scopedStep p =>
    intro sites b ok
    simp only [premiseAtUsing,isBase,Bool.false_eq_true,ite_false,stepEndpoints]
    cases moved : applyBindingsMoved? sites b (stepDepth sites (.scopedStep p)) p.source with
    | none => rfl
    | some instantiated =>
      simp only [premise, stepEndpoints, moved, Option.toList_some, List.flatMap_singleton] at ok
      simp only [Option.toList_some, List.flatMap_singleton]
      rw [replay _ ok]
  | forAll coll param pr ih =>
    intro sites b ok
    cases get : b.lookup coll with
    | none => simp [premiseAtUsing,get]
    | some value =>
      cases value <;> simp [premiseAtUsing,get]
      case collection kind es rest =>
        cases rest with
        | some => rfl
        | none =>
          simp only [premise,get] at ok
          apply congrArg (List.map _)
          apply same_bodies
          intro e member
          exact ih _ _ (fun q found => ok q (List.mem_flatMap.mpr ⟨e,member,found⟩))

private theorem premises_replay {old new_ : RelationEnv} (l : LanguageDef.Source) (left right : Pattern → List (Witness × Pattern))
    (recur : Pattern → List Request) (replay : ∀ s, Agrees old new_ (recur s) → left s = right s)
    (sites : Pattern) (ps : List Premise) : ∀ b, Agrees old new_ (premises old l left recur sites b ps) →
      premisesAtUsing old l left sites b ps = premisesAtUsing new_ l right sites b ps := by
  induction ps with
  | nil => intros; rfl
  | cons p ps ih =>
    intro b ok
    have first := premise_replay l left right recur replay p sites b (fun q mem => ok q (List.mem_append_left _ mem))
    simp only [premisesAtUsing,←first]
    apply List.flatMap_congr
    intro entry available
    rw [ih _ (fun q mem => ok q (List.mem_append_right _ (List.mem_flatMap.mpr ⟨entry,available,mem⟩)))]

theorem replay {old new_ : RelationEnv} (l : LanguageDef.Source) (n : Nat) (s : Pattern)
    (same : Agrees old new_ (requests old l n s)) : stepsAt old l n s = stepsAt new_ l n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [stepsAt]
    apply List.flatMap_congr
    intro i mem
    cases get : l.rewrites[i]? with
    | none => rfl
    | some r =>
      apply List.flatMap_congr
      intro b matched
      apply congrArg (List.filterMap _)
      apply premises_replay l _ _ _ ih
      intro q seen
      apply same q
      apply List.mem_flatMap.mpr
      exact ⟨i,mem,by simpa only [get] using List.mem_flatMap.mpr ⟨b,matched,seen⟩⟩

end Mettapedia.GSLT.Compilation.EvaluationLookupTrace
