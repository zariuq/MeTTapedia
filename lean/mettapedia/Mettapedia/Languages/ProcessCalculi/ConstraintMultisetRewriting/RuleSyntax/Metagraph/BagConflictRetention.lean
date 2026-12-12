module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagConfluenceEdits
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GuardedOverlapCheck

/-! # Reusing a refuted fork after deleting rules
An actual nonjoinable fork can invalidate a smaller program without a
fresh search for common descendants, provided both branches can still
be taken. Their original rule identities need not be the same for the
bag endpoint observer. An extension gets no such negative shortcut. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagConfluenceEdits
open GroundBagConfluence BagJoinWitnesses _root_.Relation
open GuardedOverlapCheck (Fork peaks arms)
open Mettapedia.Logic.Relation (Confluent)
variable {A : Type} [DecidableEq A]
abbrev Plain (A : Type) := GroundBagConfluence.Rule A

structure Conflict (rs : List (Plain A)) where
  fork : Fork A
  leftStep : GroundBagConfluence.Step rs fork.entry fork.left
  rightStep : GroundBagConfluence.Step rs fork.entry fork.right
  apart : ¬ Join (ReflTransGen (GroundBagConfluence.Step rs)) fork.left fork.right

/-- Only an identified peak with a checked negative result at a sufficient
rank is recorded. Rejected rank and absence of a witness differ. -/
def discover (w : A → Nat) (rs : List (Plain A)) : Option (Conflict rs) :=
  if rank : decreasesBy w rs=true then
    match h : (peaks rs).find? (fun f => !(joinableBy w rs f.left f.right)) with
    | none => none
    | some f =>
      let split := arms (List.mem_of_find?_eq_some h)
      let rejected := List.find?_some (p:=fun f : Fork A => !(joinableBy w rs f.left f.right)) h
      some ⟨f,split.1,split.2,by
        intro j; have yes := (joinable_exact _ rank ..).mpr j
        simp [yes] at rejected⟩
  else none

theorem discover_exact (w : A → Nat) (rs : List (Plain A)) :
    (discover w rs).isSome=(decreasesBy w rs && !checkBy w rs) := by
  cases rank : decreasesBy w rs with
  | false => simp [discover,rank]
  | true =>
    have same : (discover w rs).isSome=((peaks rs).find? (fun f => !(joinableBy w rs f.left f.right))).isSome := by
      unfold discover; simp only [rank,↓reduceDIte]; split <;> rename_i eq <;> simp [eq]
    rw [same,Bool.eq_iff_iff]
    simp [List.find?_isSome,peaks,checkBy,rank,List.all_eq_true]

def Conflict.kept {old : List (Plain A)} (c : Conflict old) (now : List (Plain A)) :=
  let targets := next now c.fork.entry
  now.all old.contains && targets.contains c.fork.left && targets.contains c.fork.right

theorem kept_exact {old : List (Plain A)} (c : Conflict old) (now : List (Plain A)) :
    c.kept now=true ↔ now ⊆ old ∧ GroundBagConfluence.Step now c.fork.entry c.fork.left ∧
      GroundBagConfluence.Step now c.fork.entry c.fork.right := by
  simp [Conflict.kept,List.all_eq_true,List.subset_def,next_exact,and_assoc]

theorem still_conflicts {old now : List (Plain A)} (c : Conflict old) (checked : c.kept now=true) :
    ¬Confluent (GroundBagConfluence.Step now) := by
  obtain ⟨subset,left,right⟩ := (kept_exact ..).mp checked
  intro conf
  obtain ⟨t,l,r⟩ := conf _ _ _ (.single left) (.single right)
  have incl {x y : Bag A} (s : GroundBagConfluence.Step now x y) : GroundBagConfluence.Step old x y := by
    obtain ⟨rule,mem,rest,h,k⟩ := s; exact ⟨rule,subset mem,rest,h,k⟩
  exact c.apart ⟨t,ReflTransGen.mono (fun _ _ => incl) _ _ l,ReflTransGen.mono (fun _ _ => incl) _ _ r⟩

/-- A failed negative validation falls back to the ordinary positive
repair path. In particular removing a fork arm may restore confluence. -/
def recheck (w : A → Nat) (old now : List (Plain A)) (failed : Option (Conflict old)) (cache : List (Entry A)) :=
  if failed.any (fun c => c.kept now) then false else repair now w cache

theorem recheck_exact (w : A → Nat) (old now : List (Plain A)) (failed : Option (Conflict old)) (cache : List (Entry A)) :
    recheck w old now failed cache=checkBy w now := by
  unfold recheck; split
  · rename_i h
    cases failed with
    | none => contradiction
    | some c =>
      have checked : c.kept now=true := h
      cases yes : checkBy w now with
      | false => rfl
      | true => exact False.elim (still_conflicts c checked ((check_by_exact ..).mp yes).2)
  · exact repair_eq_full ..

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagConfluenceEdits
