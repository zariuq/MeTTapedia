module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagJoinSearch

/-! # Incremental confluence checks under catalogue edits
Use an old, independently validated joining witness when both of its
rule words remain available. On a miss search the *current* catalogue:
losing a witness does not mean losing joinability. A newly added rule
can also repair a previously unjoinable fork. The rank gate is separate. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagConfluenceEdits
open GroundBagConfluence BagJoinWitnesses Relation
open Mettapedia.Logic.Relation (Confluent)
variable {A : Type} [DecidableEq A]

structure Entry (A : Type) [DecidableEq A] where
  left : Bag A
  right : Bag A
  witness : Proof left right

def fetch (x y : Bag A) (e : Entry A) : Option (Proof x y) :=
  if hx : e.left=x then if hy : e.right=y then some (hx ▸ hy ▸ e.witness) else none else none

def refresh (w : A → Nat) (rs : List (Rule A)) (x y : Bag A) (cached : Option (Proof x y)) :=
  match cached with
  | none => search w rs x y
  | some p => if p.available rs then some p else search w rs x y

theorem refresh_available {w : A → Nat} {rs : List (Rule A)} {x y : Bag A} {cached : Option (Proof x y)} {p}
    (found : refresh w rs x y cached=some p) : p.available rs=true := by
  cases cached with
  | none => exact search_available found
  | some prev =>
    cases ok : prev.available rs with
    | false => exact search_available (by simpa [refresh,ok] using found)
    | true =>
      obtain rfl : prev=p := by simpa [refresh,ok] using found
      exact ok

theorem refresh_exact {w : A → Nat} {rs : List (Rule A)} (ranked : decreasesBy w rs=true) (x y : Bag A)
    (cached : Option (Proof x y)) : (refresh w rs x y cached).isSome=joinableBy w rs x y := by
  cases cached with
  | none => exact search_exact ..
  | some p =>
    cases used : p.available rs with
    | false => simpa [refresh,used] using search_exact w rs x y
    | true => simp [refresh,used,(joinable_exact _ ranked ..).mpr (retained p used)]

def peak (rs : List (Rule A)) (w : A → Nat) (cache : List (Entry A)) (u v : Rule A) :=
  let m := minimum u v
  let x := issue u m
  let y := issue v m
  refresh w rs x y (cache.findSome? (fetch x y))

def repair (rs : List (Rule A)) (w : A → Nat) (cache : List (Entry A)) :=
  decreasesBy w rs && rs.all fun u => rs.all fun v => (peak rs w cache u v).isSome

theorem repair_eq_full (rs : List (Rule A)) (w : A → Nat) (cache : List (Entry A)) :
    repair rs w cache=checkBy w rs := by
  cases h : decreasesBy w rs with
  | false => simp [repair,checkBy,h]
  | true => simp [repair,checkBy,h,peak,refresh_exact h]

theorem repair_exact (rs : List (Rule A)) (w : A → Nat) (cache : List (Entry A)) :
    repair rs w cache=true ↔ decreasesBy w rs=true ∧ Confluent (Step rs) := by
  rw [repair_eq_full,check_by_exact]

/-- Actually retain the successful witnesses, including newly discovered
ones. A failed sweep supplies no certificate for confluence. -/
def gather (rs : List (Rule A)) (w : A → Nat) (cache : List (Entry A)) : Option (List (Entry A)) :=
  if !decreasesBy w rs then none else
    (rs.flatMap (fun u => rs.map (u,·))).mapM fun (u,v) =>
      let m := minimum u v
      (peak rs w cache u v).map fun p => (⟨issue u m,issue v m,p⟩ : Entry A)

theorem mapM_available {B C : Type} (f : B → Option C) (xs : List B) :
    (xs.mapM f).isSome=xs.all (fun x => (f x).isSome) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : f a <;> cases t : xs.mapM f <;> simp [List.mapM_cons,h,t] at ih ⊢ <;> simp_all

theorem gather_passes (rs : List (Rule A)) (w : A → Nat) (cache : List (Entry A)) :
    (gather rs w cache).isSome=checkBy w rs := by
  rw [← repair_eq_full rs w cache]
  cases h : decreasesBy w rs <;> simp [gather,repair,h,mapM_available,List.all_flatMap,List.all_map,Function.comp_def]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagConfluenceEdits
