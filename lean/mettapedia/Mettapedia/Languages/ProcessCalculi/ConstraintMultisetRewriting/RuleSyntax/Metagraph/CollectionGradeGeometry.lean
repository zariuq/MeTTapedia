module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionMovement
public import Mathlib.Data.List.InsertIdx

/-!
# Member positions before and after a selected move

The annotation keys are the existing slot and class identifiers.
Surviving slots are renumbered; surviving set keys keep their
canonical class. All lookups below refer to the unweighted
collection operation and do not depend on an annotation being nonzero.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionGradeGeometry

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (canon)
open CollectionMovement

def memberAt : Pattern → MemberId → Option Pattern
  | .collection .hashSet xs none,.memberClass q =>
      if q ∈ xs.map canon then some q else none
  | .collection k xs none,.slot i => if k = .hashSet then none else xs[i]?
  | _,_ => none

def afterTake (spent i : MemberId) : MemberId :=
  match spent,i with
  | .slot gap,.slot n => .slot (if n < gap then n else n-1)
  | _,_ => i

def afterPlace (where_ : Placement) (i : MemberId) : MemberId :=
  match where_,i with
  | .member,.slot n => .slot (n+1)
  | .gap gap,.slot n => .slot (if n < gap then n else n+1)
  | _,_ => i

def incoming (p : Pattern) (where_ : Placement) (value : Pattern) : MemberId :=
  match p,where_ with
  | .collection .hashSet _ none,.member => .memberClass (canon value)
  | _,.gap i => .slot i
  | _,.member => .slot 0

private theorem dropped_slot (l r : List Pattern) (v : Pattern) (n : Nat) (ne : n ≠ l.length) :
    (l++r)[if n < l.length then n else n-1]? = (l++v::r)[n]? := by
  have erased : (l++v::r).eraseIdx l.length = l++r := by
    rw [List.eraseIdx_append_of_length_le (Nat.le_refl l.length)]
    simp
  rw [← erased]
  by_cases lt : n < l.length
  · rw [ite_eq_left lt,List.getElem?_eraseIdx_of_lt lt]
  · have le : l.length ≤ n-1 := by omega
    rw [ite_eq_right lt,List.getElem?_eraseIdx_of_ge le,show n-1+1 = n by omega]

/-- Every surviving key still denotes exactly the member it did
before the take, including when equal values occupy different slots. -/
theorem taken_survivor {p : Pattern} {pick : Pick} (shape : Taken p pick)
    (key : MemberId) (kept : key ≠ pick.origin) (live : (memberAt p key).isSome = true) :
    memberAt pick.remaining (afterTake pick.origin key) = memberAt p key := by
  cases shape with
  | slot k neq l r v =>
    cases key with
    | slot j =>
      have ne : j ≠ l.length := fun eq => kept (congrArg MemberId.slot eq)
      simpa only [memberAt,afterTake,ite_eq_right neq] using dropped_slot l r v j ne
    | memberClass a => cases k <;> simp_all [memberAt]
  | «class» xs ys v removed =>
    cases key with
    | slot j => simp [memberAt] at live
    | memberClass q =>
      have old : q ∈ xs.map canon := by simpa [memberAt,Option.isSome_iff_exists] using live
      obtain ⟨x,hit,canonical⟩ := List.mem_map.mp old
      have survives : SetMemberEdits.has ys x := (SetMemberEdits.eraseClass_membership removed x).mpr
        ⟨List.mem_map.mpr ⟨x,hit,rfl⟩,fun eq => kept (congrArg MemberId.memberClass (canonical.symm.trans eq))⟩
      have after : q ∈ ys.map canon := canonical ▸ survives
      simp [memberAt,afterTake,old,after]

theorem taken_at_key {p : Pattern} {pick : Pick} (shape : Taken p pick) :
    memberAt p pick.origin = some pick.value := by
  cases shape with
  | slot k neq l r v =>
    simp [memberAt,neq]
  | «class» xs _ v removed =>
    have present := (SetMemberEdits.eraseClass_present xs v).mp (by simp [removed])
    simp [memberAt,SetMemberEdits.has] at present ⊢
    exact present

private theorem insert_between (xs : List Pattern) (i : Nat) (v : Pattern) (bound : i ≤ xs.length) :
    xs.take i ++ v::xs.drop i = xs.insertIdx i v := by
  induction xs generalizing i with
  | nil => cases i <;> simp_all
  | cons a xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have le : i ≤ xs.length := by simpa using bound
      simp [List.insertIdx,ih i le]

theorem place_vector_at (xs : List Pattern) (i : Nat) (v : Pattern) (gap : i ≤ xs.length) :
    place (.collection .vec xs none) (.gap i) v =
      some (.collection .vec (xs.insertIdx i v) none) := by
  simp [place, gap, insert_between xs i v gap]

/-- A readout of the ordinary placement operation. Vector payload
positions are tied to the already checked gap. -/
inductive Added : Pattern → Placement → Pattern → Pattern → Prop where
  | bag (xs : List Pattern) (v : Pattern) :
      Added (.collection .hashBag xs none) .member v (.collection .hashBag (v::xs) none)
  | vec (xs : List Pattern) (i : Nat) (v : Pattern) (bound : i ≤ xs.length) :
      Added (.collection .vec xs none) (.gap i) v (.collection .vec (xs.insertIdx i v) none)
  | class (xs : List Pattern) (v : Pattern) :
      Added (.collection .hashSet xs none) .member v (.collection .hashSet (SetMemberEdits.adjoin xs v) none)

theorem placed_shape {p : Pattern} {where_ : Placement} {v next : Pattern} (yes : place p where_ v = some next) :
    Added p where_ v next := by
  cases p <;> try cases yes
  case collection k xs rest =>
    cases rest <;> cases k <;> cases where_ <;> simp [place] at yes
    · obtain ⟨bound,rfl⟩ := yes
      rw [insert_between _ _ _ bound]
      exact .vec _ _ _ bound
    · obtain rfl := yes
      exact .bag _ _
    · obtain rfl := yes
      exact .class _ _

theorem added_survivor {p next : Pattern} {where_ : Placement} {v : Pattern}
    (shape : Added p where_ v next) (i : MemberId) (live : (memberAt p i).isSome = true) :
    memberAt next (afterPlace where_ i) = memberAt p i := by
  cases shape with
  | bag xs v =>
    cases i with
    | slot n => rfl
    | memberClass q => cases live
  | vec xs gap v bound =>
    cases i with
    | slot n =>
      by_cases lt : n < gap
      · simpa [memberAt,afterPlace,lt] using
          (List.getElem?_insertIdx_of_lt (l:=xs) (x:=v) lt)
      · have less : gap < n+1 := by omega
        simpa [memberAt,afterPlace,lt] using
          (List.getElem?_insertIdx_of_gt (l:=xs) (x:=v) less)
    | memberClass q => cases live
  | «class» xs v =>
    cases i with
    | slot n => cases live
    | memberClass q =>
      have old : q ∈ xs.map canon := by simpa [memberAt,Option.isSome_iff_exists] using live
      obtain ⟨x,hit,canonical⟩ := List.mem_map.mp old
      have retained := (SetMemberEdits.adjoin_membership xs v x).mpr (.inr (List.mem_map.mpr ⟨x,hit,rfl⟩))
      have after : q ∈ (SetMemberEdits.adjoin xs v).map canon := canonical ▸ retained
      simp [memberAt,afterPlace,old,after]

theorem added_at_key {p next : Pattern} {where_ : Placement} {v : Pattern}
    (shape : Added p where_ v next) : (memberAt next (incoming p where_ v)).isSome = true := by
  cases shape with
  | bag xs v => rfl
  | vec xs n v bound => simp [memberAt,incoming,List.getElem?_insertIdx_self,bound]
  | «class» xs v =>
    have present := (SetMemberEdits.adjoin_membership xs v v).mpr (.inl rfl)
    simp [memberAt,incoming,SetMemberEdits.has] at present ⊢
    exact present

/-- Removing the spent key makes the slot renumbering injective. -/
theorem afterTake_injOn (spent : MemberId) :
    Set.InjOn (afterTake spent) {i | i ≠ spent} := by
  intro i hi j hj equal
  cases spent with
  | memberClass _ => exact equal
  | slot gap =>
    cases i <;> cases j <;> simp [afterTake] at equal ⊢
    · rename_i a b
      have ha : a ≠ gap := fun same => hi (congrArg MemberId.slot same)
      have hb : b ≠ gap := fun same => hj (congrArg MemberId.slot same)
      split at equal <;> split at equal <;> omega
    · exact equal

theorem afterPlace_injective (where_ : Placement) : Function.Injective (afterPlace where_) := by
  intro i j equal
  cases where_ <;> cases i <;> cases j <;> simp [afterPlace] at equal ⊢
  all_goals first | exact equal | (split at equal <;> split at equal <;> omega)

/-- The receiving key reads the delivered value; a set reads its
canonical class representative, not the incoming spelling. -/
def incomingValue (p : Pattern) (where_ : Placement) (value : Pattern) : Pattern :=
  match p,where_ with
  | .collection .hashSet _ none,.member => canon value
  | _,_ => value

theorem incoming_read {p next : Pattern} {where_ : Placement} {v : Pattern}
    (shape : Added p where_ v next) :
    memberAt next (incoming p where_ v) = some (incomingValue p where_ v) := by
  cases shape with
  | bag xs v => rfl
  | vec xs i v bound => simp [memberAt,incoming,incomingValue,List.getElem?_insertIdx_self,bound]
  | «class» xs v =>
    have present := (SetMemberEdits.adjoin_membership xs v v).mpr (.inl rfl)
    simp only [SetMemberEdits.has] at present
    simp [memberAt,incoming,incomingValue,present]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionGradeGeometry
