module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleEntries

/-!
# The order test for the standard groups

Only the quotient and the three assumptions refer to earlier
entries. The order test uses these four dependency lists and the
freshness of each publication. A question may revisit an assumption
without publishing a new record.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open LibraryRenaming (Scoped)
open StandardDirectory (Statement References)
open Articles (publishing)
open OriginalArticle (Steps)
open MixedArticleAgreement (Action)
open CanonicalFamilies (Group)

namespace CanonicalSchedule

noncomputable section

def dependencies : Item → List Item
  | .quotient => [.equality]
  | .propositions => [.equality,.equivalence]
  | .classes => [.equality,.quotient]
  | .choice => [.existence]
  | _ => []

def available (past : List Item) (i : Item) := (dependencies i).all past.contains

inductive Command
  | publish (item : Item)
  | ask (item : Item) (role : item ∈ ([.propositions,.classes,.choice] : List Item))

def ordered : List Item → List Command → Bool
  | _,[] => true
  | past,.publish i :: rest => !past.contains i && available past i && ordered (i::past) rest
  | past,.ask i _ :: rest => available past i && ordered past rest

def actions (large : Bool) : List Command → List Action
  | [] => []
  | .publish i :: rest => .publish (event large i) :: actions large rest
  | .ask i _ :: rest => .ask (event large i) :: actions large rest

variable {N : Type}

def article [DecidableEq N] (f : Item → N) (large : Bool) : List Command → Steps N .open
  | [] => []
  | .publish i :: rest => .publish (f i) (line f large i) :: article f large rest
  | .ask i _ :: rest => .require (line f large i) :: article f large rest

variable {f : Item → N} {i : Item} {past : List Item}

theorem address (one : Function.Injective f) : f i ∈ past.map f ↔ i ∈ past := by
  constructor
  · intro found
    obtain ⟨j,mem,same⟩ := List.mem_map.mp found
    exact one same ▸ mem
  · exact List.mem_map_of_mem

variable [DecidableEq N]

theorem closed (f : Item → N) (old : List N) (g : Group) :
    Scoped .open old (NameTransport.move (alphabet f) g.line) := by
  apply LibraryRenaming.scope (p := .open) (past := [])
  · intro _ _
    cases g <;> rfl
  · intro _ absent; cases absent

theorem in_scope {old : List N} (present : ∀ i, f i ∈ old ↔ i ∈ past)
    (large : Bool) (i : Item) :
    Scoped .open old (line f large i) ↔ available past i = true := by
  cases i with
  | equality => exact iff_of_true (closed f old .equality) rfl
  | equivalence => exact iff_of_true (closed f old .iff) rfl
  | existence => exact iff_of_true (closed f old .existence) rfl
  | natural => exact iff_of_true (closed f old (numbers large)) rfl
  | quotient =>
    refine (StandardDirectory.quotient_scope (f := alphabet f) .open).trans ?_
    change f .equality ∈ old ↔ _
    simp [available,dependencies,present]
  | propositions =>
    refine (Statement.scope (f := alphabet f) .propositions .open).trans ?_
    simp only [available,dependencies,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,
      List.contains_iff_mem]
    constructor
    · intro seen
      cases seen with
      | propositions a b => exact ⟨(present _).mp a,(present _).mp b⟩
    · exact fun ⟨a,b⟩ => .propositions ((present _).mpr a) ((present _).mpr b)
  | classes =>
    refine (Statement.scope (f := alphabet f) .classes .open).trans ?_
    simp only [available,dependencies,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,
      List.contains_iff_mem]
    constructor
    · intro seen
      cases seen with
      | classes a b => exact ⟨(present _).mp a,(present _).mp b⟩
    · exact fun ⟨a,b⟩ => .classes ((present _).mpr a) ((present _).mpr b)
  | choice =>
    refine (Statement.scope (f := alphabet f) .choice .open).trans ?_
    simp only [available,dependencies,List.all_cons,List.all_nil,Bool.and_true,List.contains_iff_mem]
    constructor
    · intro seen
      cases seen with
      | choice m => exact (present _).mp m
    · exact fun m => .choice ((present _).mpr m)

/-- Earlier unrelated publications do not affect the dependency test.
Only the addresses of the eight topics are observed. -/
theorem scope_at (one : Function.Injective f) (large : Bool) {old : List N}
    (present : ∀ i, f i ∈ old ↔ i ∈ past) (xs : List Command) :
    (publishing N .open).Scoped old (article f large xs) ↔ ordered past xs = true := by
  induction xs generalizing past old with
  | nil => exact iff_of_true trivial rfl
  | cons cmd rest ih =>
    cases cmd with
    | publish i =>
      have added (j : Item) : f j ∈ f i :: old ↔ j ∈ i :: past := by
        rw [List.mem_cons,List.mem_cons,one.eq_iff,present]
      change (f i ∉ old ∧ Scoped .open old (line f large i)) ∧
        (publishing N .open).Scoped (f i :: old) (article f large rest) ↔ _
      simp only [present,in_scope present,ih added,ordered,Bool.and_eq_true,Bool.not_eq_true',
        ← Bool.not_eq_true,List.contains_iff_mem]
    | ask i role =>
      change Scoped .open old (line f large i) ∧
        (publishing N .open).Scoped old (article f large rest) ↔ _
      rw [in_scope present,ih present,ordered,Bool.and_eq_true]

theorem scope_iff (one : Function.Injective f) (large : Bool) (past : List Item) (xs : List Command) :
    (publishing N .open).Scoped (past.map f) (article f large xs) ↔ ordered past xs = true :=
  scope_at one large (fun _ => address one) xs

end
end CanonicalSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
