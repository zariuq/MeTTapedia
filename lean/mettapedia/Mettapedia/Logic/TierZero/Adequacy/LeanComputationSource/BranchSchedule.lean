module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.BranchSeparation

/-!
# Scheduling mutual indexed groups among standard declarations

A public address belongs either to a standard topic or to one
branching group. The graph stored at an address is independent of
its key. Giving the same key a different graph cannot circumvent
the freshness condition. Unpublished role questions can be repeated.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Revision.Core (Event)
open _root_.Lean (Name)
open MutualBranches (Graph)
open CanonicalSchedule (Item)
open ThreeFamilies (Symbol)
open MixedArticleAgreement (Action publications)
open OriginalArticle (Steps)
open LeanDeclarations.Revised (records)

namespace BranchSchedule

noncomputable section

abbrev Key := Item ⊕ Nat

inductive Entry
  | standard (item : Item)
  | family (g : Graph)

def key : Entry → Key
  | .standard i => .inl i
  | .family g => .inr g.key

def owner : Key → Name
  | .inl i => CanonicalSchedule.owner i
  | .inr k => MutualBranches.vertex k 0

def exports : Entry → List Name
  | .standard i => CanonicalSchedule.exports i
  | .family g => MutualBranches.names g

def event (large : Bool) : Entry → Event
  | .standard i => CanonicalSchedule.event large i
  | .family g => MutualBranches.event g

theorem exported (large : Bool) (t : Theory) (e : Entry) :
    (records t (event large e)).map ConstInfo.name = exports e := by
  cases e with
  | standard i => exact CanonicalSchedule.exported large t i
  | family g => exact MutualBranches.exported_names g t

theorem included (e : Entry) : owner (key e) ∈ exports e := by
  cases e with
  | standard i => exact CanonicalSchedule.included i
  | family g => exact MutualBranches.included g

theorem distinct (e : Entry) : (exports e).Nodup := by
  cases e with
  | standard i => exact CanonicalSchedule.distinct i
  | family g => exact MutualBranches.distinct g.key g.size

theorem apart {a b : Entry} (ne : key a ≠ key b) : List.Disjoint (exports a) (exports b) := by
  cases a <;> cases b with
  | standard i =>
    first
    | exact CanonicalSchedule.apart _ _ (fun h => ne (congrArg Sum.inl h))
    | exact MutualBranches.separate _ i
  | family g =>
    first
    | exact List.Disjoint.symm (MutualBranches.separate g _)
    | exact MutualBranches.disjoint.mpr (fun h => ne (congrArg Sum.inr h))

theorem exclusive {a : Entry} {k : Key} (seen : owner k ∈ exports a) : k = key a := by
  cases k with
  | inl i =>
    by_contra ne
    exact apart (a := .standard i) ne (CanonicalSchedule.included i) seen
  | inr n =>
    cases a with
    | standard i => cases (show some n = none from MutualBranches.no_key (i := i) seen)
    | family g =>
      have same : some n = some g.key := MutualBranches.recognized (g := g) seen
      exact congrArg Sum.inr (Option.some.inj same)

inductive Command
  | publish (entry : Entry)
  | ask (item : Item) (role : item ∈ ([.propositions,.classes,.choice] : List Item))

def standards : List Key → List Item
  | [] => []
  | .inl i :: rest => i :: standards rest
  | .inr _ :: rest => standards rest

theorem present (i : Item) (past : List Key) : i ∈ standards past ↔ Sum.inl i ∈ past := by
  induction past with
  | nil => simp [standards]
  | cons k ks ih => cases k <;> simp [standards,ih]

def available (past : List Key) : Entry → Bool
  | .standard i => CanonicalSchedule.available (standards past) i
  | .family _ => true

def ordered : List Key → List Command → Bool
  | _,[] => true
  | past,.publish e :: rest => !past.contains (key e) && available past e && ordered (key e::past) rest
  | past,.ask i _ :: rest => available past (.standard i) && ordered past rest

def actions (large : Bool) : List Command → List Action
  | [] => []
  | .publish e :: rest => .publish (event large e) :: actions large rest
  | .ask i _ :: rest => .ask (CanonicalSchedule.event large i) :: actions large rest

def published : List Command → List Entry
  | [] => []
  | .publish e :: rest => e :: published rest
  | .ask _ _ :: rest => published rest

theorem issued (large : Bool) (xs : List Command) :
    publications (actions large xs) = (published xs).map (event large) := by
  induction xs with
  | nil => rfl
  | cons c _ ih =>
    cases c with
    | publish e => exact congrArg (List.cons (event large e)) ih
    | ask => exact ih

variable {N : Type}

def usual (f : Key → N) (i : Item) := f (.inl i)

def alphabet (f : Key → N) := CanonicalSchedule.alphabet (usual f)

def line (f : Key → N) (large : Bool) : Entry → Files.Says N
  | .standard i => CanonicalSchedule.line (usual f) large i
  | .family g => NameTransport.move (alphabet f) (MutualBranches.statement g)

def article [DecidableEq N] (f : Key → N) (large : Bool) : List Command → Steps N .open
  | [] => []
  | .publish e :: rest => .publish (f (key e)) (line f large e) :: article f large rest
  | .ask i _ :: rest => .require (line f large (.standard i)) :: article f large rest

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
