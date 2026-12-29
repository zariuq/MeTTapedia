module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleQuestions

/-!
# Addresses for all names that a comparison may mention

Publication itself uses one address per family. An open comparison
also needs the raw spellings of member and recursor names when an
argument is missing. A finite alphabet for the particular input
provides both kinds of address.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open Revision (Theory Grows)
open DeclarationOrder (Library)
open PublicDirectory (Book)
open CallerLevels (Registered Receives)
open ThreeFamilies (Symbol)
open Revision.Layout (Request)
open Revision.Core (Event result)
open Revision
open CanonicalFamilies (Group)
open MutualBranches (Graph canonical options)
open LeanDeclarations.Revised (Admits)
open _root_.Lean (Name)

namespace BranchSchedule

noncomputable section

open NameCoverage (Active)

variable {N : Type} {D : Index N} {f : Key → N} {xs : List Command} {es : List Entry} {n : Name}

def vocabulary (xs : List Command) := (published xs).flatMap exports ++ (keys xs).map owner

def Labels (D : Index N) (f : Key → N) (xs : List Command) :=
  (∀ k ∈ keys xs, D.refer (f k) = owner k) ∧
  (∀ n ∈ (published xs).flatMap exports, D.refer (D.route.raw n) = n)

theorem Labels.distinct (labels : Labels D f xs) : Distinct f xs := by
  intro i left j right eq
  have same := (labels.1 i left).symm.trans ((congrArg D.refer eq).trans (labels.1 j right))
  have witness : ∃ e, key e = j := by
    rcases List.mem_append.mp right with used | reserved
    · obtain ⟨e,_,atKey⟩ := List.mem_map.mp used
      exact ⟨e,atKey⟩
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp reserved
      exact ⟨.standard a,rfl⟩
  obtain ⟨e,rfl⟩ := witness
  exact exclusive (a := e) (same.symm ▸ included e)

namespace FiniteIndex

abbrev Alphabet (names : List Name) := Fin (names.length + 1)

def symbol (names : List Name) (n : Name) : Alphabet names :=
  ⟨names.idxOf n,Nat.lt_succ_of_le List.idxOf_le_length⟩

def refer (names : List Name) (i : Alphabet names) := names.getD i.val .anonymous

theorem assigned {names : List Name} (hit : n ∈ names) : refer names (symbol names n) = n := by
  change names.getD (names.idxOf n) .anonymous = n
  rw [List.getD_eq_getElem?_getD,List.getElem?_idxOf hit]
  rfl

def index (names : List Name) : Index (Alphabet names) :=
  initial ⟨symbol names,fun n => (symbol names n,0),symbol names natName,symbol names stringName⟩
    (refer names)

def keysAt (names : List Name) (k : Key) := symbol names (owner k)

theorem labels {names : List Name} (covered : vocabulary xs ⊆ names) :
    Labels (index names) (keysAt names) xs :=
  ⟨fun _ h => assigned (covered (List.mem_append_right _ (List.mem_map_of_mem h))),
    fun _ h => assigned (covered (List.mem_append_left _ h))⟩

end FiniteIndex

abbrev Alphabet (xs : List Command) := FiniteIndex.Alphabet (vocabulary xs)

def symbol (xs : List Command) (n : Name) : Alphabet xs := FiniteIndex.symbol (vocabulary xs) n

def refer (xs : List Command) (i : Alphabet xs) := FiniteIndex.refer (vocabulary xs) i

theorem assigned (hit : n ∈ vocabulary xs) : refer xs (symbol xs n) = n :=
  FiniteIndex.assigned hit

def alphabet_index (xs : List Command) : Index (Alphabet xs) :=
  FiniteIndex.index (vocabulary xs)

def addressesOf (xs : List Command) (k : Key) := FiniteIndex.keysAt (vocabulary xs) k

theorem labels (xs : List Command) : Labels (alphabet_index xs) (addressesOf xs) xs :=
  FiniteIndex.labels (List.Subset.refl _)

theorem mentioned (large : Bool) (good : ordered [] xs = true) (known : Active (finalTheory large xs) n) :
    n ∈ (published xs).flatMap exports := by
  obtain ⟨ci,visible,_⟩ := known
  obtain ⟨e,used,member,label⟩ := lookup_source good large visible
  refine List.mem_flatMap.mpr ⟨e,used,?_⟩
  rw [← exported large .empty]
  exact List.mem_map.mpr ⟨ci,member,label⟩

variable [DecidableEq N]

theorem same_names (large : Bool) (assigned : ∀ e ∈ es, D.refer (f (key e)) = owner (key e)) :
    (table f large es D).refer = D.refer := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    funext a
    by_cases atKey : a = f (key e)
    · subst a
      rw [assigned e List.mem_cons_self]
      change (if f (key e) = f (key e) then card large e else (table f large es D).cards _).name = _
      rw [ite_eq_left rfl,primary]
    · have remain := congrFun (ih (fun _ m => assigned _ (.tail _ m))) a
      change (if a = f (key e) then card large e else (table f large es D).cards a).name = _
      rw [ite_eq_right atKey]
      exact remain

theorem same_raw (large : Bool) (assigned : ∀ e ∈ es, D.refer (f (key e)) = owner (key e))
    (named : D.refer (D.route.raw n) = n) :
    D.refer ((table f large es D).route.raw n) = n := by
  induction es with
  | nil => exact named
  | cons e es ih =>
    change D.refer (if n = owner (key e) then f (key e) else (table f large es D).route.raw n) = n
    split
    · exact (assigned e List.mem_cons_self).trans (Eq.symm (by assumption))
    · exact ih (fun _ m => assigned _ (.tail _ m))

theorem Labels.final (labels : Labels D f xs) (large : Bool) (good : ordered [] xs = true)
    (known : Active (finalTheory large xs) n) :
    DeclaringNames.Assigned (directory f large xs D).route.raw (directory f large xs D).refer n := by
  have assigned : ∀ e ∈ published xs, D.refer (f (key e)) = owner (key e) :=
    fun e h => labels.1 _ (List.mem_append_left _ (List.mem_map_of_mem h))
  rw [DeclaringNames.Assigned,directory,same_names large assigned]
  exact same_raw large assigned (labels.2 _ (mentioned large good known))

theorem Labels.separates (labels : Labels D f xs) (large : Bool) (good : ordered [] xs = true)
    (M : Places N) (U : Nat) :
    let root := (directory f large xs D).book.scope M U
    let P := Active (finalTheory large xs)
    ScopeReflection.Separates U P P root root := by
  let R := directory f large xs D
  have law := (IssuedDirectory.share R.owners R.route R.route).separates M U
  have use := fun {n} => labels.final (n := n) large good
  exact ⟨law.left,law.right,law.slot,law.level,
    fun _ _ _ _ x y => law.name _ _ _ _ (use x) (use y),
    fun _ _ x y => law.record _ _ (use x) (use y),law.data⟩

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
