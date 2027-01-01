module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.SnapshotSteps
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.MatchIdentity
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Maximal

/-!
# Comparing physical choices with every admitted bag of the program

A finite catalogue can represent all solver matches at a cut. Two
representations of a key must select the same physical resources.
The identity can distinguish more than the default ordered key, for
example several successful projections of the same selected row.

An admissible representation cannot hide a larger solution. Every
jointly admitted bag maps to a feasible set of catalogue keys and
every nonempty feasible set is realized by a jointly admitted bag.
The correspondence concerns choices. To identify two published
payloads one needs their own agreement, or agreement up to the
relevant renaming of fresh names.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Cut

open OneFrame (Terms frames ext)
open Mettapedia.Machines.Cursor.JointChoices (Plan)

universe u v w z

variable {T : Type u} {S : Type v} {O : Type w} [DecidableEq O]
    {A : SubstitutionAction T S} {P : Program (Terms T)}
    {s : State (Terms T) O} {identity : MatchIdentity O (ext A) P}
    [DecidableEq identity.Key] {atKey : identity.Key → OneMember A O P}
    {ids : List identity.Key}

structure Complete (s : State (Terms T) O) (identity : MatchIdentity O (ext A) P)
    [DecidableEq identity.Key] (atKey : identity.Key → OneMember A O P)
    (ids : List identity.Key) : Prop extends Catalogue s atKey ids where
  names : ∀ i ∈ ids, identity.key (atKey i).firing = i
  covers : ∀ f : Firing O (ext A) P s.frame, f.Admits (frames A) s → identity.key f ∈ ids
  taken : ∀ f : Firing O (ext A) P s.frame, f.Admits (frames A) s →
    takes atKey (identity.key f) = f.selection.taken
  read : ∀ f : Firing O (ext A) P s.frame, f.Admits (frames A) s →
    reads atKey (identity.key f) = f.selection.read

def selection (atKey : identity.Key → OneMember A O P) (ids : List identity.Key)
    (t : Finset identity.Key) :=
  bagOf A ((chosen ids t).map atKey)

omit [DecidableEq O] [DecidableEq identity.Key] in
theorem recover_keys {xs : List identity.Key}
    (names : ∀ i ∈ xs, identity.key (atKey i).firing = i) :
    (bagOf A (xs.map atKey)).keysBy identity = xs := by
  change (xs.map atKey).map (fun m : OneMember A O P => identity.key m.firing) = xs
  rw [List.map_map]
  exact (List.map_congr_left (g := id) names).trans (List.map_id _)

theorem Complete.names_of {t : Finset identity.Key} (c : Complete s identity atKey ids) :
    (selection (identity := identity) atKey ids t).keysBy identity = chosen ids t := by
  exact recover_keys (identity := identity) (atKey := atKey) (xs := chosen ids t)
    (fun i hi => c.names i (List.mem_filter.mp hi).1)

theorem Complete.distinct_selection {t : Finset identity.Key} (c : Complete s identity atKey ids) :
    (selection (identity := identity) atKey ids t).DistinctBy identity := by
  rw [Bag.DistinctBy,c.names_of]
  exact c.distinct.filter _

/-- This includes bags named with openings other than those used in
the catalogue. Their guards are still projections of joint solutions. -/
theorem Complete.subset {l : List (OneMember A O P)} (c : Complete s identity atKey ids)
    (bag : (bagOf A l).Admits (frames A) s) :
    ((bagOf A l).keysBy identity).toFinset ⊆ ids.toFinset ∧
    (plan atKey).Feasible ((bagOf A l).keysBy identity).toFinset := by
  classical
  have one (m : OneMember A O P) (inside : m ∈ l) : m.firing.Admits (frames A) s :=
    Bag.admits_member (frames A) (fun _ _ => ⟨A.identity⟩) (local_guards A c.fixed bag) inside
  constructor
  · intro i mem
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
    exact List.mem_toFinset.mpr (c.covers _ (one m hm))
  · intro i hi j hj ne
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
    have distinct : m ≠ r := by rintro rfl; exact ne rfl
    have low := feasible (store := s.present) (ids := l) (id : OneMember A O P → OneMember A O P)
      (by rw [List.map_id];exact bag.1.2.1) (by rw [List.map_id];exact bag.2.1)
    have fit := low m (List.mem_toFinset.mpr hm) r (List.mem_toFinset.mpr hr) distinct
    refine ⟨ne,?_⟩
    rw [c.taken _ (one m hm),c.taken _ (one r hr),c.read _ (one m hm),c.read _ (one r hr)]
    exact fit.2

theorem Complete.every (c : Complete s identity atKey ids) (active : ids ≠ [])
    (ok : (plan atKey).Feasible ids.toFinset) :
    (bagOf A (ids.map atKey)).AdmitsEveryBy (frames A) s identity (fun k => k ∈ ids) := by
  have admitted := (admitted_iff atKey c.fixed active c.distinct c.fresh c.allocated).mpr
    ⟨c.accepted,ok⟩
  have same : (bagOf A (ids.map atKey)).keysBy identity = ids := by
    exact recover_keys c.names
  refine ⟨local_guards A c.fixed admitted,?_,?_,?_⟩
  · rw [same];exact fun _ h => h
  · rw [Bag.DistinctBy,same];exact c.distinct
  · intro f _ accepted
    rw [same];exact c.covers _ accepted

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Cut
