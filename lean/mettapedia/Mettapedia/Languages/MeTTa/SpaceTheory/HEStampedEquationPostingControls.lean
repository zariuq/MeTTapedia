module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEStampedEquationCoverage
import all Mettapedia.Languages.MeTTa.SpaceTheory.HEStampedEquationCoverage
import all Mettapedia.Languages.MeTTa.SpaceTheory.HEStampedEquationPostings
import all Mettapedia.Languages.MeTTa.SpaceTheory.HEIndexedEmissionVisit
import all Mettapedia.Machines.Cursor.ProjectedStampedIndex
import all Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationEmission
import all Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationVisitCoverage
import all Mettapedia.Languages.MeTTa.HE.IndexedEquationFrontier
import all Mettapedia.Machines.Cursor.StampedSnapshotsIndex
import all Mettapedia.Languages.MeTTa.SpaceTheory.HEStampedEquationOrigins
import all Mettapedia.Languages.MeTTa.HE.EquationPostingCoverage
import all Mettapedia.Machines.Cursor.StampedSnapshots
import all Mettapedia.Util.StableCandidateWork
import all Mettapedia.Languages.MeTTa.SpaceTheory.HEAlignedEquationPublication
import all Mettapedia.Languages.MeTTa.HE.CheckedEquationFrontier
import all Mettapedia.Languages.MeTTa.HE.FirstSuccessSourceApplicability
import all Mettapedia.Util.StableCandidatePostings
import all Init.Data.Repr
/-!
# An old lookup and a fresh lookup share the same birth index

Retire a non-equation ahead of two equal declarations, then append a
new match. The old view keeps its original word and grant to use the
old slots. The fresh view needs the additional bucket occurrence and
uses its own lower ranks. A second edit replaces an equal declaration
at a new slot without reviving the original.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEStampedEquationPostings.Controls

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE
open Spec.Eval Spec.Eval.Steps
open Mettapedia.Machines.Cursor.StampedSnapshots
open Mettapedia.Machines.Cursor.StampedSnapshotsIndex (Index Valid)
open HEAddressedEquationBranch (Call)
open HEStampedEquationOrigins (Offer entries)
open HEStampedEquationCoverage (close ord)
open EquationVisits

def term (a : Atom) : Atom := .expression [.symbol "f",a]
def eqn (a : Atom) (body : String) : Atom :=
  .expression [.symbol "=",term a,.symbol body]
def exact_ : Atom := eqn (.symbol "a") "out"
def other : Atom := eqn (.symbol "b") "skip"
def wildcard : Atom := eqn (.var "x") "open"
def hash_ (k : IndexedEquationFrontier.Shape) : Fin 2 := if k.2.2 = "a" then 0 else 1

def s0 : Store Atom :=
  [Atom.symbol "unrelated",exact_,other,exact_,wildcard].foldl add empty
def original : Reader := start s0
def i0 : Index (Bucket 2) := prepare hash_ s0
def s1 : Store Atom := add (remove s0 0) exact_
def i1 : Index (Bucket 2) := afterBirth hash_ i0 exact_
def fresh : Reader := start s1
def s2 : Store Atom := add (remove s1 1) exact_
def i2 : Index (Bucket 2) := afterBirth hash_ i1 exact_
def newest : Reader := start s2

private theorem i1_valid : Valid (encode hash_ s1) i1 ∧ i1.coverage = s1.next :=
  birth_valid hash_ (remove s0 0) i0 (retire_valid hash_ s0 i0 (prepare_valid hash_ s0) 0)
    ((prepare_covered hash_ s0).trans (remove_next _ _).symm) exact_

private theorem i2_valid : Valid (encode hash_ s2) i2 ∧ i2.coverage = s2.next :=
  birth_valid hash_ (remove s1 1) i1 (retire_valid hash_ s1 i1 i1_valid.1 1)
    (i1_valid.2.trans (remove_next _ _).symm) exact_

def q : Atom := term (.symbol "a")
def call : Call := ⟨[],[],Entry.Value.ofAtom q,.symbol "Atom",Completed.Frame.empty,[]⟩
def key := IndexedEquationFrontier.queryKey hash_ q 8
def ids (s : Store Atom) (i : Index (Bucket 2)) (r : Reader) (k : Bucket 2) :=
  (HEStampedEquationPostings.query s i r k).map (List.map Prod.fst)

/-- The visible rank of slot 1 falls from 1 to 0, but its identity
does not change. An index that has not seen slot 5 is not caught up. -/
theorem one_index_two_views :
    ids s1 i0 original key = some [1,3,4] ∧
    ids s1 i0 fresh key = none ∧
    ids s1 i1 original key = some [1,3,4] ∧
    ids s1 i1 fresh key = some [1,3,4,5] ∧
    ids s1 i1 fresh (IndexedEquationFrontier.queryKey hash_ q 2) = some [1,2,3,4,5] ∧
    ord (entries s1 original) 1 = 1 ∧ ord (entries s1 fresh) 1 = 0 := by
  decide_cbv

/-- The equal declaration added at slot 6 does not impersonate slot 1.
Both reader projections are certified at the same later store. -/
theorem same_atom_new_slot :
    ids s2 i2 original key = some [1,3,4] ∧
    ids s2 i2 newest key = some [3,4,5,6] ∧
    i2.coverage = s2.next ∧ Valid (encode hash_ s2) i2 :=
  ⟨by decide_cbv,by decide_cbv,i2_valid.2,i2_valid.1⟩

def observed : Status Offer → Option (List (Nat × Nat))
  | .complete word => some (word.map (fun x => (x.1,x.2.slot)))
  | _ => none

/-- Old and fresh callers may each complete; the selected occurrence
identities pair with different ranks in their two original views.
A stale rank function refuses even when the visits themselves are right. -/
theorem actual_coverage_reads :
    observed (close s1 i1 original hash_ call [] 0 8 (ord (entries s1 original)) [1,3,4]) =
        some [(1,1),(3,3),(4,4)] ∧
    observed (close s1 i1 fresh hash_ call [] 0 8 (ord (entries s1 fresh)) [0,2,3,4]) =
        some [(0,1),(2,3),(3,4),(4,5)] ∧
    observed (close s1 i1 fresh hash_ call [] 0 8 (ord (entries s1 original)) [0,2,3,4]) = none ∧
    observed (close s1 i1 fresh hash_ call [] 0 8 (ord (entries s1 fresh)) [0,2,3]) = none := by
  decide_cbv

end Mettapedia.Languages.MeTTa.SpaceTheory.HEStampedEquationPostings.Controls
