module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedOpenAsk

/-!
# Provenance of the checked collection firings

At the two-field parent the first split determines the second. Enumerate
all legal allocations of the normalized members independently of the
constructor map. Then compare replay with the specific descendant of
each accepted source occurrence.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.EntryFirings

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open AuthoredStages AuthoredStages.Derived
open CollectionSelections (Pool Split splits)
open Descent (constant expansion identification OccurrenceMap)

variable {k : CollType}

namespace Row

variable (r : Row k)

def parent : Split :=
  if r.swap then ⟨{1},{0}⟩ else ⟨{0},{1}⟩

def descendant := (r.view.origins k).descend r.parent

def members := arrange k (match r.view with
  | .original => Cases.sourceMembers
  | .expand => Descent.expandedMembers
  | .identify => Descent.identifiedMembers)

/-- Spell each selected group in the bare core representation. -/
def group (p : Pool) :=
  CoreReduction.unwrap [("Items",k)] (Descent.holds (Descent.items k)
    (Cases.valueOf r.members) r.members.length p)

def enumerate (k : CollType) (n : Nat) : Finset Split :=
  match k with
  | .vec => (Finset.range (n+1)).image fun i =>
      ⟨((List.range n).take i).toFinset, ((List.range n).drop i).toFinset⟩
  | kind => splits kind (Finset.range n)

theorem enumerate_eq (kind : CollType) (n : Nat) :
    enumerate kind n = splits kind (Finset.range n) := by
  cases kind with
  | hashBag | hashSet => rfl
  | vec =>
    simp only [enumerate,splits,Finset.card_range]
    congr 1
    funext i
    simp [CollectionSelections.segment,CollectionSelections.positions,Finset.sort_range]

def allocations := enumerate k r.members.length

def replays := r.allocations.filter fun a => r.group a.picked = r.x ∧ r.group a.rest = r.y

def transported := r.replays.filter (· = r.descendant)

theorem present :
    r.descendant ∈ r.replays ∧ r.origins = [r.descendant.picked,r.descendant.rest] := by
  obtain ⟨v,b,h⟩ := r
  cases k <;> cases b <;> cases v <;> decide +kernel +revert

theorem exact_image : r.transported = {r.descendant} := by
  ext a
  simp only [transported,Finset.mem_filter,Finset.mem_singleton]
  exact ⟨And.right,fun eq => ⟨eq.symm ▸ r.present.1,eq⟩⟩

/-- An accepted placement fixes the precise child assignments of both
Observe and the inner match in Ask. The two firings use that assignment. -/
theorem carries (a : Split) (ha : a ∈ r.transported) :
    a = (r.view.origins k).descend r.parent ∧
    r.bindings = [("y",r.group a.rest),("x",r.group a.picked)] ∧
    StepValid .empty (language k) r.expose r.observe r.result ∧
    StepValid .empty (language k) r.call r.ask done (declaredBoundaryPolicy .empty (language k)) := by
  obtain ⟨seen,placed⟩ := Finset.mem_filter.mp ha
  obtain ⟨_,l,h⟩ := Finset.mem_filter.mp seen
  exact ⟨placed,by rw [l,h]; rfl,(checkStep_eq_some_iff _ _ _).mp (accepted r).1,cutGive r⟩

end Row

def choices (k : CollType) (v : View) : List (Row k) :=
  (orders k).attach.map fun h => ⟨v,h.val,h.property⟩

def counts (k : CollType) :=
  let rs := choices k .expand
  (rs.foldl (fun n r => n + r.transported.card) 0,rs.foldl (fun n r => n + r.replays.card) 0)

/-- Counts refer to origin-labelled matches. A rule witness alone
forgets which copy of A in the flattened bag supplied a binding. -/
theorem counts_per_entry :
    counts .hashBag = (2,4) ∧ counts .hashSet = (2,2) ∧ counts .vec = (1,1) := by
  decide +kernel

theorem five_seven :
    let sizes := [counts .hashBag,counts .hashSet,counts .vec]
    ((sizes.map Prod.fst).sum,(sizes.map Prod.snd).sum) = (5,7) := by
  obtain ⟨b,s,v⟩ := counts_per_entry
  rw [b,s,v]
  rfl

def bag : Row .hashBag := ⟨.expand,false,by decide⟩
def rival : Split := ⟨{1},{0,2}⟩

theorem negative :
    rival ∈ bag.replays ∧ rival ∉ bag.transported ∧
    Descent.empty.descend bag.parent ∉ bag.transported ∧
    Descent.rival.descend bag.parent ∉ bag.transported ∧
    Descent.originless.descend bag.parent ∉ bag.transported ∧
    checkStep .empty (language .hashBag) bag.call
      (.rule 4 bag.input [.premiseStep bag.source.give bag.subject bag.bindings bag.final]) =
      none := by
  decide +kernel

/-- Identification leaves two different bag origins for a single
program proof. With set membership the origins themselves coincide. -/
theorem origins :
    let b := choices .hashBag .identify
    let s := choices .hashSet .identify
    (b.map Row.descendant).toFinset.card = 2 ∧
    (s.map Row.descendant).toFinset.card = 1 ∧
    (b.map Row.result).toFinset.card = 1 ∧
    (b.map Row.bindings).toFinset.card = 1 := by
  decide +kernel

#print axioms Row.carries
#print axioms five_seven
#print axioms negative
#print axioms origins

end Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.EntryFirings
