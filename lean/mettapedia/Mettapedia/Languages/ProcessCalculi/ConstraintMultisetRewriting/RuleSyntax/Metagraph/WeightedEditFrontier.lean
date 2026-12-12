module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedEditRepair
public import Mettapedia.Util.ListBuckets

/-! # Forward propagation of the weighted edit mask

The semantic check looks backwards. This implementation prepares postings
from read atoms to output atoms once, then looks up only the previous
frontier. Repeated read/output ports may repeat postings; the *mask* is
a set. Firing contributions themselves still use multisets. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedEdits.Repair.Frontier
open Mettapedia.GSLT.Causality.ResourceInteraction Mettapedia.Util.ListBuckets
variable {R : Type} {K : Type*} [LinearOrder R] [CommSemiring K] [DecidableEq K]
variable (S : System R) (rules : List S.Entry) (coeff : S.Entry → Change K)

def arcs : List (R × R) := rules.flatMap fun e =>
  if coeff e = 0 then [] else (S.read e.2).sort.flatMap fun a =>
    (S.produce e.2).sort.map fun r => (a,r)

theorem arc_mem (a r : R) :
    (a,r) ∈ arcs S rules coeff ↔
      ∃ e ∈ rules, coeff e ≠ 0 ∧ a ∈ S.read e.2 ∧ r ∈ S.produce e.2 := by
  simp only [arcs,List.mem_flatMap]
  apply exists_congr; intro e
  apply and_congr_right; intro _
  by_cases z : coeff e = 0 <;> simp [z,List.mem_flatMap,List.mem_map]

def changedHeads : Finset R := rules.foldr (fun e heads =>
  if changed (coeff e) then (S.produce e.2).toFinset ∪ heads else heads) ∅

theorem head_mem (r : R) : r ∈ changedHeads S rules coeff ↔
    ∃ e ∈ rules, r ∈ S.produce e.2 ∧ changed (coeff e) = true := by
  induction rules with
  | nil => simp [changedHeads]
  | cons e es ih =>
    change r ∈ (if changed (coeff e) then _ ∪ changedHeads S es coeff else changedHeads S es coeff) ↔ _
    cases h : changed (coeff e) <;> simp [h,ih]

variable {width : Nat}
abbrev Postings (R : Type) := Array (List (R × R))
def bucket (key : R → Fin width) (t : Postings R) (a : R) := (t[(key a).val]?).getD []
def prepare (key : R → Fin width) (edges : List (R × R)) :=
  build (fun e : R × R => (key e.1).val) width edges
def targets (key : R → Fin width) (t : Postings R) (a : R) :=
  ((bucket key t a).filterMap fun e => if e.1=a then some e.2 else none).toFinset

theorem targets_mem (key : R → Fin width) (edges : List (R × R)) (a r : R) :
    r ∈ targets key (prepare key edges) a ↔ (a,r) ∈ edges := by
  simp only [targets,bucket,prepare,build_eq,Array.getElem?_ofFn,(key a).isLt,dite_true,
    Option.getD_some,List.mem_toFinset,List.mem_filterMap,List.mem_filter]
  constructor
  · rintro ⟨⟨b,v⟩,⟨mem,_⟩,h⟩
    by_cases same : b=a
    · subst b; simpa using (by simpa using h : v=r) ▸ mem
    · simp [same] at h
  · intro mem; exact ⟨(a,r),⟨mem,by simp⟩,by simp⟩

def advance (key : R → Fin width) (t : Postings R) (base prev : Finset R) : Finset R :=
  base ∪ prev.biUnion (targets key t)

def propagate (key : R → Fin width) (t : Postings R) (base : Finset R) : Nat → Finset R
  | 0 => ∅
  | n+1 => advance key t base (propagate key t base n)

/-- The supplied seed inventory describes only the edit's finite support.
No cached answer or claim about the final frontier is a premise. -/
theorem exactly_dirty (seed : R → Change K) (seeds : Finset R)
    (edits : ∀ r, r ∈ seeds ↔ changed (seed r) = true) (key : R → Fin width)
    (n : Nat) (r : R) :
    r ∈ propagate key (prepare key (arcs S rules coeff)) (seeds ∪ changedHeads S rules coeff) n ↔
      dirty S rules seed coeff n r = true := by
  induction n generalizing r with
  | zero => simp [propagate,dirty]
  | succ n ih =>
    simp only [propagate,advance,Finset.mem_union,Finset.mem_biUnion,edits,head_mem,
      targets_mem,arc_mem,ih,dirty,Bool.or_eq_true_iff,List.any_eq_true,decide_eq_true_eq,
      Multiset.mem_toFinset]
    aesop

omit [LinearOrder R] in
/-- Exact number of posting equality checks for this frontier (not a time
bound). A constant hash can force every lookup to visit every posting. -/
theorem inspections (key : R → Fin width) (edges : List (R × R)) (a : R) :
    (bucket key (prepare key edges) a).length =
      edges.countP (fun e => (key e.1).val == (key a).val) := by
  simp [bucket,prepare,build_eq,(key a).isLt,List.countP_eq_length_filter]

/-- In a family of isolated self-edges a collision-free bucket examines
one posting. A single shared bucket examines all n, yet both propagate
the same edit. Preparing either table still visits the n input postings. -/
theorem isolated (n : Nat) (i : Fin n) :
    let edges := (List.finRange n).map (fun j => (j,j))
    let collide := fun _ : Fin n => (0 : Fin 1)
    edges.length = n ∧
    (bucket id (prepare id edges) i).length = 1 ∧
    (bucket collide (prepare collide edges) i).length = n ∧
    targets id (prepare id edges) i = {i} ∧ targets collide (prepare collide edges) i = {i} := by
  dsimp only
  refine ⟨by simp,?_,?_,?_,?_⟩
  · rw [inspections,List.countP_map]
    have same : (fun a : Fin n => (a.val == i.val)) = (fun a => a == i) := by
      funext a; simp [Fin.ext_iff]
    change (List.finRange n).countP (fun a : Fin n => a.val == i.val) = 1
    rw [same]
    simpa [List.count_eq_countP] using
      List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange i)
  · simp [inspections,List.countP_eq_length_filter]
  · ext j; simp [targets_mem,eq_comm]
  · ext j; simp [targets_mem,eq_comm]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedEdits.Repair.Frontier
