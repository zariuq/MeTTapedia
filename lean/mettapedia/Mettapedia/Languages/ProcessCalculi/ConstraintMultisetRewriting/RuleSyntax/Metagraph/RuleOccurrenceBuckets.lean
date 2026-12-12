module

public import Mettapedia.Util.ListBuckets
public import Mathlib.Data.List.Lex
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleSearchDispatcher

/-! # Exact indexed probes over the selected occurrence domain
Build the existing stable buckets from physical occurrences, storing the
address and its entry value together. The key may collide: every hit is
checked by structural equality. The index is prepared for this value
space and policy, not keyed by term equality across different dialects. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleOccurrenceBuckets
open Mettapedia.Util.ListBuckets
open Publication RulePositions RuleDomains RuleDomains.ClosedValues
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
local instance : DecidableEq Tree := Interchange.Ground.structuralEq
variable {O : Type} [DecidableEq O] {width : Nat}

abbrev Table (O : Type) := Array (List (Slot O × Tree))
def prepare (key : Tree → Fin width) (label : Slot O → Tree) (ids : List (Slot O)) : Table O :=
  build (fun e => (key e.2).val) width (ids.map (fun i => (i,label i)))
def bucket (key : Tree → Fin width) (table : Table O) (p : Tree) := (table[(key p).val]?).getD []
def answer (key : Tree → Fin width) (table : Table O) (p : Tree) :=
  (bucket key table p).filterMap fun (i,t) => if p = t then some i else none

omit [DecidableEq O] in
/-- This counts final equality checks, not hash cost or memory traffic. -/
theorem probes (key : Tree → Fin width) (label : Slot O → Tree) (ids : List (Slot O)) (p : Tree) :
    (bucket key (prepare key label ids) p).length = ids.countP (fun i => (key (label i)).val == (key p).val) := by
  simp [bucket,prepare,build_eq,(key p).isLt,List.filter_map,List.countP_eq_length_filter,Function.comp_def]

omit [DecidableEq O] in
theorem answer_exact (key : Tree → Fin width) (label : Slot O → Tree) (ids : List (Slot O)) (p : Tree) :
    answer key (prepare key label ids) p = ids.filter (fun i => decide (p = label i)) := by
  simp only [answer,bucket,prepare,build_eq,Array.getElem?_ofFn,(key p).isLt,dite_true,Option.getD_some]
  induction ids with
  | nil => rfl
  | cons i rest ih =>
    by_cases same : p = label i
    · subst p; simp [ih]
    · by_cases bucketEq : (key (label i)).val = (key p).val <;> simp [same,bucketEq,ih]

theorem prepared_exact (key : Tree → Fin width) (m : Policy) (s : State T O) (ids : List (Slot O))
    (enumeration : (ids : Multiset _) = (expose m s).present.val) (p : Tree) :
    let v := expose m s
    (answer key (prepare key v.label ids) p : Multiset _) = (GroundRuleAdmission.hits v.present v.label p).val := by
  intro v; rw [answer_exact]
  change Multiset.filter (fun i => p = v.label i) (Multiset.ofList ids) = _
  rw [enumeration]; rfl

section Ordered
variable {N : Type} [LinearOrder N]
def walk (m : Policy) (s : State T N) :=
  s.present.sort.flatMap (fun o => (addresses m (s.label o)).sort.map (fun p => Slot.site (o,p)))

theorem walk_mem (m : Policy) (s : State T N) (i : Slot N) :
    i ∈ walk m s ↔ i ∈ (expose m s).present := by
  cases i with
  | output a => simp [walk,output_not_present]
  | site a => rcases a with ⟨o,p⟩; simp [walk,site_iff,address_exact]

theorem walk_unique (m : Policy) (s : State T N) : (walk m s).Nodup := by
  unfold walk; rw [List.nodup_flatMap]
  constructor
  · intro o _
    apply List.Nodup.map _ (Finset.sort_nodup ..)
    intro l r e; cases e; rfl
  · apply List.Pairwise.imp _ (Finset.sort_nodup ..)
    intro i j ne path left right
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp left
    obtain ⟨_,_,eq⟩ := List.mem_map.mp right
    cases eq; exact ne rfl

theorem walk_exact (m : Policy) (s : State T N) :
    (walk m s : Multiset _) = (expose m s).present.val := by
  have good : (Multiset.ofList (walk m s)).Nodup := Multiset.coe_nodup.mpr (walk_unique m s)
  exact (Multiset.Nodup.ext good (expose m s).present.nodup).mpr (walk_mem m s)
end Ordered

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleOccurrenceBuckets
