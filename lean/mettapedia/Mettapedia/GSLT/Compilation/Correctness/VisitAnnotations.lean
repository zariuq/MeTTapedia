module

public import Mettapedia.GSLT.Compilation.Correctness.VisitCharges
public import Mettapedia.GSLT.Compilation.Correctness.FormationOptions

/-!
# Recovering typed visits from a concrete unannotated proof

A witness determines the sequence of visited declaration indices.
Look up formations independently for each such visit, even for
two visits of one rule. The final replay checks the actual choices
at all ambient and local contexts.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Stage

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open SymbolMap (reader Choice Ticket)
open RuleObservations (positions ordered)
open TypedFirings (visits)
open FormationChoices (authored all_visits)
open ModuleReplay (record)
open ContextualReduction (Judgment)

variable (A : Stage)

def annotations (n i : Nat) : List (Ticket A) :=
  if h : i < A.definition.rewrites.length then
    (authored (reader A) A.entry.source ⟨i,h⟩ n).map (record (reader A))
  else []

theorem available (n : Nat) (visits : List (Choice A))
    (ok : ∀ i ∈ visits, i ∈ authored (reader A) A.entry.source i.position n) :
    visits.map (record (reader A)) ∈
      ((visits.map fun i => i.position.val).map (annotations A n)).sections := by
  rw [List.mem_sections]
  induction visits with
  | nil => exact .nil
  | cons i tail ih =>
    refine .cons ?_ (ih (fun u mem => ok u (List.mem_cons_of_mem _ mem)))
    rw [annotations,dite_eq_left i.position.isLt]
    exact List.mem_map_of_mem (ok i List.mem_cons_self)

variable (question : Judgment) (x : Pattern) (w : Witness) (y : Pattern)

def proposals (n : Nat) : List A.Visit :=
  ((positions w).map (A.annotations n)).sections.map fun sites => ⟨question,x,w,y,sites⟩

def recover (n : Nat) := (A.proposals question x w y n).filter fun p => p.verify n

def reads (p : A.Visit) :=
  p.question = question ∧ p.before = x ∧ p.proof = w ∧ p.after = y ∧ p.observed

theorem recovered (n : Nat) (p : A.Visit) (hit : p ∈ A.recover question x w y n) :
    A.reads question x w y p := by
  obtain ⟨mem,valid⟩ := List.mem_filter.mp hit
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  exact ⟨rfl,rfl,rfl,rfl,ModuleReplay.verifySource_sound _ _ _ _ _ _ _ _ _ _ valid⟩

theorem supplied (p : A.Visit) (seen : A.reads question x w y p) :
    ∃ n, ∀ k ≥ n, p ∈ A.recover question x w y k := by
  obtain ⟨rfl,rfl,rfl,rfl,ok⟩ := seen
  obtain ⟨n,fires⟩ := p.eventually ok
  obtain ⟨tr,respects,same⟩ := ok
  obtain ⟨m,ready⟩ := all_visits (reader A) A.entry.source (visits tr) respects
  refine ⟨max m n,fun k le => List.mem_filter.mpr ⟨?_,fires k (le_trans (le_max_right ..) le)⟩⟩
  apply List.mem_map.mpr
  refine ⟨p.sites,?_,rfl⟩
  rw [← same,← ordered tr]
  exact A.available k (visits tr) (ready k (le_trans (le_max_left ..) le))

def readings : FormationOptions (A.reads question x w y) :=
  ⟨A.recover question x w y,fun n {_} => A.recovered question x w y n _,
    fun {_} => A.supplied question x w y _⟩

#print axioms readings

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Stage
