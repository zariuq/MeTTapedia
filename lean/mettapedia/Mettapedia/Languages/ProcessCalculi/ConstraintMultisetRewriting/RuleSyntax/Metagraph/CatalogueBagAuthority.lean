module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CatalogueBagConfluence

/-! # Code changes with ordinary positive authority premises
An edit has the same take, read, entry-count and make semantics as another
firing. Its additional result is the selected catalogue. Each operation
is part of an authored finite set of alternatives. Changing an authority
atom is not equated with replacing the program. No privileged write
follows from this bag presentation. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CatalogueBag.Positive
open GroundBagConfluence (Bag)
open PositiveBagOverlaps (Law Runs lower)
open Mettapedia.Logic.Relation (Confluent)
variable {P A : Type}

structure Entry (P A : Type) where
  src : P
  dst : P
  contract : Law A
  deriving DecidableEq, Repr

def Step (rs : List (Entry P A)) (s t : World P A) :=
  ∃ e ∈ rs, s.1=e.src ∧ t.1=e.dst ∧ Runs e.contract s.2 t.2

variable [DecidableEq A]
def compile (e : Entry P A) : CatalogueBag.Entry P A :=
  ⟨e.src,e.dst,lower e.contract⟩

theorem compile_exact (rs : List (Entry P A)) (s t : World P A) :
    Step rs s t ↔ CatalogueBag.Step (rs.map compile) s t := by
  constructor
  · rintro ⟨e,mem,left,right,fire⟩
    exact ⟨compile e,List.mem_map_of_mem mem,left,right,(PositiveBagOverlaps.runs_exact ..).mp fire⟩
  · rintro ⟨_,mem,left,right,fire⟩
    obtain ⟨e,entry,rfl⟩ := List.mem_map.mp mem
    exact ⟨e,entry,left,right,(PositiveBagOverlaps.runs_exact ..).mpr fire⟩

variable [DecidableEq P]
def checked (p : P → Nat) (w : A → Nat) (rs : List (Entry P A)) :=
  CatalogueBag.check p w (rs.map compile)

theorem confirmed (p : P → Nat) (w : A → Nat) (rs : List (Entry P A)) :
    checked p w rs=true ↔ CatalogueBag.decreases p w (rs.map compile)=true ∧ Confluent (Step rs) := by
  unfold checked
  have eq : CatalogueBag.Step (rs.map compile)=Step rs :=
    funext₂ (fun s t => propext (compile_exact rs s t).symm)
  rw [CatalogueBag.check_exact,eq]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CatalogueBag.Positive
