module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagConfluenceAppend
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PositiveBagOverlaps
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.StoredBagRules

/-! # What an incremental confluence answer licenses for the hosted step
The first instance is the existing positive take/read/threshold
fragment. The second runs the existing reflected literal rule interpreter
on an explicitly selected word of stored atoms. Inert data may occur in
that word. The result concerns bag endpoints for a *fixed* selection,
not equality of output words, occurrences or schedules across edits. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagConfluenceEdits
open GroundBagConfluence
open Mettapedia.Logic.Relation (Confluent)

namespace Positive
open PositiveBagOverlaps (Law lower)
variable {A : Type} [DecidableEq A]

theorem repair_program (w : A → Nat) (rs : List (Law A)) (cache : List (Entry A)) :
    repair (rs.map lower) w cache=true ↔ PositiveBagOverlaps.ranked w rs=true ∧
      Confluent (PositiveBagOverlaps.Step rs) := by
  rw [repair_eq_full]; exact PositiveBagOverlaps.check_exact ..

theorem extend_program (w : A → Nat) (old fresh : List (Law A))
    (ok : PositiveBagOverlaps.check w old=true) :
    extend w (old.map lower) (fresh.map lower)=true ↔
      PositiveBagOverlaps.ranked w (old++fresh)=true ∧ Confluent (PositiveBagOverlaps.Step (old++fresh)) := by
  rw [extend_eq_full _ _ _ ok,← List.map_append]
  exact PositiveBagOverlaps.check_exact ..
end Positive

namespace Reflected
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open StoredBagRules (RuleData decode encode bag evaluate)

/-- A firing from the selected stored atoms, using the existing reader
and matcher. Only its final input/output bags are observed. -/
def SelectedStep (codes : List Pattern) (s t : Multiset Pattern) :=
  ∃ (xs : List Pattern) (code_ : Pattern) (ys : List Pattern),
    (xs : Multiset Pattern)=s ∧ code_∈codes ∧ bag ys ∈ evaluate code_ (bag xs) ∧ (ys : Multiset Pattern)=t

theorem decoded_step (codes : List Pattern) (s t : Multiset Pattern) :
    SelectedStep codes s t ↔ GroundBagConfluence.Step (codes.filterMap decode) s t := by
  constructor
  · rintro ⟨xs,c,ys,rfl,mem,fire,out⟩
    obtain ⟨r,_,written,_,_⟩ := (StoredBagRules.execution_exact ..).mp fire
    have read := (StoredBagRules.decode_exact ..).mpr written
    exact (StoredBagRules.fixed_program ..).mp ⟨c,ys,List.mem_map.mpr
      ⟨r,List.mem_filterMap.mpr ⟨c,mem,read⟩,written.symm⟩,fire,out⟩
  · intro step
    have raw : GroundBagConfluence.Step (codes.filterMap decode) (s.toList : Multiset Pattern) t := by simpa using step
    obtain ⟨c,ys,inside,fire,out⟩ := (StoredBagRules.fixed_program ..).mpr raw
    obtain ⟨r,listed,rfl⟩ := List.mem_map.mp inside
    obtain ⟨d,mem,read⟩ := List.mem_filterMap.mp listed
    have same := (StoredBagRules.decode_exact ..).mp read
    exact ⟨s.toList,encode r,ys,Multiset.coe_toList _,same ▸ mem,fire,out⟩

private theorem confluence (codes : List Pattern) :
    Confluent (GroundBagConfluence.Step (codes.filterMap decode)) ↔ Confluent (SelectedStep codes) := by
  have eq := funext₂ (fun s t => propext (decoded_step codes s t)); rw [eq]

theorem selected_repair (codes : List Pattern) (w : Pattern → Nat) (cache : List (Entry Pattern)) :
    repair (codes.filterMap decode) w cache=true ↔ decreasesBy w (codes.filterMap decode)=true ∧
      Confluent (SelectedStep codes) := by rw [repair_exact,confluence]

theorem selected_append (old fresh : List Pattern) (w : Pattern → Nat)
    (accepted : checkBy w (old.filterMap decode)=true) :
    extend w (old.filterMap decode) (fresh.filterMap decode)=true ↔
      decreasesBy w ((old++fresh).filterMap decode)=true ∧ Confluent (SelectedStep (old++fresh)) := by
  rw [extend_exact _ _ _ accepted,← List.filterMap_append,confluence]
end Reflected
end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagConfluenceEdits
