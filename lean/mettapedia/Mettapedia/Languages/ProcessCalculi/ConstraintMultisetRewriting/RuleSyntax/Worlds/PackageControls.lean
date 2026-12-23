module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Worlds.ModalGuards
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.RuleOccurrences.Exec

/-! # A mobile world with its own knowledge and a linear rule -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Worlds.Packages.Example

open RuleOccurrences RuleOccurrences.Exec
open Examples (X Tm E)
open Mettapedia.GSLT.Compilation.Correctness.ModalReceipts

abbrev World := RState Tm ℕ ℕ Code Unit
abbrev internal := (rstep X ℕ ℕ E codes ∅).toStep.execution
abbrev test : Question Empty := .dia () .top
def observe (e : Empty) (_ : World) : Bool := nomatch e
abbrev source := factState
abbrev installed := onceFiring.result X

/-- The permission to publish is a negative possibility certificate.
There is no ambient rule and the internal step used the only held rule. -/
def terminal : Receipt (readings internal observe) test installed false :=
  .coverage [] (by
    rintro y ⟨f,h,_⟩
    exact (once_then_stuck f h).elim) (fun _ h => (List.not_mem_nil h).elim)

def canFire : Receipt (readings internal observe) test source true :=
  .witness ⟨onceFiring,once_admitted⟩ .top

theorem no_false_terminal : ¬ Nonempty (Receipt (readings internal observe) test source false) :=
  fun ⟨no⟩ => canFire.consistent no

def install : Trial internal (asks internal observe test false) :=
  ⟨.move,source,installed,.cons onceFiring once_admitted (.nil _),terminal⟩

def peek : Trial internal (asks internal observe test true) :=
  ⟨.inspect,source,source,.nil _,canFire⟩

/-- Re-emitting the very same world still changes the outer occurrence. -/
def refresh : Trial internal (asks internal observe test true) :=
  ⟨.move,source,source,.nil _,canFire⟩

def inbox : State (Term Tm World) ℕ :=
  ⟨PUnit.unit,[],{7}, fun _ => .inr source⟩

theorem source_ok : (extend X World).Solvable inbox.knowledge :=
  ⟨PUnit.unit, X.id PUnit.unit, Interface.Frames.models_nil _⟩

theorem can_install : (offer inbox.frame install 7 8).Admits (extend X World) inbox :=
  (admits_iff ..).mpr ⟨source_ok, rfl, by decide, fun _ => by decide⟩

theorem received :
    let out := commit inbox install 7 8
    7 ∉ out.present ∧ 8 ∈ out.present ∧ out.label 8 = .inr installed ∧
    installed.rules = ∅ ∧ installed.label 1 = Examples.c 22 ∧
    installed.knowledge = onceFiring.information X := by
  obtain ⟨present,label⟩ := moved inbox install 7 8 rfl
  exact ⟨by rw [present]; decide, by rw [present]; decide, label,
    once_taken, once_result_label, rfl⟩

theorem can_peek : (offer inbox.frame peek 7 8).Admits (extend X World) inbox :=
  (admits_iff ..).mpr ⟨source_ok, rfl, by decide, by simp [peek]⟩

theorem can_refresh : (offer inbox.frame refresh 7 8).Admits (extend X World) inbox :=
  (admits_iff ..).mpr ⟨source_ok, rfl, by decide, fun _ => by decide⟩

theorem read_vs_reemit :
    (offer inbox.frame peek 7 8).Admits (extend X World) (commit inbox peek 7 8) ∧
    ¬ (offer inbox.frame peek 7 8).Admits (extend X World) (commit inbox refresh 7 8) ∧
    (offer inbox.frame peek 8 7).Admits (extend X World) (commit inbox refresh 7 8) := by
  obtain ⟨present,label⟩ := moved inbox refresh 7 8 rfl
  refine ⟨(after_read inbox peek 7 8 peek 7 8 can_peek rfl).mpr can_peek,
    after_move_same inbox refresh 7 8 peek 8 can_refresh rfl, ?_⟩
  apply (admits_iff (commit inbox refresh 7 8) peek 8 7).mpr
  exact ⟨(solvable_iff inbox refresh 7 8 can_refresh).mpr source_ok,
    label, by rw [present]; decide, by simp [peek]⟩

#print axioms received
#print axioms read_vs_reemit
#print axioms no_false_terminal
#print axioms admits_test_iff
#print axioms native

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Worlds.Packages.Example
