module

public import Mettapedia.GSLT.Compilation.PositiveInterfaceQueries

/-! # A positive interface and an extra target step

The supplying presentation moves the original rule to a different index
and adds a reset. The original tick still fires. A reset on the old terms
has no witness in the required presentation.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.PositiveInterfaceControls
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep
open Mettapedia.GSLT.LanguageDef.PositiveInterface (check)

def constructor (s : String) : GrammarRule :=
  {label := s,category := "State",params := [],syntaxPattern := [.terminal s]}
def idle : Pattern := .apply "Idle" []
def doneState : Pattern := .apply "Done" []
def tick : RewriteRule := ⟨"Tick",[],[],idle,doneState,none⟩
def reset : RewriteRule := ⟨"Reset",[],[],doneState,idle,none⟩
def timer : LanguageDef.Source :=
  { LanguageDef.Source.empty "Timer" with
    «types» := [TypeDecl.plain "State"]
    terms := [constructor "Idle",constructor "Done"]
    rewrites := [tick] }
def resetTimer : LanguageDef.Source := {timer with rewrites := [reset,tick]}

theorem included : check timer resetTimer = true := by decide +kernel

theorem reversed_refused : check resetTimer timer = false := by decide +kernel

theorem extra_move :
    Step RelationEnv.empty resetTimer doneState idle ∧ ¬ Step RelationEnv.empty timer doneState idle := by
  constructor
  · exact ⟨.rule 0 [] [], .rule (rule := reset) (by rfl) (by decide +kernel) (.nil _) (by rfl)⟩
  · rintro ⟨w,h⟩
    cases h with
    | rule lookup matched _ _ =>
      have isTick := List.mem_singleton.mp (List.mem_of_getElem? lookup)
      subst isTick
      have empty : Inputs.schematic.matchLeft tick doneState = [] := by decide +kernel
      rw [empty] at matched
      exact List.not_mem_nil matched

theorem original_move :
    Step RelationEnv.empty resetTimer idle doneState := by
  have one : Step RelationEnv.empty timer idle doneState :=
    ⟨.rule 0 [] [],.rule (rule := tick) (by rfl) (by decide +kernel) (.nil _) (by rfl)⟩
  exact step_of_rewrite_inclusion ((Mettapedia.GSLT.LanguageDef.PositiveInterface.check_iff ..).mp included).2.rewrites one

end Mettapedia.GSLT.Compilation.PositiveInterfaceControls
