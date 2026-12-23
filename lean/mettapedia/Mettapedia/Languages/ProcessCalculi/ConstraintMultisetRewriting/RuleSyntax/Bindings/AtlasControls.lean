module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Atlas

/-!
# Changing a carried rule, spending permission, and refusing capture

The first lab has two admissible entries. Its answer to the first question
is data for a different rule on the second visit. The second lab holds a
contextual closure with a dependency and an ambient name. Lifting its
argument crosses an object binder.
-/
@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Atlas.Controls

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.RuleBinding (ContextualValue)
open Mettapedia.GSLT.LanguageDef.RuleBindingABT.Controls (value)
open FrameContinuation.Controls (X entryFrame)

def wrap (head : String) : ContextualValue :=
  ⟨[.base "Expr"],0,.apply head [.bvar 0]⟩

def first : Script := ⟨wrap "signal",[wrap "answer"],none⟩
def second : Script := ⟨wrap "answer",[],none⟩
def sky : Pattern := .apply "sky" []
def seen := Pattern.apply "signal" [sky]
def received := Pattern.apply "answer" [seen]

def note := blank.save first [sky] seen
def both := note.save second [seen] received

def wren : World := (0,.room (.visits 2) 0 (.lab first blank [sky]))
def middle : World := (1,.room (.visits 1) 1 (.lab second note [seen]))
def finish : World := (2,.room (.visits 0) 2 (.lab second both [received]))

theorem record :
    run wren = [middle] ∧ run middle = [finish] ∧ run finish = [] := by decide +kernel

theorem permissions :
    Step wren middle ∧ Step middle finish ∧ ¬ ∃ y, Step finish y := by
  obtain ⟨a,b,c⟩ := record
  exact ⟨(Capsule.correct ..).mpr (by change middle ∈ run wren; rw [a]; simp),
    (Capsule.correct ..).mpr (by change finish ∈ run middle; rw [b]; simp),(Capsule.exhausted ..).mp c⟩

theorem wrong_law :
    let same : World := (1,.room (.visits 1) 1 (.lab first note [seen]))
    ¬ Step same finish := by
  dsimp only [Step]
  rw [Capsule.correct]
  decide +kernel

def insideBinder : Script := ⟨Presentation.Binding.Controls.nested,[],none⟩
def scope : Book := ⟨1,1,[]⟩
def aimed := Pattern.lambda (some "new") (.apply "pair" [.bvar 1, .bvar 2])

theorem captured :
    ∃ p, Step (0,.lab insideBinder scope [.bvar 0])
        (1,.lab insideBinder (scope.save insideBinder [.bvar 0] p) [p]) ∧ p.AlphaEquiv aimed := by
  obtain ⟨p,h,alpha⟩ := (application insideBinder scope [.bvar 0] aimed).mp
    (by simpa [aimed,scope,insideBinder] using
      (Presentation.Binding.Controls.nested_application.trans
        (congrArg some (Presentation.Binding.alpha_renamed_binder_agrees "other" "new" _))))
  exact ⟨p,(Capsule.unfolds ..).mpr ⟨rfl,_,h,rfl⟩,alpha⟩

theorem escape :
    ¬ ∃ y, Step (0,.lab ⟨value,[],none⟩ scope [.bvar 2]) y :=
  (refuses ..).mpr Presentation.Binding.Controls.escaped_argument_refused

theorem missing :
    ¬ ∃ y, Step (0,.lab ⟨value,[],none⟩ scope []) y :=
  (refuses ..).mpr Presentation.Binding.Controls.missing_dependency_refused

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Atlas.Controls
