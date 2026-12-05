import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.StoredBagRules

/-! # An ordinary firing edits the code consumed by the next firing
The editor replaces a member of the rule's output bag. No edits to the
interpreter, fresh top-level facts or special rule-installation step occur. -/
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.StoredBagRules.Edits
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (wire)
open Publication RuleDomains RulePositions RuleDomains.ClosedValues
open Mettapedia.Algorithms.Compression.FramedTree (Tree)

def a := Pattern.apply "a" []
def b := Pattern.apply "b" []
def c := Pattern.apply "c" []
def editor := encode ([b],[c])
def before_ := encode ([a],[b])
def after_ := encode ([a],[c])

private def start : Store Nat := ⟨{0,1,2},fun
  | 0 => wire editor
  | 1 => wire before_
  | _ => wire (bag [a])⟩
private def middle : Store Nat := ⟨start.live,Function.update start.label 1 (wire after_)⟩
private def finish : Store Nat := ⟨middle.live,Function.update middle.label 2 (wire (bag [c]))⟩
private def firstInfo : EquationStore Tree := [(wire (bag [b]),wire (bag [b])),(wire editor,wire editor)]
private def secondInfo : EquationStore Tree := [(wire (bag [a]),wire (bag [a])),(wire after_,wire after_)]
private def state (m : Store Nat) (k : EquationStore Tree) : State T Nat := ⟨(),k,m.live,m.label⟩

theorem two_publications :
    let enabled := fun _ : Write Nat => true
    Fires (E := Extensions.identity.{0,0,0,0} ground) (.parts anywhere universal) ground (state start []) (state middle firstInfo) enabled ∧
    Fires (E := Extensions.identity.{0,0,0,0} ground) (.parts anywhere universal) ground (state middle firstInfo) (state finish (firstInfo++secondInfo)) enabled := by
  intro enabled
  constructor
  · exact publish start (0,[]) (1,[1,1,0]) editor (bag [b]) (bag [c]) (wire after_) [] anywhere enabled
      (by intro _ h; cases h) (by decide) (by decide) (by decide) rfl rfl
      (by decide_cbv) ((replace_exact ..).mp rfl) rfl
  · apply publish middle (1,[]) (2,[]) after_ (bag [a]) (bag [c]) (wire (bag [c])) firstInfo anywhere enabled
    · intro p h; rcases List.mem_cons.mp h with rfl|h
      · rfl
      · obtain rfl := List.mem_singleton.mp h; rfl
    · decide
    · decide
    · decide
    · rfl
    · rfl
    · decide_cbv
    · exact .root _ _
    · rfl

theorem code_is_live :
    evaluate before_ (bag [a]) = [bag [b]] ∧
    bag [c] ∉ evaluate before_ (bag [a]) ∧ evaluate after_ (bag [a]) = [bag [c]] ∧
    evaluate (Pattern.apply "bag-rule" []) (bag [a]) = [] := by decide_cbv

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.StoredBagRules.Edits
