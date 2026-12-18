module

public import Mettapedia.Validation.GSLT.FormationChoices
meta import Mettapedia.Validation.GSLT.FormationChoices
meta import Mettapedia.GSLT.Compilation.Correctness.ResultTemplates

/-!
# Result formation from the authored alternatives

The independent formation procedure will not answer an output-only
question at level zero. Construction can nevertheless establish the
typed result from the chosen declaration. The next level compares
with the same replay using explicit obligations throughout.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.ResultFormationControls

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.WellSorted

def later {P : Prop} (x : OpenTypingSearch.Test P) : OpenTypingSearch.Test P where
  run n := 0 < n && x.run n
  sound _ h := x.sound _ ((Bool.and_eq_true ..).mp h).2
  complete h := by
    obtain ⟨i,only⟩ := x.complete h
    exact ⟨i+1, fun n hn => by simp [only n (by omega),show 0 < n by omega]⟩

def alternatives : Option (List (Bool × Bool × Bool × Bool × Bool)) := do
  let e ← FormationChoices.entry "Collections"
  let r ← (TypedOccurrenceReader.read e.language []).toOption
  let some i := (List.finRange e.language.rewrites.length).head? | none
  let p := Pattern.collection .hashBag [.apply "Seed" []] none
  let w := ReferenceStep.Witness.rule 0 [] []
  return (Mettapedia.GSLT.Compilation.Correctness.FormationChoices.stage r i 0).map fun (s : r.Selection) =>
    let f := s.result.formation
    let ids := [ModuleReplay.record r s]
    let test := fun Γ t u =>
      let base := OpenTypingSearch.typed e.language .empty Γ t u
      if u == f.input then base else later base
    let run := fun (target : Pattern) (outputs : ModuleReplay.Outputs (HasType e.language .empty)) =>
      ModuleReplay.verifyVisits .empty [] f.input f.output p w target test
        r.sites (ModuleReplay.accept r) ids outputs
    let standard := ResultFormation.Sorted.prepare e.language .empty
    let explicit := run p fun _ _ => .residual ..
    (f.input == f.output,(run p standard).run 0,explicit.run 0,explicit.run 1,
      (run (.collection .hashBag [] none) standard).run 1)

#guard alternatives.any fun cases =>
  cases.length = 9 && (cases.filter (·.1)).length = 3 &&
  cases.all fun (same,generated,slow,confirmed,wrong) =>
    generated && (same == slow) && confirmed && !wrong

/-- Exercise the emitted instructions themselves, including the
application of a contextual value recorded below a binder. Clearing
the declared local telescope must remove each of these derivations. -/
def functions : Option (List (String × Bool × Bool × Bool)) := do
  let e ← FormationChoices.entry "Functions"
  let r ← (TypedOccurrenceReader.read e.language []).toOption
  let machine := TypedFirings.compile .empty r.sites
  let fn := Pattern.lambda (some "t") (.apply "End" [])
  let hold := Pattern.apply "Hold" [fn]
  let closed := Pattern.apply "Bind" [.lambda (some "y") hold]
  let pair := Pattern.apply "Pair" [hold,.apply "Bind" [.lambda (some "v") (.bvar 0)]]
  return (List.finRange e.language.rewrites.length).flatMap fun i =>
    (Mettapedia.GSLT.Compilation.Correctness.FormationChoices.authored r e i 0).map
      fun (s : r.Selection) =>
        let f := s.result.formation
        let code := machine.code s
        let name := s.result.source.name
        let input := if name == "Whole" then hold else if name == "Together" then pair else closed
        let ask := OpenTypingSearch.typed e.language .empty
        let plan := ResultFormation.Sorted.prepare e.language .empty f code.right
        let uses := (ScopedPatterns.run code.left input).map fun bs =>
          let locals := ModuleReplay.bindings ask [] bs f.locals
          if yes : locals.run 0 then
            match plan.issue [] bs (locals.sound 0 yes) with
            | some ⟨p,.formed _⟩ =>
              let w := ReferenceStep.Witness.rule i.val bs []
              (ModuleReplay.replay ask machine [] f.input f.output input p w [s]
                (ResultFormation.Sorted.prepare e.language .empty)).run 0
            | _ => false
          else false
        let stripped := {f with locals := []}
        (name,(ResultFormation.Sorted.derive e.language .empty f code.right).isSome,
          uses == [true],(ResultFormation.Sorted.derive e.language .empty stripped code.right).isNone)

#guard functions == some [
  ("Whole",true,true,true),("Capture",true,true,true),
  ("Together",true,true,true),("Once",true,true,true)]

end Mettapedia.Validation.GSLT.ResultFormationControls
