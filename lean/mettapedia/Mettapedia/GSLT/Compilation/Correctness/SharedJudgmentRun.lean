module

public import Mettapedia.GSLT.Compilation.Correctness.SharedJudgments

/-!
# One dependent evaluator for collection and indexed judgments

A caller selects its sequent directly in the unified dependent language.
Every test and child call follows the corresponding introduction rule.
A single verification checks the entire declaration family as well as
the requested proof.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.SharedJudgments

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ModuleGrammar (Files)
open Hosting.Premises
open CallReturn
open ReturnReplay (Complete)

namespace Reading

variable {files : Files Atom} (r : Reading files)

abbrev Question := DependentJudgments.Request r.language.judgments
abbrev Test := DependentJudgments.Packet
abbrev Index := DependentJudgments.Citation r.language
abbrev Ticket := DependentJudgments.Ticket r.language
abbrev Request := r.Question
abbrev Record := DependentJudgments.Record r.language

abbrev Formed : Prop := DependentJudgments.Formed r.language
abbrev Evidence := DependentJudgments.Receipts r.language.declarations

def declarations (e : r.Evidence) : Bool :=
  DependentJudgments.replay r.language.entry r.language.declarations e

theorem declarations_iff : (∃ e, r.declarations e) ↔ r.Formed :=
  DependentJudgments.verified r.language

abbrev program : Program r.Request Unit DependentJudgments.Packet r.Index :=
  DependentJudgments.machine r.language

abbrev Derives (q : r.Request) : Prop := DependentJudgments.Derives r.language q

theorem answer (q : r.Request) : r.program.leastModel q () ↔ r.Derives q :=
  DependentJudgments.answer_iff r.language q

theorem run (q : r.Request) :
    (∃ e trace, r.declarations e ∧ Evaluation r.program (.call q) () trace) ↔
      r.Formed ∧ r.Derives q := by
  simpa only [declarations,exists_and_left] using DependentJudgments.execution_iff r.language q

abbrev reader := DependentJudgments.reader r.language

theorem complete : Complete r.reader := DependentJudgments.complete r.language

def check (q : r.Request) (moves : r.Record) : Bool :=
  DependentJudgments.review r.language #[] q moves

theorem checked (q : r.Request) : (∃ moves, r.check q moves) ↔ r.Derives q :=
  DependentJudgments.review_iff r.language (by intro i r v h; simp at h) q

def accepts (e : r.Evidence) (q : r.Request) (moves : r.Record) : Bool :=
  DependentJudgments.accept r.language q e moves

theorem accepts_iff (q : r.Request) :
    (∃ e moves, r.accepts e q moves) ↔ r.Formed ∧ r.Derives q :=
  DependentJudgments.accept_iff r.language q

end Reading

#print axioms Reading.declarations_iff
#print axioms Reading.answer
#print axioms Reading.run
#print axioms Reading.accepts_iff

end Mettapedia.GSLT.Compilation.Correctness.SharedJudgments
