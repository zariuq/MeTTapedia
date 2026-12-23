module

public import Mettapedia.GSLT.Compilation.Correctness.Families.JointPrograms
public import Mettapedia.GSLT.Compilation.Correctness.Families.EffectivePresentations

/-!
# Listed families with open questions at several origins

Reading the source diagram fixes the languages and the declared
arrows. It need not yet determine the telescope of a question. Even
the hypothesis and the conclusion of one sequent may come from
different languages. The program leaves that join to the receiver.

At each of the two choices, a reading at some finite rank and a
compatible family of images, there is only one choice for the whole
batch. The program requires neither a bound on the number of stages
nor a proof of filteredness to run.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation.Receiver

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Document
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open PresentedRoutes IndCompiler IndCompiler.Contextual
open Receiving (positive)

variable {r : ModuleGrammar.Reader} {lookup : String → Option Document}
    (R : Receiver r lookup) (request : Request)

/-- Each complete reading selects a program. It can use the offers as
declared or postcompose them with a change of family. Neither choice
changes the original source or selects a particular derivation. -/
def readings {I : Type} {C : I → Type}
    (run : R.Sources → RuleSearch.Program (RuleSearch.Alternatives.Request C)) :
    RuleSearch.Alternatives R.Sources (fun _ => RuleSearch.Alternatives.Request C) where
  offer k := (R.sources k request).toOption
  program := run
  asks _ := [.start]

theorem readings_iff {I : Type} {C : I → Type}
    (run : R.Sources → RuleSearch.Program (RuleSearch.Alternatives.Request C)) :
    (∃ n, (R.readings request run).compile.search .start n) ↔
      ∃ k s, R.sources k request = .ok s ∧ ∃ n, (run s).search .start n := by
  refine (R.readings request run).search.trans ?_
  refine exists_congr fun k => exists_congr fun s => and_congr to_option ?_
  simp only [readings,List.forall_mem_singleton]

/-- The name of each origin is the address in the source file. -/
def program := (R.readings request fun s => s.support.compiled s.address request.question).compile

instance : Finite (R.program request).Site :=
  inferInstanceAs (Finite (R.readings request fun s => s.support.compiled s.address request.question).compile.Site)

theorem read_iff :
    (∃ n, (R.program request).search .start n) ↔
      ∃ k s, R.sources k request = .ok s ∧
        ∃ n, (s.support.compiled s.address request.question).search .start n :=
  R.readings_iff request fun s => s.support.compiled s.address request.question

/-- Once a set of representatives has been chosen, every occurrence
gets its answer in the same receiving installation. -/
theorem one_installation {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (o : Obj) (prior : G) :
    CallFirings.Live.Answers (R.program request).entry X o prior .start () ↔
      ∃ k s, R.sources k request = .ok s ∧
        ∃ v : s.support.Reception, (R.family.input v.stage).Witnessed ∧
          let E := s.support.entrance s.address v.images
          ∃ ws cs, E.batch request.question = .ok ws ∧ ws.mapM (E.issue v.maps) = some cs ∧
            (∀ q ∈ cs, positive (R.family.input v.stage).program q) ∧
            (R.family.input v.stage).program.executePlans X o prior cs.get := by
  refine ((R.program request).executes X o prior _).symm.trans ((R.read_iff request).trans ?_)
  exact exists_congr fun k => exists_congr fun s => and_congr_right fun _ =>
    ((s.support.compiled s.address request.question).executes X o prior _).trans
      (s.support.one_installation s.address request.question X o prior)

theorem compile_iff (cones : R.shape.Supported)
    (stable : ∀ k s, R.sources k request = .ok s → s.support.Stable s.address request.question) :
    (∃ n, (R.program request).search .start n) ↔
      ∃ k s, R.sources k request = .ok s ∧
        ∃ a : s.support.Choice, (∀ i, ∃ n, a i ∈ s.support.offered i n) ∧
          (∀ l ∈ s.support.links, ∃ j u, R.family.Commutes a l j u) ∧
          let E := s.support.entrance s.address a
          ∃ ws, E.batch request.question = .ok ws ∧
            ∀ w ∈ ws, E.Satisfies (R.family.Holds R.free cones) w := by
  refine (R.read_iff request).trans ?_
  exact exists_congr fun k => exists_congr fun s => and_congr_right fun read =>
    s.support.compile_iff s.address request.question R.free cones (stable k s read)

#print axioms one_installation
#print axioms compile_iff

end Mettapedia.GSLT.FamilyInterpretation.Receiver

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Posed.PresentationData

open Mettapedia.GSLT.FamilyInterpretation
open Mettapedia.GSLT.LanguageDef.ModuleSource

variable {r : ModuleGrammar.Reader} {lookup : String → Option Document}
    {file family request : String} {p : Posed r lookup file family request} (d : p.PresentationData)

/-- A finite program for a parsed file even when the local contexts
cannot yet be joined at any of their original stages. -/
def joint := d.receiver.program d.question

instance : Finite d.joint.Site := inferInstanceAs (Finite (d.receiver.program d.question).Site)

theorem joint_iff (cones : d.receiver.shape.Supported)
    (stable : ∀ k s, d.receiver.sources k d.question = .ok s →
      s.support.Stable s.address d.question.question) :
    (∃ n, d.joint.search .start n) ↔
      ∃ k s, d.receiver.sources k d.question = .ok s ∧
        ∃ a : s.support.Choice, (∀ i, ∃ n, a i ∈ s.support.offered i n) ∧
          (∀ l ∈ s.support.links, ∃ j u, d.receiver.family.Commutes a l j u) ∧
          let E := s.support.entrance s.address a
          ∃ ws, E.batch d.question.question = .ok ws ∧
            ∀ w ∈ ws, E.Satisfies (d.receiver.family.Holds d.receiver.free cones) w :=
  d.receiver.compile_iff d.question cones stable

#print axioms joint_iff

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Posed.PresentationData
