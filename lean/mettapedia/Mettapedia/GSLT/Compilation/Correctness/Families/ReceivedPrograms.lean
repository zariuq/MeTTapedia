module

public import Mettapedia.GSLT.Compilation.Correctness.CompiledRules
public import Mettapedia.GSLT.Compilation.Correctness.ProgramAlternatives
public import Mettapedia.GSLT.Compilation.Correctness.Families.PositiveCompilation

/-!
# Programs with a choice of receiving installation

A proposal supplies a single checked language and an ordered batch
in that language. Each path or judgment may require several ordinary
calls. Choose their plans independently but keep their order and the
chosen installation. The inner program is the compilation of that
installation, including its services and contextual rules.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation.Positive

open _root_.CategoryTheory
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open IndCompiler IndCompiler.Contextual
open Receiving (positive)

/-- A batch is an ordered list. Selecting a different proposal can
change both the language of the questions and the questions themselves. -/
structure Received where
  site : Submission
  questions : List site.Claim

namespace Received

variable (P : Program)

def calls : List P.Claim → Nat → Option (List P.Claim)
  | [],_ => some []
  | q :: qs,n => do
    let row ← P.premiseLists.atRank n.unpair.1
    guard (positive P q ∧ P.acceptsPlan q row)
    return row ++ (← calls qs n.unpair.2)

theorem calls_iff (qs : List P.Claim) :
    (∃ n ps, calls P qs n = some ps ∧ ∀ x ∈ ps, P.closed x) ↔
      ∀ q ∈ qs, Family.answers P q := by
  induction qs with
  | nil => simp [calls]
  | cons q qs ih =>
    rw [List.forall_mem_cons]
    constructor
    · rintro ⟨n,ps,read,done⟩
      rw [calls] at read
      obtain ⟨row,_,read⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨_,ready,read⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨rest,found,finish⟩ := Option.bind_eq_some_iff.mp read
      have good : positive P q ∧ P.acceptsPlan q row := by
        unfold guard at ready
        split at ready <;> first | assumption | contradiction
      cases Option.some.inj finish
      have ⟨a,b⟩ := List.forall_mem_append.mp done
      exact ⟨⟨good.1,(P.reads_iff_plan q).mpr ⟨row,good.2,a⟩⟩,ih.mp ⟨_,_,found,b⟩⟩
    · rintro ⟨⟨visible,yes⟩,other⟩
      obtain ⟨row,plan,done⟩ := (P.reads_iff_plan q).mp yes
      obtain ⟨i,here⟩ := P.premiseLists.reaches row
      obtain ⟨j,rest,read,all⟩ := ih.mpr other
      refine ⟨Nat.pair i j,row ++ rest,?_,List.forall_mem_append.mpr ⟨done,all⟩⟩
      simp [calls,here,visible,plan,read]

variable (choose : Nat → Option Received)

/-- Split the search rank between choosing the receiver and assigning
an independent plan to each of its questions. -/
def proposals : RuleSearch.Alternatives Received (fun b => b.site.Claim) where
  offer n := do
    let b ← choose n.unpair.1
    return ⟨b.site,← calls b.site.program b.questions n.unpair.2⟩
  program b := b.site.program.compiled
  asks b := b.questions

def program := (proposals choose).compile

instance : Finite (program choose).Site := inferInstanceAs (Finite (proposals choose).compile.Site)

theorem search :
    (∃ n, (program choose).search .start n) ↔
      ∃ i b, choose i = some b ∧ ∀ q ∈ b.questions, Family.answers b.site.program q := by
  rw [program,RuleSearch.Alternatives.search]
  constructor
  · rintro ⟨n,_,pick,run⟩
    unfold proposals at pick
    obtain ⟨b,offered,pick⟩ := Option.bind_eq_some_iff.mp pick
    obtain ⟨ps,called,found⟩ := Option.bind_eq_some_iff.mp pick
    cases Option.some.inj found
    refine ⟨_,_,offered,(calls_iff ..).mp ⟨_,ps,called,fun x mem => ?_⟩⟩
    exact (b.site.program.closed_iff _).mpr ((b.site.program.compiled_search x).mp (run x mem))
  · rintro ⟨i,b,offered,ok⟩
    obtain ⟨j,ps,read,done⟩ := (calls_iff ..).mpr ok
    refine ⟨Nat.pair i j,⟨b.site,ps⟩,?_,fun x mem => ?_⟩
    · simp [proposals,offered,read]
    · exact (b.site.program.compiled_search x).mpr ((b.site.program.closed_iff _).mp (done x mem))

theorem execution {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (o : Obj) (prior : G) :
    CallFirings.Live.Answers (program choose).entry X o prior .start () ↔
      ∃ i b, choose i = some b ∧ b.site.Witnessed ∧
        (∀ q ∈ b.questions, positive b.site.program q) ∧
        b.site.program.executePlans X o prior b.questions.get := by
  refine ((program choose).executes X o prior _).symm.trans
    ((search choose).trans (exists_congr fun i => exists_congr fun b => and_congr_right fun _ => ?_))
  rw [and_iff_right b.site.witnessed, Program.executePlans_iff]
  constructor
  · exact fun known => ⟨fun q mem => (known q mem).1,fun j => (known _ (List.get_mem _ j)).2⟩
  · rintro ⟨pos,run⟩ q mem
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp mem
    exact ⟨pos _ mem,run j⟩

#print axioms calls_iff
#print axioms search
#print axioms execution

end Received
end Mettapedia.GSLT.FamilyInterpretation.Positive
