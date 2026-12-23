module

public import Mettapedia.GSLT.Compilation.Correctness.ProgramSum
public import Mettapedia.GSLT.Compilation.Correctness.Families.VisitQuestions

/-!
# One search for judgments and operational tests at a chosen stage

A caller can mix paths, judgments and tests on two points. The
compiled program first chooses the interpretation for the entire
batch. It gives each judgment its own plan and sends each operational
test to the positions selected by the question. Negative and universal
questions retain their separate semantics in VisitQuestions.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation.Cospan

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Document
open IndCompiler IndCompiler.Contextual
open RuleSearch (Alternatives)
open Mettapedia.GSLT.FamilyInterpretation.Positive (Received)
open LbnfDecode (Decode)

namespace Local

variable (s : Submission)

/-- A judgment invokes the compiled stage. An observation can open
extra positions in its own step without changing the stage's rules. -/
def call : Option Frames.Scope → Type
  | none => s.Claim
  | some _ => Frames.Question s.program

def component : ∀ i, RuleSearch.Program (call s i)
  | none => s.program.compiled
  | some p => Frames.program (p.positions s.program)

abbrev Task := Sigma (call s)

def compiled := RuleSearch.Components.program (component s)

variable {s}

def success (u : Task s) : Prop := ∃ n, (compiled s).search u n

theorem plain (q : s.Claim) : success (s := s) ⟨none,q⟩ ↔ s.program.closed q :=
  (RuleSearch.Components.search (component s) (i := none) q).trans
    ((s.program.compiled_search q).trans (s.program.closed_iff q).symm)

theorem measured (p : Frames.Scope) (q : Frames.Question s.program) :
    success (s := s) ⟨some p,q⟩ ↔
      (Frames.Observation.test (P := s.program) p q).holds Frames.source :=
  (RuleSearch.Components.search (component s) (i := some p) q).trans
    ((Frames.search _ q).trans
      ⟨q.1.carry (Frames.source p s.program).iso.hom,
        q.1.carry (Frames.source p s.program).iso.inv⟩)

def searchable : Local s → Prop
  | .statement _ | .observation (.test ..) => True
  | _ => False

def tasks : Local s → Nat → Option (List (Task s))
  | .statement q,n =>
    (Received.calls s.program [q] n).map (List.map (Sigma.mk (β := call s) none))
  | .observation (.test p q),_ => some [⟨some p,q⟩]
  | _,_ => none

theorem tasks_iff (q : Local s) :
    (∃ n ps, q.tasks n = some ps ∧ ∀ x ∈ ps, success x) ↔ q.searchable ∧ q.holds := by
  cases q with
  | statement q =>
    simp only [searchable,true_and,holds,tasks]
    have iff := Received.calls_iff s.program [q]
    simp only [List.forall_mem_singleton] at iff
    rw [← iff]
    constructor
    · rintro ⟨n,ps,asked,ok⟩
      obtain ⟨xs,read,rfl⟩ := Option.map_eq_some_iff.mp asked
      exact ⟨n,xs,read,fun x mem => (plain x).mp (ok _ (List.mem_map_of_mem mem))⟩
    · rintro ⟨n,xs,read,ok⟩
      refine ⟨n,_,by rw [read]; rfl,?_⟩
      intro x mem
      obtain ⟨y,kept,rfl⟩ := List.mem_map.mp mem
      exact (plain y).mpr (ok y kept)
  | observation o =>
    cases o <;> simp [tasks,searchable,holds,measured]

def distribute : List (Local s) → Nat → Option (List (Task s))
  | [],_ => some []
  | q :: qs,n => do
    let row ← q.tasks n.unpair.1
    return row ++ (← distribute qs n.unpair.2)

theorem distribute_iff (qs : List (Local s)) :
    (∃ n ps, distribute qs n = some ps ∧ ∀ x ∈ ps, success x) ↔
      ∀ q ∈ qs, q.searchable ∧ q.holds := by
  induction qs with
  | nil => simp [distribute]
  | cons q qs ih =>
    rw [List.forall_mem_cons,← tasks_iff,← ih]
    constructor
    · rintro ⟨n,ps,seen,done⟩
      rw [distribute] at seen
      obtain ⟨head,first,seen⟩ := Option.bind_eq_some_iff.mp seen
      obtain ⟨tail,rest,all⟩ := Option.bind_eq_some_iff.mp seen
      cases Option.some.inj all
      have ⟨one,two⟩ := List.forall_mem_append.mp done
      exact ⟨⟨_,_,first,one⟩,⟨_,_,rest,two⟩⟩
    · rintro ⟨⟨i,head,seen,one⟩,⟨j,tail,read,two⟩⟩
      exact ⟨Nat.pair i j,head ++ tail,by simp [distribute,seen,read],List.forall_mem_append.mpr ⟨one,two⟩⟩

end Local

/-- The receiving installation is chosen once. Every local task
carries an index of this installation's program. -/
abbrev Work := Σ s : Submission, List (Local.Task s)

namespace Request

variable {r : ModuleGrammar.Reader} {lookup : String → Option Doc}
  {file family name : String} (p : Request r lookup file family name)

def schedule : Alternatives Work (fun v => Local.Task v.1) where
  offer n := do
    let d ← (p.atRank (choices n.unpair.1) n.unpair.2.unpair.1).toOption
    let qs ← (d.images.visits p.asked).toOption
    return ⟨d.tip.input,← Local.distribute qs n.unpair.2.unpair.2⟩
  program v := Local.compiled v.1
  asks v := v.2

abbrev mixed := p.schedule.compile

/-- All the positive questions that can be asked at one visit.
No bound on the number, order, or depth of the independent
subcomputations is assumed. -/
theorem mixed_iff :
    (∃ n, p.mixed.search .start n) ↔
      ∃ i k d qs, p.atRank i k = .ok d ∧ d.images.visits p.asked = .ok qs ∧
        ∀ q ∈ qs, q.searchable ∧ q.holds := by
  rw [mixed, Alternatives.search]
  constructor
  · rintro ⟨n,w,offer,done⟩
    unfold schedule at offer
    obtain ⟨d,seen,offer⟩ := Option.bind_eq_some_iff.mp offer
    obtain ⟨qs,read,offer⟩ := Option.bind_eq_some_iff.mp offer
    obtain ⟨ps,plans,offer⟩ := Option.bind_eq_some_iff.mp offer
    cases Option.some.inj offer
    exact ⟨_,_,d,qs,to_option.mp seen,to_option.mp read,
      (Local.distribute_iff qs).mp ⟨_,ps,plans,done⟩⟩
  · rintro ⟨i,k,d,qs,seen,read,yes⟩
    obtain ⟨n,rfl⟩ := choices_reach i
    obtain ⟨l,ps,ready,success⟩ := (Local.distribute_iff qs).mpr yes
    refine ⟨Nat.pair n (Nat.pair k l),⟨d.tip.input,ps⟩,?_,success⟩
    simp [schedule,seen,read,ready,Except.toOption]

/-- Every local question executes on the same installed source.
This also holds for a batch mixing the two frame policies. -/
theorem mixed_execution {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (z : Obj) (prior : G) :
    CallFirings.Live.Answers p.mixed.entry X z prior .start () ↔
      ∃ i k d qs, p.atRank i k = .ok d ∧ d.images.visits p.asked = .ok qs ∧
        d.tip.input.Witnessed ∧ (∃ v, submit r lookup v = .ok d.tip.input) ∧
        List.Forall₂ (fun x y => d.images.visit x = .ok y) (TypedDiagram.questions p.asked) qs ∧
        ∀ q ∈ qs, q.searchable ∧ q.runs X z prior := by
  refine ((p.mixed.executes X z prior _).symm.trans p.mixed_iff).trans ?_
  simp only [Local.runs_iff]
  constructor
  · rintro ⟨i,k,d,qs,chosen,read,done⟩
    exact ⟨i,k,d,qs,chosen,read,d.tip.input.witnessed,⟨d.tip.address.site,d.tip.found⟩,
      (d.images.ordered_visits read).2,done⟩
  · rintro ⟨i,k,d,qs,chosen,read,_,_,_,ok⟩
    exact ⟨i,k,d,qs,chosen,read,ok⟩

#print axioms Local.distribute_iff
#print axioms mixed_iff
#print axioms mixed_execution

end Request

end Mettapedia.GSLT.FamilyInterpretation.Cospan
