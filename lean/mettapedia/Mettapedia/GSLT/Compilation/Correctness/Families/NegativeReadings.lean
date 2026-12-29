module

public import Mettapedia.GSLT.Compilation.Correctness.Families.AcceptedImages
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.WrittenConditions
public import Mettapedia.GSLT.Compilation.Correctness.Execution.FinishedSearch

/-!
# Negative premises along written family arrows

The reader determines the denial names and the unique meaning of each
installation. An open interpretation can nevertheless introduce an
answer that the source lacks. A sufficient local condition for carrying
a denial is that every answer at the receiver lifts to an answer at the
source. Only the generating arrows need this check.

The search for a finite batch uses the declarations of the selected
stages. To enumerate evidence of absence it also needs terminating
answer tables for the denied questions. These are separate hypotheses.
A finite prefix with no answer is never used for this purpose.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual

open _root_.CategoryTheory
open Mettapedia.Computability.PrefixEnumeration (Enumeration)
open Mettapedia.GSLT.Control.ListedStageRoutes (listed)
open Mettapedia.GSLT.TheoryWithNot (Negations)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open InferenceTheory (inject)
open DependentJudgments

namespace Submission

variable (s : Submission)

abbrev negative := s.program.negations s.stage.denials

noncomputable def facts : Set s.Claim := s.stage.unique_meaning.exists.choose

theorem means : s.negative.theory.Meaning s.facts :=
  s.stage.unique_meaning.exists.choose_spec

/-- Only the question with no answer has to have a terminating search
to contribute a negative fact. A run with answers may continue forever. -/
structure Tables where
  rows : s.Claim → Nat → Option (List s.Claim)
  closed : ∀ q n ys, rows q n = some ys →
    q ∈ s.negative.denials ∧ ∃ asked found, s.program.system.Finished (s.negative.lacking s.facts) asked found ∧
      s.negative.denied q ⊆ asked ∧ ∀ x, x ∈ ys ↔ x ∈ s.negative.denied q ∧ x ∈ found
  ends : ∀ q ∈ s.negative.denials, (∀ x ∈ s.negative.denied q, x ∉ s.facts) → ∃ n ys, rows q n = some ys

namespace Tables

variable {s : Submission} (t : s.Tables)

def empty (q : s.Claim) (n : Nat) := (t.rows q n).any List.isEmpty

theorem empty_iff (q : s.Claim) : s.negative.lacking s.facts q ↔ ∃ n, t.empty q n := by
  constructor
  · rintro ⟨neg,no⟩
    obtain ⟨n,ys,done⟩ := t.ends q neg no
    obtain ⟨_,_,_,closed,_,listed⟩ := t.closed q n ys done
    refine ⟨n,(Option.any_eq_true ..).mpr ⟨ys,done,List.isEmpty_iff.mpr ?_⟩⟩
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x there
    obtain ⟨asked,found⟩ := (listed x).mp there
    exact no x asked ((s.negative.meaning_iff.mp s.means x).mpr (closed.sound x found))
  · rintro ⟨n,empty⟩
    obtain ⟨ys,done,no⟩ := (Option.any_eq_true ..).mp empty
    obtain ⟨neg,_,_,closed,all,listed⟩ := t.closed q n ys done
    refine ⟨neg,fun x asked yes => ?_⟩
    have mem := (listed x).mpr ⟨asked,closed.complete ((s.negative.meaning_iff.mp s.means x).mp yes) (all asked)⟩
    rw [List.isEmpty_iff.mp no] at mem
    exact List.not_mem_nil mem

/-- The declarations remain the ordinary alternatives. An additional
label supplies a finite table for a negative premise. -/
def code : Code (s.program.system.adjoin (s.negative.lacking s.facts)) :=
  s.program.code.adjoin (Enumeration.encodable Nat) t.empty t.empty_iff

end Tables

/-- A program with no negative calls needs no table computation. -/
def noTables (noneWritten : Denial.indices s.program.root.judgments = []) : s.Tables where
  rows _ _ := none
  closed _ _ _ := nofun
  ends q negative := by
    obtain ⟨d,mem,_⟩ := negative
    rw [Except.ok.inj (s.stage.read_denials.symm.trans (s.program.without_denials noneWritten))] at mem
    exact (List.not_mem_nil mem).elim

/-- New answers at a negative question must come from old answers.
No reflection is required at unrelated judgments. -/
structure LiftsAnswers (t : Submission) (f : s.Claim → t.Claim) : Prop where
  names : ∀ x ∈ s.negative.denials, f x ∈ t.negative.denials
  back : ∀ x ∈ s.negative.denials, ∀ y ∈ t.negative.denied (f x), y ∈ t.facts →
    ∃ z ∈ s.negative.denied x, z ∈ s.facts ∧ f z = y

theorem LiftsAnswers.lacking {s t : Submission} {f : s.Claim → t.Claim} (lift : s.LiftsAnswers t f)
    {x : s.Claim} (lacks : s.negative.lacking s.facts x) :
    t.negative.lacking t.facts (f x) := by
  refine ⟨lift.names x lacks.1,fun y mem yes => ?_⟩
  obtain ⟨z,there,proved,_⟩ := lift.back x lacks.1 y mem yes
  exact lacks.2 z there proved

theorem no_lift_of_new {s t : Submission} {f : s.Claim → t.Claim} {x : s.Claim}
    (lacks : s.negative.lacking s.facts x) {y : t.Claim}
    (asked : y ∈ t.negative.denied (f x)) (new : y ∈ t.facts) : ¬s.LiftsAnswers t f :=
  fun lift => (lift.lacking lacks).2 y asked new

theorem no_denials_lift (noneWritten : Denial.indices s.program.root.judgments = [])
    (t : Submission) (f : s.Claim → t.Claim) : s.LiftsAnswers t f := by
  have none (q : s.Claim) (neg : q ∈ s.negative.denials) : False := by
    obtain ⟨d,mem,_⟩ := neg
    rw [Except.ok.inj (s.stage.read_denials.symm.trans (s.program.without_denials noneWritten))] at mem
    exact List.not_mem_nil mem
  exact ⟨fun q neg => (none q neg).elim,fun q neg => (none q neg).elim⟩

end Submission

namespace Actions

variable {J : Type} [SmallCategory J] [DecidableEq J] {P : PresentedRoutes.Presentation J}
    (s : Actions P)

def LiftsAnswers : Prop := ∀ {i j : J} (u : i ⟶ j), listed P.arrows u →
    (s.input i).LiftsAnswers (s.input j) (s.act u)

variable (free : P.Free) (supported : P.Supported) (lifts : s.LiftsAnswers)

include free lifts in
theorem lack_along {i j : J} (u : i ⟶ j) (x : (s.input i).Claim)
    (lacks : (s.input i).negative.lacking (s.input i).facts x) :
    (s.input j).negative.lacking (s.input j).facts (s.act u x) := by
  induction free.generated u with
  | of u listed => exact (lifts u listed).lacking lacks
  | id => rwa [s.unit]
  | comp_of u v _ hv ih =>
    rw [s.join]
    exact (lifts v hv).lacking (ih x lacks)

/-- Generate the semantics from the installations over the quotient
of the routes by the diagram equations. -/
noncomputable def withDenials (lifts : s.LiftsAnswers) :
    Negations.Family ((P.diagram free supported (s.diagram free) (s.respects free)).F ⋙ systems) :=
  Negations.Family.overRoutes P (fun i => (s.input i).negative) (fun i => (s.input i).facts)
    (fun i => (s.input i).means) (s.lack_along free lifts)

variable (tables : ∀ i, (s.input i).Tables)
    {sites : List J} {links : List Nat} (ne : sites ≠ []) (inside : P.Inside sites.toFinset links)
    {V : Type} {m : Nat} (src : V → sites.toFinset) (claim : ∀ v, (s.input (src v).val).Claim)
    (goals : Fin m → V)

/-- The search reads the declarations and table enumeration of one
receiving stage. The meaning of the family is absent from the algorithm. -/
def searchWithNot (sites : List J) (ne : sites ≠ []) (links : List Nat)
    (src : V → sites.toFinset) (claim : ∀ v, (s.input (src v).val).Claim) (n : Nat) : Bool :=
  P.search sites ne links (fun k legs =>
    letI : DecidableEq ((s.input k).program.system.adjoin
        ((s.input k).negative.lacking (s.input k).facts)).Judgment :=
      inferInstanceAs (DecidableEq (s.input k).Claim)
    (tables k).code.tryAll fun i => ([], s.act (legs _ (src (goals i)).property) (claim (goals i)))) n

variable {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (o : Obj) (prior : G)

include inside in
/-- One finite batch with local hypotheses in the sequents and a
joint choice of all the negative facts used at the receiver. -/
theorem negative_batch :
    let F := s.diagram free
    let D := (P.diagram free supported F (s.respects free)).F ⋙ systems
    let N := s.withDenials free supported lifts
    let holds := ∀ i, inject D (P.project.obj (src (goals i)).val) (claim (goals i)) ∈ N.limitHolds
    ((∃ n, s.searchWithNot tables goals sites ne links src claim n) ↔ holds) ∧
      (holds ↔ ∃ k word legs, P.Certified sites.toFinset links k word legs ∧
        (s.input k).Witnessed ∧ ∃ known : List (s.input k).Claim,
          (∀ q ∈ known, (s.input k).negative.lacking (s.input k).facts q) ∧
          Code.execute X o prior (S := (s.input k).program.system)
            (fun i => (known, s.act (legs _ (src (goals i)).property) (claim (goals i))))) := by
  let N := s.withDenials free supported lifts
  let eq : ∀ i : J, DecidableEq (N.stages.obj (P.project.obj i)).Judgment :=
    fun i => inferInstanceAs (DecidableEq (s.input i).Claim)
  refine ⟨N.compile_iff P free supported inside src claim goals ne (fun i => (tables i).code) (deq := eq),?_⟩
  refine (execution_iff_with_not P (s.diagram free) src claim goals X o prior free supported
    (s.respects free) inside N).trans ?_
  refine exists_congr fun k => exists_congr fun word => exists_congr fun legs =>
    and_congr_right fun _ => ?_
  exact (and_iff_right (s.input k).stage.issued).trans (and_iff_right (s.input k).witnessed).symm

#print axioms negative_batch
#print axioms lack_along
#print axioms withDenials
#print axioms Submission.Tables.empty_iff
#print axioms Submission.no_lift_of_new

end Actions

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual

namespace Mettapedia.GSLT.FamilyInterpretation.Problem

open _root_.CategoryTheory
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open IndCompiler IndCompiler.Contextual

variable {r : ModuleGrammar.Reader} {lookup : String → Option Doc} {q : Inquiry}
    (p : Problem r lookup q) {qs : p.Batch} (ok : p.read = .ok qs) {k : Nat}
    (yes : p.verified k) (strict : p.diagram.allLinks Receiving.openAt k)

/-- Every generator acts on the installed rules at its actual endpoints. -/
abbrev checkedRules (ok : p.read = .ok qs) (yes : p.verified k)
    (strict : p.diagram.allLinks Receiving.openAt k) : Actions p.plan.square.shape.index :=
  Positive.Family.ruleActions (t := p.family ok yes)
    (p.diagram.open_family (p.diagram.open_actions strict) (p.accepted ok).1)

/-- A written batch with negative premises. Its program uses the
checked declarations of the receiving stage, including the providers
at that stage. Only lifting of answers to denied questions and the
termination of the relevant tables remain as additional conditions. -/
theorem search_with_not (tables : ∀ i, ((p.checkedRules ok yes strict).input i).Tables)
    (lifts : (p.checkedRules ok yes strict).LiftsAnswers)
    {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (o : Obj) (prior : G) :
    let d := p.plan.square
    let s := p.checkedRules ok yes strict
    let src := fun _ : Fin qs.length => p.site
    let claim := fun i : Fin qs.length => (qs.get i).val
    (∃ n, s.searchWithNot tables id d.shape.objects d.shape.nonempty d.shape.edges src claim n) ↔
      ∃ z word legs, d.shape.index.Certified d.shape.objects.toFinset d.shape.edges z word legs ∧
        load r lookup d.vertices.entries[z.name].site = .ok (s.input z).stage ∧
        (s.input z).Witnessed ∧ ∃ known : List (s.input z).Claim,
          (∀ x ∈ known, (s.input z).negative.lacking (s.input z).facts x) ∧
          Code.execute X o prior (S := (s.input z).program.system)
            (fun i => (known, (p.diagram.path (legs _ p.site.property)).claim (claim i))) := by
  let d := p.plan.square
  let s := p.checkedRules ok yes strict
  obtain ⟨answers,execution⟩ := s.negative_batch d.shape.graph.free
    (d.supported p.diagram.source.cone) lifts tables d.shape.nonempty d.shape.inside
    (fun _ : Fin qs.length => p.site) (fun i => (qs.get i).val) id X o prior
  refine (answers.trans execution).trans ?_
  refine exists_congr fun z => exists_congr fun word => exists_congr fun legs =>
    and_congr_right fun _ => ?_
  exact (and_iff_right (p.diagram.source.readings.installed z.name)).symm

#print axioms search_with_not

end Mettapedia.GSLT.FamilyInterpretation.Problem
