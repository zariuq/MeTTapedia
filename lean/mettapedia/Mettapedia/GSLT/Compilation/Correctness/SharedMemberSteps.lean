module

public import Mettapedia.GSLT.Compilation.Correctness.SharedEvidence
public import Mettapedia.GSLT.Compilation.Correctness.MemberConversion

/-!
# Collection occurrences of a dependent object

A visit can use a different representative for each operand. The
original term, the term after these conversions and the term offered
to the premise are all formed at the same dependent type. A set must
account for each class exactly once. A bag or vector must account for
every occurrence. A run replays in the same finite table as the
conversions that selected its operands.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.SharedJudgments.Reading.ObjectProgram

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ModuleGrammar (Files)
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open DependentJudgments
open MemberPresentations (carrier)
open MemberConversion (Marks separates)
open ResolvedEquations (Tables)

variable {files : Files Atom} {r : Reading files} {γ : r.Caller} {a b : Term γ.depth}
  (p : r.ObjectProgram) (q : r.Boundary γ a b)
  (env : Engine.RelationEnv) (domain : Objects.Domain) (v : r.Supply γ)
  (xs : List Pattern) (site : MemberPresentations.Visit)

def original (xs : List Pattern) (site : MemberPresentations.Visit) :=
  site.context.fill (carrier site.kind xs)

structure MemberStep where
  written : Object (γ := γ) (original xs site) a
  representative : Object (γ := γ) site.input a
  members : MemberConversion.Reading r.entry.literals p.reading (v.provider env) xs site
  event : p.Event q env domain v site.focus

variable (h : Objects.Advice) (marks : Marks)

/-- Try the proposed operand list at this occurrence. The supplied
predicates are checked against the equations of the whole family. -/
def memberSteps (x : Object (γ := γ) (original xs site) a)
    (choose start finish : Objects.Proposal) (n : Nat) :
    List (p.MemberStep q env domain v xs site) :=
  let check := MemberConversion.inspect r.entry.literals p.reading (v.provider env) xs site marks
  if ok : check.run n then
    match Objects.admitWith r.language.entry γ.context site.input a choose,
        Objects.admitWith r.language.entry γ.context site.focus a start with
    | some y,some z =>
      (p.moves q env domain v h z finish n).map fun event =>
        ⟨x,y,(check.sound n ok).1,event⟩
    | _,_ => []
  else []

/-- A fixed list of predicates suffices exactly when it distinguishes
the surviving classes. In particular no predicates are needed for a
vector, a bag or a set with at most one surviving member. -/
theorem MemberStep.seen (m : p.MemberStep q env domain v xs site) :
    (∃ i j k l, ∀ n ≥ l, m ∈ p.memberSteps q env domain v xs site h marks m.written
      (fun cs => (Listing.receipts cs).atRank i)
      (fun cs => (Listing.receipts cs).atRank j)
      (fun cs => (Listing.receipts cs).atRank k) n) ↔
      separates r.entry.literals p.signature marks site := by
  let check := MemberConversion.inspect r.entry.literals p.reading (v.provider env) xs site marks
  constructor
  · rintro ⟨i,j,k,l,all⟩
    have seen := all l le_rfl
    by_cases ok : check.run l
    · exact (check.sound l ok).2
    · dsimp only [check] at ok
      simp only [memberSteps,dite_eq_right ok] at seen
      contradiction
  · intro separated
    obtain ⟨i,chosen⟩ := Objects.eventually _ _ _ _ m.representative
    obtain ⟨j,source⟩ := Objects.eventually _ _ _ _ m.event.input
    obtain ⟨k,d,occurs⟩ := Event.seen p q env domain v h m.event
    obtain ⟨l,valid⟩ := check.complete ⟨m.members,separated⟩
    refine ⟨i,j,k,max d l,fun n le => ?_⟩
    have good := valid n ((le_max_right ..).trans le)
    dsimp only [check] at good
    unfold Objects.search at chosen source
    simp only [memberSteps,dite_eq_left good,chosen,source]
    exact List.mem_map.mpr ⟨m.event,occurs n ((le_max_left ..).trans le),rfl⟩

theorem MemberStep.converted (m : p.MemberStep q env domain v xs site) :
    ∃ B : Tables r.entry.literals p.reading, ∃ d : Witness, ∃ vs : List p.Visit,
      let image := ScopedContexts.compile (v.provider env) B.language
      ConditionalExecution.conversion image (site.comparison xs) (site.comparison site.observed) ∧
      d.mapRules (TypedFirings.origin p.sites B.rewrites) = m.event.proof ∧
      (AuthoredStages.RuleObservations.positions d).mapM (fun i => B.rewrites[i]?) = some vs ∧
      vs.map ResolvedCollections.Visit.offer = m.event.data ∧
      ∀ select, ScopedContexts.fires .presentation select image site.focus d m.event.target := by
  obtain ⟨vs,ran,issued⟩ := m.event.checked
  obtain ⟨B,h⟩ := MemberConversion.Reading.converted _ _ _ _ _ m.members
  let V : Tables r.entry.literals p.reading := ⟨[],vs⟩
  let D := B.join V
  have kept := (B.left V).conversion (v.provider env) _ _ h
  obtain ⟨d,seen,back,visits⟩ := DeclarationFamilies.replay _ _ ran D (fun _ x => (B.right V).2 x)
  exact ⟨D,d,vs,(ConditionalExecution.conversion_iff ..).mpr kept,back,visits,issued,fun select =>
    (ScopedContexts.fires_iff _ _ .presentation select _ _ _).mpr
      ((checkStep_eq_some_iff ..).mp seen)⟩

theorem MemberStep.modulo (m : p.MemberStep q env domain v xs site)
    (before : (carrier site.kind xs).hasCanonicalBinderMetadata)
    (after : (carrier site.kind site.observed).hasCanonicalBinderMetadata) :
    ∃ B : Tables r.entry.literals p.reading,
      StepModulo (v.provider env) B.language (original xs site) m.event.target := by
  obtain ⟨B,d,_,eq,_,_,_,run⟩ := MemberStep.converted p q env domain v xs site m
  have moved := (ConditionalExecution.conversion_iff ..).mp eq
  simp only [MemberPresentations.Visit.comparison,
    Pattern.eraseBinderMetadata_eq_self_of_canonical before,
    Pattern.eraseBinderMetadata_eq_self_of_canonical after] at moved
  have raw : StepValid (v.provider env) B.language site.focus d m.event.target :=
    (ScopedContexts.fires_iff _ _ .presentation _ _ _ _).mp (run (fun _ => true))
  exact ⟨B,site.focus,m.event.target,moved,stepWith_equational_of_presentation _ ⟨d,raw⟩,
    (equivalentSetoid (v.provider env) B.language).iseqv.refl _⟩

#print axioms MemberStep.seen
#print axioms MemberStep.converted
#print axioms MemberStep.modulo

end Mettapedia.GSLT.Compilation.Correctness.SharedJudgments.Reading.ObjectProgram
