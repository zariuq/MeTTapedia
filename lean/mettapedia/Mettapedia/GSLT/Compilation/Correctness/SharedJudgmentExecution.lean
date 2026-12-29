module

public import Mettapedia.GSLT.Compilation.Correctness.SharedMemberSteps
public import Mettapedia.GSLT.Compilation.Correctness.DeclarationFamilies
public import Mettapedia.GSLT.Compilation.Correctness.ResolvedEquationUseShared

/-!
# Finite observations of a dependent judgment system

The declarations and all replies come from the same selected source.
An observation of the underlying computation ranges over finite lists
of checked rule and equation uses. A single list can contain different
readings of the same declaration.

A typed step is an event with both endpoint receipts. Forgetting the
receipts yields a contraction of the underlying computation with the
same ordered visits. No converse from an untyped observation is assumed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.SharedJudgments.Reading.ObjectProgram

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open ModuleGrammar (Files Reader)
open DependentJudgments (Term)
open Control.FairOccurrenceEnumeration (Enumerates)
open IndexedOperational IndexedOperational.OperationalColimits

variable {files : Files Atom} {r : Reading files} {γ : r.Caller}
  (p : r.ObjectProgram) (env : Engine.RelationEnv)
  (v : r.Supply γ) (s : Pattern) (what : IndexedOperational.OperationalColimits.Test)

def runWith :=
  ResolvedEquations.search r.entry.literals p.reading fun B =>
    JointDerivation.Discovery.run B.language (ResidualQueries.Scoped.program (v.provider env) B.language) s what

theorem exhaustive : Enumerates (p.runWith env v s what)
    (fun z => ∃ B : p.LawTable, what.holds (B.stage (v.provider env)).source s z) := by
  apply ResolvedEquations.search_exact r.entry.literals p.reading
    (fun B => JointDerivation.Discovery.exact_at (v.provider env) B.language s what)
  intro B D inside z h
  obtain ⟨step,_⟩ := inside.extension (v.provider env)
  let f : OperationalTranslation (B.stage (v.provider env)).source
      (D.stage (v.provider env)).source :=
    ⟨id,fun seen => step.conversion _ _ seen,step.proper⟩
  exact what.carry f h

theorem supported {n z} (seen : z ∈ p.runWith env v s what n) :
    r.Ready γ ∧ ∃ B : p.LawTable, ∃ f : (r.supply γ env B.language).Batch,
      f.rows = v.answers.map (·.use) ∧ what.holds f.stage.source s z := by
  obtain ⟨B,h⟩ := (p.exhaustive env v s what).sound n z seen
  let f : (r.supply γ env B.language).Batch :=
    ⟨_,(r.batch γ _).mp ⟨v.answers,rfl,v.approved⟩⟩
  exact ⟨v.ready,B,f,rfl,h⟩

theorem observed (γ : r.Caller) (z : Pattern) :
    (∃ (supply : r.Supply γ) (n : Nat), z ∈ p.runWith env supply s what n) ↔
      r.Ready γ ∧ ∃ B : p.LawTable, what.holds (r.supply γ env B.language).theory s z := by
  constructor
  · rintro ⟨supply,_,hit⟩
    obtain ⟨ready,B,f,_,holds⟩ := p.supported env supply s what hit
    exact ⟨ready,B,((r.supply γ env B.language).finite what s z).mp ⟨f,holds⟩⟩
  · rintro ⟨ready,B,holds⟩
    obtain ⟨f,shown⟩ := ((r.supply γ env B.language).finite what s z).mpr holds
    obtain ⟨e,good⟩ := (r.submitted_iff γ).mpr ready
    obtain ⟨ps,same,legal⟩ := (r.batch γ _).mpr f.approved
    let supply : r.Supply γ := ⟨e,good,ps,legal⟩
    have provider : supply.provider env = f.provider := by
      simp only [supply,Supply.provider,ConversionReads.Supply.Batch.provider,same,Reading.supply]
    obtain ⟨n,later⟩ := (p.exhaustive env supply s what).complete z
      ⟨B,by rw [provider]; exact shown⟩
    exact ⟨supply,n,later n le_rfl⟩

/-- Interleave the ranks of the caller's context and replies with the
search for a computation. The resulting pair retains its actual evidence.
In particular, two different proofs of one premise can both occur. -/
def discover (γ : r.Caller) (n : Nat) : List (r.Supply γ × Pattern) :=
  let inputs := (DependentJudgments.Listing.receipts γ.requirements).product r.replies.lists
  (List.range (n+1)).flatMap fun k =>
    match inputs.atRank k with
    | none => []
    | some (e,ps) =>
      match r.submit γ e ps with
      | none => []
      | some supply => (p.runWith env supply s what n).map (supply,·)

theorem discoveries (γ : r.Caller) : Enumerates (p.discover env s what γ)
    (fun item => ∃ B : p.LawTable,
      what.holds (B.stage (item.1.provider env)).source s item.2) := by
  let inputs := (DependentJudgments.Listing.receipts γ.requirements).product r.replies.lists
  constructor
  · intro n item seen
    obtain ⟨k,_,hit⟩ := List.mem_flatMap.mp seen
    split at hit
    · contradiction
    split at hit
    · contradiction
    obtain ⟨z,member,rfl⟩ := List.mem_map.mp hit
    exact (p.exhaustive env _ s what).sound n z member
  · rintro ⟨supply,z⟩ h
    obtain ⟨i,found⟩ := inputs.reaches (supply.context,supply.answers)
    obtain ⟨j,later⟩ := (p.exhaustive env supply s what).complete z h
    refine ⟨max i j,fun n le => List.mem_flatMap.mpr
      ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le ((le_max_left ..).trans le)),?_⟩⟩
    unfold inputs at found
    simp only [found,(supply.supplied env).1]
    exact List.mem_map.mpr ⟨z,later n ((le_max_right ..).trans le),rfl⟩

theorem observations_from_source (R : Reader) (input : Files String) (γ : r.Caller) (z : Pattern) :
    (∃ i tree, (tree,⟨files,r⟩) ∈ R.enumerate input choose i ∧ r.objects = .ok p ∧
      ∃ (supply : r.Supply γ) (j : Nat), ∀ n ≥ j, (supply,z) ∈ p.discover env s what γ n) ↔
      R.Parses input files ∧ r.Ready γ ∧
        ∃ B : p.LawTable, what.holds (r.supply γ env B.language).theory s z := by
  rw [← r.issued,← p.observed env s what γ z]
  constructor
  · rintro ⟨i,tree,parsed,_,supply,j,seen⟩
    have h := (p.discoveries env s what γ).sound _ _ (seen j le_rfl)
    obtain ⟨n,later⟩ := (p.exhaustive env supply s what).complete z h
    exact ⟨⟨i,tree,parsed⟩,supply,n,later n le_rfl⟩
  · rintro ⟨⟨i,tree,parsed⟩,supply,j,hit⟩
    exact ⟨i,tree,parsed,r.objects_issued p,supply,(p.discoveries env s what γ).complete _
      ((p.exhaustive env supply s what).sound j z hit)⟩

variable {a b : Term γ.depth} {q : r.Boundary γ a b}
  {domain : DependentJudgments.Objects.Domain} {s : Pattern}

/-- The very same checked answers and ordered visits support the
underlying contraction. They need no re-elaboration of the host. -/
theorem Event.projected (z : p.Event q env domain v s) :
    ∃ n, ∀ k ≥ n, z.target ∈ p.runWith env v s .contraction k := by
  obtain ⟨vs,ran,_⟩ := z.checked
  let B : p.LawTable := ⟨[],vs⟩
  obtain ⟨d,seen,_⟩ := DeclarationFamilies.replay _ _ ran B (fun _ x => x)
  have raw : StepValid (v.provider env) B.language s d z.target :=
    (checkStep_eq_some_iff ..).mp seen
  apply (p.exhaustive env v s .contraction).complete
  have eq := (equivalentSetoid (v.provider env) B.language).iseqv
  exact ⟨B,s,z.target,eq.refl _,stepWith_equational_of_presentation _ ⟨d,raw⟩,eq.refl _⟩

/-- A representative of a collection can be chosen by conversion at
its occurrence. The originating term still has a contraction in the
same underlying computation, using the very same replies. -/
theorem MemberStep.projected {xs : List Pattern} {site : MemberPresentations.Visit}
    (m : p.MemberStep q env domain v xs site)
    (before : (MemberPresentations.carrier site.kind xs).hasCanonicalBinderMetadata)
    (after : (MemberPresentations.carrier site.kind site.observed).hasCanonicalBinderMetadata) :
    ∃ n, ∀ k ≥ n, m.event.target ∈ p.runWith env v (original xs site) .contraction k :=
  (p.exhaustive env v (original xs site) .contraction).complete _
    (MemberStep.modulo p q env domain v xs site m before after)

#print axioms discoveries
#print axioms observations_from_source
#print axioms MemberStep.projected
#print axioms exhaustive
#print axioms supported
#print axioms observed
#print axioms Event.projected

end Mettapedia.GSLT.Compilation.Correctness.SharedJudgments.Reading.ObjectProgram
