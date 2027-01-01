module

public import Mettapedia.GSLT.Compilation.Correctness.MemberReplay
public import Mettapedia.GSLT.Compilation.Correctness.DependentGuardReplay

/-!
# Ordered dependent evidence at a quantified call

A visit has a record at each position, including repeated positions of
a bag. Each record must justify its own request and the tuple from
which its own reply was obtained. Sharing the supply of tuples across
the derivation does not authorize exchanging their citations.

The selected premise may follow other calls. Its actual index,
assignment and local scope are recovered by replay of that prefix.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Guards

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match
open Mettapedia.GSLT.LanguageDef.ModuleSource (ApplicationPolicy)
open AuthoredCompilation
open ContextualReduction (Judgment)
open RelationReads (Use Available extend)
open MemberPresentations (Visit carrier)

variable {L : Language}

structure Member (L : Language) where
  citation : CitationFor L
  answer : Bindings

def Member.witness (p : Member L) := Witness.base p.answer

structure Traversal where
  frame : Frame
  before : Bindings
  collection : String
  member : String
  relation : String
  arguments : List Pattern

namespace Traversal

def body (r : Traversal) := Premise.relationQuery r.relation r.arguments

def localFrame (r : Traversal) :=
  Inputs.schematic.localSites r.frame r.collection r.member r.body

def atMember (r : Traversal) (x : Pattern) := bindParameter r.before r.member x

variable (γ : Caller L) (r : Traversal)

def receipts (x : Pattern) (u : Use) :=
  (Guard.accept (some r.localFrame) (r.atMember x) r.arguments u.result).filterMap
    (mergeBindings (r.atMember x))

def valid (x : Pattern) (p : Member L) : Bool :=
  let u := p.citation.use
  verified γ p.citation && r.relation == u.relation &&
    Guard.offer (some r.localFrame) (r.atMember x) r.arguments == some u.request &&
    decide (p.answer ∈ r.receipts x u)

structure Justified (x : Pattern) (p : Member L) : Prop where
  reviewed : ∃ q, request γ p.citation.use = some q ∧ review L #[] q p.citation.proof
  head : r.relation = p.citation.use.relation
  actual : Guard.offer (some r.localFrame) (r.atMember x) r.arguments = some p.citation.use.request
  answer : p.answer ∈ r.receipts x p.citation.use

theorem valid_iff {x : Pattern} {p : Member L} : valid γ r x p ↔ Justified γ r x p := by
  simp only [valid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  have read : verified γ p.citation ↔
      ∃ q, request γ p.citation.use = some q ∧ review L #[] q p.citation.proof := by
    unfold verified
    cases request γ p.citation.use <;> simp
  rw [read]
  exact ⟨fun ⟨⟨⟨a,b⟩,c⟩,d⟩ => ⟨a,b,c,d⟩,fun h => ⟨⟨⟨h.reviewed,h.head⟩,h.actual⟩,h.answer⟩⟩

theorem requested {x : Pattern} {p : Member L} (ok : Justified γ r x p)
    {l : LanguageDef.Source} {env : Engine.RelationEnv} (present : Available l env p.citation.use) :
    PremiseValid env l r.localFrame (r.atMember x) r.body p.witness p.answer := by
  apply Inputs.PremiseValid.base (by rfl)
  rw [body,Guard.read_query,Inputs.scope,Guard.query]
  refine List.mem_flatMap.mpr ⟨p.citation.use.result,?_,ok.answer⟩
  rw [Guard.provided,ok.actual,ok.head]
  exact present

def check : List Pattern → List (Member L) → Bool
  | [],[] => true
  | x :: xs,p :: ps => valid γ r x p && check xs ps
  | _,_ => false

theorem check_iff {xs : List Pattern} {ps : List (Member L)} :
    check γ r xs ps ↔ List.Forall₂ (Justified γ r) xs ps := by
  induction xs generalizing ps with
  | nil => cases ps <;> simp [check]
  | cons x xs ih => cases ps <;> simp [check,valid_iff,ih]

theorem holds {l : LanguageDef.Source} {env : Engine.RelationEnv}
    {xs : List Pattern} {ps : List (Member L)}
    (ok : List.Forall₂ (Justified γ r) xs ps)
    (available : ∀ p ∈ ps, Available l env p.citation.use) :
    ForAllValid env l r.localFrame r.before r.member r.body xs (ps.map Member.witness) := by
  induction ok with
  | nil => exact .nil
  | cons h _ ih =>
    exact .cons (requested γ r h (available _ List.mem_cons_self))
      (ih fun p m => available p (List.mem_cons_of_mem _ m))

theorem supplied {xs : List Pattern} {ps : List (Member L)}
    (ok : List.Forall₂ (Justified γ r) xs ps) :
    (ps.map Member.citation).all (verified γ) := by
  induction ok with
  | nil => rfl
  | cons h _ ih =>
    have first := (valid_iff γ r).mpr h
    exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp first).1).1).1,ih⟩

end Traversal

structure RecordAt (L : Language) where
  rule : Nat
  initial : Bindings
  previous : List Witness
  members : List (Member L)
  later : List Witness

namespace RecordAt

variable (p : RecordAt L)

def witness := Witness.rule p.rule p.initial
  (p.previous ++ Witness.forAll (p.members.map Member.witness) :: p.later)

def environment (base : Engine.RelationEnv) :=
  extend base ((p.members.map Member.citation).map (·.use))

def locate (base : Engine.RelationEnv) (l : LanguageDef.Source) : Option Traversal := do
  let r ← l.rewrites[p.rule]?
  let .forAll xs name (.relationQuery pred args) ← r.premises[p.previous.length]? | none
  let earlier := r.premises.take p.previous.length
  let f := Inputs.schematic.start r
  let bs ← checkPremises (p.environment base) l f p.initial earlier p.previous
  return ⟨earlier.foldl (fun current _ => Inputs.schematic.next current) f,bs,xs,name,pred,args⟩

variable (γ : Caller L) (base : Engine.RelationEnv) (v : Visit) (j : Judgment) (t : Pattern)

def check (d : AuthoredCompilation.Declaration) (data : List (ModuleReplay.Offer d.installation.receiver))
    (level : Nat) : Bool :=
  match p.locate base d.language with
  | none => false
  | some r =>
    r.before.lookup r.collection == some (carrier v.kind v.observed) &&
      Traversal.check γ r v.observed p.members &&
      v.replay (p.environment base) j p.witness t d data level

theorem checked {grammar : String} {files : ModuleGrammar.Files String} {pick : ApplicationPolicy}
    {choices : Proposals} {program : DeclaredImage}
    (issued : Compiled (p.environment base) grammar files pick choices program)
    (select : Nat → Bool) {data : List (ModuleReplay.Offer program.entry.installation.receiver)}
    {n : Nat} (accepted : p.check γ base v j t program.entry data n) :
    Equivalent (p.environment base) program.entry.language (v.comparison v.written)
        (v.comparison v.observed) ∧
      ScopedContexts.fires .presentation select program.program v.focus p.witness t ∧
      StepValid (p.environment base) program.entry.language v.focus p.witness t ∧
      readStep γ base program.entry.language (p.members.map Member.citation) v.focus p.witness = some t ∧
      ∃ r, p.locate base program.entry.language = some r ∧
        r.before.lookup r.collection = some (carrier v.kind v.observed) ∧
        List.Forall₂ (Traversal.Justified γ r) v.observed p.members ∧
        ForAllValid (p.environment base) program.entry.language r.localFrame r.before r.member r.body
          v.observed (p.members.map Member.witness) := by
  unfold check at accepted
  split at accepted
  · contradiction
  · rename_i r found
    obtain ⟨pair,replayed⟩ := Bool.and_eq_true_iff.mp accepted
    obtain ⟨binding,ports⟩ := Bool.and_eq_true_iff.mp pair
    have exactCalls := (Traversal.check_iff γ r).mp ports
    obtain ⟨same,firing,step,_⟩ := v.checked _ j p.witness t issued select replayed
    have read := (readStep_iff γ base program.entry.language (p.members.map Member.citation)
      v.focus p.witness t).mpr ⟨Traversal.supplied γ r exactCalls,step⟩
    refine ⟨same,firing,step,read,r,found,eq_of_beq binding,exactCalls,?_⟩
    apply Traversal.holds γ r exactCalls
    intro m mem
    apply (RelationReads.extend_iff ..).mpr
    exact .inr (List.mem_map.mpr ⟨m.citation,List.mem_map_of_mem mem,rfl⟩)

end RecordAt
end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Guards

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Guards.Traversal.valid_iff
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Guards.RecordAt.checked
