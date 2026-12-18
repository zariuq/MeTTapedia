module

public import Mettapedia.GSLT.Compilation.Correctness.DeclarationDependencies

/-!
# Exact declaration support of a replay

In a fixed signature one can vary the available rule occurrences.
A checked run survives precisely the restrictions that keep its
source declarations. This says nothing against the existence of
another proof of the same request using different declarations.

A directed family of such selections needs no chosen enumeration.
Every accepted finite witness over the union is accepted unchanged
at a single stage.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DeclarationComposition.Citations

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Origin Scope
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open ParametricDecode (Context)
open ParametricJoins (Scope Origin)
open FamilyFormation (Site Request DerivesWithin)
open FamilyFormation.Replay (Ticket Instruction reader body follow verify check)
open Hosting.Premises

variable {V : Type} {c : Context} {B : Frame (ParametricSource.objects c.signature V)}

def active (s : Scope) (keep : Origin → Bool) (atSite : Site c.signature) : Bool :=
  s.rules[atSite.position.val]?.any fun item => keep item.origin

def keeps (keep : Origin → Bool) : Reference → Bool
  | .rule o => keep o
  | .hypothesis _ => true

def permitted (s : Scope) (keep : Origin → Bool) (t : Ticket c.signature B) : Bool :=
  (identify s t).any (keeps keep)

theorem collected {s : Scope} {tickets : List (Ticket c.signature B)}
    {refs} (written : tickets.mapM (identify s) = some refs) (keep : Origin → Bool) :
    tickets.all (permitted s keep) = refs.all (keeps keep) := by
  have readings := List.mapM_eq_some_iff_forall₂.mp written
  clear written
  induction readings with
  | nil => rfl
  | cons h _ ih => simp only [List.all_cons,permitted,h,Option.any_some,ih]

variable (c : Context) (B : Frame (ParametricSource.objects c.signature V))
  [DecidableEq V] [DecidableEq B.Names] (C : GuardedPremises.Interpretation B)

theorem restricts (s : Scope) (keep : Origin → Bool) :
    ReturnReplay.Restriction
      (reader c.signature B C (fun _ _ => True))
      (reader c.signature B C (fun site _ => active s keep site = true)) (permitted s keep) := by
  refine ⟨?_,rfl,rfl⟩
  rintro ⟨Γ,hs,j⟩ ticket
  cases ticket with
  | hypothesis => rfl
  | rule site Ω σ vs =>
    cases input : FamilyFormation.SourceBindings.read site σ B Ω vs with
    | none => simp [reader,FamilyFormation.Replay.receive,input]
    | some θ =>
      cases index : s.rules[site.position.val]? with
      | none => simp [permitted,identify,index,reader,FamilyFormation.Replay.receive,body,active,input]
      | some row =>
        cases h : keep row.origin <;>
          simp [permitted,identify,index,keeps,h,reader,FamilyFormation.Replay.receive,body,
            active,input]

def replayAt (s : Scope) (keep : Origin → Bool) :=
  verify c.signature B C (fun site _ => active s keep site = true)

theorem replay_support {s : Scope} (keep : Origin → Bool)
    (q : Request c.signature B) {moves : List (Instruction c.signature B)} {refs}
    (written : collect s moves = some refs) :
    replayAt c B C s keep q moves =
      (refs.all (keeps keep) && check c.signature B C q moves) := by
  let _ : DecidableEq (Request c.signature B) := PremiseValues.sourceRequestEq c.signature B
  have run := (restricts c B C s keep).run #[] (fun _ _ => 1)
    moves ⟨.call q,[]⟩
  unfold replayAt check verify follow
  unfold collect at written
  rw [run,← collected written keep]
  unfold entries
  cases (moves.filterMap ReturnReplay.Move.entry?).all (permitted s keep) <;> rfl

/-- Ordered declaration dependencies of the run. Hypotheses belong
to the local sequent, so they do not consume a module declaration. -/
def support (refs : List Reference) : List Origin :=
  refs.filterMap fun
    | .rule o => some o
    | .hypothesis _ => none

theorem keeps_iff (keep : Origin → Bool) (refs : List Reference) :
    refs.all (keeps keep) ↔ ∀ o ∈ support refs, keep o := by
  induction refs with
  | nil => simp [support]
  | cons r rs ih =>
    cases r <;> simp only [List.all_cons,Bool.and_eq_true,keeps,ih] <;> simp [support]

omit [DecidableEq V] [DecidableEq B.Names] in
theorem declaration {s : Scope} {tickets : List (Ticket c.signature B)}
    {refs} (written : tickets.mapM (identify s) = some refs) {o : Origin} (mem : o ∈ support refs) :
    o ∈ s.rules.map (·.origin) := by
  have readings := List.mapM_eq_some_iff_forall₂.mp written
  clear written
  induction readings with
  | nil => cases mem
  | @cons t r ts rs h _ ih =>
    cases r with
    | hypothesis i => exact ih mem
    | rule origin =>
      rcases List.mem_cons.mp mem with rfl | m
      · cases t with
        | hypothesis => cases h
        | rule site Ω σ vs =>
          obtain ⟨entry,occur,eq⟩ := Option.map_eq_some_iff.mp h
          exact List.mem_map.mpr ⟨entry,List.mem_of_getElem? occur,Reference.rule.inj eq⟩
      · exact ih m

/-- The declarations in the trace give the least restriction that
still accepts this proof. A different proof may have smaller support. -/
theorem least {s : Scope} (q : Request c.signature B)
    {moves : List (Instruction c.signature B)} {refs}
    (written : collect s moves = some refs) (valid : check c.signature B C q moves)
    (keep : Origin → Bool) :
    replayAt c B C s keep q moves ↔ ∀ o ∈ support refs, keep o := by
  rw [replay_support c B C keep q written,valid,Bool.and_true,keeps_iff]

variable {I : Type*} [Nonempty I] (stage : I → Origin → Bool)
  (directed : Directed (fun p q : Origin → Bool => ∀ o, p o → q o) stage)

include directed in
theorem gathered (owners : List Origin) (present : ∀ o ∈ owners, ∃ i, stage i o) :
    ∃ i, ∀ o ∈ owners, stage i o := by
  induction owners with
  | nil => obtain ⟨i⟩ := ‹Nonempty I›; exact ⟨i,by simp⟩
  | cons o os ih =>
    obtain ⟨i,first⟩ := present o List.mem_cons_self
    obtain ⟨j,later⟩ := ih (fun x mem => present _ (List.mem_cons_of_mem _ mem))
    obtain ⟨k,l,r⟩ := directed i j
    refine ⟨k,?_⟩
    intro x h
    rcases List.mem_cons.mp h with rfl | tail
    · exact l _ first
    · exact r _ (later x tail)

include directed in
theorem at_one_stage {s : Scope} (q : Request c.signature B)
    {moves : List (Instruction c.signature B)} {refs}
    (written : collect s moves = some refs)
    (present : ∀ o ∈ support refs, ∃ i, stage i o) :
    check c.signature B C q moves ↔ ∃ i, replayAt c B C s (stage i) q moves := by
  constructor
  · intro valid
    obtain ⟨i,covered⟩ := gathered stage directed _ present
    exact ⟨i,(least c B C q written valid (stage i)).mpr covered⟩
  · rintro ⟨i,accepted⟩
    rw [replay_support c B C (stage i) q written,Bool.and_eq_true] at accepted
    exact accepted.2

theorem selected_iff (s : Scope) (keep : Origin → Bool) (q : Request c.signature B) :
    (∃ moves, replayAt c B C s keep q moves) ↔
      DerivesWithin c.signature B C (fun site _ => active s keep site = true) q :=
  (FamilyFormation.Replay.verify_iff ..).trans (FamilyFormation.selected_execution_iff ..)

include directed in
/-- Typed source derivability over the whole selected signature is
the union of stage derivability when each issued rule becomes available.
The stages vary the available declarations in the fixed ambient signature. -/
theorem directed_iff {typed : String → Bool} {docs}
    (read : (ModuleGrammar.Declarations.polymorphic typed).Provides docs c) :
    ∃ deps e s, layout typed docs = some (deps,e,s) ∧
      ((∀ o ∈ s.rules.map (·.origin), ∃ i, stage i o) →
      ∀ q : Request c.signature B, FamilyFormation.Derives c.signature B C q ↔
        ∃ i, DerivesWithin c.signature B C (fun site _ => active s (stage i) site = true) q) := by
  obtain ⟨deps,e,s,atTree,all⟩ := source typed docs c B read
  refine ⟨deps,e,s,atTree,?_⟩
  intro coverage q
  rw [← FamilyFormation.Replay.check_iff]
  constructor
  · rintro ⟨moves,yes⟩
    obtain ⟨refs,observed⟩ := (all moves).1
    obtain ⟨i,visible⟩ := (at_one_stage c B C stage directed q observed
      (fun o m => coverage o (declaration c B (tickets := entries moves) observed m))).mp yes
    exact ⟨i,(selected_iff ..).mp ⟨moves,visible⟩⟩
  · rintro ⟨i,supported⟩
    obtain ⟨moves,yes⟩ := (selected_iff ..).mpr supported
    obtain ⟨refs,observed⟩ := (all moves).1
    rw [replay_support c B C (stage i) q observed,Bool.and_eq_true] at yes
    exact ⟨moves,yes.2⟩

#print axioms least
#print axioms directed_iff
#print axioms replay_support

end Mettapedia.GSLT.Compilation.Correctness.DeclarationComposition.Citations
