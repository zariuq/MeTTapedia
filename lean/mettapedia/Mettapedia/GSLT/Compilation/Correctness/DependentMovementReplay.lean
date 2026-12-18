module

public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementClosure

/-!
# Checked execution of a dependent movement program

The reader reconstructs the complete goal, proof obligations and
children from a citation. An invocation across equations carries its
central citation and the ordered, oriented equation uses at its ends.
Paths name their steps, each of which requires its own proof.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

open Mettapedia.GSLT.LanguageDef
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ModuleSource
open PathPremises (Shape)

variable {ds : Signature} {n m : Nat}

open Hosting.Premises CallReturn
open _root_.Relation (EqvGen ReflTransGen)

variable (T : Theory)

open ReturnReplay (Reader Complete)

structure Ticket where
  citation : Citation T
  evidence : Receipts (activate T citation).obligations.checks

def reader : Reader (direct T) (Ticket T) where
  clause q ticket :=
    let inst := activate T ticket.citation
    if permitted T ticket.citation ∧ q = inst.result then
      some (ticket.citation,body T inst.obligations ticket.evidence)
    else none
  entered := by
    intro q ticket id b found
    dsimp only at found
    split at found
    · rename_i valid
      cases found
      exact ⟨valid.1,valid.2,ticket.evidence,rfl⟩
    · contradiction
  test := Packet.verify T.entry
  checked := fun h => h
  sameRequest q r := decide (q = r)
  transport := by
    intro q r v same seen
    exact (of_decide_eq_true same).symm ▸ seen

theorem complete : Complete (reader T) where
  localScopes := rfl
  names := by
    rintro q id b ⟨allowed,rfl,h,rfl⟩
    exact ⟨⟨id,h⟩,by simp [reader,allowed]⟩
  tests g := fun h => h
  reflexive q := by simp [reader]

def source := PathConversion.reader observe (reader T)

abbrev Record := PathPremises.Record (Query T) (PathConversion.Ticket (Query T) (Ticket T))

def check (q : Query T) (moves : Record T) :=
  PathPremises.replay observe (source T) q moves

theorem check_iff (q : Query T) : (∃ log, check T q log) ↔ Derives T q :=
  (PathPremises.replay_iff observe _ (PathConversion.complete observe (reader T)
    (complete T)) q).trans (answer_iff T q)

def accept (q : Query T) (h : Receipts (T.declarations ++ q.requirements))
    (moves : Record T) : Bool :=
  replay T.entry _ h && check T q moves

theorem accept_iff (q : Query T) :
    (∃ h log, accept T q h log) ↔ T.Formed ∧ Valid T.entry q.requirements ∧ Derives T q := by
  have append (a b : List Check) : Valid T.entry (a ++ b) ↔ Valid T.entry a ∧ Valid T.entry b := by
    simp only [Valid,List.mem_append,or_imp,forall_and]
  simp only [accept,Bool.and_eq_true,exists_and_left,exists_and_right,
    replay_iff,append,T.declared,check_iff,and_assoc]

def suggest (fuel : Nat) (i : Citation T) : Option (Ticket T) := do
  guard (permitted T i)
  return ⟨i,← propose T.entry fuel (activate T i).obligations.checks⟩

def issue (fuel : Nat) (i : T.Index) (Γ : Context n) (hs : List (Call T.judgments n))
    (xs : List (Term n)) : Option (Ticket T) := do
  let σ ← vector (T.atIndex i).size xs
  suggest T fuel (.site i Γ hs σ)

def named (fuel : Nat) (label : String) (Γ : Context n) (hs : List (Call T.judgments n))
    (xs : List (Term n)) : List (Ticket T) :=
  (List.finRange T.source.sites.length).filterMap fun i =>
    if (T.original i).statement.name == label then issue T fuel i Γ hs xs else none

theorem named_iff (fuel : Nat) (label : String) (Γ : Context n)
    (hs : List (Call T.judgments n)) (xs : List (Term n)) (t : Ticket T) :
    t ∈ named T fuel label Γ hs xs ↔
      ∃ i : T.Index, (T.original i).statement.name = label ∧ issue T fuel i Γ hs xs = some t := by
  simp only [named,List.mem_filterMap,List.mem_finRange,true_and,beq_iff_eq]
  apply exists_congr
  intro i
  split <;> simp_all

def Used (q : Query T) (i : T.Index) (Γ : Context n) (hs : List (Call T.judgments n))
    (σ : Assignment (T.atIndex i).size n) :=
  q = (applyAt (T.atIndex i) Γ hs σ).result ∧
  (applyAt (T.atIndex i) Γ hs σ).obligations.waiting = [] ∧
  lower T.entry T.judgments (T.advice T.entry (T.original i)) (T.original i) =
    some (T.atIndex i) ∧
  ∀ j, (T.original j).origin = (T.original i).origin → j = i

variable {q : Query T} {rest : Record T}
  {i : T.Index} {Γ : Context n} {hs : List (Call T.judgments n)}
  {σ : Assignment (T.atIndex i).size n}
  {h : Receipts (activate T (.site i Γ hs σ)).obligations.checks}

private theorem used_at {j : Citation T} {b}
    (seen : (reader T).clause q ⟨.site i Γ hs σ,h⟩ = some (j,b)) :
    Used T q i Γ hs σ := by
  dsimp only [reader] at seen
  split at seen
  · rename_i ok
    exact ⟨ok.2,List.isEmpty_iff.mp ok.1,T.occurred i,fun j => T.distinct j i⟩
  · contradiction

theorem source_position
    (accepted : check T q (.enter (.inl (.inl ⟨.site i Γ hs σ,h⟩)) :: rest)) :
    Used T q i Γ hs σ := by
  obtain ⟨_,_,acceptedClause⟩ := PathPremises.source_clause observe (source T) accepted
  obtain ⟨⟨j,b⟩,atSite,_⟩ := Option.map_eq_some_iff.mp acceptedClause
  exact used_at T atSite

theorem converted_position {u : PathConversion.Use (Query T)}
    (accepted : check T q (.enter (.inl (.inr (u,⟨.site i Γ hs σ,h⟩))) :: rest)) :
    PathConversion.aligned observe q u ∧ Used T u.center i Γ hs σ := by
  obtain ⟨_,_,acceptedClause⟩ := PathPremises.source_clause observe (source T) accepted
  dsimp only [source, PathConversion.reader] at acceptedClause
  split at acceptedClause
  · rename_i aligned
    obtain ⟨⟨j,b⟩,atSite,_⟩ := Option.map_eq_some_iff.mp acceptedClause
    exact ⟨aligned, used_at T atSite⟩
  · contradiction

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.accept_iff
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.source_position
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.converted_position
