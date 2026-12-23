module

public import Mettapedia.GSLT.Compilation.Correctness.Families.QuestionImages

/-!
# Assembling a question after choosing the receiving stage

A caller can give a conclusion in one language and a hypothesis
in another. Their images meet in one named telescope. The same
operation accepts two endpoints in separate scopes. A failed join
eliminates this choice of representatives only.

Every local part is already typed. The placements of their slots
supply the substitutions needed to type the combined question.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation.QuestionContexts

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open IndCompiler.Contextual DependentJudgments
open SortReadback (bind_ok)

variable {P : Program}

theorem gathered_typed {xs : List (Statement P)} {s : Frame}
    {gs : List (Motion.Goal P.root.judgments s.size)} (seen : gathered xs = .ok ⟨s,gs⟩) :
    s.formed P.root.entry ∧ ∀ g ∈ gs, Valid P.root.entry (g.requirements s.context) := by
  induction xs generalizing s with
  | nil =>
    cases Except.ok.inj seen
    exact ⟨.nil,by simp⟩
  | cons x xs ih =>
    obtain ⟨⟨t,ys⟩,read,seen⟩ := bind_ok seen
    obtain ⟨j,combined,seen⟩ := bind_ok seen
    cases Except.ok.inj seen
    obtain ⟨left,each⟩ := ih read
    have goal := (List.forall_mem_append.mp x.claim.property).2
    have right : x.frame.formed P.root.entry :=
      TypedDiagram.goal_frame (g := x.claim.val.goal) goal
    have formed := join_formed left right combined
    refine ⟨formed,?_⟩
    intro g mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact Motion.Goal.specialize goal formed (j.right.valid _)
    · obtain ⟨a,prior,rfl⟩ := List.mem_map.mp rest
      exact Motion.Goal.specialize (each a prior) formed (j.left.valid _)

theorem Combined.typed {ps : List (Statement P)} {q : Motion.Query P.root} (ok : Combined ps q) :
    Motion.Typed P.root q := by
  cases ok with
  | path read =>
    obtain ⟨_,each⟩ := gathered_typed read
    have start := each _ List.mem_cons_self
    have finish := each _ (List.mem_cons_of_mem _ List.mem_cons_self)
    exact List.forall_mem_append.mpr ⟨by simp,List.forall_mem_append.mpr
      ⟨(List.forall_mem_append.mp start).1,(List.forall_mem_append.mp finish).2⟩⟩
  | judgment read =>
    obtain ⟨_,each⟩ := gathered_typed read
    refine List.forall_mem_append.mpr ⟨?_,each _ List.mem_cons_self⟩
    intro t mem
    obtain ⟨p,h,need⟩ := List.mem_flatMap.mp mem
    exact each _ (List.mem_cons_of_mem _ (List.mem_map_of_mem h)) t need

def hypotheses {ds : DependentJudgments.Signature} {n : Nat} :
    List (Motion.Goal ds n) → Option (List (Call ds n))
  | [] => some []
  | .judgment c :: xs => (hypotheses xs).map (c :: ·)
  | _ => none

theorem hypotheses_iff {ds : DependentJudgments.Signature} {n : Nat}
    {gs : List (Motion.Goal ds n)} {hs : List (Call ds n)} :
    hypotheses gs = some hs ↔ gs = hs.map .judgment := by
  induction gs generalizing hs with
  | nil => cases hs <;> simp [hypotheses]
  | cons g gs ih => cases g <;> cases hs <;> simp [hypotheses,Option.map_eq_some_iff,ih,and_comm]

def combine (ps : List (Statement P)) : Option (Motion.Query P.root) :=
  match ps, gathered ps with
  | [_,_], .ok ⟨s,[.path x _,.path _ y]⟩ => some ⟨_,s.context,[],.path x y⟩
  | _::_, .ok ⟨s,.judgment c :: tail⟩ =>
    (hypotheses tail).map fun hs => ⟨_,s.context,hs,.judgment c⟩
  | _, _ => none

theorem combine_iff {ps : List (Statement P)} {q : Motion.Query P.root} :
    combine ps = some q ↔ Combined ps q := by
  constructor
  · intro read
    unfold combine at read
    split at read
    · cases Option.some.inj read
      exact .path (by assumption)
    · obtain ⟨hs,typed,rfl⟩ := Option.map_eq_some_iff.mp read
      exact .judgment (by rwa [← hypotheses_iff.mp typed])
    · contradiction
  · intro formed
    cases formed with
    | path read => simp [combine,read]
    | judgment read => simp [combine,read,hypotheses_iff.mpr (Eq.refl _)]

/-- Return a typed claim in the common context. -/
def assemble (ps : List (Statement P)) : Option P.Claim :=
  match read : combine ps with
  | none => none
  | some q => some ⟨q,(combine_iff.mp read).typed⟩

theorem assemble_iff {ps : List (Statement P)} {q : P.Claim} :
    assemble ps = some q ↔ Combined ps q.val := by
  rw [← combine_iff]
  unfold assemble
  split <;> rename_i eq <;> simp [eq,Subtype.ext_iff]

#print axioms Combined.typed
#print axioms assemble_iff

end Mettapedia.GSLT.FamilyInterpretation.QuestionContexts
