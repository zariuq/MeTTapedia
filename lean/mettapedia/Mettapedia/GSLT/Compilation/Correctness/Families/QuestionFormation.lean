module

public import Mettapedia.GSLT.Compilation.Correctness.Families.JoiningQuestions

/-!
# Formation under a shared question context

A route may introduce a closed abstraction at the head of an
application. Its type is already determined by the interpretation.
The receiver uses this evidence directly. Extending the common
telescope preserves formation, and the placement of each part is
a typed substitution. In particular no second round of inference
is needed for an application with an unannotated lambda as its head.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open IndCompiler.Contextual DependentJudgments
open Receiving (Plan)
open FormationSensitive (ContextFormation)
open SortReadback (bind_ok)

namespace QuestionContexts

variable {e : Entry} {s t u : Frame}

abbrev Frame.formed (s : Frame) (e : Entry) := ContextFormation (rules e) s.context

theorem append_formed {a : Term s.size} {x : Label} {j : Join t s} {v : Join t (s.snoc a x)}
    (prior : j.frame.formed e) (entry : ContextFormation (rules e) (s.context.snoc a))
    (ok : append s a x j = .ok v) : v.frame.formed e := by
  unfold append at ok
  dsimp only at ok
  split at ok
  · cases Except.ok.inj ok
    exact prior
  · split at ok
    all_goals split at ok
    all_goals try contradiction
    all_goals
      cases Except.ok.inj ok
      have step := Motion.formed_snoc entry prior (j.right.valid e)
      rw [subst_renSub] at step
      exact step

theorem relabel (same : s = u) (j : Join t s) (formed : j.frame.formed e) :
    (same ▸ j : Join t u).frame.formed e := by
  cases same
  exact formed

theorem joinInto_formed (start : t.formed e) {m : Nat} {Γ : Context m}
    {xs : Fin m → Label} (new : ContextFormation (rules e) Γ)
    {v : Join t ⟨m,Γ,xs⟩} (ok : joinInto t Γ xs = .ok v) : v.frame.formed e := by
  induction new with
  | nil => cases ok; exact start
  | snoc prior typed sort ih =>
    rw [joinInto] at ok
    obtain ⟨j,read,ok⟩ := bind_ok ok
    obtain ⟨joined,extended,ok⟩ := bind_ok ok
    cases Except.ok.inj ok
    exact relabel _ joined (append_formed (ih read) (.snoc prior typed sort) extended)

theorem join_formed {v : Join s t} (left : s.formed e) (right : t.formed e)
    (ok : join s t = .ok v) : v.frame.formed e :=
  joinInto_formed left right ok

end QuestionContexts

namespace TypedDiagram

open QuestionContexts (Frame)
variable {r : ModuleGrammar.Reader} {lookup : String → Option Doc} {n : Nat}
    {plan : Plan n} {D : TypedDiagram r lookup plan}

theorem goal_frame {e : Entry} {ds : DependentJudgments.Signature} {m : Nat} {Γ : Context m}
    {g : Motion.Goal ds m} (ready : Valid e (g.requirements Γ)) : ContextFormation (rules e) Γ := by
  have scope (a : Term m) (present : Check.scope (Γ.snoc a) ∈ g.requirements Γ) :
      ContextFormation (rules e) Γ := by
    have formed : ContextFormation (rules e) (Γ.snoc a) := by
      have answer := ready _ present
      rw [Check.answer,DependentFormation.answers_iff] at answer
      exact answer
    cases formed
    assumption
  cases g with
  | judgment q => exact ((slots_iff ..).mp ready).1
  | equation a _ _ | apart a _ _ => exact scope a List.mem_cons_self
  | step x _ | path x _ | absent x _ =>
    exact scope x.type (List.mem_append_left _ List.mem_cons_self)

theorem Arrival.formed (a : D.Arrival) : a.frame.formed D.receiver.program.root.entry :=
  goal_frame (g := a.image.val.goal) (List.forall_mem_append.mp a.image.property).2

namespace Assembly

variable {a : D.Assembly}

theorem collect_formed {xs : List D.Arrival} (ok : collect xs = .ok a) :
    a.frame.formed D.receiver.program.root.entry := by
  induction xs generalizing a with
  | nil => cases ok; exact .nil
  | cons x xs ih =>
    obtain ⟨tail,read,ok⟩ := bind_ok ok
    obtain ⟨shared,joined,ok⟩ := bind_ok ok
    cases Except.ok.inj ok
    exact QuestionContexts.join_formed (ih read) x.formed joined

theorem formed {ps : List Part} (ok : gather D ps = .ok a) :
    a.frame.formed D.receiver.program.root.entry := by
  obtain ⟨_,_,done⟩ := bind_ok ok
  exact collect_formed done

variable {q : Motion.Query D.receiver.program.root}

theorem path_typed (wf : a.frame.formed D.receiver.program.root.entry)
    (ok : a.path = .ok q) : Motion.Typed D.receiver.program.root q := by
  obtain ⟨x,y,l,r,_,_,_,left,right,rfl⟩ := endpoints ok
  have start := x.typed wf
  have finish := y.typed wf
  rw [left] at start
  rw [right] at finish
  exact List.forall_mem_append.mpr ⟨by simp, List.forall_mem_append.mpr
    ⟨(List.forall_mem_append.mp start).1,(List.forall_mem_append.mp finish).2⟩⟩

theorem call_typed {s : Frame} {x : D.Positioned s} {c : Call D.receiver.program.root.judgments s.size}
    (wf : s.formed D.receiver.program.root.entry) (ok : asCall x = .ok c) :
    Valid D.receiver.program.root.entry (c.requirements s.context) := by
  have used := x.typed wf
  unfold asCall at ok
  split at ok <;> try contradiction
  cases Except.ok.inj ok
  rw [show x.goal = .judgment _ from by assumption] at used
  exact used

theorem judgment_typed (wf : a.frame.formed D.receiver.program.root.entry)
    (ok : a.judgment = .ok q) : Motion.Typed D.receiver.program.root q := by
  obtain ⟨x,facts,hs,c,_,every,last,rfl⟩ := judgment_order ok
  refine List.forall_mem_append.mpr ⟨?_,call_typed wf last⟩
  intro t mem
  obtain ⟨p,member,need⟩ := List.mem_flatMap.mp mem
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp member
  have bound : i.val < facts.length := by rw [every.length_eq]; exact i.isLt
  exact call_typed wf (every.get bound i.isLt) t need

end Assembly

#print axioms Assembly.formed
#print axioms Assembly.path_typed
#print axioms Assembly.judgment_typed

end TypedDiagram
end Mettapedia.GSLT.FamilyInterpretation
