module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementQueue

/-!
# The complete path checker as one mixed queue

An application must traverse the compiled rule bodies and discharge
its contextual permission. A comparison runs the supplied proof tree
against its own language's inference book. The two jobs can alternate
in any order and use a common queue.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

namespace Queue

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.Bindings
open Interface (Frames)
open Live (resolved)

universe u

variable {I : Type} (D : I → Stage) [DecidableEq I]
    {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Frames Tm Hom) (a : Obj) (prior : G)

def executes (ps : List (Ticket D)) :=
  LiveCalls.Reaches X (LiveCalls.Queue.view (LiveCalls.Family.view (views D)) (finished D))
    a prior (book D) (ps.map Ticket.start,[]) ([],(ps.map Ticket.done).reverse)

theorem executes_iff (ps : List (Ticket D)) :
    executes D X a prior ps ↔ ∀ p ∈ ps, Ticket.Served p := by
  induction ps with
  | nil => rw [executes,LiveCalls.Queue.run];simp
  | cons p ps ih =>
    rw [executes,LiveCalls.Queue.run,List.map_cons,List.map_cons,List.forall₂_cons]
    rw [executes,LiveCalls.Queue.run] at ih
    rw [ih,List.forall_mem_cons]

include X a prior in
theorem single (p : Ticket D) (ok : p.allowed) (ran : p.Served) :
    p.entry.2.valid (D p.entry.1) := by
  cases p with
  | application p =>
    let step := (Ticket.fire X a prior p).mp ran
    have allowed := ok p rfl
    exact (Live.discharge D X a prior (Live.command (resolved D) X a prior p allowed.2 step)).mp
      allowed.1
  | equation i x y h => exact (Ticket.change X a prior ..).mp ran

include X a prior in
theorem supply (i : I) (c : Command) (h : c.valid (D i)) :
    ∃ p : Ticket D, p.entry = (i,c) ∧ p.allowed ∧ p.Served := by
  cases c with
  | fire e =>
    obtain ⟨ps,entries,valid,finished⟩ :=
      (Live.submit D X a prior [(i,e)]).mpr (List.forall_mem_singleton.mpr h)
    obtain ⟨p,mem,hit⟩ := List.mem_map.mp (entries.symm ▸ List.mem_singleton_self (i,e) :
      (i,e) ∈ ps.map Live.Packet.erase)
    refine ⟨.application p,?_,?_,(Ticket.fire X a prior p).mpr
      ((Live.execute_iff ..).mp finished p mem)⟩
    · exact congrArg (Prod.map id Command.fire) hit
    · intro p' h
      cases h
      exact valid p mem
  | convert x y p =>
    exact ⟨.equation i x y p,rfl,fun _ e => (nomatch e),(Ticket.change X a prior ..).mpr h⟩

def submits (xs : List (I × Command)) :=
  ∃ ps : List (Ticket D), ps.map Ticket.entry = xs ∧
    (∀ p ∈ ps, p.allowed) ∧ executes D X a prior ps

theorem submits_iff (xs : List (I × Command)) :
    submits D X a prior xs ↔ ∀ p ∈ xs, p.2.valid (D p.1) := by
  constructor
  · rintro ⟨ps,rfl,valid,exec⟩ x mem
    obtain ⟨p,hit,rfl⟩ := List.mem_map.mp mem
    exact single D X a prior p (valid _ hit) ((executes_iff ..).mp exec p hit)
  · induction xs with
    | nil => exact fun _ => ⟨[],rfl,by simp [executes_iff]⟩
    | cons x xs ih =>
      intro commands
      obtain ⟨p,one,allowed,ok⟩ := supply D X a prior x.1 x.2 (commands _ List.mem_cons_self)
      obtain ⟨ps,more,rest,done⟩ := ih (fun q m => commands q (List.mem_cons_of_mem _ m))
      refine ⟨p::ps,?_,List.forall_mem_cons.mpr ⟨allowed,rest⟩,?_⟩
      · rw [List.map_cons,one,more]
      · exact (executes_iff ..).mpr (List.forall_mem_cons.mpr
          ⟨ok,(executes_iff ..).mp done⟩)

def issued (i : I) (x y : Pattern) (xs : Word) :=
  Joined x y xs ∧ submits D X a prior (xs.map (Prod.mk i))

theorem issued_iff (i : I) (x y : Pattern) (xs : Word) :
    issued D X a prior i x y xs ↔ Checked (D i) x y xs := by
  simp only [issued,submits_iff,Checked,List.forall_mem_map]

theorem joint (ps : List (Σ i, Path (D i))) :
    submits D X a prior (ps.flatMap (fun p => p.2.steps.map (Prod.mk p.1))) := by
  apply (submits_iff ..).mpr
  intro t hit
  obtain ⟨p,_,row⟩ := List.mem_flatMap.mp hit
  obtain ⟨c,m,rfl⟩ := List.mem_map.mp row
  exact p.2.checked.2 c m

end Queue

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
