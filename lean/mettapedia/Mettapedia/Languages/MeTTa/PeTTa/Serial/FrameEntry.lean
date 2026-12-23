module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.FramePreservation

/-!
# Entering a restricted equation from a dispatcher

A function can have both updating and read-only clauses. A certificate
for one equation allows a call selecting that equation to use a smaller
set of effects than the whole function. The body may call only other
certified computations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Serial

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open SpaceSemantics (Program)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)
open EagerDFS (Control Frame)

namespace FrameRule


def checkedEntry (p : Program) (perm : Permission) (depth : Nat) (head : String)
    (params : List Atom) : Bool :=
  !Eval.ioHead head && !StdLib.known head && p.declarations.isEmpty &&
    p.equations.any fun e => e.head == head && e.arguments == params &&
      checks p perm depth [] e.body

structure Entry (p : Program) (perm : Permission) (head : String) (params : List Atom) : Prop where
  separate : separated p.equations = true
  check : ∃ n, checkedEntry p perm n head params = true

variable {p : Program} {perm : Permission} {s t : State} {b : Subst} {head : String}
  {params values answers : List Atom} {n : Nat} {e : Atom}

theorem Covered.of_check (b : Subst) (check : checks p perm n [] e = true) :
    Covered p perm b e := ⟨n,[],(by intro _ mem; cases mem),check⟩

theorem Entry.opened (h : Entry p perm head params) :
    ∃ body, Clause p head params body ∧ ∀ b, Covered p perm b body := by
  obtain ⟨n,test⟩ := h.check
  simp only [checkedEntry, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at test
  obtain ⟨env, ⟨_,_,body⟩, mem, ⟨rfl,rfl⟩, ok⟩ := test
  refine ⟨body, ⟨h.separate,?_⟩, fun b => Covered.of_check b ok⟩
  exact Bool.and_eq_true_iff.mpr ⟨by simpa only [Bool.and_eq_true] using env,
    List.any_eq_true.mpr ⟨_,mem,by simp⟩⟩

theorem Entry.frame (h : Entry p perm head params) (safe : Certified p perm)
    (compatible : SpaceSemantics.matchValue.matchValues [] params values = some b)
    (run : Invokes p s head values t answers) : Preserved perm s t := by
  obtain ⟨body, clause, checked⟩ := h.opened
  exact safe.compute (checked b) (clause.invoked compatible run)

theorem Certified.term (cert : Certified p perm)
    (check : checks p perm n [] e = true) (run : Computes p s b e t answers) : Preserved perm s t :=
  cert.compute (Covered.of_check _ check) run

end FrameRule

end Mettapedia.Languages.MeTTa.PeTTa.Serial
