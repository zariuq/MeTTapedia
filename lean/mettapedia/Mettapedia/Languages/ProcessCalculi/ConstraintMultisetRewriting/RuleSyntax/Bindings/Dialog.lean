module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.LocalProgram
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Bulk
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Worlds.Packages

/-!
# Publishing one typed interaction

A task is a suspended request tree with a journal. The responding
object is another occurrence. A rule reads those two occurrences,
requests a reply of the indicated type, and replaces both together.
The service can restrict which objects may answer a task. It has no
access to the continuation, the rest of the board or any selection of
occurrences. A reply need not determine a unique new object.

The request may itself carry functions. Neither the rule nor its
correctness proof needs a decision procedure for equality of requests.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Dialog

open Mettapedia.GSLT.Dynamics.ResumptionAlgebra
open Adaptive (Returns ask done)
open Interface (Frames)
open Worlds.Packages (Term extend)

universe u

variable {Q A E J O G T : Type} {R : Q → Type}

/-- The new entry is prepended. -/
structure Task (J : Type) (R : Q → Type) (A : Type) where
  name : J
  rest : Computation Q R A
  past : Transcript R

abbrev Cell (J : Type) (R : Q → Type) (A E : Type) := Task J R A ⊕ E

abbrev Handler (J : Type) (R : Q → Type) (E : Type) :=
  J → (q : Q) → E → R q → E → Prop

inductive Respond (H : Handler J R E) : Task J R A → E → Task J R A → E → Prop
  | reply {j : J} {q : Q} {k : R q → Computation Q R A} {xs : Transcript R}
      {e f : E} (r : R q) (ok : H j q e r f) :
      Respond H ⟨j,perform q k,xs⟩ e ⟨j,k r,⟨q,r⟩ :: xs⟩ f

inductive Service (J : Type) (R : Q → Type) (E : Type) : Type → Type → Type 1
  | reply (user : J) (q : Q) : Service J R E E (R q × E)
  | refuse : Service J R E Unit Empty

def meaning (H : Handler J R E) : Meaning (Service J R E) := fun op =>
  match op with
  | .reply j q => fun e v => H j q e v.1 v.2
  | .refuse => fun _ r => nomatch r

structure Sites (O : Type) where
  job : O
  host : O
  resume : O
  update : O

abbrev Ops (T O G J : Type) (R : Q → Type) (A E : Type) :=
  Access.Op (T ⊕ Cell J R A E) O G (Service J R E)

def stop : Adaptive.Program (Ops T O G J R A E) (Task J R A × E) :=
  ask (.call .refuse) () Empty.elim

def issue (i : Sites O) : Adaptive.Program (Ops T O G J R A E) (Task J R A × E) :=
  ask .slot i.job fun
  | some (.inr (.inl ⟨j,WType.mk (Sum.inr q) k,xs⟩)) =>
    ask .slot i.host fun
    | some (.inr (.inr e)) =>
      ask (.call (.reply j q)) e fun v => done (⟨j,k v.1,⟨q,v.1⟩ :: xs⟩,v.2)
    | _ => stop
  | _ => stop

variable (H : Handler J R E) (s : Access.Readout (T ⊕ Cell J R A E) O G)

theorem refused (a : Task J R A × E) :
    ¬ Returns (Access.meaning (meaning H) s) stop a := by
  rw [stop,Adaptive.returns_ask]
  rintro ⟨e,_⟩
  exact e.elim

theorem issued_iff (i : Sites O) (u : Task J R A) (f : E) :
    Returns (Access.meaning (meaning H) s) (issue i) (u,f) ↔
      ∃ t e, s.slot i.job = some (.inr (.inl t)) ∧ s.slot i.host = some (.inr (.inr e)) ∧
        Respond H t e u f := by
  constructor
  · intro step
    obtain ⟨x,slot,rest⟩ := (Adaptive.returns_ask ..).mp step
    rcases x with _|(_|⟨j,⟨a|q,k⟩,xs⟩|_) <;> try exact (refused H s _ rest).elim
    obtain ⟨y,host,ready⟩ := (Adaptive.returns_ask ..).mp rest
    rcases y with _|(_|_|e) <;> try exact (refused H s _ ready).elim
    obtain ⟨⟨r,z⟩,ok,last⟩ := (Adaptive.returns_ask ..).mp ready
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((Adaptive.returns_done ..).mp last)
    exact ⟨_,_,slot,host,.reply r ok⟩
  · rintro ⟨t,e,job,host,ok⟩
    cases ok with
    | @reply j q k xs _ _ r reply =>
      apply (Adaptive.returns_ask ..).mpr
      refine ⟨_,job,?_⟩
      apply (Adaptive.returns_ask ..).mpr
      refine ⟨_,host,?_⟩
      apply (Adaptive.returns_ask ..).mpr
      exact ⟨(r,f),reply,(Adaptive.returns_done ..).mpr rfl⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Dialog
