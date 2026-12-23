module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Locality
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Bulk

/-!
# A call reads code at the address bound by its task

One finite ordered body serves tasks with different books, states,
arguments and continuation values. On an invocation, the body finds
the book through the task. It instantiates an entry at a proposed
parameter, checks its request, and only then applies the continuation.
A local control transition reads no book.

The code of a book is a value of function type. It may close over
a language, including its primitives. The entry parameters and reply
types fix the calling convention, not the contents of the book.
Question equality is the sole comparison needed by this body. There
is no equality test on stored programs or suspended continuations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.LiveCalls

open Interface (Frames)
open Worlds.Packages (Term extend)

universe u

variable {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type}
  {O P Q Y S G : Type}
/-- A parameter can include a declaration number, substitution or
proof of a primitive answer. -/
abbrev Book (P Q Y : Type) := P → Q × Y

/-- A task is either stopped, requesting an answer, or locally enabled. -/
abbrev View (Q Y S : Type) := S → Option ((Q × (Y → S)) ⊕ S)

inductive Row (O P Q Y S : Type)
  | task (address : O) (payload : S)
  | library (book : Book P Q Y)

abbrev Data (Tm : Obj → Type) (O P Q Y S : Type) := Term Tm (Row O P Q Y S)
abbrev World (Tm : Obj → Type) (O P Q Y S G : Type) := Snapshot (Data Tm O P Q Y S) O G

abbrev Args (O P : Type) := O × O × Option P
abbrev Request (O P Q Y S : Type) := O × P × Q × (Y → S)
abbrev Decision (O P Q Y S : Type) := Request O P Q Y S ⊕ (O × S)
abbrev Result (O Y S : Type) := O × (Y → S) × Y

inductive Service (O P Q Y S T : Type) : Type → Type → Type 1
  | start : Service O P Q Y S T (Option P × Option T) (Decision O P Q Y S)
  | read : Service O P Q Y S T (Option T) (Book P Q Y)
  | specialize : Service O P Q Y S T (Request O P Q Y S × Book P Q Y) ((Q × Q) × Result O Y S)
  | agree : Service O P Q Y S T (Q × Q) PUnit
  | resume : Service O P Q Y S T (Result O Y S) (O × S)

abbrev Ops (O P Q Y S G T : Type) := Access.Op T O G (Service O P Q Y S T)

def body (O P Q Y S G T : Type) : Body (Ops O P Q Y S G T) (Args O P) (O × S) :=
  .bind .slot (.fst .here) <|
  .bind (.call .start) (.pair (.snd (.snd (.fst .here))) (.snd .here)) <|
  .branch (.snd .here)
    (.bind .slot (.fst (.snd .here)) <|
     .bind (.call .read) (.snd .here) <|
     .bind (.call .specialize) (.pair (.snd (.fst (.fst .here))) (.snd .here)) <|
     .bind (.call .agree) (.fst (.snd .here)) <|
     .bind (.call .resume) (.snd (.snd (.fst .here))) <|
     .ret (.snd .here))
    (.ret (.snd .here))

variable {T : Type} (inspect : View Q Y S)

def decideAt (address : O) : Option P → Option ((Q × (Y → S)) ⊕ S) →
    Option (Decision O P Q Y S)
  | some p, some (.inl (q,k)) => some (.inl (address,p,q,k))
  | none, some (.inr x) => some (.inr (address,x))
  | _, _ => none

def beginAt (param : Option P) : Option (T ⊕ Row O P Q Y S) → Option (Decision O P Q Y S)
  | some (.inr (.task j x)) => decideAt j param (inspect x)
  | _ => none

def read : Option (T ⊕ Row O P Q Y S) → Option (Book P Q Y)
  | some (.inr (.library b)) => some b
  | _ => none

def specialize (r : Request O P Q Y S) (b : Book P Q Y) : (Q × Q) × Result O Y S :=
  let (q,y) := b r.2.1
  ((r.2.2.1,q),r.1,r.2.2.2,y)

def resume (r : Result O Y S) : O × S := (r.1,r.2.1 r.2.2)

def service : Meaning (Service O P Q Y S (T ⊕ Row O P Q Y S)) := fun op =>
  match op with
  | .start => fun a d => beginAt inspect a.1 a.2 = some d
  | .read => fun row b => read row = some b
  | .specialize => fun a r => specialize a.1 a.2 = r
  | .agree => fun a _ => a.1 = a.2
  | .resume => fun r answer => resume r = answer

abbrev Slot (O P Q Y S T : Type) := O → Option (T ⊕ Row O P Q Y S)

variable (slot : Slot O P Q Y S T)

/-- Specification independent of the written instructions. -/
inductive Advances (x : S) (j : O) : Option P → S → Prop
  | internal {z} : inspect x = some (.inr z) → Advances x j none z
  | enter {q k} (b : Book P Q Y) (p : P) :
      inspect x = some (.inl (q,k)) → slot j = some (.inr (.library b)) →
      q = (b p).1 → Advances x j (some p) (k (b p).2)

/-- A derivation must start by finding a task. A library alone can
never initiate a step. -/
def Selected (input : Args O P) (j : O) (z : S) :=
  ∃ x, slot input.1 = some (.inr (.task j x)) ∧ Advances inspect slot x j input.2.2 z

variable (s : Access.Readout (T ⊕ Row O P Q Y S) O G)

def eval (input : Args O P) (dest : O × S) :=
  (body O P Q Y S G _).Yields (Access.meaning (service inspect) s) input dest

private theorem requested (i o j : O) (p : P) (q : Q) (k : Y → S) (x : S)
    (task : s.slot i = some (.inr (.task j x))) (h : inspect x = some (.inl (q,k)))
    (d : O × S) :
    eval inspect s (i,o,some p) d ↔
      ∃ b : Book P Q Y, s.slot j = some (.inr (.library b)) ∧
        q = (b p).1 ∧ (j,k (b p).2) = d := by
  simp only [eval,body,Body.Yields,Access.meaning,Expr.get,task,service,beginAt,h,decideAt,
    specialize,resume, Option.some.injEq, exists_eq_left']
  cases r : s.slot j with
  | none => simp [read]
  | some row =>
    cases row with
    | inl => simp [read]
    | inr obj => cases obj <;> simp [read]

theorem eval_iff (i o : O) (arg : Option P) (j : O) (z : S) :
    eval inspect s (i,o,arg) (j,z) ↔ Selected inspect s.slot (i,o,arg) j z := by
  unfold Selected
  cases t : s.slot i with
  | none => simp [eval,body,Body.Yields,Access.meaning,Expr.get,t,service,beginAt]
  | some row =>
    cases row with
    | inl => simp [eval,body,Body.Yields,Access.meaning,Expr.get,t,service,beginAt]
    | inr obj =>
      cases obj with
      | library => simp [eval,body,Body.Yields,Access.meaning,Expr.get,t,service,beginAt]
      | task addr x =>
        simp only [Option.some.injEq, Sum.inr.injEq, Row.task.injEq]
        cases v : inspect x with
        | none =>
          cases arg <;>
            simp [eval,body,Body.Yields,Access.meaning,Expr.get,t,service,beginAt,v,decideAt]
          all_goals intro _ r; cases r; simp_all
        | some a =>
          cases a with
          | inl req =>
            obtain ⟨q,k⟩ := req
            cases arg with
            | none =>
              simp [eval,body,Body.Yields,Access.meaning,Expr.get,t,service,beginAt,v,decideAt]
              intro _ r; cases r; simp_all
            | some p =>
              rw [requested inspect s i o addr p q k x t v]
              constructor
              · rintro ⟨b,h,e,eq⟩
                obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
                exact ⟨x,⟨rfl,rfl⟩,.enter b p v h e⟩
              · rintro ⟨_,⟨rfl,rfl⟩,ad⟩
                cases ad with
                | enter b _ w h e =>
                  cases Option.some.inj (v.symm.trans w)
                  exact ⟨_,h,e,rfl⟩
          | inr result =>
            cases arg with
            | none =>
              simp [eval,body,Body.Yields,Access.meaning,Expr.get,t,service,beginAt,v,decideAt]
              intro _
              constructor
              · rintro rfl
                exact .internal v
              · rintro ad
                cases ad with
                | internal w => cases Option.some.inj (v.symm.trans w); rfl
            | some p =>
              simp [eval,body,Body.Yields,Access.meaning,Expr.get,t,service,beginAt,v,decideAt]
              intro _ r; cases r; simp_all

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.LiveCalls
