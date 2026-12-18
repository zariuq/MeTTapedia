module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ClosedCode

/-!
# Assembling a tree of staged applications

A leaf is either a piece of closed annotated source, or an input slot
of code type. The latter is not a literal referring to a local variable.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.StagedApplication

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ClosedCode TypedEquality

variable {H : Type} {n : Nat}

inductive Plan (H : Type) (n : Nat) where
  | source (t : ATm H 0)
  | input (i : Fin n)
  | apply (f a : Plan H n)

namespace Plan

def program : Plan H n → Term H n
  | .source t => .literal (.annotated t)
  | .input i => .var i
  | .apply f a => .splice f.program a.program

def assemble (args : Fin n → ATm H 0) : Plan H n → ATm H 0
  | .source t => t
  | .input i => args i
  | .apply f a => .app (f.assemble args) (a.assemble args)

def fill (args : Fin n → ATm H 0) : Term.Env H n 0 :=
  fun i => .literal (.annotated (args i))

/-- The order of staging, then running; or filling code slots and
then building the unexecuted source, has the same ordinary term. -/
theorem forget_fill (args : Fin n → ATm H 0) (p : Plan H n) :
    (p.program.plug (fill args)).forget = (p.assemble args).erase := by
  have closed (t : Tm H 0) : (liftClosed t : Tm H 0) = t := by
    have e : (Fin.elim0 : Ren 0 0) = idRen := by funext i; exact i.elim0
    rw [liftClosed,e,rename_id]
  induction p with
  | source t => simp only [program,Term.plug,Term.forget,Term.forget_annotated,assemble,closed]
  | input i => simp only [program,Term.plug,fill,Term.forget,Term.forget_annotated,assemble,closed]
  | apply f a ihf iha => simp only [program,Term.plug,Term.forget,assemble,ATm.erase,ihf,iha]

theorem assemble_typed {R : Rules H} {Γ : Context H n} {p : Plan H n} {A : Term H n}
    (given : Proof R (.has Γ p.program (.code A))) (args : Fin n → ATm H 0)
    (inputs : ∀ i, Proof R (.has .nil (fill args i) ((Γ.lookup i).plug (fill args)))) :
    Typed R .nil (p.assemble args).erase (A.plug (fill args)).forget := by
  have typed := (Proof.plug (σ := fill args) given inputs).interpret
  simpa only [Judgment.forget,Context.forget,Term.plug,Term.forget,forget_fill] using typed

def connect {m : Nat} (σ : Fin n → Plan H m) : Plan H n → Plan H m
  | .source t => .source t
  | .input i => σ i
  | .apply f a => .apply (f.connect σ) (a.connect σ)

theorem program_connect {m : Nat} (σ : Fin n → Plan H m) (p : Plan H n) :
    (p.connect σ).program = p.program.plug (fun i => (σ i).program) := by
  induction p <;> simp_all only [connect,program,Term.plug]

theorem assemble_connect {m : Nat} (σ : Fin n → Plan H m)
    (args : Fin m → ATm H 0) (p : Plan H n) :
    (p.connect σ).assemble args = p.assemble (fun i => (σ i).assemble args) := by
  induction p <;> simp_all only [connect,assemble]

theorem connect_typed {m : Nat} {R : Rules H} {Γ : Context H n} {Δ : Context H m}
    {p : Plan H n} {A : Term H n} (given : Proof R (.has Γ p.program (.code A)))
    (σ : Fin n → Plan H m)
    (inputs : ∀ i, Proof R (.has Δ (σ i).program
      ((Γ.lookup i).plug (fun j => (σ j).program)))) :
    Proof R (.has Δ (p.connect σ).program (.code (A.plug (fun i => (σ i).program)))) := by
  rw [program_connect]
  exact Proof.plug (σ := fun i => (σ i).program) given inputs

/-- A plan gives code of an ordinary type and, when run, is equal
at that type to its materialized application tree. The latter fact
can change the domain of every subsequent argument. -/
structure Realizes (R : Rules H) (p : Plan H 0) (A : Tm H 0) : Prop where
  staged : Proof R (.has .nil p.program (.code (Term.embed A)))
  value : Proof R (.eqAt .nil (.run p.program)
    (Term.embed (p.assemble Fin.elim0).erase) (Term.embed A))

namespace Realizes

variable {R : Rules H} {A : Tm H 0}

theorem source {t : ATm H 0} (typed : ATyped R .nil t A) : Realizes R (.source t) A := by
  have checked := Proof.checked typed
  constructor
  · simpa only [Term.reindex_closed,program] using (Proof.literal (Γ := .nil) checked)
  · have eq := Proof.runLiteral (Γ := .nil) checked
    simp only [Term.reindex_closed] at eq
    exact .trans eq (.checkedEq typed)

theorem typed {p : Plan H 0} (h : Realizes R p A) :
    Typed R .nil (p.assemble Fin.elim0).erase A := by
  have t := assemble_typed h.staged (fun i => i.elim0) (fun i => i.elim0)
  rw [Term.forget_plug,Term.forget_embed] at t
  have e : Term.eraseEnv (fill (H := H) (n := 0) (fun i => i.elim0)) = ids := by
    funext i; exact i.elim0
  rwa [e,subst_ids] at t

theorem apply {f q : Plan H 0} {B : Tm H 1} {u : H}
    (fn : Realizes R f (.pi A B)) (arg : Realizes R q A)
    (formed : Typed R (.snoc .nil A) B (.head u)) (univ : R.isUniverse u) :
    Realizes R (.apply f q) (inst0 (q.assemble Fin.elim0).erase B) := by
  have move := Proof.family (Proof.base (j := .typing (.snoc .nil A) B (.head u)) formed)
    univ (Proof.run arg.staged) arg.value
  rw [Term.open_embed] at move
  have op : Proof R (.has .nil f.program (.code (.pi (Term.embed A) (Term.embed B)))) := fn.staged
  constructor
  · exact .convert (.splice op arg.staged) (.codeCong move univ) univ
  · refine .convEq (.trans (.runSplice op arg.staged) ?_) move univ
    exact .appCong (B := Term.embed B) fn.value arg.value

end Realizes

end Plan

end Mettapedia.Languages.MeTTa.Relay.StagedApplication
